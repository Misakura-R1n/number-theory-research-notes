"""Generate independently checkable certificates for the lower deletion layers."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
import ctypes
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZIP_DEFLATED

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path.insert(0,str(BASE))
sys.path.insert(0,str(Path(os.environ["TEMP"]) / "erdos500-graph-runtime"))
from verify_13_links import MissingPairFormula, Solver, RUNTIME
import igraph


def threshold(n):
    e = 221
    for v in range(14,n,-1):
        e = ((v-3)*e + v-1)//v
    return e


@lru_cache(None)
def triples(n):
    return tuple(combinations(range(n),3))


@lru_cache(None)
def indices(n):
    return {e:i for i,e in enumerate(triples(n))}


@lru_cache(None)
def catalogue(n):
    return frozenset(int(row,16) for row in (BASE/f"level-{n}.txt").read_text().split())


CALLBACK = ctypes.CFUNCTYPE(None,ctypes.POINTER(ctypes.c_uint))


@lru_cache(None)
def hint_library():
    return ctypes.CDLL(str(BASE/"link_search.dll"))


def link_hints(n,old,d,pairs):
    """The unchecked hint generator can be replaced by any list of witnesses.

    The final CNF and the separate verifier detect missing and invalid hints.
    """
    vcount = n-1
    minima = (ctypes.c_int*vcount)(*(d-sum(v in t for t in old) for v in range(vcount)))
    forbidden = (ctypes.c_uint*(vcount*vcount))()
    for a,b,c in old:
        for u,v,w in ((a,b,c),(a,c,b),(b,c,a)):
            forbidden[u*vcount+v] |= 1 << w
            forbidden[v*vcount+u] |= 1 << w
    answers=[]

    @CALLBACK
    def save(row):
        answers.append([i for (a,b),i in pairs if not row[a]>>b&1])

    hint_library().links(vcount,d,minima,forbidden,save)
    return answers


def permutation(n, child):
    missing = [e for e in triples(n) if e not in child]
    small = missing if len(child)>len(missing) else sorted(child)
    edges = [(v,n+i) for i,t in enumerate(small) for v in t]
    incidence = igraph.Graph(n=n+len(small),edges=edges)
    canon = incidence.canonical_permutation(color=[0]*n+[1]*len(small))[:n]
    perm = [0]*n
    for label,v in enumerate(canon):
        perm[v] = label
    target = sum(1 << indices(n)[tuple(sorted(perm[v] for v in t))] for t in child)
    if target not in catalogue(n):
        raise RuntimeError(f"unlisted {n}-vertex extension {target:x}")
    return f"{target:x}",perm


def certificate(n, mask, total, scratch):
    old = frozenset(e for i,e in enumerate(triples(n-1)) if mask>>i&1)
    d = total-len(old)
    f = MissingPairFormula(n-1)
    cover = [[f.pair_ids[p] for p in combinations(e,2)] for e in sorted(old)]
    f.clauses.extend(cover)
    pairs = [(pair,v) for pair,v in f.pair_ids.items()]
    allids = list(f.pair_ids.values())
    restrictions = [(allids,len(allids)-d),([-i for i in allids],d)]
    for v in range(n-1):
        cap = sum(v in e for e in old) + n-2-d
        restrictions.append(([i for p,i in pairs if v in p],cap))
    witnesses = []
    for lits,cap in restrictions:
        f.at_most(lits,cap)
    for missing in link_hints(n,old,d,pairs):
        omitted = set(missing)
        child = old | {(*p,n-1) for p,i in pairs if i not in omitted}
        target,perm = permutation(n,child)
        witnesses.append([missing,target,perm])
        f.clauses.append([-i for i in missing])
    cnf = f.as_bytes()
    (scratch/"f.cnf").write_bytes(cnf)
    with Solver(name="cadical153",bootstrap_with=f.clauses,with_proof=True) as final:
        if final.solve():
            raise RuntimeError("remaining assignment after enumeration")
        proof = ("\n".join(final.get_proof())+"\n").encode("ascii")
    (scratch/"f.drat").write_bytes(proof)
    check = subprocess.run([str(RUNTIME/"drat-trim.exe"),"f.cnf","f.drat"],cwd=scratch,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if check.returncode or b"s VERIFIED" not in check.stdout:
        raise RuntimeError(f"DRAT checker rejected {n},{mask:x},{total}: {check.stdout[-400:]!r}")
    return dict(mask=f"{mask:x}",edges=total,links=witnesses,
                cnf_sha256=sha256(cnf).hexdigest(),proof_sha256=sha256(proof).hexdigest()),proof


def process(job):
    n,start,jobs = job
    path = HERE/f"to-{n:02d}-{start:05d}.zip"
    if path.exists():
        with ZipFile(path) as z:
            rows = json.loads(z.read("witnesses.json"))
        if [(int(r["mask"],16),r["edges"]) for r in rows] != jobs:
            raise RuntimeError("existing batch covers a different range")
    else:
        stage = path.with_suffix(".part")
        rows = []
        with TemporaryDirectory() as scratch, ZipFile(stage,"w",compression=ZIP_DEFLATED,
                                                     compresslevel=1) as z:
            for mask,e in jobs:
                record,proof = certificate(n,mask,e,Path(scratch))
                z.writestr(f"{mask:x}-{e}.drat",proof)
                rows.append(record)
            z.writestr("witnesses.json",json.dumps(rows,separators=(",",":")))
        stage.replace(path)
    return n,len(rows),sum(len(r["links"]) for r in rows)


def run(lo,hi,workers):
    jobs = []
    for n in range(lo,hi+1):
        rows = [(m,e) for m in sorted(catalogue(n-1))
                for e in range(175 if n==13 else threshold(n), n*m.bit_count()//(n-3)+1)]
        jobs.extend((n,i,rows[i:i+40]) for i in range(0,len(rows),40))
    done = Counter()
    links = Counter()
    with ProcessPoolExecutor(workers,max_tasks_per_child=5) as executor:
        for t in as_completed([executor.submit(process,j) for j in jobs]):
            n,count,models = t.result()
            done[n] += count
            links[n] += models
            print(f"PROGRESS to {n} certified {done[n]} witnesses {links[n]}",flush=True)
    print("COMPLETE",dict(done),dict(links),flush=True)


if __name__=="__main__":
    arg=argparse.ArgumentParser()
    arg.add_argument("--lo",type=int,default=4)
    arg.add_argument("--hi",type=int,default=13)
    arg.add_argument("--workers",type=int,choices=(1,2),default=2)
    opt=arg.parse_args()
    run(opt.lo,opt.hi,opt.workers)
