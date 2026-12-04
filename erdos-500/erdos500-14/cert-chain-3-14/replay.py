"""Independently replay the complete finite proof, with optional DRAT checker.

This reader uses Python's standard library. It does not import the certificate
producer, use a SAT solver to search, or rely on an isomorphism library.
"""

import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
BASE = HERE.parent


def require(condition,message):
    if not condition:
        raise ValueError(message)


@lru_cache(None)
def indices(n):
    return {edge:i for i,edge in enumerate(combinations(range(n),3))}


@lru_cache(None)
def point_pairs(n):
    return tuple(combinations(range(n),2))


def edge_set(n,mask):
    return {edge for edge,i in indices(n).items() if mask>>i&1}


def load(n):
    contents = (BASE/f"level-{n}.txt").read_bytes()
    rows = [int(line,16) for line in contents.splitlines()]
    require(len(set(rows))==len(rows),f"duplicate {n}-vertex masks")
    quadruples = [sum(1 << indices(n)[e] for e in combinations(q,3))
                  for q in combinations(range(n),4)]
    for row in rows:
        require(0<=row<1<<len(indices(n)),f"invalid mask at {n}")
        require(all(row&t != t for t in quadruples),f"tetrahedron in {n}-vertex input")
    return set(rows),sha256(contents).hexdigest()


def cnf(n,old,d,blocked,exact):
    """Missing pairs hit each old edge. Bound their total and every incidence."""
    pairs = point_pairs(n-1)
    ids = {p:i for i,p in enumerate(pairs,1)}
    rows = [[ids[p] for p in combinations(edge,2)] for edge in sorted(old)]
    nv = len(pairs)

    def at_most(literals,limit):
        nonlocal nv
        if limit<0:
            rows.append([])
            return
        if limit>=len(literals):
            return
        previous = []
        for k,x in enumerate(literals,1):
            current = list(range(nv+1,nv+min(k,limit+1)+1))
            nv = current[-1]
            rows.append([-x,current[0]])
            for j,y in enumerate(previous):
                rows.append([-y,current[j]])
                if j+1<len(current):
                    rows.append([-x,-y,current[j+1]])
            previous = current
        rows.append([-previous[-1]])

    at_most(list(ids.values()),len(pairs)-d)
    if exact:
        at_most([-i for i in ids.values()],d)
    for v in range(n-1):
        degree = sum(v in edge for edge in old)
        at_most([i for (a,b),i in ids.items() if v in (a,b)],degree+n-2-d)
    rows.extend([[-i for i in omissions] for omissions in blocked])
    lines = [f"p cnf {nv} {len(rows)}"]
    lines.extend(" ".join(map(str,row))+" 0" for row in rows)
    return ("\n".join(lines)+"\n").encode("ascii")


def validate_proof(raw,proof,record,work,checker):
    require(sha256(raw).hexdigest()==record["cnf_sha256"],"CNF hash mismatch")
    require(sha256(proof).hexdigest()==record["proof_sha256"],"proof hash mismatch")
    if checker:
        (work/"f.cnf").write_bytes(raw)
        (work/"f.drat").write_bytes(proof)
        result = subprocess.run([checker,"f.cnf","f.drat"],cwd=work,capture_output=True)
        require(result.returncode==0 and b"s VERIFIED" in result.stdout,
                f"invalid DRAT {record['mask']}")


def witness(n,old,d,entry,targets):
    missing,tag,perm = entry
    pairs = point_pairs(n-1)
    require(sorted(set(missing))==missing and len(missing)==len(pairs)-d
            and all(1<=i<=len(pairs) for i in missing),"wrong omissions")
    omissions = frozenset(missing)
    extended = old|{(*p,n-1) for i,p in enumerate(pairs,1) if i not in omissions}
    require(len(extended)==len(old)+d and min(sum(v in e for e in extended)
            for v in range(n))==d,"invalid min-degree link witness")
    require(sorted(perm)==list(range(n)),"invalid point permutation")
    image = sum(1 << indices(n)[tuple(sorted(perm[v] for v in edge))] for edge in extended)
    require(image==int(tag,16) and image in targets,"isomorphism maps to wrong target")
    return image,tuple(missing)


def records(n):
    for path in sorted(HERE.glob(f"to-{n:02d}-*.zip")):
        with ZipFile(path) as archive:
            for r in json.loads(archive.read("witnesses.json")):
                yield r["edges"],r,r["links"],archive.read(f"{r['mask']}-{r['edges']}.drat")
    if n==13:
        for path in sorted((BASE/"cert-12-13").glob("*.zip")):
            with ZipFile(path) as archive:
                for r in json.loads(archive.read("witnesses.json")):
                    links = [(j["missing"],j["target"],j["perm"]) for j in r["links"]]
                    yield 174,r,links,archive.read(r["mask"]+".drat")
    elif n==14:
        directory = BASE/"cert-13-14"
        info = json.loads((directory/"manifest.json").read_bytes())
        for r in info["records"]:
            yield 221,r,[],(directory/(r["file_prefix"]+".drat")).read_bytes()


def replay(n,lower,parents,targets,work,checker):
    # Minimum degree is <= 3E/n. A deletion of size e gives E <= ne/(n-3).
    expected = {(p,e) for p in parents for e in range(lower,
                (221 if n==14 else (n*p.bit_count())//(n-3))+1)}
    if n==14:
        require(all(p.bit_count()==174 for p in parents),"top-layer premise")
    witnesses = Counter()
    by_total = Counter()
    seen = set()
    checksums = []
    proof_bytes = 0
    for total,r,links,proof in records(n):
        mask = int(r["mask"],16)
        slot = mask,total
        require(slot in expected and slot not in seen,f"unexpected/duplicate slot {slot}")
        seen.add(slot)
        old = edge_set(n-1,mask)
        d = total-len(old)
        blocked = []
        for entry in links:
            target,missing = witness(n,old,d,entry,targets)
            witnesses[target] += 1
            blocked.append(missing)
        require(len(set(blocked))==len(blocked),"duplicate assignment witness")
        raw = cnf(n,old,d,blocked,n!=14)
        validate_proof(raw,proof,r,work,checker)
        link_hash = sha256(json.dumps(links,separators=(",",":")).encode("ascii")).hexdigest()
        checksums.append([r["mask"],total,r["cnf_sha256"],r["proof_sha256"],link_hash])
        proof_bytes += len(proof)
        by_total[total] += 1
    require(seen==expected,f"incomplete {n}-vertex coverage: {len(expected-seen)} gaps")
    require(set(witnesses)==targets,f"incomplete catalogue image for {n}")
    return dict(parent_classes=len(parents),target_classes=len(targets),threshold=lower,
                cases=len(seen),cases_by_edge_total=dict(sorted(by_total.items())),
                labelled_links=witnesses.total(),drat_bytes=proof_bytes,
                records_sha256=sha256(json.dumps(sorted(checksums),separators=(",",":"))
                                      .encode("ascii")).hexdigest())


def construction14():
    colors = (0,)*4 + (1,)*5 + (2,)*5
    edges = set()
    for t in combinations(range(14),3):
        counts = Counter(colors[v] for v in t)
        if len(counts)==3 or any(counts[i]==2 and counts[(i+1)%3]==1 for i in range(3)):
            edges.add(t)
    require(len(edges)==220,"wrong witness size")
    count = 0
    for q in combinations(range(14),4):
        require(any(t not in edges for t in combinations(q,3)),"witness contains a tetrahedron")
        count += 1
    return dict(class_sizes=[4,5,5],edges=len(edges),quadruples_checked=count)


def main():
    args=argparse.ArgumentParser()
    args.add_argument("--checker",type=Path,help="replay every proof with this drat-trim binary")
    args.add_argument("--lo",type=int,default=4)
    args.add_argument("--hi",type=int,default=14)
    args.add_argument("--output",type=Path)
    opt=args.parse_args()
    require(4<=opt.lo<=opt.hi<=14,"invalid level bounds")
    checker = opt.checker.resolve() if opt.checker else None
    ranks = {14:221}
    for n in range(14,3,-1):
        ranks[n-1] = -(-(n-3)*ranks[n]//n)
    seed,_ = load(3)
    require(ranks[3]==1 and seed=={1},"incorrect base catalogue")
    report = dict(checked_drat=bool(checker),catalogue_sha256={},levels={},
                  construction14=construction14())
    if checker:
        report["checker_sha256"] = sha256(checker.read_bytes()).hexdigest()
    with TemporaryDirectory() as temp:
        work = Path(temp)
        parents,digest = load(opt.lo-1)
        report["catalogue_sha256"][opt.lo-1] = digest
        for n in range(opt.lo,opt.hi+1):
            targets,digest = load(n) if n<14 else (set(),None)
            if digest:
                report["catalogue_sha256"][n] = digest
            level = replay(n,ranks[n],parents,targets,work,checker)
            report["levels"][n] = level
            print(f"level {n} cases {level['cases']} links {level['labelled_links']} "
                  f"classes {level['target_classes']}",flush=True)
            parents=targets
    report["total_cases"] = sum(r["cases"] for r in report["levels"].values())
    report["total_links"] = sum(r["labelled_links"] for r in report["levels"].values())
    print(f"verified {report['total_cases']} cases and {report['total_links']} witnesses",flush=True)
    if opt.output:
        opt.output.write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")


if __name__=="__main__":
    main()
