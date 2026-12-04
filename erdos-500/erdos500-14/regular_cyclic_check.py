"""Check the exact maxima for translation-invariant triple graphs on Z/16 and Z/17."""
from itertools import combinations
from pathlib import Path
import json
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
RUNTIME=Path(os.environ["TEMP"])/"erdos963-sat-runtime"
sys.path.insert(0,str(RUNTIME))
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver


def translate(t,n,h):
    return tuple(sorted((v+h)%n for v in t))


def run(n,maximum):
    representatives={}
    for t in combinations(range(n),3):
        orbit={translate(t,n,h) for h in range(n)}
        assert len(orbit)==n
        representatives[t]=min(orbit)
    indices={x:i for i,x in enumerate(sorted(set(representatives.values())),1)}
    tetra={tuple(sorted({indices[representatives[t]] for t in combinations(q,3)})) for q in combinations(range(n),4)}
    clauses=[[-v for v in c] for c in sorted(tetra)]
    need=maximum//n+1
    count=CardEnc.atleast(list(indices.values()),need,encoding=EncType.cardnetwrk)
    cnf=clauses+count.clauses
    directory=ROOT/"orbit-certs"
    directory.mkdir(exist_ok=True)
    base=directory/f"regular-plain-{n}-exclude-{need*n}"
    Path(str(base)+".cnf").write_bytes((f"p cnf {count.nv} {len(cnf)}\n"+
        "".join(" ".join(map(str,c))+" 0\n" for c in cnf)).encode())
    with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as sat:
        assert sat.solve() is False
        Path(str(base)+".drat").write_bytes(("\n".join(sat.get_proof())+"\n").encode())
    proc=subprocess.run([str(RUNTIME/"drat-trim.exe"),str(base)+".cnf",str(base)+".drat"],capture_output=True)
    assert proc.returncode==0 and b"s VERIFIED" in proc.stdout
    Path(str(base)+".checked.txt").write_bytes(proc.stdout)
    saved=json.loads((ROOT/"global-regular-cyclic-extrema.json").read_text())
    witness=next(x for x in saved if x["n"]==n and x["satisfiable"])
    edges={tuple(t) for t in witness["triples"]}
    assert len(edges)==maximum
    assert {translate(t,n,1) for t in edges}==edges
    assert all(not all(t in edges for t in combinations(q,3)) for q in combinations(range(n),4))
    print({"n":n,"orbits":len(indices),"maximum":maximum,"next_value":need*n,
           "certificate_verified":True},flush=True)


if __name__=="__main__":
    run(16,304)
    run(17,374)
