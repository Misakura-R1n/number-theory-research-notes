from itertools import combinations
from pathlib import Path
from hashlib import sha256
import argparse
import json
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"erdos500-17"))
from sat_extension61 import Formula, Solver, CardEnc, EncType, RUNTIME

def build(ix,target):
    ent=json.loads((HERE/"kostochka-18.json").read_text())[ix]
    raw=int(ent["mask"],16)
    pairs=list(combinations(range(18),2))
    var={p:i+1 for i,p in enumerate(pairs)}
    E={e for i,e in enumerate(combinations(range(18),3)) if raw>>i&1}
    f=Formula(153)
    f.cl.extend([[-var[p] for p in combinations(e,2)] for e in sorted(E)])
    card=CardEnc.equals(list(var.values()),target,top_id=f.top,encoding=EncType.cardnetwrk)
    f.cl.extend(card.clauses);f.top=card.nv
    ds=[f.thresholds([var[p] for p in pairs if v in p]) for v in range(18)]
    low=target-81
    for row in ds:f.cl.append([row[low]])
    for (i,j),x in var.items():
        bound=target-81+sum(i in e and j in e for e in E)
        for a in range(low,18):
            if bound-a>low:f.cl.append([ds[i][a+1],ds[j][bound-a]])
            if bound+1-a>low:f.cl.append([-x,ds[i][a+1],ds[j][bound+1-a]])
    for p in ent["auto"]:
        assert {tuple(sorted(p[v] for v in t)) for t in E}==E
        first=[ds[v][h] for v in range(18) for h in range(17,low,-1)]
        moved=[ds[p[v]][h] for v in range(18) for h in range(17,low,-1)]
        f.lex(first+list(var.values()),moved+[var[tuple(sorted((p[i],p[j])))] for i,j in pairs])
    return f,E,pairs

def solve(n,target,limit,proof):
    f,E,pairs=build(n,target)
    base=HERE/f"sat-parent{n}-link{target}"
    st=time.monotonic()
    with Solver(name="g4",bootstrap_with=f.cl,with_proof=proof) as sat:
        sat.conf_budget(limit);ans=sat.solve_limited()
        rec=dict(parent=n,target=target,answer=ans,conflicts=sat.accum_stats()["conflicts"],seconds=time.monotonic()-st)
        if ans:
            model=set(sat.get_model())
            edges=E|{(*p,18) for j,p in enumerate(pairs,1) if j in model}
            assert len(edges)==486+target and all(not all(e in edges for e in combinations(q,3)) for q in combinations(range(19),4))
            rec["witness"]=sorted(edges)
        if ans is False and proof:
            Path(str(base)+".cnf").write_text(f"p cnf {f.top} {len(f.cl)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in f.cl),encoding="ascii")
            Path(str(base)+".drat").write_text("\n".join(sat.get_proof())+"\n",encoding="ascii")
            p=subprocess.run([str(RUNTIME/"drat-trim.exe"),str(base)+".cnf",str(base)+".drat"],capture_output=True)
            assert p.returncode==0 and b"s VERIFIED" in p.stdout
            Path(str(base)+".checked").write_bytes(p.stdout)
            rec["drat"]=True
    Path(str(base)+".json").write_text(json.dumps(rec),encoding="utf8")
    print({k:v for k,v in rec.items() if k!="witness"},flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("indices",type=int,nargs="+")
    ap.add_argument("--target",type=int,default=88);ap.add_argument("--conflicts",type=int,default=10000)
    ap.add_argument("--proof",action="store_true");a=ap.parse_args()
    for i in a.indices:solve(i,a.target,a.conflicts,a.proof)
