from concurrent.futures import ThreadPoolExecutor,as_completed
from hashlib import sha256
from itertools import combinations
import argparse,json,subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
TRIPLES=tuple(combinations(range(18),3))

def one(cl,idx,goal,force,out,unbounded,timeout):
    parent={t for j,t in enumerate(TRIPLES) if int(cl["parent"],16)>>j&1}
    w=cl["witnesses"][0]
    required=set(combinations(w["f"],2))|set(combinations(w["g"],2)) if force else set()
    forbidden=set(combinations(w["t"],2))-required if force else set()
    pos=sorted((*p,1) for p in required)+sorted((*p,0) for p in forbidden)
    ex18,ex17=(1000,1000) if unbounded else (486,405)
    lines=[f"{len(parent)} {goal} {ex18} {ex17}"]+[" ".join(map(str,t)) for t in sorted(parent)]
    lines += [str(len(pos))]+[" ".join(map(str,q)) for q in pos]
    inp=out/f"{idx:02d}.in";log=out/f"{idx:02d}.log"
    inp.write_text("\n".join(lines)+"\n",encoding="ascii")
    try:
        with log.open("w") as of:
            run=subprocess.run([str(HERE/"verify89.exe"),str(inp)],stdout=of,
                               stderr=subprocess.STDOUT,timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(index=idx,status="TIMEOUT",timeout=timeout)
    if run.returncode:raise ValueError(idx,run.returncode)
    records=log.read_text().splitlines()
    if records[-1].startswith("UNSAT "):
        status="UNSAT";count=int(records[-1].split()[-1])
    else:
        assert records[-2].startswith("SAT ")
        count=int(records[-2].split()[-1]);status="SAT"
        rows=list(map(int,records[-1].split()))
        assert len(rows)==18 and all(not (rows[i]>>i&1) for i in range(18))
        assert all(((rows[i]>>j)^(rows[j]>>i))&1==0 for i,j in combinations(range(18),2))
        link={(i,j) for i,j in combinations(range(18),2) if rows[i]>>j&1}
        assert len(link)==goal and required<=link and not forbidden&link
        assert all(not all(p in link for p in combinations(t,2)) for t in parent)
    return dict(index=idx,status=status,nodes=count,log_sha256=sha256(log.read_bytes()).hexdigest())

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--goal",type=int,default=89);p.add_argument("--workers",type=int,default=2)
    p.add_argument("--free",action="store_true");p.add_argument("--unbounded",action="store_true")
    p.add_argument("--shared",action="store_true")
    p.add_argument("--timeout",type=int,default=600)
    p.add_argument("idx",nargs="*",type=int);args=p.parse_args()
    classes=json.loads((HERE/("shared-classes.json" if args.shared else "classification.json")).read_bytes())["classes"]
    out=HERE/(f"link{args.goal}-"+("free" if args.free else "forced")+("-pure" if args.unbounded else "")+
              ("-shared" if args.shared else ""))
    out.mkdir(exist_ok=True)
    indices=args.idx or range(len(classes));results=[]
    with ThreadPoolExecutor(args.workers) as pool:
        fut=[pool.submit(one,classes[i],i,args.goal,not args.free,out,args.unbounded,args.timeout) for i in indices]
        for t in as_completed(fut):
            r=t.result();results.append(r);print(r,flush=True)
    path=out/("report"+("-"+"-".join(map(str,args.idx)) if args.idx else "")+".json")
    path.write_text(json.dumps(dict(goal=args.goal,forced=not args.free,prior_order_bounds=not args.unbounded,
                                   classes=sorted(results,key=lambda r:r["index"])),indent=2))
if __name__=="__main__":main()
