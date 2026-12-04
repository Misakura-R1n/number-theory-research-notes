"""Independent SAT encoding for a 61-link extension of a 275-edge parent on 15 points."""
from itertools import combinations
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
RUNTIME=Path(os.environ["TEMP"])/"erdos963-sat-runtime"
sys.path.insert(0,str(RUNTIME))
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver


class Formula:
    def __init__(self,npairs):
        self.top=npairs
        self.cl=[]
        self.one=self.new()
        self.cl.append([self.one])

    def new(self):
        self.top+=1
        return self.top

    def thresholds(self, xs):
        # p[k] <-> the sum of variables already seen is at least k.
        p=[self.one]
        for x in xs:
            q=[self.one]
            for i in range(1,len(p)+1):
                a=p[i] if i<len(p) else -self.one
                b=p[i-1]
                z=self.new()
                self.cl.extend([[-a,z],[-x,-b,z],[-z,a,x],[-z,a,b]])
                q.append(z)
            p=q
        return p+[-self.one]
    def lex(self, xs,ys):
        # Lexicographic descent under a permutation; its global maximal labeling survives.
        prefix=self.one
        for x,y in zip(xs,ys):
            if x==y:continue
            self.cl.append([-prefix,x,-y])
            eq=self.new()
            self.cl.extend([[-prefix,x,y,eq],[-prefix,-x,-y,eq]])
            prefix=eq


def build(parent,mins,sym):
    triples=list(combinations(range(15),3))
    mask=int((HERE/"maximum-chain/level-15.txt").read_text().split()[parent],16)
    edges={t for i,t in enumerate(triples) if mask>>i&1}
    assert len(edges)==275 and all(sum(v in t for t in edges)==55 for v in range(15))
    assert all(not all(t in edges for t in combinations(q,3)) for q in combinations(range(15),4))
    pairs=list(combinations(range(15),2))
    ids={p:i+1 for i,p in enumerate(pairs)}
    f=Formula(len(pairs))
    for t in sorted(edges):f.cl.append([-ids[p] for p in combinations(t,2)])
    k=CardEnc.equals(list(ids.values()),61,top_id=f.top,encoding=EncType.cardnetwrk)
    f.cl.extend(k.clauses);f.top=k.nv
    ds=[f.thresholds([ids[p] for p in pairs if v in p]) for v in range(15)]
    for row in ds:f.cl.append([row[mins]])
    for (i,j),x in ids.items():
        b=6+sum(i in t and j in t for t in edges)
        for a in range(mins,15):
            if b-a>mins:f.cl.append([ds[i][a+1],ds[j][b-a]])
            if b+1-a>mins:f.cl.append([-x,ds[i][a+1],ds[j][b+1-a]])
    if sym:
        # Compare degrees first (unary representation) and then the link incidence string.
        raw=(HERE/f"ext61/parent-{parent}.txt").read_text().splitlines()
        for s in raw[276:276+sym]:
            p=list(map(int,s.split()))
            assert sorted(p)==list(range(15)) and {tuple(sorted(p[v] for v in e)) for e in edges}==edges
            dx=[ds[v][h] for v in range(15) for h in range(14,mins,-1)]
            dy=[ds[p[v]][h] for v in range(15) for h in range(14,mins,-1)]
            f.lex(dx+list(ids.values()),dy+[ids[tuple(sorted((p[i],p[j])))] for i,j in pairs])
    return f,pairs,edges


def go(parent,opt):
    f,pairs,edges=build(parent,opt.min,opt.sym)
    root=HERE/f"ext61/sat-{parent}-min{opt.min}-sym{opt.sym}"
    raw=(f"p cnf {f.top} {len(f.cl)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in f.cl)).encode("ascii")
    start=time.monotonic()
    with Solver(name=opt.solver,bootstrap_with=f.cl,with_proof=opt.proof) as sat:
        sat.conf_budget(opt.conflicts)
        r=sat.solve_limited()
        rec=dict(parent=parent,min=opt.min,sym=opt.sym,variables=f.top,clauses=len(f.cl),satisfiable=r,
                 conflicts=sat.accum_stats()["conflicts"],seconds=round(time.monotonic()-start,3))
        if r:
            model=set(sat.get_model())
            full=edges|{(*p,15) for i,p in enumerate(pairs,1) if i in model}
            assert len(full)==336 and all(not all(t in full for t in combinations(q,3)) for q in combinations(range(16),4))
            rec["edges"]=sorted(full)
        if r is False and opt.proof:
            Path(str(root)+".cnf").write_bytes(raw)
            Path(str(root)+".drat").write_bytes(("\n".join(sat.get_proof())+"\n").encode("ascii"))
            chk=subprocess.run([str(RUNTIME/"drat-trim.exe"),str(root)+".cnf",str(root)+".drat"],capture_output=True)
            assert chk.returncode==0 and b"s VERIFIED" in chk.stdout
            Path(str(root)+".checked").write_bytes(chk.stdout)
            rec["drat_verified"]=True
        Path(str(root)+".json").write_text(json.dumps(rec),encoding="utf8")
        print({k:v for k,v in rec.items() if k!="edges"},flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("indices",type=int,nargs="+")
    parser.add_argument("--min",type=int,default=6);parser.add_argument("--sym",type=int,default=10)
    parser.add_argument("--conflicts",type=int,default=10000)
    parser.add_argument("--solver",default="g4");parser.add_argument("--proof",action="store_true")
    options=parser.parse_args()
    for index in options.indices:go(index,options)
