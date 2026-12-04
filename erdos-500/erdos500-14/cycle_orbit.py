"""Search all cycle types with few orbits on triples, at unrestricted edit distance."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from math import gcd
import argparse
import json
import os
import sys
import time

sys.path.insert(0,str(Path(os.environ["TEMP"])/"erdos963-sat-runtime"))
from pysat.solvers import Solver


def partitions(n, largest):
    if not n:
        yield ()
    for first in range(min(largest,n),0,-1):
        for rest in partitions(n-first,first):
            yield (first,)+rest


def permutation(cycles):
    p=[]
    for length in cycles:
        start=len(p)
        p.extend(start+(i+1)%length for i in range(length))
    return p


def orbit_data(cycles):
    p=permutation(cycles)
    n=len(p)
    rows=[]
    assignment={}
    for t in combinations(range(n),3):
        if t in assignment:continue
        orbit=[]
        while t not in assignment:
            assignment[t]=len(rows)+1
            orbit.append(t)
            t=tuple(sorted(p[i] for i in t))
        rows.append(orbit)
    return rows,assignment


class Formula:
    def __init__(self,n):
        self.top=n
        self.clauses=[]

    def atleast(self, variables, minimum):
        # Node (i,b) requires weight >= b from suffix i. A true node
        # forces the branch corresponding to the actual value of variable i.
        terms=sorted([(weight,var) for var,weight in variables if weight],reverse=True)
        divisor=0
        for w,_ in terms:divisor=gcd(w,divisor)
        if divisor:
            minimum=(minimum+divisor-1)//divisor
            terms=[(w//divisor,v) for w,v in terms]
        suffix=[0]*(len(terms)+1)
        for i in range(len(terms)-1,-1,-1):suffix[i]=suffix[i+1]+terms[i][0]
        @lru_cache(None)
        def node(i,b):
            if b<=0:return True
            if b>suffix[i]:return False
            w,v=terms[i]
            hi=node(i+1,b-w)
            lo=node(i+1,b)
            if type(hi) is int and hi==lo and type(lo) is int:return hi
            self.top+=1
            z=self.top
            for lit,child in [(-v,hi),(v,lo)]:
                if child is True:continue
                self.clauses.append([-z,lit]+([] if child is False else [child]))
            return z
        root=node(0,minimum)
        if root is not True:self.clauses.append([] if root is False else [root])


def case(n,cycles,target,budget,proof_prefix=None):
    old_bound={16:275,17:338}[n]
    rows,which=orbit_data(cycles)
    f=Formula(len(rows))
    forbid={tuple(sorted({which[t] for t in combinations(q,3)})) for q in combinations(range(n),4)}
    f.clauses.extend([[-v for v in orbit_clause] for orbit_clause in sorted(forbid)])
    f.atleast([(i,len(row)) for i,row in enumerate(rows,1)],target)
    base=0
    for length in cycles:
        f.atleast([(i,sum(base in t for t in row)) for i,row in enumerate(rows,1)],target-old_bound)
        base+=length
    with Solver(name="g4",bootstrap_with=f.clauses,with_proof=proof_prefix is not None) as sat:
        sat.conf_budget(budget)
        start=time.monotonic()
        verdict=sat.solve_limited()
        out=dict(n=n,cycles=cycles,target=target,orbits=len(rows),satisfiable=verdict,
                 variables=f.top,clauses=len(f.clauses),conflicts=sat.accum_stats()["conflicts"],
                 seconds=round(time.monotonic()-start,4))
        if verdict:
            model=set(sat.get_model())
            selected=sorted(t for t,i in which.items() if i in model)
            members=set(selected)
            assert len(selected)>=target and all(not all(t in members for t in combinations(q,3)) for q in combinations(range(n),4))
            out["triples"]=selected
        if verdict is False and proof_prefix is not None:
            cnf=f"p cnf {f.top} {len(f.clauses)}\n"+"".join(
                    " ".join(map(str,cl))+" 0\n" for cl in f.clauses)
            Path(str(proof_prefix)+".cnf").write_bytes(cnf.encode("ascii"))
            Path(str(proof_prefix)+".drat").write_bytes(("\n".join(sat.get_proof())+"\n").encode("ascii"))
    return out


if __name__=="__main__":
    args=argparse.ArgumentParser()
    args.add_argument("n",type=int,choices=[16,17]);args.add_argument("--max-orbits",type=int,default=80)
    args.add_argument("--conflicts",type=int,default=10000);args.add_argument("--target",type=int)
    a=args.parse_args()
    target=a.target if a.target is not None else {16:336,17:406}[a.n]
    candidates=[]
    for cy in partitions(a.n,a.n):
        k=len(orbit_data(cy)[0])
        if k<=a.max_orbits:candidates.append((k,cy))
    saved=[]
    path=Path(f"global-cyclic-{a.n}-{target}-{a.max_orbits}.json")
    for k,cy in sorted(candidates):
        rec=case(a.n,cy,target,a.conflicts);saved.append(rec)
        path.write_text(json.dumps(saved),encoding="utf8")
        if rec["satisfiable"]:
            print("witness",cy,flush=True);break
    print(a.n,len(candidates),{str(key):sum(r["satisfiable"] is key for r in saved)
          for key in (True,False,None)},flush=True)
