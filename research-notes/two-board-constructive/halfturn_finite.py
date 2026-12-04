from itertools import combinations
from math import gcd
from pathlib import Path
import json,os,sys,time
from pysat.solvers import Solver

def solve(k):
    n=k*k
    pairs=[(x,y) for x in range(n//2) for y in range(n)]
    def rot(p):return n-1-p[0],n-1-p[1]
    code={point:v for v,p in enumerate(pairs,1) for point in (p,rot(p))}
    need=(24*n+15*k)//32+1
    with Solver(name="minicard") as sat:
        sat.add_atmost([-i for i in range(1,len(pairs)+1)],len(pairs)-need)
        lines=0
        for dx in range((n-1)//2+1):
            for dy in range(-(n-1)//2,(n-1)//2+1):
                if gcd(dx,abs(dy))!=1 or (dx==0 and dy!=1):continue
                for x in range(n):
                    for y in range(n):
                        if 0<=x-dx<n and 0<=y-dy<n:continue
                        if not (0<=x+2*dx<n and 0<=y+2*dy<n):continue
                        row=[];a=x;b=y
                        while 0<=a<n and 0<=b<n:
                            row.append(code[a,b]);a+=dx;b+=dy
                        row_ids=sorted(set(row))
                        if len(row)==len(row_ids):
                            sat.add_atmost(row_ids,2)
                        else:
                            assert len(row)==2*len(row_ids)
                            sat.add_atmost(row_ids,1)
                        lines+=1
        sat.conf_budget(100000)
        ok=sat.solve_limited()
        print(k,n,need,lines,ok,sat.accum_stats(),flush=True)
        if ok:
            accept=set(sat.get_model());half=[p for j,p in enumerate(pairs,1) if j in accept]
            full=half+[rot(p) for p in half]
            assert 32*len(half)>24*n+15*k and all(
                (a[0]-b[0])*(a[1]-c[1]) != (a[0]-c[0])*(a[1]-b[1])
                for a,b,c in combinations(full,3))
            Path(f"halfturn-k{k}.json").write_text(json.dumps(half))

if __name__=="__main__":solve(int(sys.argv[1]))
