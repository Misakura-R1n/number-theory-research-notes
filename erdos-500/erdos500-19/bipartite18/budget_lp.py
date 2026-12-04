"""Test necessary deficit constraints for a maximal 14-point induced core."""
from itertools import combinations
from pathlib import Path
from time import perf_counter
import argparse
import numpy as np
from scipy.optimize import linprog, Bounds, LinearConstraint, milp
from scipy.sparse import csr_matrix

n=14;V=range(n);pairs=list(combinations(V,2));pi={p:i for i,p in enumerate(pairs)}
ts=list(combinations(V,3));ti={t:i for i,t in enumerate(ts)}
S=[]
for size in (2,3,4):
    for subset in combinations(V,size):
        S.append((size,[pi[p] for p in combinations(subset,2)],[ti[t] for t in combinations(subset,3)]))
A=[];B=[]
for sz,ps,es in S:
    if sz==2:continue
    a=np.zeros(91);a[ps]=-1;A.append(a);B.append((sz,ps,es))
for v in V:
    a=np.zeros(91);a[[i for i,p in enumerate(pairs) if v in p]]=1;A.append(a)
A=np.array(A);sp=csr_matrix(A)

def solve(mask,integer=False):
    edges=np.array([int((mask>>i)&1) for i in range(len(ts))])
    nedge=int(edges.sum());c=np.zeros(91,dtype=int);d=np.zeros(14,dtype=int)
    for t,e in zip(ts,edges):
        if e:
            for p in combinations(t,2):c[pi[p]]+=1
            for i in t:d[i]+=1
    lo=np.maximum(0,6-c);hi=10-c
    if np.any(hi<lo):return 'local',0,0
    b=[]
    for sz,ps,es in B:
        if sz==3:
            if edges[es[0]]: bound=max(0,22-int(c[ps].sum()))
            else:bound=1
        else:bound=max(0,222-nedge-int(edges[es].sum()))
        b.append(-bound)
    b.extend(min(8,55-int(q)) for q in d)
    if integer:
        res=milp(np.ones(91),integrality=np.ones(91),
                 bounds=Bounds(lo,hi),constraints=LinearConstraint(sp,-np.inf,b),
                 options={'time_limit':1.0})
        return res.message,res.fun,res.mip_dual_bound
    res=linprog(np.ones(91),A_ub=sp,b_ub=b,bounds=list(zip(lo,hi)),method="highs")
    return res.message,res.fun,(262-nedge)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--samples",type=int,default=10);p.add_argument("--milp",action="store_true")
    a=p.parse_args();src=Path(__file__).resolve().parents[2]/"erdos500-18"/"level-14.txt"
    with src.open() as f:
        for j in range(a.samples):
            data=f.readline();r=solve(int(data,16),a.milp);print(j,r,flush=True)
