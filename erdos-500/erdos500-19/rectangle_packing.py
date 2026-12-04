"""Compare the lower-hinge deficit to a feasible rectangle packing in arbitrary bipartite tournaments."""
from fractions import Fraction
from itertools import combinations
from collections import Counter
from functools import cache
from random import Random
import argparse

def values(a,b,rows,off=0):
    cols=[a-sum(r>>j&1 for r in rows) for j in range(b)]
    rs=[r.bit_count() for r in rows];ts=[]
    for t in range(1,max(a,b+abs(off))+2):
        u=max(0,min(a,t-max(off,0)));v=max(0,min(b,t-max(-off,0)))
        h=u*v-sum(max(v-d,0) for d in rs)-sum(max(u-d,0) for d in cols)
        ts.append(max(0,h))
    deficit=sum(ts)
    if not deficit:return 0,0,[],{}
    avail=(1<<b)-1;cycles=[];cost=Counter()
    for i,k in combinations(range(a),2):
        l=rows[i]&~rows[k];r=rows[k]&~rows[i]
        if not l or not r:continue
        for j in range(b):
            if not l>>j&1:continue
            for q in range(b):
                if not r>>q&1:continue
                keys=((0,i,k,j),(0,i,k,q),(1,min(j,q),max(j,q),i),(1,min(j,q),max(j,q),k))
                cycles.append(keys);cost.update(keys)
    pack=sum(Fraction(1,max(cost[p] for p in cs)) for cs in cycles)
    return deficit,pack,cycles,cost

def solveLP(cycles,cost):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    lookup={p:i for i,p in enumerate(cost)};row=[];col=[]
    for j,cs in enumerate(cycles):
        for p in cs:row.append(lookup[p]);col.append(j)
    A=coo_matrix((np.ones(len(row)),(row,col)),shape=(len(cost),len(cycles)))
    sol=linprog(-np.ones(len(cycles)),A_ub=A,b_ub=np.ones(len(cost)),method='highs')
    return -sol.fun

def go(a,b,samples,seed):
    rng=Random(seed);seen=set();worst=5;bad=0
    for _ in range(samples):
        rows=tuple(sorted(rng.getrandbits(b) for i in range(a)))
        if rows in seen:continue
        seen.add(rows)
        for off in [0,1,-1,2,-2]:
            d,p,cs,ct=values(a,b,rows,off)
            if d:
                ratio=float(p/d)
                if ratio<worst:worst=ratio
                if p<d:
                    lp=solveLP(cs,ct);bad+=1
                    if lp<d-1e-6:print('LPFAIL',a,b,rows,off,d,float(p),lp,flush=True);return
    print(a,b,len(seen),worst,'elementary failures',bad,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('a',type=int);p.add_argument('b',type=int);p.add_argument('n',type=int);p.add_argument('--seed',type=int,default=1341);ar=p.parse_args();go(ar.a,ar.b,ar.n,ar.seed)
