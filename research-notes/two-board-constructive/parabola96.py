"""Actual integer lines in the four parabolas of frozen cut 96cb2e."""
import argparse
from collections import defaultdict
from math import gcd,comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def lines(p,h):
    P=[(x,(x*x+j*h)%p) for x in range(p) for j in range(4)]
    for i,(x,y) in enumerate(P):
        slopes=defaultdict(list);earlier=set()
        for k,(X,Y) in enumerate(P):
            if i==k:continue
            a,b=X-x,Y-y;g=gcd(a,b)
            a//=g;b//=g
            if a<0 or (not a and b<0):a,b=-a,-b
            if k<i:earlier.add((a,b))
            else:slopes[a,b].append(k)
        for d,ls in slopes.items():
            if len(ls)>=2 and d not in earlier:yield d,[i]+ls


def calculate(p,h):
    N=4*p;rows=[];cols=[];dirs=[];ntriples=0
    for j,(d,vs) in enumerate(lines(p,h)):
        rows.extend([j]*len(vs));cols.extend(vs);dirs.append(d)
        ntriples+=comb(len(vs),3)
    A=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(dirs),N)).tocsr()
    results={}
    for label,keep in [('axes',np.array([a==0 or b==0 for a,b in dirs])),
                       ('small',np.array([max(a,abs(b))<=3 for a,b in dirs])),
                       ('all',np.ones(len(dirs),dtype=bool))]:
        res=linprog(-np.ones(N),A_ub=A[keep],b_ub=np.full(sum(keep),2),bounds=(0,1),method='highs')
        results[label]=round(-res.fun,6)
    return len(dirs),ntriples,results


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('p',type=int);a.add_argument('h',type=int,nargs='+');o=a.parse_args()
    assert all(pow(v%o.p,(o.p-1)//2,o.p)==1 for v in range(-6,7) if v)
    for h in o.h:
        assert pow(h,(o.p-1)//2,o.p)==o.p-1
        print(o.p,h,calculate(o.p,h),flush=True)
