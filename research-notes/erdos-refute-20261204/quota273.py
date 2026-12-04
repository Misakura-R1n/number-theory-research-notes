"""Certify the remaining projected cases with separate cardinality budgets for the two parities."""
from collections import defaultdict,Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd,prod
from pathlib import Path
import json
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from sympy import divisors,primerange,factorint
from smooth273 import core_masks,prime_part


def run(path):
    data=json.loads(path.read_text())
    B=data['base'];K=data['K'];N=data['limit']
    assert data['full']
    hard={(tuple(map(Q,a)),tuple(map(Q,b)),t) for a,b,t,w,v in data['rows'] if Q(v)>=1}
    gs=tuple(divisors(B));eligible=[(p-1)//2 for p in primerange(5,2*N+2)]
    core=tuple(m for m in eligible if B%m==0)
    gone=set();factors={}
    for raw,ms in data['sieves'].items():
        p=int(raw);gone.update(ms)
        factors[p]=1/(1-sum(Q(1,prime_part(m,p)) for m in ms))
    mult=prod(factors.values())
    cd=defaultdict(list)
    for m in eligible:
        if m in core or m in gone:continue
        w=prod(v for p,v in factors.items() if m%p==0)*Q(1,m)
        c=sum((p-1)*e for p,e in factorint(m).items())
        cd[gcd(m,B)].append((w,m,c))
    for g in gs:cd[g].sort(reverse=True)
    @cache
    def pool(g,k):
        return [(v,m) for v,m,c in cd[g] if c<k][:K]
    @cache
    def highest(A,k):
        options=[(w*a,m) for g,a in zip(gs,A) for w,m in pool(g,k)]
        if 2**max(0,k-1)>N:
            # Ignore any distinctness constraint on unseen terms; this is an upper bound.
            options.extend((max(A)*mult/N,-1-j) for j in range(K))
        return sorted(options,reverse=True)[:K]
    masks=core_masks(B,core)
    @cache
    def prof(S):
        res=set()
        for u in masks(S):
            R=[j for j in range(B) if u>>j&1];assert R
            res.add(tuple(Q(g*max(sum(j%g==r for j in R) for r in range(g)),len(R)) for g in gs))
        return res
    failures=set()
    for owner in product((0,1,2),repeat=len(core)):
        sel=[tuple(m for m,j in zip(core,owner) if j==s) for s in range(2)]
        t=K-len(sel[0])-len(sel[1])
        for a,b in product(prof(sel[0]),prof(sel[1])):
            two=tuple(sorted([(a,len(sel[0])),(b,len(sel[1]))]))
            if (two[0][0],two[1][0],t) in hard:failures.add(two)
    report=[];worst=Q(0);unknown=0;methods=Counter()
    for ((A,jA),(C,jC)) in sorted(failures):
        results=[]
        for k in range(jA,K-jC+1):
            la=k-jA;lb=K-k-jC
            a=highest(A,k);b=highest(C,K-k)
            if sum((v for v,m in a[:la]),Q(0))<1:
                method='a';bound=sum((v for v,m in a[:la]),Q(0));params=[]
            elif sum((v for v,m in b[:lb]),Q(0))<1:
                method='b';bound=sum((v for v,m in b[:lb]),Q(0));params=[]
            else:
                av={m:v for v,m in a};bv={m if m>0 else m-K:v for v,m in b}
                labels=sorted(set(av)|set(bv));n=len(labels)
                row=[];col=[];val=[];rhs=[]
                for i,m in enumerate(labels):
                    aa=float(av.get(m,0));bb=float(bv.get(m,0))
                    row.extend([2*i]*3+[2*i+1]*3);col.extend([0,1,i+3,0,2,i+3])
                    val.extend([aa,-1,-1,-bb,-1,-1]);rhs.extend([0,-bb])
                M=coo_matrix((val,(row,col)),shape=(2*n,3+n)).tocsr()
                res=linprog([0,la,lb]+[1]*n,A_ub=M,b_ub=rhs,
                            bounds=[(0,1)]+[(0,None)]*(2+n),method='highs')
                assert res.success
                w,h,l=[Q(round(v*10**8),10**8) for v in res.x[:3]]
                assert 0<=w<=1 and min(h,l)>=0
                bound=la*h+lb*l+sum(max(Q(0),w*av.get(m,0)-h,(1-w)*bv.get(m,0)-l) for m in labels)
                method='dual';params=list(map(str,(w,h,l)))
            worst=max(worst,bound);unknown+=bound>=1;methods[method]+=1
            results.append((k,method,params,str(bound)))
        report.append(dict(a=list(map(str,A)),b=list(map(str,C)),ja=jA,jb=jC,splits=results))
    dest=path.with_name('quota-'+path.name)
    dest.write_text(json.dumps(dict(K=K,base_certificate=path.name,rows=report,unresolved=unknown,
                                    worst_refined=str(worst),methods=methods)))
    print('K',K,'profile ownership cases',len(failures),'split certificates',methods,'unresolved',unknown,
          'worst refined bound',float(worst),flush=True)


if __name__=='__main__':
    for s in sys.argv[1:]:run(Path(s))
