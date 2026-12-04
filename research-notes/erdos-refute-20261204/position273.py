"""Choose an exact test probability on individual surviving positions of the core period."""
from collections import defaultdict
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
    G=tuple(divisors(B));eligible=[(p-1)//2 for p in primerange(5,2*N+2)]
    core=tuple(m for m in eligible if B%m==0);gone=set();dist={}
    for key,ms in data['sieves'].items():
        p=int(key);gone.update(ms);dist[p]=1/(1-sum(Q(1,prime_part(m,p)) for m in ms))
    mult=prod(dist.values());bucket=defaultdict(list)
    for m in eligible:
        if m in core or m in gone:continue
        if data['degree'] and sum((p-1)*e for p,e in factorint(m).items())>=K:continue
        bucket[gcd(m,B)].append(Q(1,m)*prod(v for p,v in dist.items() if m%p==0))
    for g in G:bucket[g]=sorted(bucket[g],reverse=True)[:K]
    masks=core_masks(B,core)
    @cache
    def profile(u):
        R=[j for j in range(B) if u>>j&1]
        return tuple(Q(g*max(sum(v%g==r for v in R) for r in range(g)),len(R)) for g in G)
    work=set()
    for owner in product((0,1,2),repeat=len(core)):
        sets=[tuple(m for m,j in zip(core,owner) if j==s) for s in range(2)]
        t=K-sum(map(len,sets))
        for u,v in product(masks(sets[0]),masks(sets[1])):
            a,b=sorted((profile(u),profile(v)))
            if (a,b,t) in hard:work.add((min(u,v),max(u,v),t))
    worst=Q();out=[]
    for u,v,t in sorted(work):
        pos=[(s,i) for s,mask in enumerate((u,v)) for i in range(B) if mask>>i&1]
        n=len(pos);ng=len(G);delta=n+ng
        terms=[(j,c) for j,g in enumerate(G) for c in bucket[g][:t]]
        nv=delta+1+len(terms)
        rows=[];cols=[];vals=[];nr=0
        for j,g in enumerate(G):
            for s in (0,1):
                for a in range(g):
                    idx=[i for i,(side,x) in enumerate(pos) if side==s and x%g==a]
                    if not idx:continue
                    rows.extend([nr]*(1+len(idx)));cols.extend([n+j]+idx);vals.extend([-1]+[g]*len(idx));nr+=1
        for i,(j,c) in enumerate(terms):
            rows.extend([nr]*3);cols.extend([n+j,delta,delta+1+i]);vals.extend([float(c),-1,-1]);nr+=1
        mat=coo_matrix((vals,(rows,cols)),shape=(nr,nv)).tocsr()
        lp=linprog([0]*delta+[t]+[1]*len(terms),A_ub=mat,b_ub=np.zeros(nr),
                   A_eq=[[1]*n+[0]*(nv-n)],b_eq=[1],bounds=(0,None),method='highs')
        assert lp.success
        w=[max(0,round(y*10**8)) for y in lp.x[:n]];den=sum(w);assert den
        coef=[Q(g*max(sum(a for a,(side,x) in zip(w,pos) if side==s and x%g==r)
                             for s in (0,1) for r in range(g)),den) for g in G]
        top=sorted((c*coef[j] for j,c in terms),reverse=True)[:t]
        assert top[-1]>=max(coef)*mult/N
        cap=sum(top,Q());worst=max(worst,cap)
        out.append([u,v,t,w,str(cap)])
    dest=path.with_name('positions-'+path.name)
    dest.write_text(json.dumps(dict(K=K,base_certificate=path.name,rows=out,unresolved=sum(Q(r[-1])>=1 for r in out))))
    print('K',K,'position pairs',len(out),'unresolved',sum(Q(r[-1])>=1 for r in out),'worst',float(worst),flush=True)


if __name__=='__main__':
    for s in sys.argv[1:]:run(Path(s))
