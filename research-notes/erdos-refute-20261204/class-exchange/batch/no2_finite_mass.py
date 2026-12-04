"""Projected rational upper bound for all moduli surviving the order-dependent sieve."""
from no2_project import possible
from probe import HERE,ROOT
from fractions import Fraction as F
from math import gcd,prod
from functools import cache
from itertools import combinations
from pathlib import Path
import sys,argparse,json
sys.path.insert(0,str(ROOT))
from smooth273 import core_masks,find_sieves,prime_part
from sympy import factorint
def optimize_mass(B,x,groups,weights,K):
    import numpy as np
    from scipy.optimize import linprog
    pos=[i for i in range(B) if x>>i&1]
    gs=list(groups);ms=list(weights)
    wi=len(pos);ti=wi+len(gs);vi=ti+1;nn=vi+len(ms)
    R=[]
    for j,g in enumerate(gs):
        for a in range(g):
            ids=[k for k,s in enumerate(pos) if s%g==a]
            if not ids:continue
            row=np.zeros(nn);row[ids]=g;row[wi+j]=-1;R.append(row)
    for i,m in enumerate(ms):
        row=np.zeros(nn);row[wi+gs.index(gcd(m,B))]=float(weights[m]);row[ti]=-1;row[vi+i]=-1;R.append(row)
    cost=np.zeros(nn);cost[ti]=K;cost[vi:]=1;eq=np.zeros(nn);eq[:wi]=1
    sol=linprog(cost,A_ub=R,b_ub=np.zeros(len(R)),A_eq=[eq],b_eq=[1],method='highs')
    assert sol.success
    wt=[max(0,round(1e8*z)) for z in sol.x[:wi]];scale=sum(wt);assert scale>0
    u={g:F(g*max(sum(v for s,v in zip(pos,wt) if s%g==a) for a in range(g)),scale) for g in gs}
    upper=sum(sorted((w*u[gcd(m,B)] for m,w in weights.items()),reverse=True)[:K],F())
    return upper,wt
def run(n,B,lp=False):
    allowed=possible(n)
    core=tuple(m for m in allowed if B%m==0)
    outside=set(allowed)-set(core)
    primes=sorted({p for m in outside for p in factorint(m) if B%p},reverse=True)
    sieve=find_sieves(outside,primes)
    removed={m for ms in sieve.values() for m in ms}
    penalty={p:1/(1-sum(F(1,prime_part(m,p)) for m in ms)) for p,ms in sieve.items()}
    weights={m:F(1,m)*prod(v for p,v in penalty.items() if m%p==0) for m in outside-removed}
    # Entire classes removed by a projection sieve may originally have been absent;
    # excluding their prime residues still leaves a nonempty test measure.
    masks=core_masks(B,core)
    groups={}
    for m in weights:groups.setdefault(gcd(B,m),[]).append(m)
    @cache
    def gain(mask,g):
        size=mask.bit_count()
        return F(g*max(sum((mask>>i)&1 for i in range(j,B,g)) for j in range(g)),size)
    total=F();worst=None;count=0;tuned={}
    for k in range(min(len(core),n)+1):
        for subset in combinations(core,k):
            for x in masks(subset):
                count+=1
                if not x:return None
                scores=sorted((gain(x,g)*weights[m] for g,ms in groups.items() for m in ms),reverse=True)
                cap=sum(scores[:n-k],F())
                if lp and cap>=1:
                    cap,wt=optimize_mass(B,x,groups,weights,n-k)
                    tuned[f'{k}-{x}']=wt
                if cap>total:total=cap;worst=(subset,x)
    return total,count,worst,sieve,tuned
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('ns',type=int,nargs='+');p.add_argument('--base',type=int,default=30);p.add_argument('--lp',action='store_true');a=p.parse_args()
    for n in a.ns:
        r=run(n,a.base,a.lp)
        if r is None:print('covered by core',n,a.base,flush=True);continue
        cap,c,w,s,t=r
        suffix='-lp' if a.lp else ''
        (HERE/f'mass-no2-{n}-{a.base}{suffix}.json').write_text(json.dumps(dict(n=n,B=a.base,capacity=str(cap),cases=c,worst=w,sieve=s,tuned=t)),encoding='ascii')
        print(n,a.base,float(cap),c,flush=True)
