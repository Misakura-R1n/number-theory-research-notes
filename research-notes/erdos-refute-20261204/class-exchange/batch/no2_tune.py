"""Refine the surviving finite-period cases by rational test measures and quota multipliers."""
import argparse,json,sys
from collections import Counter
from fractions import Fraction as F
from math import gcd,prod
from functools import cache
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from no2_lcm import layers
from no2_project import possible
from probe import HERE,ROOT
sys.path.insert(0,str(ROOT))
from smooth273 import find_sieves,prime_part

def bound(B,x,K,mm,coef,quotas):
    pos=[i for i in range(B) if x>>i&1];gs=sorted({gcd(m,B) for m in mm});N=len(pos)
    e0=N;t0=e0+len(gs);z0=t0+1;u0=z0+len(mm);nv=u0+len(quotas)
    row=[];col=[];val=[];nr=0
    def add(v):
        nonlocal nr
        for j,c in v:row.append(nr);col.append(j);val.append(c)
        nr+=1
    for gi,g in enumerate(gs):
        for r in range(g):
            ids=[i for i,s in enumerate(pos) if s%g==r]
            if ids:add([(a,g) for a in ids]+[(e0+gi,-1)])
    for j,m in enumerate(mm):
        add([(e0+gs.index(gcd(m,B)),float(coef[m])),(t0,-1),(z0+j,-1)]+[(u0+t,1) for t,(q,h) in enumerate(quotas) if m%q==0])
    objective=[0]*t0+[K]+[1]*len(mm)+[-h for q,h in quotas]
    A=coo_matrix((val,(row,col)),shape=(nr,nv)).tocsr()
    sol=linprog(objective,A_ub=A,b_ub=[0]*nr,A_eq=[[1]*N+[0]*(nv-N)],b_eq=[1],method='highs')
    if sol.status==3:
        # Incompatible mandatory quotas. Obtain an explicit linear separating inequality.
        assert quotas
        def slack(ws):return sum(sorted((sum(w for (q,h),w in zip(quotas,ws) if m%q==0) for m in mm),reverse=True)[:K])-sum(h*w for (q,h),w in zip(quotas,ws))
        from itertools import product
        for ws in product(range(4),repeat=len(quotas)):
            if slack(ws)<0:return F(-1),[],list(ws)
    assert sol.success,(sol.status,sol.message)
    scale=10**8;wt=[max(0,round(t*scale)) for t in sol.x[:N]];mult=[max(0,round(t*scale)) for t in sol.x[u0:]]
    gains={g:F(g*max(sum(w for i,w in zip(pos,wt) if i%g==r) for r in range(g)),sum(wt)) for g in gs}
    yield_score={m:coef[m]*gains[gcd(m,B)]+F(sum(w for (q,h),w in zip(quotas,mult) if m%q==0),scale) for m in mm}
    maxmass=sum(sorted(yield_score.values(),reverse=True)[:K],F())-F(sum(h*w for (q,h),w in zip(quotas,mult)),scale)
    return maxmass,wt,mult

def run(n,B):
    doc=json.loads((HERE/f'period-no2-{n}-{B}.json').read_text());pool=possible(n);previous=doc['bad'];bad=[];records=[];worst=F(-1)
    @cache
    def terms(L):
        ms=tuple(m for m in pool if L%m==0 and B%m)
        ps=[p for p,q in reversed(layers(L)) if B%p]
        sieve=find_sieves(set(ms),ps);dead={m for vs in sieve.values() for m in vs}
        pen={p:1/(1-sum(F(1,prime_part(m,p)) for m in vs)) for p,vs in sieve.items()}
        coeff=[{m:F(1,m) for m in ms}]
        if dead:coeff.append({m:F() if m in dead else F(1,m)*prod(f for p,f in pen.items() if not m%p) for m in ms})
        return ms,coeff
    for L,ch,x,_ in previous:
        mm,cc=terms(L);q=[(e,p-sum(d%e==0 for d in ch)) for p,e in layers(L) if p>sum(d%e==0 for d in ch)]
        proofs=[]
        for j,co in enumerate(cc):
            cap,w,z=bound(B,x,n-len(ch),mm,co,q);proofs.append((cap,j,w,z))
            if cap<1:break
        v,j,w,z=min(proofs);worst=max(worst,v)
        if v>=1:bad.append((L,ch,x,str(v)))
        else:records.append((L,ch,x,j,w,z,str(v)))
    (HERE/f'tuned-period-no2-{n}-{B}.json').write_text(json.dumps(dict(previous=len(previous),worst=str(worst),excluded=records,bad=bad),separators=(',',':')),encoding='ascii')
    print(n,B,len(previous),float(worst),len(bad),Counter(r[0] for r in bad).most_common(5),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('ns',nargs='+',type=int);p.add_argument('--base',type=int,default=30);a=p.parse_args()
    for n in a.ns:run(n,a.base)
