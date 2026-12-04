"""Charge the count of residue classes used in each prime-coordinate sieve."""
from collections import defaultdict
from fractions import Fraction as Q
from math import gcd,prod
from pathlib import Path
import json
import sys
import numpy as np
from scipy.optimize import minimize_scalar
from sympy import factorint,primerange,divisors
from smooth273 import prime_part


def run(path):
    post=json.loads(path.read_text());base=path.with_name(post['base_certificate'])
    data=json.loads(base.read_text());N=data['limit'];B=data['base'];K=data['K']
    curves={}
    gone=set()
    for k,ms in data['sieves'].items():
        p=int(k);gone.update(ms);s=Q();v=[Q(1)]
        for c in sorted((Q(1,prime_part(m,p)) for m in ms),reverse=True):
            s+=c;v.append(1/(1-s))
        curves[p]=v
    F=prod(z[-1] for z in curves.values())
    raw=[]
    G=tuple(divisors(B))
    for pr in primerange(5,2*N+2):
        m=(pr-1)//2
        if B%m==0 or m in gone:continue
        if data['degree'] and sum((p-1)*e for p,e in factorint(m).items())>=K:continue
        primes=[p for p in curves if m%p==0]
        # One actual coordinate multiplier per mass term; all other coordinates
        # retain their most pessimistic factors.
        g=max(primes,key=lambda p:curves[p][-1]) if primes else 0
        mass=prod(curves[p][-1] for p in primes)*Q(1,m)
        raw.append((g,G.index(gcd(m,B)),mass))
    # For a given gcd and owning coordinate, no more than K of its terms can
    # appear. Retain them before relaxing the count through a dual threshold.
    buckets=defaultdict(list)
    for p,g,v in raw:buckets[p,g].append(v)
    pooled=[(p,g,w) for (p,g),vs in buckets.items() for w in sorted(vs,reverse=True)[:K]]
    records=[];worst=Q()
    for u,v,t,w,previous in post['rows']:
        if Q(previous)<1:continue
        pos=[(s,j) for s,m in enumerate((u,v)) for j in range(B) if m>>j&1]
        coeff=[Q(g*max(sum(a for a,(side,j) in zip(w,pos) if side==s and j%g==r)
                            for s in (0,1) for r in range(g)),sum(w)) for g in G]
        terms=defaultdict(list)
        for p,g,vv in pooled:terms[p].append(coeff[g]*vv)
        numeric={p:np.array([float(x) for x in group]) for p,group in terms.items()}
        cuts={p:[float(x/z[-1]) for x in z] for p,z in curves.items()}
        low=max(coeff)*F/N
        def score(h):
            v=t*h+np.maximum(numeric.get(0,np.empty(0))-h,0).sum()
            for p in curves:
                if p not in numeric:continue
                y=numeric[p]
                v+=max(np.maximum(y*b-h,0).sum()-i*h for i,b in enumerate(cuts[p]))
            return v
        sol=minimize_scalar(score,bounds=(float(low),.07),method='bounded',options={'xatol':1e-11})
        h=max(low,Q(round(sol.x*10**10),10**10))
        val=t*h+sum(max(Q(),x-h) for x in terms[0])
        for p,cs in curves.items():
            # Positive-part excess summed by a descending prefix.
            vs=sorted(terms[p],reverse=True)
            vals=[]
            for i,c in enumerate(cs):
                y=c/cs[-1];out=-i*h
                for x in vs:
                    if x*y<=h:break
                    out+=x*y-h
                vals.append(out)
            val+=max(vals)
        records.append((u,v,t,str(h),str(val)));worst=max(worst,val)
    out=path.with_name('sieve-count-'+path.name)
    out.write_text(json.dumps(dict(K=K,position_certificate=path.name,rows=records,
                                  unresolved=sum(Q(r[-1])>=1 for r in records))))
    print('K',K,'sieve-count cases',len(records),'unresolved',sum(Q(r[-1])>=1 for r in records),
          'worst',float(worst),flush=True)


if __name__=='__main__':
    for s in sys.argv[1:]:run(Path(s))
