"""Bound an unrestricted K-term cover by the largest K projected class masses."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd,isqrt,prod
from pathlib import Path
import json
import sys
import numpy as np
from sympy import divisors,primerange,factorint
from smooth273 import core_masks,prime_part


def mass_certificate(B,K,N,full,output,primes=(),take=0,degree=False):
    eligible=[(p-1)//2 for p in primerange(5,2*N+2)]
    core=tuple(m for m in eligible if B%m==0)
    gs=tuple(divisors(B))
    gone=set()
    distortion={}
    sieves={}
    for p in primes:
        assert B%p
        ms=[m for m in eligible if m%p==0 and m not in gone][:take]
        cost=sum((F(1,prime_part(m,p)) for m in ms),F())
        assert cost<1
        gone.update(ms);sieves[p]=ms;distortion[p]=1/(1-cost)
    cap_factor=prod(distortion.values())
    # The coefficient is the same throughout a gcd group. Its first K
    # candidates suffice for every test distribution.
    candidates=defaultdict(list)
    for m in eligible:
        g=gcd(m,B)
        if m in core or m in gone:continue
        if degree and sum((q-1)*e for q,e in factorint(m).items())>=K:continue
        score=prod(v for p,v in distortion.items() if m%p==0)*F(1,m)
        candidates[g].append((score,m))
    weights=[(i,w,m) for i,g in enumerate(gs) for w,m in sorted(candidates[g],reverse=True)[:K]]
    group=np.array([i for i,w,m in weights])
    inv=np.array([float(w) for i,w,m in weights])
    masks=core_masks(B,core)
    @cache
    def profiles(S):
        out=set()
        for raw in masks(S):
            R=[j for j in range(B) if raw>>j&1]
            assert R
            out.add(tuple(F(g*max(sum(j%g==a for j in R) for a in range(g)),len(R)) for g in gs))
        return out
    cases=set()
    owners=(0,1,2) if full else (0,1)
    for z in product(owners,repeat=len(core)):
        used=len(core)-z.count(2)
        if next((j for j in z if j<2),0)==1:continue
        if used>K:continue
        S=[tuple(m for m,o in zip(core,z) if o==b) for b in range(2)]
        for A,C in product(profiles(S[0]),profiles(S[1])):
            cases.add((min(A,C),max(A,C),K-used if full else K))
    print('core',core,'profile pairs',len(cases),flush=True)
    worst=F()
    mx=0;cert=[]
    mesh=[F(i,32) for i in range(33)]
    for A,C,tail in sorted(cases):
        if not tail:continue
        af=np.array([float(v) for v in A]);cf=np.array([float(v) for v in C])
        test=sorted(set(mesh+[c/(a+c) for a,c in zip(A,C)]))
        t=np.array([float(v) for v in test])[:,None]
        coeff=np.maximum(t*af,(1-t)*cf)
        matrix=coeff[:,group]*inv
        vals=np.partition(matrix,-tail,axis=1)[:,-tail:].sum(axis=1)
        w=test[int(vals.argmin())]
        factor=[max(w*a,(1-w)*c) for a,c in zip(A,C)]
        top=sorted((factor[i]*gain for i,gain,m in weights),reverse=True)[:tail]
        assert len(top)==tail and top[-1]>=max(factor)*cap_factor/N
        cap=sum(top,F())
        worst=max(worst,cap)
        if output:
            cert.append(([str(v) for v in A],[str(v) for v in C],tail,str(w),str(cap)))
    print('K',K,'capacity',float(worst),'excluded',worst<1,flush=True)
    if output:
        output.write_text(json.dumps(dict(K=K,base=B,limit=N,full=full,sieves=sieves,degree=degree,rows=cert,worst=str(worst))))
    return worst


if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser()
    a.add_argument('base',type=int);a.add_argument('counts',type=int,nargs='+')
    a.add_argument('--full',action='store_true');a.add_argument('--out',action='store_true')
    a.add_argument('--sieve',type=int,nargs='*',default=[]);a.add_argument('--take',type=int,default=2)
    a.add_argument('--degree',action='store_true')
    z=a.parse_args()
    for k in z.counts:
        dest=Path(__file__).with_name(f'minsize-{z.base}-{k}.json') if z.out else None
        mass_certificate(z.base,k,100000,z.full,dest,z.sieve,z.take,z.degree)
