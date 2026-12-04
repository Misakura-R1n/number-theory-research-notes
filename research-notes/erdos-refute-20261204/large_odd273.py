"""Construct a fresh candidate on a large CRT period and verify a genuine hole if present."""
from argparse import ArgumentParser
from math import lcm,prod
from pathlib import Path
import json
import numpy as np
from sympy import factorint,isprime,primerange


def split_period(n):
    limbs=[1,1]
    for p,a in sorted(factorint(n).items(),key=lambda z:z[0]**z[1],reverse=True):
        i=limbs.index(min(limbs)); limbs[i]*=int(p**a)
    assert max(limbs)<2**62 and prod(limbs)==n
    return limbs


def projections(X,Y,A,m):
    return (X%m+(A%m)*(Y%m))%m


def sample(limbs,assigned,size,rng):
    xx=[];yy=[]; count=0;generated=0
    while count<size:
        batch=max(10000,2*(size-count))
        X=rng.integers(limbs[0],size=batch,dtype=np.int64);Y=rng.integers(limbs[1],size=batch,dtype=np.int64)
        for m,r in assigned:
            keep=projections(X,Y,limbs[0],m)!=r; X,Y=X[keep],Y[keep]
        xx.append(X);yy.append(Y);count+=len(X);generated+=batch
    return np.concatenate(xx)[:size],np.concatenate(yy)[:size],generated,count


def optimize_wave(X,Y,A,moduli,rounds,rng):
    # Refit smaller classes on the newly sampled conditional distribution.
    res={}; cnt=np.zeros(len(X),dtype=np.int16);choices={}
    for m in moduli:
        # Cache moderate waves only.
        if len(moduli)*len(X)<18000000:res[m]=projections(X,Y,A,m).astype(np.int32)
        rr=res[m] if m in res else projections(X,Y,A,m)
        freq=np.bincount(rr[cnt==0],minlength=m);top=np.flatnonzero(freq==freq.max())
        r=int(rng.choice(top));choices[m]=r;cnt+=rr==r
    for i in range(rounds):
        order=moduli.copy();rng.shuffle(order); gain=0
        for m in order:
            rr=res[m] if m in res else projections(X,Y,A,m)
            old=choices[m];cnt-=rr==old
            freq=np.bincount(rr[cnt==0],minlength=m);top=np.flatnonzero(freq==freq.max())
            r=old if freq[old]==freq.max() else int(rng.choice(top));choices[m]=r;cnt+=rr==r
            gain+=int(freq[r])-int(freq[old])
        if not gain:break
    return list(choices.items()),int((cnt==0).sum())


def run(k,samples,rng_seed,limits,reserved,out,radix_max):
    rng=np.random.default_rng(rng_seed); period=lcm(*range(1,k+1),2**10,3**6,5**4,7**2,11**2)
    limbs=split_period(period);ban={int(s.split()[0]) for s in reserved.read_text().splitlines()}
    eligible=[m for m in range(2,max(limits)+1) if m not in ban and period%m==0 and isprime(2*m+1)]
    assigned=[];stages=[]; prev=1
    for h in limits:
        mods=[m for m in eligible if prev<m<=h];prev=h
        if not mods:continue
        X,Y,_,_=sample(limbs,assigned,samples,rng)
        new,lenmiss=optimize_wave(X,Y,limbs[0],mods,3 if h<=500 else 0,rng)
        assigned.extend(new)
        # This independent sample is taken from the full period, not conditioned on the training set.
        Z=rng.integers(limbs[0],size=radix_max,dtype=np.int64);T=rng.integers(limbs[1],size=radix_max,dtype=np.int64)
        for m,r in assigned:
            ok=projections(Z,T,limbs[0],m)!=r; Z,T=Z[ok],T[ok]
        hole=int(Z[0])+limbs[0]*int(T[0]) if len(Z) else None
        if hole is not None:assert 0<=hole<period and all(hole%m!=a for m,a in assigned)
        stages.append(dict(max_m=h,size=len(new),train_missing=lenmiss,holdout=len(Z),holdout_total=radix_max,hole=hole))
        print(k,h,len(new),lenmiss,'holdout',len(Z),'/',radix_max,flush=True)
        out.write_text(json.dumps(dict(period=period,seed=rng_seed,ban=sorted(ban),classes=assigned,stages=stages)))
    return assigned


if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--k',type=int,default=71);p.add_argument('--sample',type=int,default=12000);p.add_argument('--holdout',type=int,default=12000)
    p.add_argument('--seed',type=int,default=273001);p.add_argument('--limits',nargs='+',type=int,default=[40,160,700,4000,20000,75000]);p.add_argument('--reserved',type=Path,default=Path('even-closed-4320.txt'));p.add_argument('--out',type=Path,default=Path('largeodd-4320-candidate.json'));o=p.parse_args()
    run(o.k,o.sample,o.seed,o.limits,o.reserved,o.out,o.holdout)
