"""Construct odd residue classes on thousands of CRT coordinates using independent uniform samples."""
import argparse,json
from functools import cache
from math import gcd,lcm,prod
from pathlib import Path
import numpy as np
from check_wide_density273 import factors


class Universe:
    def __init__(self,k,limit):
        N=lcm(*range(1,k+1),2**10,3**6,5**4,7**2,11**2)
        self.N=N
        # Factoring N directly is unnecessary. Find each prime power from its largest available input.
        pp={}
        for t in list(range(2,k+1))+[2**10,3**6,5**4,7**2,11**2]:
            for p,h in factors(t):pp[p]=max(pp.get(p,1),h)
        assert prod(pp.values())==N
        self.ps=sorted(pp);self.pp=pp;self.ix={p:i for i,p in enumerate(self.ps)}
        self.limit=limit

    def points(self,n,rng):
        return np.array([rng.integers(self.pp[q],size=n,dtype=np.uint32) for q in self.ps],dtype=np.uint32)

    @cache
    def recipe(self,m):
        return tuple((self.ix[p],q,(m//q)*pow(m//q,-1,q)%m) for p,q in factors(m))

    def project(self,X,m,ids):
        rec=self.recipe(m)
        if len(rec)==1:
            j,q,_=rec[0];return X[j,ids]%q
        out=np.zeros(len(ids),dtype=np.int64)
        for j,q,c in rec:out+=(X[j,ids]%q).astype(np.int64)*c
        return out%m

    def survivors(self,X,classes):
        ids=np.arange(X.shape[1])
        for m,r in classes:
            proj=self.project(X,m,ids);ids=ids[proj!=r]
            if not len(ids):break
        return ids

    def witness(self,X,id):
        return sum(int(X[self.ix[p],id])*(self.N//q)*pow(self.N//q,-1,q) for p,q in self.pp.items())%self.N


def refine(u,X,ids,mods,rounds,rng):
    choices={};cnt=np.zeros(len(ids),dtype=np.int16);small={}
    for m in mods:
        if rounds:
            rr=u.project(X,m,ids); small[m]=rr; active=rr[cnt==0]
        else:active=u.project(X,m,ids[cnt==0])
        if not len(active):break
        if m<3*len(active):
            freq=np.bincount(active,minlength=m);top=np.flatnonzero(freq==freq.max())
        else:
            rr2,n=np.unique(active,return_counts=True);top=rr2[n==n.max()]
        r=int(rng.choice(top));choices[m]=r
        if rounds:cnt+=rr==r
        else:cnt[cnt==0]+=active==r
    for _ in range(rounds):
        order=list(choices);rng.shuffle(order);improve=0
        for m in order:
            rr=small[m];old=choices[m];cnt-=rr==old;freq=np.bincount(rr[cnt==0],minlength=m)
            top=np.flatnonzero(freq==freq.max());r=old if freq[old]==freq.max() else int(rng.choice(top));cnt+=rr==r;choices[m]=r
            improve+=int(freq[r]-freq[old])
        if not improve:break
    return list(choices.items())


def eligible_moduli(u,ban,limit):
    pmax=2*limit+1; sieve=bytearray(b'\1')*(1+pmax);sieve[:2]=b'\0\0'
    for d in range(2,int(pmax**.5)+1):
        if sieve[d]:sieve[d*d::d]=b'\0'*(1+(pmax-d*d)//d)
    pool=[m for m in range(2,limit+1) if m not in ban and sieve[2*m+1] and u.N%m==0]
    # Delete isolated prime coordinates. This cannot delete an essential modulus.
    while True:
        good=set(pool)
        for p in reversed(u.ps):
            group=[(m,q) for m in pool for v,q in factors(m) if v==p]
            if group:
                D=max(q for _,q in group)
                if sum(D//q for _,q in group)<D:good.difference_update(m for m,q in group)
        if len(good)==len(pool):return pool
        pool=sorted(good)


def run(k,limit,sample,holdout,limits,seed,reserve,out,base):
    u=Universe(k,limit);rng=np.random.default_rng(seed);ban={int(row.split()[0]) for row in reserve.read_text().splitlines()}
    pool=eligible_moduli(u,ban,limit);classes=[];h=0
    if base:
        dat=json.loads(base.read_text());assert set(dat['ban'])==ban and u.N%dat['period']==0
        classes=[tuple(x) for x in dat['classes']]; h=max(m for m,r in classes)
    stats=[];rh=.065 if base else .7
    for bound in limits:
        taken={m for m,r in classes};mods=[m for m in pool if m<=bound and m not in taken]
        if not mods:continue
        # Train in batches of sufficiently many conditional points without carrying all waves in RAM.
        X=u.points(min(1100000,max(2*sample,int(sample/max(rh,.004)*1.15))),rng)
        ids=u.survivors(X,classes)[:sample]
        new=refine(u,X,ids,mods,4 if bound<=400 else 0,rng);classes.extend(new)
        Y=u.points(holdout,rng); rem=u.survivors(Y,classes);rh=len(rem)/holdout
        hole=u.witness(Y,rem[0]) if len(rem) else None
        if hole is not None:assert all(hole%m!=r for m,r in classes)
        stats.append(dict(bound=bound,pool=len(pool),training=len(ids),new=len(new),holdout=len(rem),holdout_total=holdout,hole=hole))
        print('threshold',bound,'pool',len(pool),'added',len(new),'training',len(ids),'independent misses',len(rem),'/',holdout,flush=True)
        out.write_text(json.dumps(dict(period=u.N,seed=seed,ban=sorted(ban),classes=classes,stages=stats)))
    return classes


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--k',type=int,default=211);p.add_argument('--sample',type=int,default=12000);p.add_argument('--holdout',type=int,default=12000);p.add_argument('--seed',type=int,default=273131);p.add_argument('--limit',type=int,default=120000)
    p.add_argument('--limits',nargs='+',type=int,default=[40,160,700,4000,20000,120000]);p.add_argument('--reserve',type=Path,default=Path('even-closed-4320.txt'));p.add_argument('--out',type=Path,default=Path('wideodd-4320-candidate.json'));p.add_argument('--from-seed',type=Path);o=p.parse_args()
    run(o.k,o.limit,o.sample,o.holdout,o.limits,o.seed,o.reserve,o.out,o.from_seed)
