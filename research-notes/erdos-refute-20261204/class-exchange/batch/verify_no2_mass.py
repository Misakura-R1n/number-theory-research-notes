"""Independent standard-library reader for mass-no2-N-B[-lp].json."""
import argparse,json
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd,prod,isqrt
from pathlib import Path

@cache
def prime_factors(m):
    a=[];q=2
    while q*q<=m:
        if m%q==0:
            d=1
            while m%q==0:m//=q;d*=q
            a.append((q,d))
        q+=1
    if m>1:a.append((m,m))
    return tuple(a)

def eligible_pool(k):
    primes=[p for p in range(2,k+1) if prime_factors(p)==((p,p),)]
    rows=[1]
    for p in primes:
        prev=rows;rows=list(prev)
        for m in prev:
            f=m
            cost=sum((q-1)*exponent(t,q) for q,t in prime_factors(m))
            while cost+p-1<k:
                f*=p;cost+=p-1;rows.append(f)
    rows={m for m in rows if m>=3 and prime_factors(2*m+1)==((2*m+1,2*m+1),)}
    while True:
        new={m for m in rows if all(sum(t%a==0 for t in rows)>=p for p,a in prime_factors(m))}
        if new==rows:return sorted(rows)
        rows=new

def exponent(d,p):
    e=0
    while d>1:e+=1;d//=p
    return e

def check(path):
    doc=json.loads(path.read_text());n=doc['n'];B=doc['B'];mods=eligible_pool(n)
    core=tuple(m for m in mods if not B%m);other=set(mods)-set(core)
    excluded=set();factors={}
    for ps,vs in doc['sieve'].items():
        p=int(ps);assert B%p and prime_factors(p)==((p,p),)
        assert len(set(vs))==len(vs) and set(vs)<=other-excluded
        costs=[]
        for d in vs:
            q=dict(prime_factors(d))[p];costs.append(Fraction(1,q))
        f=1-sum(costs);assert f>0;factors[p]=1/f;excluded.update(vs)
    weights={m:Fraction(1,m)*prod(f for p,f in factors.items() if m%p==0) for m in other-excluded}
    full=(1<<B)-1
    @cache
    def translations(x):return tuple({((x<<j)&full)|(x>>(B-j)) for j in range(B)})
    @cache
    def residuals(ms):
        if not ms:return (full,)
        m=ms[-1];cs=[sum(1<<j for j in range(r,B,m)) for r in range(m)]
        xx={min(translations(x&~c)) for x in residuals(ms[:-1]) for c in cs}
        return tuple(x for x in xx if not any(y.bit_count()<x.bit_count() and any(z&x==z for z in translations(y)) for y in xx))
    worst=Fraction();count=0
    for j in range(len(core)+1):
        for subset in combinations(core,j):
            for x in residuals(subset):
                count+=1;xs=[i for i in range(B) if x>>i&1];assert xs
                wt=doc.get('tuned',{}).get(f'{j}-{x}',[1]*len(xs));assert len(wt)==len(xs) and all(type(a)==int and a>=0 for a in wt) and sum(wt)>0
                cache_r={}
                for g in {gcd(B,m) for m in weights}:
                    bins=[0]*g
                    for v,a in zip(xs,wt):bins[v%g]+=a
                    cache_r[g]=Fraction(g*max(bins),sum(wt))
                cap=sum(sorted((w*cache_r[gcd(B,m)] for m,w in weights.items()),reverse=True)[:n-j]);worst=max(worst,cap)
    assert count==doc['cases'] and worst==Fraction(doc['capacity'])
    print('verified',path.name,'masks',count,'upper',worst,'excluded',worst<1)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('certificate',nargs='+',type=Path);a=p.parse_args()
    for path in a.certificate:check(path)
