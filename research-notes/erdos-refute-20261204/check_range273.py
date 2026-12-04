"""Independent verification using only the Python standard library."""
import json,sys
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd,isqrt,prod


def verify(path):
    w=json.load(open(path))
    B=w['B']; P=w['P'];allbits=(1<<B)-1
    def prime(n):return n>=2 and all(n%k for k in range(2,isqrt(n)+1))
    def pp(m,q):
        d=1
        while m%(d*q)==0:d*=q
        return d
    ms={m for m in range(2,(P-1)//2+1) if prime(2*m+1)}
    for wave in w['waves']:
        for q in wave:
            assert prime(q) and sum(Q(1,pp(m,q)) for m in ms if m%q==0)<1
        ms={m for m in ms if all(m%q for q in wave)}
    core=tuple(sorted(m for m in ms if B%m==0))
    factors={};gone=set()
    for qstr,ls in w['h'].items():
        q=int(qstr)
        assert prime(q) and B%q and len(set(ls))==len(ls) and set(ls)<=ms-set(core)-gone
        assert all(m%q==0 for m in ls)
        cost=sum(Q(1,pp(m,q)) for m in ls);assert cost<1
        gone.update(ls);factors[q]=1/(1-cost)
    G=sorted({gcd(B,m) for m in ms})
    mass={g:sum(Q(1,m)*prod(v for q,v in factors.items() if m%q==0)
                for m in ms-gone-set(core) if gcd(m,B)==g) for g in G}
    def translations(x):
        return {((x<<k)|(x>>(B-k)))&allbits for k in range(B)}
    masks={m:[sum(1<<x for x in range(r,B,m)) for r in range(m)] for m in core}
    @lru_cache(None)
    def all_residues(ds):
        if not ds:return {allbits}
        m=ds[-1]
        return {min(translations(a&~c)) for a in all_residues(ds[:-1]) for c in masks[m]}
    @lru_cache(None)
    def critical_profiles(ds):
        # Enumerate every translated configuration before dominance reduction.
        minimal=[]
        for x in sorted(all_residues(ds),key=int.bit_count):
            if any(z&x==z for size,reps in minimal if size<x.bit_count() for z in reps):continue
            minimal.append((x.bit_count(),translations(x)))
        result=set()
        for count,group in minimal:
            assert count>0
            a=next(iter(group));R=[i for i in range(B) if a>>i&1]
            result.add(tuple(Q(g*max(sum(x%g==r for x in R) for r in range(g)),count) for g in G))
        return result
    worst=Q();cases=0
    for owner in product((0,1),repeat=len(core)-1):
        bits=(0,)+owner
        sides=[tuple(m for m,j in zip(core,bits) if j==i) for i in range(2)]
        for A,C in product(*[critical_profiles(s) for s in sides]):
            candidates={Q(),Q(1)}|{b/(a+b) for a,b in zip(A,C)}
            bound=min(sum(mass[g]*max(t*a,(1-t)*b) for g,a,b in zip(G,A,C)) for t in candidates)
            assert bound<1
            worst=max(worst,bound);cases+=1
    print('excluded primes up to',P,'base',B,'cases',cases,'worst',worst, float(worst))


if __name__=='__main__':
    for path in sys.argv[1:]:verify(path)
