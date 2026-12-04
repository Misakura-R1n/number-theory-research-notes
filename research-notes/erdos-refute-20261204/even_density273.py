"""Residue-independent lower bound on holes of bounded length even-half templates."""
from fractions import Fraction as F
from math import gcd, isqrt
from functools import lru_cache
import argparse


def isprime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def certify(B,K,threshold,banned,base=2):
    assert base>=1
    allbits=(1<<B)-1
    def shift(x,k):return ((x<<k)|(x>>(B-k)))&allbits
    @lru_cache(None)
    def translates(x):
        return tuple({shift(x,k) for k in range(B)})
    @lru_cache(None)
    def canon(x):
        # Translations suffice for the bound and keep the certificate short.
        return min(translates(x))
    core=sorted((m//gcd(base,m),m) for m in range(3,base*B+1) if m not in banned and
                isprime(2*m+1) and B%(m//gcd(base,m))==0 and m//gcd(base,m)<=threshold)
    outside=sorted((m//gcd(m,base),m) for m in range(3,4001) if m not in banned and
                    isprime(2*m+1) and all(m!=n for _,n in core))
    groups={k:[allbits] if k==0 else [] for k in range(K+1)}
    for d,m in core:
        cut=[sum(1<<i for i in range(r,B,d)) for r in range(d)]
        for k in reversed(range(1,K+1)):
            xx=set(groups[k])
            xx.update(canon(x&~z) for x in groups[k-1] for z in cut)
            small=[]
            for x in sorted(xx,key=int.bit_count):
                n=x.bit_count()
                if not any(z&x==z for s,t in small if s<n for z in t):small.append((n,translates(x)))
            groups[k]=[min(reps) for _,reps in small]
    gs=[d for d in range(1,B+1) if B%d==0]
    bins={g:[sum(1<<x for x in range(r,B,g)) for r in range(g)] for g in gs}
    profiles={k:{tuple(max((a&c).bit_count() for c in bins[g]) for g in gs) for a in states}
              for k,states in groups.items()}
    worst=F(1); data=None
    for k,pr in profiles.items():
        for prof in pr:
            hi=dict(zip(gs,prof));slots=K-k
            # Each unknown modulus m>4000 has effective denominator >4000/base.
            costs=sorted([F(hi[g]*g,B*d) for d,m in outside for g in [gcd(B,d)]]
                         +[F(base,4000)]*slots,reverse=True)[:slots]
            miss=F(hi[1],B)-sum(costs)
            if miss<worst:worst=miss;data=(k,hi,costs)
    return core,{k:len(z) for k,z in profiles.items()},worst,data


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('B',type=int);a.add_argument('K',type=int);a.add_argument('threshold',type=int)
    a.add_argument('--ban',type=int,nargs='*',default=[3]);a.add_argument('--base',type=int,default=2);o=a.parse_args()
    c,n,v,d=certify(o.B,o.K,o.threshold,set(o.ban),o.base);print(c,n,v,float(v),d)
