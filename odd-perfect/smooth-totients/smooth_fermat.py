"""Independent all-base enumeration using u | A-b for the Fermat support A."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import prod

from sympy import factorint, isprime, primerange

from smooth_all_u import FERMAT, certified_prime


@lru_cache(maxsize=None)
def possible_factors(u,hi):
    pairs=[]
    v=1
    while 2*v<hi:
        n=2*v
        while n<hi:
            if isprime(n+1):
                pairs.append(n+1)
            n*=2
        v*=u
    parts=sorted(pairs)
    tiny=tuple(p for p in parts if p<1000)
    rest=tuple(p for p in parts if p>=1000)
    large_H=1/(1-sum((Fraction(1,p-1) for p in rest),Fraction()))
    return tiny,rest,large_H


@lru_cache(maxsize=None)
def exceeds_two(u,mask,hi):
    return prod(Fraction(p,p-1) for p in mask)*possible_factors(u,hi)[2]>2


def run(lo,hi):
    assert hi<(1<<512)+1
    for exp,d in [(32,641),(64,274177),(128,59649589127497217),(256,1238926361552897)]:
        assert ((1<<exp)+1)%d==0
    primorial=1
    kmax=0
    for p in primerange(3,2000):
        primorial*=p
        if primorial>hi:
            break
        kmax+=1
    seeds=set()
    counts=Counter()
    hits=[]
    for bits in range(1,32,2):
        fermats=tuple(f for i,f in enumerate(FERMAT) if bits>>i&1)
        A=prod(fermats)
        for b in range(1,(kmax+1)//2+1,2):
            kmin=max(9,2*b-1)
            a0=sum((f-1).bit_length()-1 for f in fermats)+kmin-len(fermats)
            c0=max(1,kmin-len(fermats))
            us=[3] if A==b==3 else ([] if A==b else list(factorint(abs(A-b))))
            for u in us:
                if u==2 or any(f<=u and f not in fermats for f in FERMAT):
                    continue
                assert 3<=u<(1<<32)+1
                seeds.add(u)
                counts["Fermat-mask b u tuples"]+=1
                M0=(u**c0)<<a0
                while 2*M0<hi:
                    M=M0
                    while 2*M<hi:
                        R=2*M+b
                        if lo<R<=hi and R%A==0 and all((R%f==0)==(f in fermats) for f in FERMAT) and all(R%(f*f) for f in fermats):
                            counts["parameter candidates"]+=1
                            tiny,rest,upper=possible_factors(u,hi)
                            small=tuple(p for p in tiny if R%p==0)
                            if exceeds_two(u,small,hi):
                                counts["survive abundancy"]+=1
                                divisors=small+tuple(p for p in rest if R%p==0)
                                assert all(certified_prime(p,u) for p in divisors)
                                if prod(divisors)==R and prod(p-1 for p in divisors)==M and len(divisors)>=kmin:
                                    hits.append((R,b,u,divisors))
                                    print("hit",hits[-1],flush=True)
                        M*=2
                    M0*=u
    print("bounds",lo,hi,"kmax",kmax,"potential odd bases",len(seeds))
    print(dict(counts),"hits",hits)


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--digits",type=int,default=110)
    p.add_argument("--floor-digits",type=int,default=26)
    o=p.parse_args()
    run(10**o.floor_digits,10**o.digits)
