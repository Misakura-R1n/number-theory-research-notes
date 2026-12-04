"""Recover big prime bases from discrete logarithms modulo the Fermat factors."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, prod

from sympy import isprime, primerange

from smooth_all_u import FERMAT, certify_and_recover


def powers_table(p):
    base=2 if p==3 else 3
    powers=[1]
    for i in range(1,p-1):
        powers.append(powers[-1]*base%p)
    logs={v:i for i,v in enumerate(powers)}
    assert len(logs)==p-1
    return powers,logs


TABLES={p:powers_table(p) for p in FERMAT}


def crt_roots(c,rhs,primes):
    modulus=prod(primes)
    choices=[]
    for p in primes:
        powers,logs=TABLES[p]
        z=rhs%p
        g=gcd(c,p-1)
        if z==0 or logs[z]%g:
            return
        step=(p-1)//g
        j=logs[z]//g*pow(c//g,-1,step)%step
        component=modulus//p*pow(modulus//p,-1,p)
        choices.append([component*powers[j+i*step] for i in range(g)])
    for terms in product(*choices):
        yield sum(terms)%modulus


@lru_cache(maxsize=10000)
def small_and_tail(u):
    cutoff=1024
    mixed_small=[]
    total=Fraction(1,u-1)
    uj=u
    while 2*uj<cutoff:
        d=2*uj
        while d<cutoff:
            total-=Fraction(1,d)
            if isprime(d+1):
                mixed_small.append(d+1)
            d*=2
        uj*=u
    # The only Fermat prime above 1024 in this height window is 65537.
    upper=Fraction(65537,65536)/(1-total)
    return tuple(FERMAT[:-1]+mixed_small),upper


def search(lo,hi):
    assert hi<(1<<512)+1
    for j,f in [(5,641),(6,274177),(7,59649589127497217),(8,1238926361552897)]:
        assert ((1<<(1<<j))+1)%f==0
    assert certify_and_recover(5187,3,5,4)==(3,7,13,19)
    control=(3,5,17)
    d=prod(control)
    for c in range(1,12):
        for rhs in (1,4,11,16,19,32,64,98,128):
            exact={x for x in range(d) if gcd(x,d)==1 and pow(x,c,d)==rhs}
            assert set(crt_roots(c,rhs,control))==exact
    kmax=0
    primorial=1
    for p in primerange(3,2000):
        primorial*=p
        if primorial>hi:
            break
        kmax+=1
    bmax=(kmax+1)//2
    counts=Counter()
    hits=[]

    @lru_cache(maxsize=100000)
    def can_reach(u,mask):
        upper=small_and_tail(u)[1]
        return prod(Fraction(p,p-1) for p in mask)*upper>2

    def test(u,c,uc,residue,b,count):
        amin=(1<<count)-1+9-count
        period=1<<count
        amax=(hi//uc).bit_length()-2
        for a in range(amin+(residue-amin)%period,amax+1,period):
            R=(uc<<(a+1))+b
            if not lo<R<=hi or 2*b>=min(a,kmax)+2 or any(R%(p*p)==0 for p in FERMAT[:count]):
                continue
            counts["exact candidates"]+=1
            small=small_and_tail(u)[0]
            mask=tuple(p for p in small if R%p==0)
            if not can_reach(u,mask):
                continue
            counts["survive abundancy"]+=1
            support=certify_and_recover(R,u,a,c)
            if support and prod(p-1 for p in support)==uc<<a:
                counts["exact radicals"]+=1
                if len(support)>=9 and 2*b<len(support)+2:
                    hits.append((u,a,c,R,b,support))
                    print("hit",hits[-1],flush=True)

    residue_tables={}
    for count in range(1,len(FERMAT)+1):
        modulus=prod(FERMAT[:count])
        period=1<<count
        table={}
        for res in range(period):
            for b in range(1,bmax+1,2):
                rhs=-b*pow(2,-(res+1),modulus)%modulus
                table.setdefault(rhs,[]).append((res,b))
        residue_tables[count]=table
    for u in primerange(3,65538):
        count=sum(p<=u for p in FERMAT)
        amin=(1<<count)-1+9-count
        modulus=prod(FERMAT[:count])
        c=4
        uc=u**c
        while uc<<(amin+1)<hi:
            for res,b in residue_tables[count].get(uc%modulus,()):
                test(u,c,uc,res,b,count)
            uc*=u
            c+=1
    # Above 65537, all five Fermat factors are mandatory. The base u is
    # below F5, so its class modulo 2^32-1 determines the prime exactly:
    # the only additional positive representative is 2^32, which is even.
    modulus=prod(FERMAT)
    c=4
    while (65539**c)<<36 < hi:
        for rhs,pairs in residue_tables[5].items():
            for u in crt_roots(c,rhs,tuple(FERMAT)):
                counts["CRT roots"]+=1
                if u<=65537 or not isprime(u):
                    continue
                uc=u**c
                if uc<<36>=hi:
                    continue
                for res,b in pairs:
                    test(u,c,uc,res,b,5)
        c+=1
    print("bounds",lo,hi,"kmax",kmax,"largest exponent for large bases",c-1)
    print(dict(counts),"hits",hits)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--digits",type=int,default=110)
    p.add_argument("--floor-digits",type=int,default=26)
    o=p.parse_args()
    search(10**o.floor_digits,10**o.digits)
