"""Complete bounded inverse-totient search over all one-odd-prime bases u."""

import argparse
from collections import Counter
from functools import lru_cache
from math import isqrt, prod

from sympy import isprime, primerange


FERMAT = [3,5,17,257,65537]


def prime_bases(limit):
    flags=bytearray(b"\1")*(limit+1)
    flags[:2]=b"\0\0"
    for r in range(2,isqrt(limit)+1):
        if flags[r]:
            flags[r*r::r] = b"\0"*((limit-r*r)//r+1)
    r=flags.find(1,3)
    while r>=0:
        yield r
        r=flags.find(1,r+1)


@lru_cache(maxsize=None)
def certified_prime(p,u):
    if p==2:
        return True
    d=p-1
    factors=[]
    for r in sorted(set((2,u))):
        if d%r==0:
            factors.append(r)
        while d%r==0:
            d//=r
    assert d==1
    # Full-factorization Lucas primality criterion, with independent
    # witnesses allowed for each prime divisor of p-1.
    from math import gcd
    for r in factors:
        assert any(pow(x,p-1,p)==1 and gcd(pow(x,(p-1)//r,p)-1,p)==1
                   for x in range(2,2049)), (p,u,r)
    return True


def certify_and_recover(R,u,a,c):
    # Sort before dividing, so a hypothetical probable-prime false
    # positive could never hide a valid smaller factor of a true support.
    divisors=[]
    u_power=1
    for j in range(c+1):
        d=2*u_power
        for i in range(1,a+1):
            p=d+1
            if p>R:
                break
            if R%p==0 and isprime(p):
                assert certified_prime(p,u)
                divisors.append(p)
            d*=2
        u_power*=u
    result=tuple(sorted(divisors))
    return result if prod(result)==R else ()


def run(lo,hi):
    assert hi < (1<<256)+1
    assert ((1<<32)+1)%641==0
    assert ((1<<64)+1)%274177==0
    assert ((1<<128)+1)%59649589127497217==0
    assert certify_and_recover(5187,3,5,4)==(3,7,13,19)
    assert 5187-2*(2**5*3**4)==3
    kmax=0
    primorial=1
    for p in primerange(3,1000):
        primorial*=p
        if primorial>hi:
            break
        kmax+=1
    bmax=(kmax+1)//2
    cache={}
    for count in range(1,len(FERMAT)+1):
        modulus=prod(FERMAT[:count])
        period=1<<count
        table={}
        for residue in range(period):
            inv=pow(2,-(residue+1),modulus)
            for b in range(1,bmax+1,2):
                table.setdefault((-b*inv)%modulus,[]).append((residue,b))
        cache[count]=(modulus,period,table)
    # If u>65537 there are five mandatory Fermat factors and at least
    # four more primes, contributing 2^(31+4) u^4 to phi(R).
    u_max=max(FERMAT[-1],isqrt(isqrt(hi//(1<<36))))
    counts=Counter()
    hits=[]
    for u in prime_bases(u_max):
        count=sum(p<=u for p in FERMAT)
        modulus,period,table=cache[count]
        counts["prime bases"]+=1
        a_min=period-1+9-count
        c=4
        uc=u**c
        while (uc<<(a_min+1))<hi:
            a_max=(hi//uc).bit_length()-2
            for residue,b in table.get(uc%modulus,()):
                for a in range(a_min+(residue-a_min)%period,a_max+1,period):
                    R=(uc<<(a+1))+b
                    if not lo<R<=hi or 2*b >= min(a,kmax)+2:
                        continue
                    # Required Fermat factors remain mandatory even when
                    # the modular equation alone forgot squarefreeness.
                    if any(R%(p*p)==0 for p in FERMAT[:count]):
                        continue
                    counts["exact candidates"]+=1
                    support=certify_and_recover(R,u,a,c)
                    if support and prod(p-1 for p in support)==uc<<a:
                        counts["exact radicals"]+=1
                        if len(support)>=9 and 2*b<len(support)+2:
                            hits.append([u,a,c,R,b,support])
                            print("hit",hits[-1],flush=True)
            c+=1
            uc*=u
    print("bounds",lo,hi,"kmax",kmax,"u_max",u_max)
    print(dict(counts),"hits",hits)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--digits",type=int,default=42)
    parser.add_argument("--floor-digits",type=int,default=26)
    o=parser.parse_args()
    run(10**o.floor_digits,10**o.digits)
