"""Inverse-totient search for R-2 phi(R)=b when phi(R)=2^a u^c.

For every possible prime factor p of a squarefree R, p-1 divides phi(R).
Finite coefficient enumeration and exact division suffice, without factoring R.
"""

import argparse
from collections import Counter
from fractions import Fraction
from math import prod

from sympy import isprime, primerange

from radical_f import classify


def explore(u, ceiling, floor):
    candidate_primes = set()
    u_power = 1
    while 2*u_power < ceiling:
        d = 2*u_power
        while d < ceiling:
            if isprime(d+1):
                candidate_primes.add(d+1)
            d *= 2
        u_power *= u
    primes = sorted(candidate_primes)
    tiny = [p for p in primes if p<=1024]
    other = [p for p in primes if p>1024]
    tail_reciprocals = sum((Fraction(1,p-1) for p in other), Fraction())
    assert tail_reciprocals<1
    # An overestimate retaining every permissible large prime.  False
    # positives in a probable-prime test would only make this bound larger.
    tail_H = 1/(1-tail_reciprocals)
    allowed = {}
    counts = Counter()
    found = []
    primorial = 1
    maximum_k = 0
    for p in primerange(3,1000):
        primorial *= p
        if primorial>ceiling:
            break
        maximum_k += 1
    pow2 = 1 << 9
    a = 9
    while 2*pow2*u < ceiling:
        M = pow2*u
        c = 1
        while 2*M < ceiling:
            # Every viable R is divisible by 3, as proved in SmoothTotients.md.
            max_b = (min(a,maximum_k)+1)//2
            for b in range(1,max_b+1,2):
                R = 2*M+b
                if not floor<R<=ceiling or R%3:
                    continue
                counts["surplus candidates"]+=1
                mask=tuple(p for p in tiny if R%p==0)
                if mask not in allowed:
                    allowed[mask] = (prod(Fraction(p,p-1) for p in mask)*tail_H>2)
                if not allowed[mask]:
                    continue
                counts["survive abundancy"]+=1
                small_rad=prod(mask)
                rem=R//small_rad
                if any(rem%p==0 for p in mask):
                    continue
                large=[]
                for p in other:
                    if p>rem:
                        break
                    if rem%p==0:
                        rem//=p
                        large.append(p)
                        if rem%p==0:
                            break
                support=mask+tuple(large)
                if rem != 1 or prod(p-1 for p in support) != M:
                    continue
                counts["radicals"]+=1
                k=len(support)
                if k<9 or 2*b>=k+2:
                    continue
                row=[R,b,list(support),classify(support,b)]
                print("hit",row,flush=True)
                found.append(row)
            M*=u
            c+=1
        a+=1
        pow2*=2
    print(f"u={u} prime-candidates={len(primes)}",dict(counts),flush=True)
    return found


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--digits",type=int,default=80)
    parser.add_argument("--floor-digits",type=int,default=26)
    parser.add_argument("--u-max",type=int,default=97)
    opts=parser.parse_args()
    for u in primerange(3,opts.u_max+1):
        explore(u,10**opts.digits,10**opts.floor_digits)
