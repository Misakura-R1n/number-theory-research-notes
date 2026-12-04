"""Exhaustively generate small odd supports with R-2 phi(R) small and positive."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod

from sympy import divisors, isprime, primerange


def first_powers(primes, radical):
    powers = []
    for p in primes:
        x = p*p
        while x < 2*radical:
            x *= p
        powers.append(x)
    return powers


def classify(primes, surplus):
    radical = prod(primes)
    phi = prod(p-1 for p in primes)
    assert radical-2*phi == surplus
    powers = first_powers(primes, radical)
    bound = Fraction(2*phi, radical)

    def scaled_abundancy(xs):
        return prod(Fraction(x-1, x) for x in xs)

    def dominates_after_deletion(xs):
        h = scaled_abundancy(xs)
        return next((i for i,(p,x) in enumerate(zip(primes,xs))
                     if h*Fraction(x-p,x-1) >= bound), None)

    first = dominates_after_deletion(powers)
    if first is not None:
        return {"status": "blocked", "divisor": primes[first]}

    # Enumerate minimal non-deficient vectors in this orthant. For an
    # infinite allowed exponent use the limiting local factor 1.
    minimal = set()
    def visit(lo, hi):
        if dominates_after_deletion(lo) is not None:
            return
        if scaled_abundancy(lo) >= bound:
            minimal.add(tuple(lo))
            return
        factors = [Fraction(x-1,x) for x in hi if x is not None]
        upper = prod(factors)
        if upper < bound or (upper == bound and None in hi):
            return
        hit = lo[:]
        while scaled_abundancy(hit) < bound:
            hit = [p*x if cap is None or x<cap else x for p,x,cap in zip(primes,hit,hi)]
        # Every feasible vector either dominates hit or first falls short
        # at i. The latter disjoint boxes have earlier coordinates ≥ hit.
        if dominates_after_deletion(hit) is None:
            minimal.add(tuple(hit))
        child_lo = lo[:]
        for i,(x,p) in enumerate(zip(hit,primes)):
            if child_lo[i] < x:
                child_hi = hi[:]
                child_hi[i] = x//p
                visit(child_lo[:], child_hi)
            child_lo[i] = x

    visit(powers[:], [None]*len(primes))
    return {"status": "counterexample" if minimal else "no extension",
            "n": [prod(x//p for x,p in zip(xs,primes)) for xs in sorted(minimal)]}


def run(k, first=None, prefix_override=()):
    counters = Counter()
    supports = []

    def accept(primes, b):
        assert len(primes)==k
        assert all(isprime(p) for p in primes)
        result = classify(primes,b)
        entry = {"primes":primes,"b":b,**result}
        supports.append(entry)
        counters[result["status"]] += 1
        print(json.dumps(entry), flush=True)

    def enumerate_prefix(prefix, P, V):
        rem = k-len(prefix)
        counters["prefixes"] += 1
        g = 2*V-P
        assert g>0
        maximum_b = (k+prefix[0]-2)//2 if prefix else 0
        if prefix and gcd(P,2*V)>maximum_b:
            return
        low = prefix[-1]+1 if prefix else 3
        if rem == 2:
            low = max(low,2*V//g+1)
            high = (2*V+isqrt(2*V*P-g))//g
            if low>high:
                return
            def test(q,t,b):
                if q<t and q*t*P-2*V*(q-1)*(t-1)==b and isprime(t):
                    accept(prefix+(q,t),b)
            # Factor only when the interval is large. Each positive
            # divisor d <= sqrt(N) represents the first factor gq-2V.
            if high-low > 3000:
                for b in range(1,maximum_b+1,2):
                    if b % gcd(P,2*V):
                        continue
                    N=2*V*P-g*b
                    for d in divisors(N,generator=True):
                        if d*d>=N or (d+2*V)%g or (N//d+2*V)%g:
                            continue
                        q=(d+2*V)//g
                        if q>=low and isprime(q):
                            test(q,(N//d+2*V)//g,b)
            else:
                for q in primerange(low,high+1):
                    den=g*q-2*V
                    num=2*V*(q-1)
                    start=num%den or den
                    for b in range(start,maximum_b+1,den):
                        if b%2:
                            test(q,(num-b)//den,b)
            return
        high=(2*V*rem-1)//g
        if not prefix and first is not None:
            low=high=first
        if len(prefix)<len(prefix_override):
            x=prefix_override[len(prefix)]
            if not low<=x<=high:
                return
            low=high=x
        for p in primerange(low,high+1):
            PV=2*V*(p-1)
            # All relevant proper prefixes have limiting abundancy below
            # 2. A child with H>=2 would contribute >=2*phi(child) to b
            # upon adjoining the final prime, larger than maximum_b.
            if PV<=P*p:
                continue
            enumerate_prefix(prefix+(p,),P*p,V*(p-1))

    enumerate_prefix((),1,1)
    print(json.dumps({"k":k,"first":first,"prefix":prefix_override,
                      "counts":dict(counters)},sort_keys=True),flush=True)
    return supports


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("k", type=int)
    parser.add_argument("--first",type=int)
    parser.add_argument("--prefix",type=int,nargs="*",default=[])
    o=parser.parse_args()
    run(o.k,o.first,tuple(o.prefix))
