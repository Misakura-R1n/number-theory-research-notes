"""Complete Benelux search among u^a v^b < u^c v^d for a<c and b>d."""

import argparse
import json
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, log, prod

from sympy import Poly, Symbol, cyclotomic_poly, divisors, factorint, integer_nthroot, isprime


def same_primes(x,y):
    if min(x,y)<1:
        return False
    shared=gcd(x,y)
    for n in (x,y):
        while n>1:
            common=gcd(n,shared)
            if common==1:
                return False
            n//=common
    return True


@lru_cache(maxsize=None)
def certified_prime(p):
    if p<2**64:
        return bool(isprime(p))
    factors=factorint(p-1)
    assert prod(q**e for q,e in factors.items())==p-1
    for q in factors:
        assert certified_prime(int(q))
        assert any(pow(z,p-1,p)==1 and gcd(pow(z,(p-1)//q,p)-1,p)==1
                   for z in range(2,4097))
    return True


@lru_cache(maxsize=None)
def coefficients(d):
    x=Symbol("x")
    return tuple(map(int,Poly(cyclotomic_poly(d,x),x).all_coeffs()))


@lru_cache(maxsize=16384)
def cyclotomic_factors(d,u):
    value=0
    for c in coefficients(d):
        value=value*u+c
    f=factorint(value)
    assert prod(p**e for p,e in f.items())==value
    assert all(certified_prime(int(p)) for p in f)
    return tuple(map(int,f))


def spectrum(u,e,sign):
    ds=divisors(e) if sign==1 else [i for i in divisors(2*e) if e%i]
    return sorted({p for d in ds for p in cyclotomic_factors(d,u)})


def smooth(primes,limit):
    values=[1]
    for p in primes:
        new=[]
        for v in values:
            t=p*v
            while t<=limit:
                new.append(t)
                t*=p
        values.extend(new)
    return values


def one(u,a,b,c,d,counts):
    vmax=int(integer_nthroot(u**(c-a)-1,b-d)[0])
    if vmax<2:
        return []
    uc=u**c
    Y=uc*vmax**d+1
    primes=spectrum(u,b*c-a*d,(-1)**(b-d))
    bins=[[],[]]
    weights=[0.,0.]
    for p in primes:
        i=0 if weights[0]<=weights[1] else 1
        weights[i]+=log(1.+log(Y)/log(p))
        bins[i].append(p)
    lists=[smooth(part,Y) for part in bins]
    lists.sort(key=len)
    small,large=lists
    counts["smooth half-products"]+=len(small)+len(large)
    # Invert only the shorter side of the meet-in-the-middle scan.
    residues={}
    for t in small:
        inv=pow(t,-1,uc)
        residues.setdefault(inv,[]).append(t)
    out=[]
    for w in large:
        for t in residues.get(w%uc,()):
            z=t*w
            if not 1<z<=Y:
                continue
            counts["smooth y+1 congruence"]+=1
            vd=(z-1)//uc
            if d==1:
                v=vd
            else:
                v,exact=integer_nthroot(vd,d)
                if not exact:
                    continue
            if not 2<=v<=vmax:
                continue
            x=u**a*v**b
            y=z-1
            if same_primes(x+1,y+1):
                assert x<y and same_primes(x,y)
                out.append((u,v,x,y,same_primes(x+2,y+2),same_primes(x-1,y-1)))
    return out


def run(a,b,c,d,ulimit):
    assert 0<a<c and 0<d<b
    counts=Counter()
    hits=[]
    for u in range(2,ulimit+1):
        hits.extend(one(u,a,b,c,d,counts))
    print(json.dumps({"a":a,"b":b,"c":c,"d":d,"u_max":ulimit,
                      "counts":counts,"hits":hits}),flush=True)
    return hits


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("params",nargs=5,type=int,metavar="N")
    args=cli.parse_args()
    run(*args.params)
