"""Exact projected conditional masses for the independent odd-completion search."""
from fractions import Fraction as F
from math import lcm,prod
from pathlib import Path
from sympy import divisors,factorint,isprime
from odd_sieve273 import improve
from smooth273 import prime_part


def cap(L,ban,fit=200000):
    P=list(map(int,factorint(L)));pool=[m for m in divisors(L) if m>=2 and m not in ban and isprime(2*m+1)]
    cert=improve({m for m in pool if m<=fit},list(reversed(P)))
    dead=set().union(*map(set,cert.values()));gain={}
    for p,ms in cert.items():
        assert all(m in pool and m%p==0 for m in ms)
        gain[p]=1/(1-sum(F(1,prime_part(m,p)) for m in ms));assert gain[p]>1
    den=prod(x.denominator for x in gain.values());num=0
    for m in pool:
        if m in dead:continue
        w=den
        for p,f in gain.items():
            if m%p==0:w=(w//f.denominator)*f.numerator
        num+=w*(L//m)
    return F(num,L*den),len(pool)


if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser();cli.add_argument('k',nargs='+',type=int);cli.add_argument('--reserved',type=Path,default=Path('even-closed-4320.txt'));o=cli.parse_args()
    for k in o.k:
        v,n=cap(lcm(*range(1,k+1)),{int(x.split()[0]) for x in o.reserved.read_text().splitlines()})
        print(k,n,float(v),v,flush=True)
