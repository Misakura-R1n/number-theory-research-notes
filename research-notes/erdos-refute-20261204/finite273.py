"""Exact projected test for a bounded prime pool, in original prime coordinates."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from math import gcd,prod
from sympy import divisors,factorint,primerange
from smooth273 import find_sieves,prime_part,solve


def run(P,B,lp=False):
    active={(p-1)//2 for p in primerange(5,P+1)}
    factors={m:factorint(m) for m in active}
    while True:
        costs=defaultdict(lambda:F())
        for m in active:
            for q,e in factors[m].items():
                costs[q]+=F(1,q**e)
        remove={q for q,v in costs.items() if v<1}
        if not remove:break
        active={m for m in active if remove.isdisjoint(factors[m])}
    primes=sorted({q for m in active for q in factors[m]},reverse=True)
    core=sorted(m for m in active if B%m==0)
    chosen=find_sieves(active-set(core),[q for q in primes if B%q])
    dead={m for ms in chosen.values() for m in ms}
    mult={q:1/(1-sum(F(1,prime_part(m,q)) for m in ms)) for q,ms in chosen.items()}
    s={g:F(0) for g in divisors(B)}
    for m in active-dead-set(core):
        s[gcd(m,B)]+=F(1,m)*prod(mult.get(q,F(1)) for q in factors[m])
    v,c,_=solve(0,0,B,False,lp,data=(core,s,chosen))
    return v,c,len(active),primes

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('P',type=int,nargs='+');a.add_argument('--base',type=int,default=30)
    a.add_argument('--lp',action='store_true');o=a.parse_args()
    for P in o.P:
        v,c,n,ps=run(P,o.base,o.lp)
        print(f'P={P} B={o.base} residual_moduli={n} factors={ps} cases={c} cap={float(v):.12f} exact={v}',flush=True)
