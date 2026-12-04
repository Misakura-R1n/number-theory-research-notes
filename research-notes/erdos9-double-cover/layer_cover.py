"""Group exponent pairs by difference and by simultaneous translation.

For one offset d, take all (j,j+d), j modulo T.  Modulo p each nonzero
CRT choice in a multiplicative coset of <2> hits either zero or T/ord_p(2)
of these pairs; a zero choice hits none or all. Pick nonnegative weights
on offsets. Summing each prime's maximum number of hits gives a rigorous
union bound, independent of the CRT choices.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import json
import math
from pathlib import Path
import time

import numpy as np
from scipy.optimize import linprog
import sympy


def tables(t):
    parts={}
    factors=set()
    for d in sympy.divisors(t):
        parts[d]=(2**d-1)//math.prod(v for e,v in parts.items() if d%e==0)
        for p in sympy.factorint(parts[d],limit=20000):
            if sympy.isprime(p):
                factors.add(p)
            else:
                factors.update(sympy.factorint(p))
    assert all(sympy.isprime(p) for p in factors)
    shifts = range(t//2+1)
    primes = sorted(factors)
    data = []
    for p in primes:
        order = int(sympy.n_order(2,p))
        powers = [pow(2,k,p) for k in range(order)]
        weights = {}
        orbit = {}
        for j in shifts:
            residue = (1+powers[j%order])%p
            if residue not in orbit:
                elements = {residue*r%p for r in powers}
                key=min(elements)
                orbit.update({r:key for r in elements})
            row = weights.setdefault(orbit[residue], [0]*len(shifts))
            row[j] = t if residue == 0 else t//order
        data.append((p, {k:np.array(v,dtype=np.int64) for k,v in weights.items()}))
    return data


def bound(t, data, fixed):
    n=t//2+1
    m=len(data)
    constraints=[]
    for i, (p, rows) in enumerate(data):
        for key, vector in rows.items():
            if p in fixed and key != fixed[p]:
                continue
            row=np.zeros(n+m)
            row[:n]=vector/t
            row[n+i]=-1
            constraints.append(row)
    lp=linprog([0]*n+[1]*m,A_ub=np.vstack(constraints),b_ub=np.zeros(len(constraints)),
               A_eq=[[1]*n+[0]*m],b_eq=[1],method="highs")
    assert lp.success, lp.message
    counts = [int(round(w*10**8)) for w in lp.x[:n]]
    assert sum(counts)>0
    best=sum(max(sum(int(x)*a for x,a in zip(weights,counts))
                 for key,weights in entries.items() if p not in fixed or key==fixed[p])
             for p,entries in data)
    ratio=Fraction(best,t*sum(counts))
    return ratio, [(i,a) for i,a in enumerate(counts) if a]


def main(t, depth):
    start=time.monotonic()
    data=tables(t)
    # Non-represented choices cover nothing and can be replaced by a represented choice.
    ordered=[p for p,vals in sorted(data,key=lambda item:(len(item[1]),item[0]))]
    # The smallest orders have strongest influence even when several nonzero orbits occur.
    ordered = [p for p in (3,5,7,17,13,11,31,19) if p in ordered]+[p for p in ordered if p not in (3,5,7,17,13,11,31,19)]
    options=dict(data)
    leaves=[]
    def visit(fixed):
        ratio,weights=bound(t,data,fixed)
        if ratio<1 or len(fixed)>=depth or len(fixed)>=len(ordered):
            leaves.append(dict(fixed=fixed, upper=str(ratio), weights=weights))
            return
        p=ordered[len(fixed)]
        for key in options[p]:
            visit({**fixed,p:key})
    visit({})
    unresolved=sum(Fraction(row['upper'])>=1 for row in leaves)
    record=dict(period=t,primes=sorted(options),depth=depth,leaves=leaves,
                unresolved=unresolved,seconds=round(time.monotonic()-start,3))
    Path(f"layer-{t}-{depth}.json").write_text(json.dumps(record,separators=(',',':')),encoding='utf8')
    print(t, len(leaves), unresolved,max(float(Fraction(row["upper"])) for row in leaves),record["seconds"],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('period',nargs='+',type=int)
    parser.add_argument('--depth',type=int,default=0)
    args=parser.parse_args()
    for t in args.period:
        main(t,args.depth)
