"""Exact conditional-density bound for distinct covers by m=(p-1)/2."""
import argparse
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd, prod
from sympy import divisors, isprime, primerange

SELFRIDGE = {2, 3, 5, 6, 9, 15, 18, 20, 30, 36, 90}


def smooth_pool(primes, H):
    elements, common = [1], 1
    for p in primes:
        powers = [1]
        while powers[-1] * p <= H:
            powers.append(powers[-1] * p)
        common *= powers[-1]
        elements = [m * d for m in elements for d in powers if m * d <= H]
    return elements, common


def prime_part(m, p):
    q = 1
    while m % (p*q) == 0:
        q *= p
    return q


def find_sieves(pool, primes):
    """Float scoring only chooses a finite collection for the exact check."""
    weights = {m: 1/m for m in pool}
    chosen = {}
    for p in primes:
        candidates = sorted((m for m in weights if m % p == 0),
                            key=lambda m: (-weights[m]*prime_part(m, p), m))
        total = sum(weights[m] for m in candidates)
        cost = removed = 0.
        best, end = 0., 0
        for i, m in enumerate(candidates, 1):
            cost += 1/prime_part(m, p)
            if cost >= 1-1e-10:
                break
            removed += weights[m]
            gain = total - (total-removed)/(1-cost)
            if gain > best:
                best, end = gain, i
        if end:
            chosen[p] = candidates[:end]
            factor = 1/(1-sum(1/prime_part(m, p) for m in chosen[p]))
            for m in chosen[p]:
                del weights[m]
            for m in candidates[end:]:
                weights[m] *= factor
    return chosen


def conditioned_sums(y, H, B, reserved):
    primes = list(primerange(2, y+1))
    assert all(p in primes for p in primerange(2, B+1) if B%p == 0)
    ds, common = smooth_pool(primes, H)
    eligible = {m for m in ds if m>1 and m not in reserved and isprime(2*m+1)}
    core = sorted(m for m in eligible if B % m == 0)
    chosen = find_sieves(eligible-set(core), [p for p in reversed(primes) if B % p])
    dead = {m for ms in chosen.values() for m in ms}
    factors = {p: 1/(1-sum(F(1,prime_part(m,p)) for m in ms)) for p,ms in chosen.items()}
    assert all(f>1 for f in factors.values())
    scale = prod(f.denominator for f in factors.values())
    divis = list(divisors(B))
    # Start with the exact mass of ALL smooth numbers at each gcd. Then deduct
    # all certified-ineligible, assigned to core, or explicitly excluded m≤H.
    sums = {}
    for g in divis:
        total = F(1)
        for p in primes:
            q, t = prime_part(B,p), prime_part(g,p)
            if q == 1:
                total *= 1 + factors.get(p,F(1))/(p-1)
            elif q == t:
                total *= F(p,q*(p-1))
            else:
                total /= t
        sums[g] = total
    discarded = dict.fromkeys(divis, 0)
    for m in ds:
        if m not in eligible or m in dead or m in core:
            w = scale
            for p,f in factors.items():
                if m%p == 0:
                    w = (w//f.denominator)*f.numerator
            discarded[gcd(m,B)] += (common//m)*w
    for g in divis:
        sums[g] -= F(discarded[g], common*scale)
        assert sums[g] >= 0
    return core, sums, chosen


def core_masks(B, core):
    full = (1<<B)-1
    cosets = {m: [sum(1<<x for x in range(i,B,m)) for i in range(m)] for m in core}
    def rotations(x):
        for _ in range(B):
            yield x
            x = ((x<<1)&full) | (x>>(B-1))
    @cache
    def canonical(x):
        return min(rotations(x))
    @cache
    def shifts(x):
        return tuple(set(rotations(x)))
    @cache
    def masks(ds):
        if not ds:
            return (full,)
        m = ds[-1]
        res = {canonical(x & ~c) for x in masks(ds[:-1]) for c in cosets[m]}
        # Any surviving cover requiring a larger residual also covers a
        # translated subset, after translating its remaining classes.
        small = []
        for x in sorted(res,key=int.bit_count):
            pc=x.bit_count()
            if not any((z & x)==z for yy in small if yy.bit_count()<pc for z in shifts(yy)):
                small.append(x)
        return tuple(small)
    return masks


def lp_bound(B, maskpair, sums):
    # The numerical LP only proposes nonnegative test masses. Evaluation uses integers.
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    gs=tuple(sums)
    positions=[(s,i) for s,x in enumerate(maskpair) for i in range(B) if (x>>i)&1]
    h=len(positions)
    assert h
    rows=[]; cols=[]; vals=[]; row=0
    for j,g in enumerate(gs):
        for s,x in enumerate(maskpair):
            for b in range(g):
                match=[k for k,pos in enumerate(positions) if pos[0]==s and pos[1]%g==b]
                if not match: continue
                rows.extend([row]*(len(match)+1)); cols.extend(match+[h+j]); vals.extend([g]*len(match)+[-1])
                row+=1
    A=coo_matrix((vals,(rows,cols)),shape=(row,h+len(gs))).tocsr()
    sol=linprog([0]*h+[float(sums[g]) for g in gs],A_ub=A,b_ub=np.zeros(row),
                A_eq=[[1]*h+[0]*len(gs)],b_eq=[1],method='highs')
    assert sol.success
    mass=[max(0,round(10**9*t)) for t in sol.x[:h]]
    return sum(sums[g]*g*max(sum(w for w,(u,j) in zip(mass,positions) if u==s and j%g==b)
                               for s in range(len(maskpair)) for b in range(g)) for g in gs)/sum(mass)


def solve(y, H, B, fixed, lp=False, data=None):
    core, sums, chosen = data if data is not None else conditioned_sums(y,H,B,SELFRIDGE if fixed else set())
    masks = core_masks(B,core)
    gs = tuple(sums)
    @cache
    def profile(x):
        if not x:
            return None
        return tuple(F(g * max(sum((x>>i)&1 for i in range(r,B,g)) for r in range(g)),x.bit_count())
                     for g in gs)
    if fixed:
        if lp:
            r=masks(tuple(core))
            return max(lp_bound(B,(x,),sums) for x in r),len(r),chosen
        values = [sum(sums[g]*v for g,v in zip(gs,profile(x))) for x in masks(tuple(core)) if x]
        assert 0 not in masks(tuple(core))
        return max(values, default=F()), len(values), chosen
    worst, checked = F(), 0
    for partition in product((0,1),repeat=max(0,len(core)-1)):
        sides = (0,)+partition if core else ()
        sets = [tuple(m for m,s in zip(core,sides) if s==j) for j in range(2)]
        if lp:
            for a,b in product(*[masks(side) for side in sets]):
                checked+=1
                worst=max(worst,lp_bound(B,(a,b),sums))
            continue
        profiles = [set(profile(x) for x in masks(side)) for side in sets]
        for a,b in product(*profiles):
            checked += 1
            if a is None or b is None:
                h = a or b
                if h is None:
                    raise ValueError('Both halves covered by core')
                cap = sum(sums[g]*h[i] for i,g in enumerate(gs))
            else:
                weights = {F(),F(1)} | {v/(u+v) for u,v in zip(a,b)}
                cap = min(sum(sums[g]*max(w*a[i],(1-w)*b[i]) for i,g in enumerate(gs))
                          for w in weights)
            worst = max(worst,cap)
    return worst, checked, chosen


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('y',type=int)
    ap.add_argument('base',type=int)
    ap.add_argument('--limit',type=int,default=10**6)
    ap.add_argument('--selfridge',action='store_true')
    ap.add_argument('--lp',action='store_true')
    args=ap.parse_args()
    result,count,sieves = solve(args.y,args.limit,args.base,args.selfridge,args.lp)
    print(f'y={args.y} H={args.limit} B={args.base} selfridge={args.selfridge} cases={count}')
    print(f'upper={result} decimal={float(result):.12f} strict_exclusion={result < 1}')
    print('omitted_per_prime', {p:len(v) for p,v in sieves.items()})
