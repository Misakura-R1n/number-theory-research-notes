"""Optimize the p-coordinate sieve for the independent odd arm, verify exactly."""
import argparse
from math import prod
from pathlib import Path
from random import Random

import smooth273 as s


def improve(pool, primes):
    primes = list(primes)
    coords = {p: {m:s.prime_part(m,p) for m in pool if m%p==0} for p in primes}
    support = {m: [p for p in primes if m%p==0] for m in pool}
    rng = Random(2731414)
    best, saved = float('inf'), None
    for start in range(6):
        if start: rng.shuffle(primes)
        chosen = {p: set() for p in primes}
        gains = {p: 1. for p in primes}
        for _ in range(10):
            changed=False
            for p in primes:
                old = chosen[p]
                other = set().union(*(chosen[q] for q in primes if q!=p))
                w = {m:prod(gains[q] for q in support[m] if q!=p)/m
                     for m in coords[p] if m not in other}
                values = sorted(w, key=lambda m:(-w[m]*coords[p][m],m))
                cost=0.; total = sum(w.values()); v=total; end=0
                for j,m in enumerate(values,1):
                    cost += 1/coords[p][m]
                    if cost > 1.-1e-11: break
                    total -= w[m]; z=total/(1.-cost)
                    if z<v-1e-14: v,end=z,j
                chosen[p]=set(values[:end]); changed |= old!=chosen[p]
                gains[p]=1/(1.-sum(1/coords[p][m] for m in chosen[p]))
            if not changed: break
        dead=set().union(*chosen.values())
        value=sum(prod(gains[p] for p in support[m])/m for m in pool if m not in dead)
        if value<best:
            best,saved=value,{p:sorted(ms) for p,ms in chosen.items() if ms}
    return saved


def main():
    cli=argparse.ArgumentParser(); cli.add_argument('y',type=int); cli.add_argument('H',type=int)
    cli.add_argument('--fit',type=int,default=1000000)
    cli.add_argument('--reserved',type=Path,default=Path('even-closed-1152.txt')); opts=cli.parse_args()
    ban={int(line.split()[0]) for line in opts.reserved.read_text().splitlines()}
    primes=list(s.primerange(2,opts.y+1))
    ds,_=s.smooth_pool(primes,opts.fit)
    pool={m for m in ds if m>1 and m not in ban and s.isprime(2*m+1)}
    cert=improve(pool,list(reversed(primes)))
    def choose(eligible, primes):
        for p,ms in cert.items(): assert p in primes and all(m in eligible and m%p==0 for m in ms)
        return cert
    s.find_sieves=choose
    _, sums, _ = s.conditioned_sums(opts.y,opts.H,1,ban)
    print(cert); print(sums[1],float(sums[1]))


if __name__=='__main__': main()
