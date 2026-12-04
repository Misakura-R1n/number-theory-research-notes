"""Classify both remaining positions for any reduced slope with bounded odd radical."""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE / 'small-gap'))
from pell_gaps import fundamental, kernel, signature, valuation_at_group_order


def support_groups(limit):
    least = list(range(limit + 1))
    for p in range(3,isqrt(limit)+1,2):
        if least[p] == p:
            for v in range(p*p,limit+1,2*p):
                if least[v] == v:
                    least[v] = p
    for odd in range(3, limit+1, 2):
        n = odd
        factors = [2]
        while n > 1:
            p = least[n]
            n //= p
            if n % p == 0:
                break
            factors.append(p)
        else:
            if len(factors) >= 3 and factors[-1] >= 101:
                yield tuple(factors)


def same_primes(a,b):
    if a == 0 or b == 0:
        return max(a,b) <= 1
    divisor = gcd(a,b)
    def strip(n):
        while (part := gcd(n,divisor)) > 1:
            n //= part
        return n
    return strip(a) == strip(b) == 1


def run(bound):
    pell = lru_cache(None)(fundamental)
    known = set()
    checked = set()
    pair_matches = set()
    witnesses = set()
    digest = hashlib.sha256()
    groups, runs, steps = 0,0,0
    for primes in support_groups(bound):
        groups += 1
        local = []
        for d in kernel(primes):
            a,b = pell(d)
            if signature(b,primes) is None:
                continue
            runs += 1
            const = prod(p**valuation_at_group_order(a,p) for p in primes)
            x, old_x, u, old_u, t = a,1,1,0,1
            while u <= t*const:
                steps += 1
                if signature(u,primes) is not None:
                    assert signature(x-1,primes) is not None and signature(x+1,primes) is not None
                    local.append(x)
                x,old_x,u,old_u,t = 2*a*x-old_x,x,2*a*u-old_u,u,t+1
        assert len(set(local)) == len(local)
        known.update(local)
        digest.update((str(primes)+':'+str(sorted(local))+'\n').encode('ascii'))
        for gap in [1,2]:
            by_pair = defaultdict(list)
            for c in local:
                if gap==1 and c%2==0:
                    continue
                start = (c-1)//2 if gap==1 else c-1
                key = (signature(start,primes),signature(start+gap,primes))
                assert None not in key
                by_pair[key].append(start)
            for values in by_pair.values():
                for x,y in combinations(sorted(values),2):
                    key=(gap,x,y)
                    if key in checked:
                        continue
                    checked.add(key)
                    pair_matches.add(key)
                    for j in ((-1,2) if gap==1 else (1,)):
                        if same_primes(x+j,y+j):
                            witnesses.add((x-1,y-1) if j==-1 else (x,y))
    result=dict(odd_radical_bound=bound,supports=groups,fundamentals=pell.cache_info().misses,
                smooth_fundamental_uses=runs,index_tests=steps,centers=len(known),
                equal_pairs=sorted(pair_matches),witnesses=sorted(witnesses),
                series_sha256=digest.hexdigest())
    (HERE/f'reduced-slope-{bound}.json').write_text(json.dumps(result,indent=2),encoding='ascii')
    print({k:v if k!='equal_pairs' else len(v) for k,v in result.items()})


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('bound',type=int)
    run(ap.parse_args().bound)
