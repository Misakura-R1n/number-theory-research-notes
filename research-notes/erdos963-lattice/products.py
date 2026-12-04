"""Exact dissociated witnesses for products of arbitrary symmetric integer subsets."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, prod
from pathlib import Path
import json
import sys

H = int(sys.argv[1]) if len(sys.argv)>1 else 12
root = Path(__file__).resolve().parent


def mod_diss(B,p):
    sums = {0}
    for z in B:
        shifted = {(x+z)%p for x in sums}
        if sums & shifted:
            return False
        sums |= shifted
    return True


@lru_cache(None)
def parameters(mask):
    A = tuple(i for i in range(1,H+1) if mask >> (i-1) & 1)
    if not A:
        return (0,0,0)
    size, dimension, pivot = len(A),0,0
    for p in A:
        for k in range(min(size-1,p.bit_length()-1),pivot,-1):
            if any(mod_diss(C,p) for C in combinations([a for a in A if a!=p],k)):
                pivot=k
                break
    for k in range(min((sum(A)+1).bit_length()-1,size),0,-1):
        if any(mod_diss(C,sum(A)+1) for C in combinations(A,k)):
            dimension=k
            break
    return (2*size+1,dimension,pivot)


def collect():
    buckets=Counter(parameters(i) for i in range(1,1<<H))
    checks=Counter()
    for i,(x,cnt) in enumerate(buckets.items()):
        for j,(y,cnt2) in enumerate(buckets.items()):
            if j<i:
                continue
            count=cnt*cnt2 if i!=j else cnt*(cnt+1)//2
            wanted=(x[0]*y[0]).bit_length()-1
            achieved=max(x[1]+y[1],x[2]+y[2]+3)
            checks[(wanted, wanted<=achieved)]+=count
    cores=json.loads((root/'detecting-cores.json').read_text())
    higher={}
    for t in [3,4]:
        verified=pending=0
        for profile in combinations_with_replacement(buckets,t):
            multiplicities=Counter(profile)
            choices=prod(comb(buckets[x]+k-1,k) for x,k in multiplicities.items())
            target=prod(x[0] for x in profile).bit_length()-1
            lower=max(sum(x[1] for x in profile),
                      sum(x[2] for x in profile)+len(cores[str(t)]))
            if lower>=target:
                verified+=choices
            else:
                pending+=choices
        assert verified+pending==comb((1<<H)-1+t-1,t)
        higher[t]=[verified,pending]
    return dict(H=H,buckets=[[*k,v] for k,v in sorted(buckets.items())],
                pairs=[[*k,v] for k,v in sorted(checks.items())],higher=higher)


if __name__=='__main__':
    out=collect()
    (root/f'products-{H}.json').write_text(json.dumps(out,indent=2),encoding='ascii')
    print(out['pairs'],out['higher'])
