"""Search every possible second start at each surviving fixed first start."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import argparse
import hashlib
import json
import sys

HERE=Path(__file__).resolve().parent
from reduced_slope_search import same_primes, signature, kernel, valuation_at_group_order


@lru_cache(maxsize=75000)
def fundamental(d):
    a0=isqrt(d)
    m,q,a=0,1,a0
    x,old_x,y,old_y=1,0,0,1
    while True:
        x,old_x,y,old_y=a*x+old_x,x,a*y+old_y,y
        m=q*a-m
        q=(d-m*m)//q
        if q==1:
            break
        a=(a0+m)//q
    norm=x*x-d*y*y
    assert abs(norm)==1
    return (x,y) if norm==1 else (2*x*x+1,2*x*y)


@lru_cache(maxsize=50000)
def centers(primes):
    result=[]
    for d in kernel(primes):
        a,b=fundamental(d)
        if signature(b,primes) is None:
            continue
        cap=prod(p**valuation_at_group_order(a,p) for p in primes)
        t,x,old_x,u,old_u=1,a,1,1,0
        while u<=cap*t:
            if signature(u,primes) is not None:
                result.append(x)
            x,old_x,u,old_u,t=2*a*x-old_x,x,2*a*u-old_u,u,t+1
    assert len(result)==len(set(result))
    return sorted(result)


def compute(lo,hi):
    support=[[] for _ in range(hi+3)]
    for p in range(2,len(support)):
        if not support[p]:
            for j in range(p,len(support),p):
                support[j].append(p)
    audit=Counter()
    witnesses=[]
    digest=hashlib.sha256()
    for x in range(lo,hi+1):
        rows=support[x:x+3]
        if min(map(len,rows))<2:
            audit['power']+=1
            continue
        if sum(max(s)>=101 for s in rows)<2:
            audit['smooth']+=1
            continue
        options=[]
        for i,j in combinations(range(3),2):
            s=tuple(sorted({2,*rows[i],*rows[j]}))
            options.append((prod(s)//2,i,j,s))
        r,i,j,primes=min(options)
        if r<=10**6:
            audit['pair_bound']+=1
            continue
        good=[]
        for c in centers(primes):
            if j-i==1:
                if c%2==0:
                    continue
                y=(c-1)//2-i
            else:
                y=c-1-i
            if y >= x and all(same_primes(y+k,x+k) for k in (i,j)):
                good.append(y)
        assert x in good
        audit['pell_examined']+=1
        audit['larger_partial_matches']+=len(good)-1
        digest.update((str(x)+':'+str(good)+'\n').encode('ascii'))
        for y in good:
            if y>x and all(same_primes(x+k,y+k) for k in range(3)):
                witnesses.append((x,y))
                print('WITNESS',x,y,flush=True)
    assert sum(audit[k] for k in ('power','smooth','pair_bound','pell_examined')) == hi-lo+1
    result=dict(lo=lo,hi=hi,counts=audit,witnesses=witnesses,sha256=digest.hexdigest(),
                supports=centers.cache_info().misses,pell_calculations=fundamental.cache_info().misses)
    (HERE/f'small-start-{lo}-{hi}.json').write_text(json.dumps(result,indent=2),encoding='ascii')
    print(result)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('lo',type=int)
    p.add_argument('hi',type=int)
    a=p.parse_args()
    compute(a.lo,a.hi)
