"""Exhaust at most two deleted and at most two inserted primes at fixed or decreasing rank."""
import itertools
import json
import math
from sympy import nextprime, prevprime
from check import HERE, proven_prime, primes_up_to

SUPPORTS = [
    [3, 5, 17, 257, 70607, 919901, 113258009],
    [3, 5, 17, 257, 65951, 10414721, 4494603392933],
]


def around(threshold, retained, removed):
    def allowed(q):
        return q > 2 and q not in retained and q not in removed
    q = int(nextprime(threshold))
    while not allowed(q):
        q = int(nextprime(q))
    yield q
    q = threshold+1
    while q>3:
        q = int(prevprime(q))
        if allowed(q):
            yield q
            break


def solve(s, band):
    whole = set(s)
    assert math.prod(s)-2*math.prod(p-1 for p in s) == 5
    report = {}
    summaries = []
    jobs = []
    for size in [1,2,3]:
        options = []
        for removed in itertools.combinations(s,size):
            retained = whole.difference(removed)
            a = math.prod(retained)
            c = 2*math.prod(p-1 for p in retained)
            g = c-a
            assert g>0
            options.append((g, removed, []))
            for q in around(c//g,retained,removed if size==1 else ()):
                options.append((g*q-c, removed, [q]))
            if size==2:
                assert c > band
                hi = (c+math.isqrt(c*a+g*band))//g
                jobs.append((max(3,c//g+1),hi,c,g,removed,retained))
        earliest = min(options,key=lambda v:abs(v[0]))
        report['min_abs_deletion_or_single_insertion_after_removing_'+str(size)] = earliest
    primes = primes_up_to(max(job[1] for job in jobs))
    tested = 0
    for lo,hi,c,g,removed,retained in jobs:
        for p0 in primes[(primes>=lo)&(primes<=hi)]:
            p=int(p0)
            if p in retained:
                continue
            h=g*p-c
            b=c*(p-1)
            # For D=R'-2phi(R'), h*q=b-D. p<=q hence (g*p-c)^2<=c*a-g*D.
            r=b%h
            smallest=-band+(r+band)%h
            tested+=1
            for delta in range(smallest,band+1,h):
                q=(b-delta)//h
                if q<=p or q in retained or {p,q}==set(removed) or not proven_prime(q):
                    continue
                new=sorted([*retained,p,q])
                assert math.prod(new)-2*math.prod(t-1 for t in new)==delta
                summaries.append(dict(removed=removed,inserted=[p,q],delta=delta))
    report['two_to_two_band']=band
    report['tested_prime_middle']=tested
    report['two_to_two_matches']=summaries
    return report


if __name__=='__main__':
    rows=[dict(support=s,result=solve(s,band)) for s,band in zip(SUPPORTS,[5071,415])]
    (HERE/'local-descent-result.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8')
    for row in rows:
        print(row['support'][-1],row['result'])
