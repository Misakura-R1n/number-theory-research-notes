"""Search three ordered prime extensions of the eLhmr prefix data, using exact integers."""

from collections import Counter
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import argparse
import json
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check import primes_up_to, audit, proven_prime


def prime_bounds(s):
    a, c = prod(s), 2 * prod(v - 1 for v in s)
    d = c-a
    assert d > 0 and gcd(a,c) == 1
    lo = max(s[-1]+1, c//d+1)
    # p=q=r gives a strictly larger final Euler ratio than p<q<r.
    left, right = 0, (3*c-1)//d+1
    while left+1 < right:
        m = (left+right)//2
        if a*m**3 > c*(m-1)**3:
            left = m
        else:
            right = m
    return a, c, lo, left


def solve(a, b, h, p, e, inv, g, cap, stats):
    """Use direct factors for x<=sqrt(N/h), then the trace on the complementary interval."""
    n = a*b-h*e
    step = h//g
    start = (max(p+2, b//h+1) | 1)
    x0 = start*h-b
    # Strict x<sqrt(N), since q<r.
    if x0*x0 >= n:
        return [], 0
    cut = isqrt(n//h)
    last = (b+cut)//h
    trace_start = max(start, ((last+1) | 1))
    xt = trace_start*h-b
    lower = 2*trace_start+2
    upper = (2*b+xt+n//xt)//h if xt*xt < n else lower-1
    first = (1+(e//g)*inv) % step
    if first&1:
        first += step
    period = 2*step
    first += ((lower-first+period-1)//period)*period
    direct_count = max(0, (last-start)//2+1)
    trace_count = max(0, (upper-first)//period+1)
    if direct_count+trace_count > cap:
        return None, direct_count+trace_count
    stats['direct_trials'] += direct_count
    stats['trace_trials'] += trace_count
    found = []
    for q in range(start,last+1,2):
        r, rem = divmod(b*(q-1)-e, h*q-b)
        if rem == 0 and r>q and r&1:
            found.append((q,r))
    for t in range(first,upper+1,period):
        qr, rem = divmod(b*(t-1)-e, h)
        assert rem == 0
        disc = t*t-4*qr
        if disc <= 0:
            continue
        root = isqrt(disc)
        if root*root == disc and (t-root)%2 == 0:
            q, r = (t-root)//2, (t+root)//2
            if q>=trace_start and q&1 and r&1:
                assert (h*q-b)*(h*r-b) == n
                found.append((q,r))
    return found, 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lower', type=int, default=0)
    ap.add_argument('--upper', type=int, default=200)
    ap.add_argument('--cap', type=int, default=10000)
    ap.add_argument('--name',default='pilot')
    args=ap.parse_args()
    out = HERE/args.name
    out.mkdir(exist_ok=True)
    data = (HERE.parent/'k15-frontier.json').read_bytes()
    prefixes = {tuple(row[0][:i]) for row in json.loads(data) for i in range(1,len(row[0])+1)}
    skipped = {s[:-1]:set() for s in prefixes}
    for s in prefixes:
        skipped[s[:-1]].add(s[-1])
    bases = [(s,*prime_bounds(s)) for s in sorted(prefixes)]
    primes = primes_up_to(max(row[-1] for row in bases))
    import numpy as np
    lo, hi = (np.searchsorted(primes,np.array([row[ind] for row in bases],dtype=np.int32),side=side)
              for ind,side in [(-2,'left'),(-1,'right')])
    jobs=[]
    distribution=Counter()
    for row,l,r in zip(bases,lo.tolist(),hi.tolist()):
        l=min(l,r)
        count=r-l
        distribution[count]+=1
        jobs.append((count,row,l,r))
    jobs.sort()
    stats=Counter()
    tick=time.monotonic()
    report=dict(frontier_sha256=sha256(data).hexdigest(), lower=args.lower,upper=args.upper,cap=args.cap,
                total_prefixes=len(jobs),total_first_primes=sum(k*v for k,v in distribution.items()),
                selected_prefixes=sum(v for k,v in distribution.items() if args.lower<=k<=args.upper),
                selected_prime_rows=sum(k*v for k,v in distribution.items() if args.lower<=k<=args.upper),
                distribution=sorted(distribution.items()))
    (out/'plan.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
    print({k:v for k,v in report.items() if k!='distribution'},flush=True)
    closed=Counter()
    with (out/'deferred.jsonl').open('w') as unclosed, (out/'hits.jsonl').open('w') as hits:
        for count, (s,a,c,_,_),l,r in jobs:
            if count<args.lower or count>args.upper:
                continue
            is_closed=True
            eligible=tuple(e for e in (5,7) if 2*e < len(s)+7)
            for pi in primes[l:r]:
                p=int(pi)
                stats['first_rows']+=1
                if p in skipped.get(s,()):
                    stats['previous_two_tail_rows']+=1
                    continue
                g=gcd(a,p-1)
                applicable=tuple(e for e in eligible if e%g==0)
                stats['gcd_excluded_pairs'] += len(eligible)-len(applicable)
                if not applicable:
                    continue
                a1,b=a*p,c*(p-1)
                h=b-a1
                assert h>0 and gcd(h,b)==g
                step=h//g
                # When the direct half is empty and the trace interval is empty even
                # without using a residue, inverse computation can be omitted.
                inv=pow(b//g,-1,step)
                for e in applicable:
                    stats['solved_equations']+=1
                    found,cost=solve(a1,b,h,p,e,inv,g,args.cap,stats)
                    if found is None:
                        stats['solved_equations']-=1
                        stats['deferred_equations']+=1
                        is_closed=False
                        unclosed.write(json.dumps([s,p,e,cost])+'\n')
                    else:
                        for q,r2 in found:
                            stats['odd_integer_pairs']+=1
                            if proven_prime(q) and proven_prime(r2):
                                finding=audit(s+(p,q,r2),e)
                                stats['prime_pairs']+=1
                                hits.write(json.dumps(finding)+'\n'); hits.flush()
                                print(finding,flush=True)
            closed['complete' if is_closed else 'incomplete']+=1
            if sum(closed.values()) % 10000 == 0:
                print('progress',dict(closed),dict(stats),round(time.monotonic()-tick,1),flush=True)
    result=dict(plan={k:v for k,v in report.items() if k!='distribution'},counts=stats,prefixes=closed,seconds=round(time.monotonic()-tick,2))
    (out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result,flush=True)


if __name__=='__main__':
    main()
