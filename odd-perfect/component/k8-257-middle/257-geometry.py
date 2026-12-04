"""Safe interval enclosures of possible 2R exceptions for general five-prime prefixes."""
import argparse
from collections import Counter
import json
from math import gcd, prod
from pathlib import Path
from functools import lru_cache
from sympy import isprime
from time import monotonic

UNIT=10**7
def ceil_div(a,b):return -(-a//b)

def partition(lo,hi,scale):
    while lo<=hi:
        end=min(hi,lo+max(1,lo//scale)-1)
        yield lo,end
        lo=end+1

def first_power(p,n):
    value=p
    while value<n:value*=p
    return value

def weight(l,h,zmin,zmax):
    e=1
    t=h
    while t<zmin:
        e+=1
        t*=h
    return min(UNIT,ceil_div(zmax*UNIT,l**e))

def plausible(primes,large,weights):
    upper=sum(weights)
    return upper>=(6*UNIT+1)-min((p-1)*w for p,w in zip((*primes,*large),weights))

def run(q5,scale,fourth=257):
    primes=(3,5,17,fourth,q5)
    R=prod(primes); F=2*prod(p-1 for p in primes); g=F-R
    assert isprime(q5) and g>0 and 3%gcd(R,F)==0
    counts=Counter(); bins=[]
    begin=monotonic()
    @lru_cache(maxsize=4096)
    def starts(lo):
        return tuple(first_power(p,lo) for p in primes)
    def possible(zlo,zhi,tail):
        powers=starts(zlo)
        wp=[min(UNIT,ceil_div(zhi*UNIT,t)) for t in powers]
        wt=[weight(l,h,zlo,zhi) for l,h in tail]
        large=[h for l,h in tail]
        if not plausible(primes,large,wp+wt):
            return 'simple'
        # Prime powers are the inclusive right endpoints of all prefix steps.
        endpoints={zhi}
        for p,t in zip(primes,powers):
            while t<zhi:
                endpoints.add(t)
                t*=p
        low=zlo
        for high in sorted(endpoints):
            ws=[min(UNIT,ceil_div(high*UNIT,t)) for t in starts(low)]
            ws.extend(weight(l,h,low,high) for l,h in tail)
            if plausible(primes,large,ws):return 'open'
            low=high+1
        return 'correlated'
    for a,b in partition(max(1,g*(q5+1)-F),2*F-1,scale):
        # Only u = gp-F for an odd integer p can occur.
        lo=max(q5+1,ceil_div(F+a,g));lo+=int(lo%2==0)
        hi=(F+b)//g;hi-=int(hi%2==0)
        if lo>hi:continue
        umin=g*lo-F;umax=g*hi-F
        runs=[]
        for c,d in partition(1,F*(hi-1)-1,scale):
            # q = F/g + (FR+gv)/(gu) decreases in u and increases in v.
            qlo=max(lo+2,ceil_div(F*(hi-1)+c,umax));qhi=(F*(lo-1)+d)//umin
            if qlo>qhi:
                counts['order']+=1
                continue
            rlo=max(qlo+2,1+ceil_div(R*lo*qlo-3,d));rhi=1+(R*hi*qhi-3)//c
            if rlo>rhi:
                counts['order']+=1
                continue
            result=possible(2*R*lo*qlo*rlo,2*R*hi*qhi*rhi,[(lo,hi),(qlo,qhi),(rlo,rhi)])
            counts[result]+=1
            if result=='open':
                if runs and runs[-1][1]+1==c:runs[-1][1]=d
                else:runs.append([c,d])
        bins.append([a,b,runs])
    rec=dict(q5=q5,fourth=fourth,gap=g,scale=scale,counts=dict(counts),seconds=round(monotonic()-begin,3),sections=bins)
    root=Path(__file__).resolve().parent
    (root/f'geo-{q5}-{scale}.json').write_text(json.dumps(rec,separators=(',',':')))
    print(q5, dict(counts),sum(bool(v) for a,b,v in bins),sum(len(v) for a,b,v in bins),rec['seconds'],flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('q5',type=int,nargs='+');ap.add_argument('--scale',type=int,default=12)
    ap.add_argument('--fourth',type=int,default=257)
    args=ap.parse_args()
    for q in args.q5:run(q,args.scale,args.fourth)

