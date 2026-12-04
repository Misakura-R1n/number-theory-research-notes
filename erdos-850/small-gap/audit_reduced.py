"""Independently enumerate every odd squarefree support up to a given product; include 1."""
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import gcd,prod
from pathlib import Path
from sympy import factorint
from sympy.solvers.diophantine.diophantine import diop_DN
import json,sys

ROOT=Path(__file__).resolve().parent


@lru_cache(None)
def pell(d):
    ((x,y),)=diop_DN(d,1)
    x,y=int(x),int(y)
    assert x*x-d*y*y==1
    return x,y


@lru_cache(None)
def lift(a,p):
    e=(a*a-1)%p
    if p==2:t=2
    elif e==0:t=p
    elif pow(e,(p-1)//2,p)==1:t=p-1
    else:t=p+1
    # U_t is the coefficient of T in T^t modulo T^2-2aT+1.
    k=1
    while True:
        modulus=p**k;f,g=0,1
        for bit in bin(t)[2:]:
            f,g=((2*a*f+2*g)*f)%modulus,(g*g-f*f)%modulus
            if bit=='1':f,g=(2*a*f+g)%modulus,(-f)%modulus
        if f:
            n=0
            while f%p==0:f//=p;n+=1
            assert n>=1
            return p**n
        k*=2


def smooth(n,base):
    assert n>=1
    while (r:=gcd(n,base))>1:n//=r
    return n==1


def same(a,b):
    if a==0 or b==0:return max(a,b)<=1
    r=gcd(a,b)
    return smooth(a,r) and smooth(b,r)


def run(bound):
    source=ROOT.parent/f'reduced-slope-{bound}.json';hist=Counter()
    centers={};seendigest=sha256();screen=set();by_gap={1:defaultdict(set),2:defaultdict(set)}
    for odd in range(1,bound+1,2):
        fact=factorint(odd)
        if any(z!=1 for z in fact.values()):continue
        primes=(2,*sorted(fact));rad=2*odd
        hist['supports']+=1
        local=[]
        for m in range(1,len(primes)+1):
            for subset in combinations(primes,m):
                d=prod(subset);a,b=pell(d)
                if not smooth(b,rad):continue
                hist['relevant_fundamentals']+=1
                cutoff=prod(lift(a,p) for p in primes)
                t=1;x,u=a,1
                while u<=cutoff*t:
                    hist['integral_index_tests']+=1
                    if smooth(u,rad):
                        assert smooth(x-1,rad) and smooth(x+1,rad)
                        local.append(x)
                        centers[x]=rad
                        for gap in (1,2):
                            if gap==1 and x%2==0:continue
                            y=(x-1)//2 if gap==1 else x-1
                            key=gcd(y,rad),gcd(y+gap,rad)
                            by_gap[gap][key].add(y)
                    # Multiplication by the fundamental unit, no previous-index recurrence.
                    x,u=a*x+(a*a-1)*u,x+a*u;t+=1
        assert len(local)==len(set(local))
        if len(primes)>=3 and primes[-1]>=101:
            hist['screened_supports']+=1
            seendigest.update((str(primes)+':'+str(sorted(local))+'\n').encode('ascii'))
            screen.update(local)
    pairs=set();answers=set()
    for gap,buckets in by_gap.items():
        for bucket in buckets.values():
            for a,b in combinations(sorted(bucket),2):
                assert same(a,b) and same(a+gap,b+gap)
                pairs.add((gap,a,b))
                for offset in ((-1,2) if gap==1 else (1,)):
                    if same(a+offset,b+offset):
                        answers.add((a-1,b-1) if offset==-1 else (a,b))
    screened=[]
    for gap,a,b in sorted(pairs):
        ab=(2*a+1,2*b+1) if gap==1 else (a+1,b+1)
        if all(c in screen for c in ab):screened.append([gap,a,b])
    result=dict(bound=bound,counts=hist,fundamentals=pell.cache_info().misses,centers=len(centers),
                equal_pairs=sorted(pairs),witnesses=sorted(answers),restricted_digest=seendigest.hexdigest(),
                restricted_centers=len(screen),restricted_pairs=screened)
    if source.is_file():
        parent=json.loads(source.read_bytes())
        assert seendigest.hexdigest()==parent['series_sha256'] and len(screen)==parent['centers']
        assert hist['screened_supports']==parent['supports'] and screened==parent['equal_pairs']
    path=ROOT/f'reduced-{bound}-full-audit.json'
    path.write_text(json.dumps(result,indent=2))
    print('all',dict(hist),'centers',len(centers),'pairs',len(pairs),'witnesses',answers,
          'restricted',len(screen),len(screened),seendigest.hexdigest(),flush=True)


if __name__=='__main__':run(int(sys.argv[1]))
