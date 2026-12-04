"""An independent replay using SymPy's Pell solver and Carmichael's primitive-divisor bound."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
from sympy import factorint
from sympy.solvers.diophantine.diophantine import diop_DN
import argparse
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parent


def pell_point(a,t):
    # Standard Chebyshev doubling for X_t, U_t; see T_(2j)=2T_j^2-1.
    x,u=1,0
    for bit in bin(t)[2:]:
        x,u=2*x*x-1,2*x*u
        if bit=='1':
            x,u=a*x+(a*a-1)*u,x+a*u
    return x,u


def is_smooth(x,rad):
    while True:
        g=gcd(x,rad)
        if g==1:return x==1
        x//=g


def run(bound, recheck_fundamental=True):
    sys.set_int_max_str_digits(0)
    path=ROOT/str(bound)
    summary=json.loads((path/'summary.json').read_bytes())
    for f,digest in summary['files'].items():
        assert hashlib.sha256((path/f).read_bytes()).hexdigest()==digest
    tables={}
    for row in (path/'fundamentals.tsv').read_bytes().splitlines():
        d,a,b=map(int,row.split())
        assert d not in tables and a*a-d*b*b==1
        if recheck_fundamental:
            assert diop_DN(d,1)==[(a,b)]
        tables[d]=(a,b)
    gaps=set()
    work=Counter()
    all_twins=set();all_triples=set()
    for line in (path/'supports.jsonl').open('rb'):
        record=json.loads(line)
        primes=record['primes'];rad=prod(primes);twins=set();triples=[]
        assert all(factorint(p)=={p:1} for p in primes)
        for h in record['gaps']:
            assert h not in gaps and 0<h<=bound and h%6==0
            assert set(factorint(h))==set(primes)
            gaps.add(h)
        indices=set(range(1,31))
        for p in primes:
            for z in (p-1,p+1):
                for q in range(1,isqrt(z)+1):
                    if z%q==0:
                        indices.update((q,z//q))
        for sz in range(1,len(primes)+1):
            for choice in combinations(primes,sz):
                d=prod(choice);a,b=tables[d]
                if not is_smooth(b,rad):continue
                rejected=[]
                for t in sorted(indices):
                    if any(t%r==0 for r in rejected):
                        work['divisibility_prunings']+=1
                        continue
                    x,u=pell_point(a,t);work['U_full_tests']+=1
                    if not is_smooth(u,rad):
                        rejected.append(t)
                        continue
                    if x%2==0:continue
                    y=(x-1)//2
                    assert is_smooth(y,rad) and is_smooth(y+1,rad) and y not in twins
                    twins.add(y)
                    if is_smooth(y+2,rad):
                        triples.append([y,*[sum(1<<i for i,p in enumerate(primes) if n%p==0)
                                            for n in (y,y+1,y+2)]])
        assert sorted(twins)==record['twins'] and sorted(triples)==record['triples']
        assert len({tuple(v[1:]) for v in triples})==len(triples)
        all_twins.update(twins);all_triples.update(v[0] for v in triples)
    # Independently generate every gap as 6*p*q*k. No integer sieve shared with the first code.
    from sympy import primerange
    found=set()
    for p in primerange(101,isqrt(bound//6)+1):
        for q in primerange(p+1,bound//(6*p)+1):
            m=6*p*q
            found.update(range(m,bound+1,m))
    assert gaps==found
    result=dict(bound=bound,sympy_fundamental_replay=recheck_fundamental,checked_fundamentals=len(tables),
                gaps=len(gaps),counts=work,unique_twins=len(all_twins),unique_triples=sorted(all_triples))
    (path/'primitive-divisor-replay.json').write_text(json.dumps(result,indent=2))
    print(json.dumps(result))

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('bound',type=int)
    parser.add_argument('--reuse-fundamentals',action='store_true')
    args=parser.parse_args();run(args.bound,not args.reuse_fundamentals)
