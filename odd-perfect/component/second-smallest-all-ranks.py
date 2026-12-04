"""Close all larger ranks below the explicit second R-threshold exception."""
from pathlib import Path
from math import prod,isqrt,gcd
from functools import lru_cache
import json
HERE=Path(__file__).resolve().parent
P=[3,5,17,257,117163,148727];E=[31,21,12,6,2,2]
N=prod(p**e for p,e in zip(P,E))
def root(x,t):
    a,b=0,1
    while b**t<=x:b*=2
    while b-a>1:
        m=(a+b)//2
        if m**t<=x:a=m
        else:b=m
    assert a**t<=x<(a+1)**t
    return a
@lru_cache(maxsize=None)
def prime(x):
    return x>=2 and all(x%d for d in range(2,isqrt(x)+1))
def search(k,X):
    nodes=[0]*(k+1);out=[];candidates=0
    def visit(S,A,F):
        nonlocal candidates
        nodes[len(S)]+=1
        g=F-A
        assert g>0
        t=k-len(S)
        start=S[-1]+1 if S else 3
        if t==1:
            for D in range(1,k+S[0]-1,2):
                q,r=divmod(F-D,g)
                if not r and q>=start and A*q<=X:
                    candidates+=1
                    if prime(q):out.append([*S,q])
            return
        start=max(start,F//g+1)
        stop=min((t*F-1)//g,root(X//A,t))
        for p in range(start,stop+1):
            if A*p**t<=F*(p-1)**t:break
            if prime(p):
                visit(S+[p],A*p,F*(p-1))
    visit([],1,2)
    return dict(k=k,radical_max=X,visited=nodes,integer_last_candidates=candidates,supports=out)
odd_primes=[p for p in range(3,150,2) if prime(p)]
all_results=[]
for k in range(2,len(odd_primes)):
    X=root(N,k-1)
    if prod(odd_primes[:k])>X:
        stop=dict(k=k,least_radical=prod(odd_primes[:k]),greatest_possible_radical=X)
        break
    result=search(k,X);all_results.append(result)
    print(result,flush=True)
report=dict(N=N,closed=all_results,all_higher_ranks_impossible_from=stop)
(HERE/'second-smallest-all-ranks.json').write_text(json.dumps(report,indent=2))
print(stop)
