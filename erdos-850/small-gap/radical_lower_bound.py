"""Exact finite minimum for three odd pairwise-coprime squarefree radicals with ab > B."""
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import json


@lru_cache(None)
def classify(n):
    f=[]
    for p in range(3,isqrt(n)+1,2):
        if n%p==0:
            n//=p
            if n%p==0:return False,0
            f.append(p)
    if n>1:f.append(n)
    return True,max(f,default=1)


def valid(a,b,c,bound,large):
    return (0<a<b<c and min(a*b,a*c,b*c)>bound and a%2==b%2==c%2==1 and
            gcd(a,b)==gcd(a,c)==gcd(b,c)==1 and a*b*c%3==0 and
            all(classify(n)[0] for n in (a,b,c)) and
            sum(classify(n)[1]>=101 for n in (a,b,c))>=large)


def minimum(bound,large):
    # A true feasible point supplies an upper bound on the minimization problem.
    best=(1009,1011,1013)
    assert valid(*best,bound,large)
    a=1
    while a**3<prod(best):
        b=max(a+2,bound//a+1)
        if b%2==0:b+=1
        if classify(a)[0]:
            while a*b*(b+2)<prod(best):
                if gcd(a,b)==1 and classify(b)[0]:
                    for c in range(b+2,(prod(best)-1)//(a*b)+1,2):
                        if valid(a,b,c,bound,large):
                            best=(a,b,c)
                            break
                b+=2
        a+=2
    return {'pair_bound':bound,'required_large_roots':large,'sorted_root_triple':best,
            'root_product':prod(best),'gap_lower_bound':2*prod(best)}


if __name__=='__main__':
    results=[minimum(bound,large) for bound in (100000,1000000) for large in (0,2)]
    print(results)
    Path(__file__).with_suffix('.json').write_text(json.dumps(results,indent=2))
