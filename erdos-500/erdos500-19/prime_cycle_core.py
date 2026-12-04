"""Reduce a single prime orbit and arbitrary fixed vertices to small exact integer data."""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import json
import sys
from cyclic_orbits import orbit_model


def cores(p):
    orbits,clauses=orbit_model([p],'diag')
    distance=lambda a,b:min((a-b)%p,(b-a)%p)
    edge_types=[sum(1<<(d-1) for d in {distance(a,b) for a,b in combinations(o[0],2)}) for o in orbits]
    bad=[sum(1<<i for i in c) for c in clauses]
    capable=[]
    for d in range(1<<(p//2)):
        capable.append(sum(1<<i for i,t in enumerate(edge_types) if d&t==t))
    best={}
    for m in range(1<<len(orbits)):
        if any(m&z==z for z in bad):
            continue
        ok=sum(1<<d for d,z in enumerate(capable) if not m&z)
        if ok not in best or m.bit_count()>best[ok].bit_count():
            best[ok]=m
    kept={}
    for ok,m in sorted(best.items(),key=lambda t:(-t[1].bit_count(),-t[0].bit_count())):
        if not any(ok&~o==0 for o in kept):
            kept[ok]=m
    return kept


def clonal_bound(types,f):
    # If two occupied nonempty types intersect, neither same-type nor between-type
    # pairs contribute. Moving all copies to one of them maximizes a linear function.
    # Remaining nonempty types therefore have pairwise disjoint supports.
    @cache
    def alloc(i,vertices,used):
        if i==len(types):
            return 0
        d=types[i]
        best=alloc(i+1,vertices,used)
        if not d&used:
            for m in range(1,vertices+1):
                score=m*d.bit_count()-m*(m-1)//2+alloc(i+1,vertices-m,used|d)
                best=max(best,score)
        return best
    return f*(f-1)//2+alloc(0,f,0)


if __name__=='__main__':
    p,f=map(int,sys.argv[1:])
    cs=cores(p)
    upper_fixed={6:14,8:36}[f]
    dist=Counter()
    survived=[]
    for ok,m in cs.items():
        allowed=[d for d in range(1,1<<(p//2)) if ok>>d&1]
        upper=p*(m.bit_count()+clonal_bound(tuple(allowed),f))+upper_fixed
        dist[upper]+=1
        if upper>=574:
            survived.append(dict(core=m,allowed=ok,bound=upper))
    out=Path(__file__).with_name('local-trades')/f'prime-cycle-{p}-{f}-cores.json'
    out.write_text(json.dumps(dict(p=p,f=f,cores=len(cs),hist=dist,survivors=survived),indent=2))
    print('core classes',len(cs),'survivors',len(survived),'bounds',sorted(dist.items()))
