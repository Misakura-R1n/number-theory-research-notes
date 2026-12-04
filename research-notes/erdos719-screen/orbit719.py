"""Exact 719 witness screening of small affine-group invariant families."""
import argparse
from collections import Counter
from itertools import combinations
import json
from math import comb,gcd
from pathlib import Path
import random
from time import monotonic

import numpy as np
from finite719 import sat_fixed_pair  # also loads the local PySAT dependency
from pysat.solvers import Minicard


def check(n,r,unit,lower,limit):
    E=list(combinations(range(n),r));Q=list(combinations(range(n),r+1))
    keys={e:i for i,e in enumerate(E)}
    assert unit==0 or gcd(unit,n)==1
    if unit==0:
        mult={i for i in range(1,n) if gcd(i,n)==1}
    else:
        mult={1};v=unit%n
        while v not in mult:mult.add(v);v=(v*unit)%n
    ids={}; weights=[]
    for e in E:
        if e in ids:continue
        orbit={tuple(sorted((a*x+b)%n for x in e)) for a in mult for b in range(n)}
        for h in orbit:ids[h]=len(weights)
        weights.append(len(orbit))
    m=len(weights)
    if m>limit:return dict(n=n,r=r,unit=unit,orbit_count=m,skipped=True)
    req=[sum(1<<i for i in {ids[e] for e in combinations(q,r)}) for q in Q]
    counts=np.zeros(1<<m,dtype=np.int32)
    edges=np.zeros(1<<m,dtype=np.int32)
    for k,v in Counter(req).items():counts[k]=v
    for i,w in enumerate(weights):
        d=1<<i;chunks=counts.reshape(-1,2*d)
        chunks[:,d:]+=chunks[:,:d];edges[d:2*d]=edges[:d]+w
    lower=max(lower,int(edges[counts==0].max()))
    dense=(edges>=lower+4*r+1)
    cand=np.flatnonzero(dense & (counts <= n*((edges-lower-1)//r)))
    tests=Counter()
    rng=random.Random(719040+n+r+unit)
    faces=[tuple(keys[e] for e in combinations(q,r)) for q in Q]
    records=[]
    for mask in cand:
        mask=int(mask);U=[j for j,k in enumerate(req) if k&mask==k]
        target=min((int(edges[mask])-lower-1)//r+1, (len(U)+2*r-2)//(2*r-1))
        best=0
        for _ in range(8):
            used=set();num=0;rng.shuffle(U)
            for j in U:
                if used.isdisjoint(faces[j]):
                    used.update(faces[j]);num+=1
                    if num>=target:break
            best=max(best,num)
            if best>=target:break
        if best>=target:continue
        tests["exact_matching"]+=1
        by_edge=[[] for _ in E]
        for i,j in enumerate(U,1):
            for e in faces[j]:by_edge[e].append(i)
        with Minicard() as solver:
            for choices in by_edge:
                if len(choices)>1:solver.add_atmost(choices,1)
            solver.add_atmost([-i for i in range(1,len(U)+1)],len(U)-target)
            if solver.solve():continue
        # A genuine 719 witness must also violate the corresponding local
        # transversal bound. Use the greedy matching as a safe first test.
        tests["transversal"]+=1
        with Minicard() as solver:
            for j in U:solver.add_clause([e+1 for e in faces[j]])
            solver.add_atmost(list(range(1,len(E)+1)),r*best)
            if solver.solve():continue
        records.append(dict(n=n,r=r,unit=unit,mask=hex(mask),edges=int(edges[mask]),cliques=len(U),
                            lower_ex=lower,lower_pack=best,upper_pack=target-1,
                            H=[e for e in E if mask>>ids[e]&1]))
    return dict(n=n,r=r,unit=unit,orbit_count=m,patterns=1<<m,lower_ex=lower,
                dense=int(dense.sum()),after_clique_count=len(cand),tests=dict(tests),survivors=records)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--limit",type=int,default=23)
    p.add_argument("--out",type=Path,required=True);o=p.parse_args()
    cases=[(11,3,1,102),(12,3,5,136),(13,3,1,174),(14,3,3,220),(15,3,2,275),
           (16,3,3,335),(17,3,4,405),(12,4,5,369),(12,4,7,369),(12,4,11,369),
           (13,4,3,494),(13,4,5,494),(14,4,3,728),(15,4,2,0),(16,4,3,0),
           (17,4,4,0),(13,5,2,962),(14,5,3,1484),
           (12,4,0,369),(15,4,0,0),(16,4,0,0),(17,4,0,0),(14,5,0,1484)]
    result=[]
    for c in cases:
        start=monotonic();v=check(*c,o.limit);v["seconds"]=round(monotonic()-start,3)
        result.append(v);print({k:(len(z) if k=="survivors" else z) for k,z in v.items()},flush=True)
        o.out.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
