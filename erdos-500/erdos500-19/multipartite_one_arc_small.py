"""Directly check unresolved orders on the incomplete underlying graph, with no topological relaxation."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import json,sys
from multipartite500 import turan

def solve(w,ca,cb):
    n=sum(w);colors=[i for i,k in enumerate(w) for _ in range(k)]
    u=colors.index(ca);v=colors.index(cb);hole=tuple(sorted((u,v)))
    P=[p for p in combinations(range(n),2) if colors[p[0]]!=colors[p[1]] and p!=hole]
    arc=dict(zip(P,range(len(P))))
    cycles=[]
    for q in combinations(range(n),4):
        edges=[p for p in combinations(q,2) if p in arc]
        if len(edges)!=4 or any(sum(x in p for p in edges)!=2 for x in q):continue
        p=[q[0]];last=-1
        while len(p)<4:
            x=p[-1];y=next(y for y in q if y not in p and tuple(sorted((x,y))) in arc)
            p.append(y)
        mask=sum(1<<arc[e] for e in edges)
        target=sum(1<<arc[tuple(sorted((a,b)))] for a,b in zip(p,p[1:]+p[:1]) if a>b)
        cycles.append((mask,target))
    internal=sum(comb(c,3) for c in w)+w[ca]+w[cb]-2;target=turan(n)
    statistics=Counter();largest=-1;degrees=[0]*n
    for a,b in P:degrees[a]+=1
    prev=0
    for j in range(1<<len(P)):
        gray=j^(j>>1)
        if j:
            bit=(gray^prev).bit_length()-1;a,b=P[bit];sign=1 if gray>>bit&1 else -1
            degrees[a]-=sign;degrees[b]+=sign
        prev=gray
        if any(gray&m in (c,m^c) for m,c in cycles):
            statistics['induced_C4']+=1;continue
        edges=comb(n,3)-internal-sum(comb(d,2) for d in degrees)
        largest=max(largest,edges);statistics['admissible']+=1
        assert edges<=target,(w,hole,gray,edges)
    assert sum(statistics.values())==1<<len(P)
    return dict(parts=w,hole_parts=(w[ca],w[cb]),all_orientations=1<<len(P),maximum=largest,counts=statistics)

def main(n):
    root=Path(__file__).resolve().parent/'one-arc-multipartite';r=json.loads((root/f'{n}.json').read_text())
    seen=set();records=[]
    for w,src in r['remaining']:
        for other in range(len(w)):
            if other==src:continue
            key=tuple(w),tuple(sorted((w[src],w[other])))
            if key in seen:continue
            seen.add(key);records.append(solve(w,src,other))
    (root/f'{n}-orientations.json').write_text(json.dumps(records,indent=2))
    print(n,len(records),sum(z['all_orientations'] for z in records),[z['maximum'] for z in records],flush=True)
if __name__=='__main__':
    for a in sys.argv[1:]:main(int(a))
