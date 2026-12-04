"""Verify every stored representative directly and separate all the extremizers."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


ROOT=Path(__file__).resolve().parent
PREV=ROOT.parent/'erdos500-14'


def incidence(n,edges):
    pairs=[[0]*n for _ in range(n)]
    degrees=[0]*n
    for a,b,c in edges:
        pairs[a][b]|=1<<c
        pairs[a][c]|=1<<b
        pairs[b][c]|=1<<a
        degrees[a]+=1
        degrees[b]+=1
        degrees[c]+=1
    # Any common witness closes all four faces with the current edge.
    assert all(not (pairs[a][b]&pairs[a][c]&pairs[b][c]) for a,b,c in edges)
    return degrees,pairs


def signature(n,edges,degrees,pairs):
    codeg=lambda i,j:pairs[min(i,j)][max(i,j)].bit_count()
    colors=[(degrees[i],tuple(sorted((codeg(i,j),degrees[j]) for j in range(n) if i!=j)))
            for i in range(n)]
    kinds=tuple(sorted(set(colors)))
    numbers={x:i for i,x in enumerate(kinds)}
    r=[numbers[x] for x in colors]
    edge_types=tuple(sorted(tuple(sorted(((r[a],codeg(b,c)),(r[b],codeg(a,c)),(r[c],codeg(a,b)))))
                            for a,b,c in edges))
    return kinds,edge_types


def lower(n):
    a,b,c=n//3,(n+1)//3,(n+2)//3
    zone=[0]*a+[1]*b+[2]*c
    result=[]
    for t in combinations(range(n),3):
        cols=[zone[i] for i in t]
        good=len(set(cols))==3 or any(cols.count(z)==2 and cols.count((z+1)%3)==1 for z in range(3))
        if good:result.append(t)
    incidence(n,result)
    return len(result)


def main():
    previous=(PREV/'level-12.txt').read_bytes()
    info=[]
    maxima={13:174,14:220,15:275,16:335}
    for n in range(13,18):
        meta=json.loads((ROOT/f'level-{n}.json').read_text(encoding='utf8'))
        raw=(ROOT/f'level-{n}.txt').read_bytes()
        assert sha256(previous).hexdigest()==meta['input_sha256']
        assert sha256(raw).hexdigest()==meta['sha256']
        values=[int(row,16) for row in raw.split()]
        assert values==sorted(set(values)) and len(values)==meta['classes']
        alltriples=list(combinations(range(n),3))
        counts=Counter()
        sigs=set()
        for m in values:
            assert 0<=m < 1<<len(alltriples)
            E=[t for i,t in enumerate(alltriples) if m>>i&1]
            d,p=incidence(n,E)
            counts[len(E)]+=1
            if len(E)==maxima[n]:
                sigs.add(signature(n,E,d,p))
        assert {str(k):v for k,v in counts.items()}==meta['counts']
        if n==17:assert not values
        else: assert len(sigs)==counts[maxima[n]]
        info.append(dict(n=n,checked=len(values),counts=dict(sorted(counts.items())),
                         distinct_extremal_signatures=len(sigs)))
        print(info[-1],flush=True)
        previous=raw
    constructions={n:lower(n) for n in range(14,19)}
    assert constructions=={14:220,15:275,16:335,17:405,18:486}
    (ROOT/'catalogue-audit.json').write_text(json.dumps(dict(levels=info,constructions=constructions),
                                             indent=2),encoding='utf8')


if __name__=='__main__':
    main()
