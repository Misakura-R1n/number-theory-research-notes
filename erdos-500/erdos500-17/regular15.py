"""Classify regular 15-point extremizers whose maximum codegree is at most 8."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from ctypes import CDLL, POINTER, c_int, c_uint
from functools import cache
from itertools import combinations
import json
from time import monotonic
import sys

from larger import HERE, PREVIOUS, ladder

PAIRS = tuple(combinations(range(12), 2))
QUERIES = tuple((sum(1 << v for v in vertices),
                 sum(1 << i for i, pair in enumerate(PAIRS) if set(pair) <= set(vertices)))
                for vertices in combinations(range(12),8))


@cache
def lib():
    engine = CDLL(str(HERE / 'max_chain_rows.dll')).links
    engine.argtypes = [c_int,c_int,POINTER(c_int),POINTER(c_uint),ladder.callback_type]
    engine.restype = None
    return engine


def solve(parent):
    edges = ladder.triples(12, parent)
    assert len(edges) == 134
    degrees = [sum(v in e for e in edges) for v in range(12)]
    table = (c_uint * 144)()
    for a,b,c in edges:
        for i,j,k in ((a,b,c),(a,c,b),(b,c,a)):
            table[i*12+j] |= 1 << k
            table[j*12+i] |= 1 << k
    codegs = [table[i*12+j].bit_count() for i,j in PAIRS]
    if min(codegs)<3 or max(codegs)>8 or min(degrees)<31 or max(degrees)>36:
        return [], 0, 0
    forbid = sum(1<<i for i,x in enumerate(codegs) if x==8)
    pair_forbid = sum(1<<i for i,x in enumerate(codegs) if x>=7)
    triple_forbid = sum(1<<i for i,x in enumerate(codegs) if x>=6)
    mins = (c_int * 12)(*(39-x for x in degrees))
    all_rows = []
    @ladder.callback_type
    def save(ptr):
        all_rows.append(tuple(ptr[:12]))
    lib()(12,39,mins,table,save)
    links, ds = [], []
    for rows in all_rows:
        d = tuple(r.bit_count() for r in rows)
        if min(d)<4 or max(d)>8 or any(v+w>42 for v,w in zip(degrees,d)):
            continue
        mask = sum(1<<k for k,(i,j) in enumerate(PAIRS) if rows[i]>>j&1)
        if mask & forbid:
            continue
        links.append(mask)
        ds.append(d)
    # Identical links of size 39 cannot admit an independent 8-subset on 12
    # vertices, since only 38 of the 66 pairs lie outside such a subset.
    assert len(links)==len(set(links))
    compatible = {}
    neighbors = [set() for _ in links]
    for i,j in combinations(range(len(links)),2):
        common = links[i] & links[j]
        if common & pair_forbid:
            continue
        full = sum(1<<v for v in range(12) if max(ds[i][v],ds[j][v])==8)
        allowed = [vertices for vertices, pairs in QUERIES
                   if not (full & vertices or common & pairs)]
        if allowed:
            compatible[i,j] = allowed
            neighbors[i].add(j)
    found = set()
    for (i,j), xy in compatible.items():
        for k in neighbors[i] & neighbors[j]:
            if links[i] & links[j] & links[k] & triple_forbid:
                continue
            need = [55-degrees[v]-ds[i][v]-ds[j][v]-ds[k][v] for v in range(12)]
            if min(need)<0 or max(need)>3:
                continue
            for a in xy:
                for b in compatible[i,k]:
                    for c in compatible[j,k]:
                        if any(sum((mask>>v)&1 for mask in (a,b,c))!=need[v]
                               for v in range(12)):
                            continue
                        current = set(edges)
                        for t,link in zip((12,13,14),(links[i],links[j],links[k])):
                            current.update((*pair,t) for h,pair in enumerate(PAIRS) if link>>h&1)
                        for x,y,mask in ((12,13,a),(12,14,b),(13,14,c)):
                            current.update((v,x,y) for v in range(12) if mask>>v&1)
                        assert len(current)==275
                        if max(Counter(p for e in current for p in combinations(e,2)).values())>8:
                            continue
                        assert all(any(e not in current for e in combinations(q,3))
                                   for q in combinations(range(15),4))
                        found.add(ladder.canonical(15,sorted(current)))
    return sorted(found),len(links),len(compatible)


def run(workers,limit):
    folder=HERE/'regular15'
    folder.mkdir(exist_ok=True)
    inputs=[int(s,16) for s in (PREVIOUS/'level-12.txt').read_text().split()]
    inputs=[p for p in inputs if p.bit_count()==134]
    assert len(inputs)==4881
    inputs=inputs[:limit] if limit else inputs
    start=monotonic()
    pairs=links=0
    found=set()
    with ProcessPoolExecutor(workers) as pool:
        for index,(sub,k,c) in enumerate(pool.map(solve,inputs,chunksize=3),1):
            pairs+=c
            links+=k
            found.update(sub)
            if index%300==0 or index==len(inputs):
                print(index,len(inputs),links,pairs,len(found),round(monotonic()-start,2),flush=True)
    name='full' if len(inputs)==4881 else f'sample-{limit}'
    (folder/(name+'.json')).write_text(json.dumps(dict(parents=len(inputs),
        eligible_links=links,compatible_pairs=pairs,representatives=[format(p,'x') for p in sorted(found)],
        seconds=round(monotonic()-start,2))),encoding='utf8')


if __name__=='__main__':
    run(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else None)
