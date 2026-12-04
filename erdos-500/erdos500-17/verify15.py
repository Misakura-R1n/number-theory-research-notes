"""Independently check the classification of the 15-point equality case."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from ctypes import c_int, c_uint
from functools import cache
from itertools import combinations
import json
import sys
from time import monotonic

from larger import HERE, PREVIOUS, ladder
import recheck


def none_low(parent):
    edges=ladder.triples(12,parent)
    allpairs=tuple(combinations(range(12),2))
    co=Counter(p for e in edges for p in combinations(e,2))
    if max(co.values())>8:
        return 0,0
    incident=Counter(v for e in edges for v in e)
    mins=(c_int*12)(*(39-incident[v] for v in range(12)))
    matrices=(c_uint*144)()
    for i,j in allpairs:
        cells=[k for k in range(12) if tuple(sorted((i,j,k))) in edges]
        matrices[i*12+j]=matrices[j*12+i]=sum(1<<k for k in cells)
    result=[]
    @recheck.callback
    def save(ptr):
        result.append(tuple(ptr[:12]))
    recheck.lib()(12,39,mins,matrices,save)
    # A single new vertex and its link contribute 0 or 1 to each old codegree.
    links=[]
    for g in result:
        if any(g[i]>>j&1 for (i,j),v in co.items() if v==8):
            continue
        if max(r.bit_count() for r in g)>8:
            continue
        links.append(g)
    def compatible(g,h):
        both=[a&b for a,b in zip(g,h)]
        if any(both[i]>>j&1 for (i,j),v in co.items() if v>=7):
            return False
        vs=[i for i in range(12) if max(g[i].bit_count(),h[i].bit_count())<=7]
        for U in combinations(vs,8):
            if all(not (both[a]>>b&1) for a,b in combinations(U,2)):
                return True
        return False
    matches=sum(compatible(g,h) for g,h in combinations(links,2))
    return len(links),matches


def upper_extensions(arg):
    n,target,parent=arg
    E=ladder.triples(n-1,parent)
    added=target-len(E)
    mins=(c_int*(n-1))(*(added-sum(i in e for e in E) for i in range(n-1)))
    incident=(c_uint*((n-1)**2))()
    present=set(E)
    pairs=tuple(combinations(range(n-1),2))
    for i,j in pairs:
        incident[i*(n-1)+j]=incident[j*(n-1)+i]=sum(1<<k for k in range(n-1)
            if tuple(sorted((i,j,k))) in present)
    out=[]
    @recheck.callback
    def save(ptr):
        out.append(tuple(ptr[:n-1]))
    recheck.lib()(n-1,added,mins,incident,save)
    result=set()
    for g in out:
        child=E+[(a,b,n-1) for a,b in pairs if g[a]>>b&1]
        assert len(child)==target
        result.add(recheck.relabel(n,child))
    return result


def levels(path):
    return [int(s,16) for s in path.read_text().split()]


def run(workers):
    start=monotonic()
    parents=[p for p in levels(PREVIOUS/'level-12.txt') if p.bit_count()==134]
    assert len(parents)==4881
    low_n=low_pairs=0
    with ProcessPoolExecutor(workers) as pool:
        for count,pairs in pool.map(none_low,parents,chunksize=8):
            low_n+=count
            low_pairs+=pairs
        high=levels(PREVIOUS/'level-13.txt')
        for n,m,expected in [(14,220,274),(15,275,8)]:
            children=set()
            for keys in pool.map(upper_extensions,((n,m,p) for p in high),chunksize=4):
                children.update(keys)
            assert len(children)==expected
            assert children==set(levels(HERE/f'maximum-chain/level-{n}.txt'))
            high=sorted(children)
    # This invariant uses only codegrees and unordered multisets on edges.
    signatures=set()
    for p in high:
        edges=ladder.triples(15,p)
        codeg=Counter(pair for edge in edges for pair in combinations(edge,2))
        vertex=[tuple(sorted(codeg[tuple(sorted((v,w)))] for w in range(15) if w!=v))
                for v in range(15)]
        sig=tuple(sorted((tuple(sorted((vertex[a],vertex[b],vertex[c]))),
                          tuple(sorted((codeg[a,b],codeg[a,c],codeg[b,c]))))
                         for a,b,c in edges))
        signatures.add(sig)
    assert len(signatures)==8
    report=dict(parents12=len(parents),weaker_filter_links=low_n,compatible_pairs=low_pairs,
                high13=138,high14=274,high15=len(high),different_invariants=len(signatures),
                seconds=round(monotonic()-start,2))
    (HERE/'regular15/independent.json').write_text(json.dumps(report),encoding='utf8')
    print(report,flush=True)


if __name__=='__main__':
    run(int(sys.argv[1]))
