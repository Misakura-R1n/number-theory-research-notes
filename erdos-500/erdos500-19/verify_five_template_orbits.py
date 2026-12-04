"""Independent exhaustive enumeration of the 640 five-part quotient orbits."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path


V=range(5)
PAIRS=list(combinations(V,2))
TRIS=list(combinations(V,3))
PERMS=list(permutations(V))
ARC={(i,j):2*h+int(i>j) for h,p in enumerate(PAIRS) for i,j in (p,p[::-1])}
BITS=[sum(1<<ARC[i,j] for j in V if i!=j) for i in V]
EDGE=[sum(1<<ARC[i,j] for j in t if j!=i) for t in TRIS for i in t]
TRIPERM=[[1<<TRIS.index(tuple(sorted(p[i] for i in t))) for t in TRIS] for p in PERMS]
DIRPERM=[[1<<ARC[p[i],p[j]] for i,j in sorted(ARC,key=ARC.get)] for p in PERMS]
TETRA=[sum(1<<TRIS.index(t) for t in combinations(q,3)) for q in combinations(V,4)]
LEGAL=[all((m&q)!=q for q in TETRA) for m in range(1024)]


def image(mask, table):
    value=0
    while mask:
        bit=mask&-mask;value|=table[bit.bit_length()-1];mask-=bit
    return value


def decode(code):
    arcs=0
    for i,j in PAIRS:
        code,r=divmod(code,3)
        if r:arcs|=1<<(ARC[i,j] if r==1 else ARC[j,i])
    assert code==0
    return arcs


def encode(arcs):
    return sum((int(bool(arcs&1<<ARC[i,j]))+2*int(bool(arcs&1<<ARC[j,i])))*3**k for k,(i,j) in enumerate(PAIRS))


@lru_cache(None)
def capacity(arcs):
    return sum(1<<i for i in range(10) if all((arcs&x)!=x for x in EDGE[3*i:3*i+3]))


@lru_cache(None)
def maximal_masks(cap):
    sub=cap;out=[]
    while True:
        if LEGAL[sub] and all(not LEGAL[sub|1<<i] for i in range(10) if cap&1<<i and not(sub&1<<i)):
            out.append(sub)
        if sub==0:return out
        sub=(sub-1)&cap


def partitions(prefix=(0,)):
    if len(prefix)==5:
        yield prefix;return
    for i in range(max(prefix)+2):yield from partitions(prefix+(i,))


def containers():
    result=[]
    for blocks in partitions():
        pairs=[(i,j) for i,j in PAIRS if blocks[i]!=blocks[j]]
        standalone=sum(1<<i for i in V if blocks.count(blocks[i])==1)
        # A bipartite induced four-cycle can only use two blocks twice each.
        cycles=[]
        for i,k in PAIRS:
            if blocks[i]!=blocks[k]:continue
            for j,l in PAIRS:
                if blocks[j]!=blocks[l] or blocks[i]>=blocks[j]:continue
                for x,y in [(j,l),(l,j)]:
                    cycles.append(sum(1<<ARC[a,b] for a,b in [(i,x),(x,k),(k,y),(y,i)]))
        no_isolate=sum(1<<u for u,t in enumerate(TRIS) if len({blocks[i] for i in t})>1)
        for h in range(1<<len(pairs)):
            arrows=sum(1<<(ARC[j,i] if h&1<<k else ARC[i,j]) for k,(i,j) in enumerate(pairs))
            if all((arrows&c)!=c for c in cycles):result.append((arrows,standalone,capacity(arrows)&no_isolate))
    return result


def run():
    allcontainers=containers()
    assigned={};stats=Counter();good={}
    for code in range(3**10):
        p=decode(code)
        if p in assigned:continue
        images=[image(p,g) for g in DIRPERM]
        autos=[i for i,v in enumerate(images) if v==p]
        for i,v in enumerate(images):assigned[v]=(code,i)
        orbit=len(set(images));stats['arrow orbits']+=1
        sink=sum(1<<i for i in V if not(p&BITS[i]))
        caps={m for c,s,m in allcontainers if (p&c)==p and not(sink&~s)}
        add=[]
        for i,j in PAIRS:
            if p&(3<<(2*PAIRS.index((i,j)))):continue
            for a,b in ((i,j),(j,i)):
                if p&BITS[a]:add.append(capacity(p|1<<ARC[a,b]))
        for m in maximal_masks(capacity(p)):
            if any(not(m&~c) for c in caps):continue
            if any(not(m&~c) for c in add):continue
            can=min(image(m,TRIPERM[i]) for i in autos)
            good[(code,can)]=True;stats['saturated labelled misses']+=orbit
    assert len(assigned)==3**10
    # A supplied list may choose arbitrary representatives. Relabel its arrows
    # to the canonical representative and then minimize on its stabilizer.
    reps=[tuple(map(int,l.split())) for l in Path(__file__).with_name('saturated-5-reps.txt').read_text().splitlines()]
    norm=set()
    for code,m in reps:
        p=decode(code);canon=assigned[p][0];c=decode(canon)
        v=min(image(m,TRIPERM[i]) for i,g in enumerate(DIRPERM) if image(p,g)==c)
        norm.add((canon,v))
    assert len(reps)==len(norm)==len(good)==640 and norm==good.keys()
    print('VERIFIED',len(reps),'orbits;',len(allcontainers),'labelled containers;',dict(stats))


if __name__=='__main__':run()
