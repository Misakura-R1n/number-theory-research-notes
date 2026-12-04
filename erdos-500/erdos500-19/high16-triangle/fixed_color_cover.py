"""Integer-certifiable lower bounds for the total deficiency of three old-vertex links."""
from itertools import combinations
from math import comb
from pathlib import Path
from collections import Counter
from time import monotonic
import gzip
import json
import os
import sys

sys.path.insert(0, str(Path(os.environ['TEMP'])/'erdos500-graph-runtime'))
import igraph as ig
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

ROOT = Path(__file__).resolve().parent
P = list(combinations(range(16),2))
T = list(combinations(range(16),3))
PI = {p:j for j,p in enumerate(P)}
TI = {t:i for i,t in enumerate(T)}
ALL = (1<<16)-1
SCALE = 65536

def subsets(mask,k):
    return [sum(1<<i for i in s) for s in combinations([i for i in range(16) if mask>>i&1],k)]

def image(mask,p):
    return sum(1<<p[i] for i in range(16) if mask>>i&1)

def orbits(universe,k,generators,swap):
    seen=set()
    for a in subsets(universe,k):
        if a in seen:continue
        q=[a];seen.add(a)
        for s in q:
            vals=[image(s,p) for p in generators]
            if swap:vals.append(universe^s)
            for n in vals:
                if n not in seen:seen.add(n);q.append(n)
        yield a,len(q)
    assert len(seen)==comb(universe.bit_count(),k)

class Core:
    def __init__(self,h):
        self.edges=[t for j,t in enumerate(T) if h>>j&1]
        self.bits=np.array([sum(1<<x for x in t) for t in self.edges])
        non=[t for j,t in enumerate(T) if not h>>j&1]
        self.graph=ig.Graph(16+len(non),[(x,16+i) for i,t in enumerate(non) for x in t])
        a=np.zeros((len(P),len(self.edges)+16),dtype=int)
        for j,t in enumerate(self.edges):
            for p in combinations(t,2):a[PI[p],j]=1
        for j,p in enumerate(P):
            for x in p:a[j,len(self.edges)+x]=-1
        self.a=csr_matrix(a)
        self.cap=np.array([sum(x in t for t in self.edges)-57 for x in range(16)])

    def generators(self,mask):
        ans=[g[:16] for g in self.graph.automorphism_group(color=[1 if mask>>i&1 else 0 for i in range(16)]+[2]*(self.graph.vcount()-16))]
        edges=set(self.edges)
        assert all(image(mask,p)==mask and all(tuple(sorted(p[x] for x in t)) in edges for t in self.edges) for p in ans)
        return ans

    def color_orbits(self,sizes):
        a,b,c=sizes
        for C,mc in orbits(ALL,c,self.generators(0),False):
            for A,ma in orbits(ALL^C,a,self.generators(C),a==b):
                yield A,ALL^C^A,C,mc*ma

    def certificate(self,a,b,c):
        # A retained 3-edge misses some color and needs one unit of deficiency.
        keep=((self.bits&a)==0)|((self.bits&b)==0)|((self.bits&c)==0)
        columns=np.r_[np.flatnonzero(keep),np.arange(len(self.edges),len(self.edges)+16)]
        mat=self.a[:,columns]
        target=np.r_[np.full(keep.sum(),-1),self.cap]
        res=linprog(target,A_ub=mat,b_ub=np.ones(len(P)),bounds=(0,32),method='highs')
        assert res.success
        w=np.floor(res.x[:keep.sum()]*SCALE+1e-7).astype(np.int64)
        z=np.ceil(res.x[keep.sum():]*SCALE-1e-7).astype(np.int64)
        w=np.maximum(w,0);z=np.maximum(z,0);vec=np.r_[w,z]
        correction=max(0,int(np.max(mat@vec-SCALE)))
        if correction:
            z+=(correction+1)//2
            vec=np.r_[w,z]
        score=int(-target@vec)
        assert np.all(mat@vec<=SCALE) and np.all(vec>=0)
        if score<=34*SCALE:return None
        return [[int(j),int(v)] for j,v in zip(columns,vec) if v]

def main(seed,sizes):
    h=int((ROOT/'../../erdos500-17/level-16.txt').read_text().splitlines()[seed],16)
    graph=Core(h);dest=ROOT/'color-covers';dest.mkdir(exist_ok=True)
    out=dest/(f'{seed}-'+''.join(map(str,sizes))+'.jsonl.gz')
    t=monotonic();stats=Counter();mass=0
    with gzip.open(out.with_suffix('.tmp'),'wt',encoding='ascii') as f:
        for a,b,c,m in graph.color_orbits(sizes):
            cert=graph.certificate(a,b,c);stats[cert is not None]+=1;mass+=m
            f.write(json.dumps([a,b,c,m,cert],separators=(',',':'))+'\n')
    out.with_suffix('.tmp').replace(out)
    expected=comb(16,sizes[2])*comb(16-sizes[2],sizes[0])
    assert mass==expected
    print(seed,sizes,dict(stats),mass,round(monotonic()-t,2),flush=True)

if __name__=='__main__':
    main(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
