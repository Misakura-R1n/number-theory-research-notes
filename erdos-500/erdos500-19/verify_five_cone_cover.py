"""Replay the five-part cone trees on the exact residual catalogue, using Python integers."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import gzip


ROOT = Path(__file__).resolve().parent
PAIRS = list(combinations(range(5), 2))
TRIPLES = list(combinations(range(5), 3))
ORDERS = list(permutations(range(5)))
MERGES = [(i, j) for i in range(5) for j in range(5) if i != j]
GROUPS = [tuple((0,) + p[::-1]) for p in product(range(3), repeat=4) if set(p) >= {1, 2}]
IDS = list(combinations_with_replacement(range(6), 3))
LOOKUP = {t: n for n, t in enumerate(IDS)}
UNITS = [tuple(int(i == j) for j in range(6)) for i in range(6)]
STATS = Counter()


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


PROBES = {}
POLAR = []
for a, b, c in IDS:
    indices = []
    for sites in [(a,b,c),(a,b),(a,c),(b,c),(a,),(b,),(c,)]:
        v = add(*(UNITS[j] for j in sites))
        indices.append(PROBES.setdefault(v, len(PROBES)))
    POLAR.append(indices)


@lru_cache(None)
def template(code, mask):
    arcs = []
    for i, j in PAIRS:
        code, rem = divmod(code, 3)
        if rem:
            arcs.append((i,j) if rem == 1 else (j,i))
    assert not code and mask < 1024
    edges = [t for k,t in enumerate(TRIPLES) if mask & (1 << k)]
    # Direct local tests on the quotient data used in each certificate.
    for q in combinations(range(5),4):
        assert not all(t in edges for t in combinations(q,3))
    for t in edges:
        assert all(sum((i,j) in arcs for j in t if j!=i)<=1 for i in t)
    return arcs, edges


def cyclic(v, z):
    a,b,c=v
    return 54*a*b*c+27*(a*(a-z)*b+b*(b-z)*c+c*(c-z)*a)


def exact(n,z,res):
    a,remainder=divmod(n-res*z,3)
    assert remainder==0
    return cyclic((a,a+int(res==2)*z,a+int(res>0)*z),z)


def upper(n,z,allow_one):
    return 5*n**3-9*n*n*z+int(allow_one)*4*z**3


def lower(n,z):
    return 5*n**3-9*n*n*z-6*n*z*z+8*z**3


class Evaluation:
    def __init__(self, key):
        code,mask,order,res=key
        self.arcs,self.edges=template(code,mask)
        self.sinks=[i for i in range(5) if all(a!=i for a,b in self.arcs)]
        self.res=res
        order=ORDERS[order]
        self.base=[0]*5
        v=1
        for i in order:
            if res>=0:
                res,r=divmod(res,3);v+=r
            self.base[i]=v
        assert res in [-1,0]
        self.samples=[]
        for p in PROBES:
            z=p[0];w=[x*z for x in self.base];s=0
            for k,i in enumerate(order):
                s+=p[k+1]*(3 if self.res>=0 else 1);w[i]+=s
            score=self.cross(w,z)
            for i in self.sinks:
                score+=exact(w[i],z,self.base[i]%3) if self.res>=0 else upper(w[i],z,self.base[i]==1)
            self.samples.append((w,z,score))

    def cross(self,w,z):
        return 27*sum(w[i]*(w[i]-z)*w[j] for i,j in self.arcs)+54*sum(w[i]*w[j]*w[k] for i,j,k in self.edges)

    def polynomial(self,opt):
        vals=[]
        if 1<=opt<=20:
            i,j=MERGES[opt-1]
            sinks=[k for k in range(5) if k!=i and all(a!=k or b==i for a,b in self.arcs)]
            base=self.base[:];base[j]+=base[i];base[i]=0
        for w,z,before in self.samples:
            if opt==0:
                n=sum(w)
                s=exact(n,z,sum(self.base)%3) if self.res>=0 else lower(n,z)
            elif opt<=20:
                w=w[:];w[j]+=w[i];w[i]=0;s=self.cross(w,z)
                for k in sinks:
                    s+=exact(w[k],z,base[k]%3) if self.res>=0 else lower(w[k],z)
            else:
                g=GROUPS[opt-21];parts=[0]*3
                for group,v in zip(g,w):parts[group]+=v
                s=cyclic(parts,z)
            vals.append(s-before)
        return [vals[abc]-vals[ab]-vals[ac]-vals[bc]+vals[a]+vals[b]+vals[c]
                for abc,ab,ac,bc,a,b,c in POLAR]


@lru_cache(None)
def transform(i,j):
    terms=[]
    for tri in IDS:
        choices=[(i,j) if x==i else (x,) for x in tri]
        terms.append([LOOKUP[tuple(sorted(t))] for t in product(*choices)])
    return terms


@lru_cache(None)
def elevation(degree):
    old={v:i for i,v in enumerate(combinations_with_replacement(range(6),degree))}
    return [[old[v[:i]+v[i+1:]] for i in range(degree+1)]
            for v in combinations_with_replacement(range(6),degree+1)]


def parse(tokens,heights):
    t=next(tokens)
    if t>=100:
        k,opt=divmod(t,100);assert 1<=k<=4 and 0<=opt<21+len(GROUPS)
        return (t,[],{opt})
    children=[]
    if t==48:
        assert sum(x>0 for x in heights)>1 or max(heights)>1
        for i,h in enumerate(heights):
            if h==1:children.append(parse(tokens,UNITS[i]))
    else:
        i,j=divmod(t,6);assert 0<=i<j<6
        for a,b in ((i,j),(j,i)):
            hs=list(heights);hs[a]+=hs[b];children.append(parse(tokens,hs))
    return (t,children,set().union(*(c[2] for c in children)))


def prove(node,heights,polys):
    t,children,opts=node
    if t>=100:
        k,opt=divmod(t,100);vals=polys[opt]
        for d in range(3,k+2):vals=[sum(vals[i] for i in s) for s in elevation(d)]
        assert min(vals)>=0,('negative leaf',t,min(vals))
        STATS['leaves']+=1;return
    if t==48:
        STATS['integer']+=1
        for c,i in zip(children,[i for i,h in enumerate(heights) if h==1]):
            keep=[all(k==i or not heights[k] for k in tri) for tri in IDS]
            prove(c,UNITS[i],{p:[v if yes else 0 for v,yes in zip(polys[p],keep)] for p in c[2]})
    else:
        STATS['splits']+=1;i,j=divmod(t,6)
        for c,(a,b) in zip(children,((i,j),(j,i))):
            hs=list(heights);hs[a]+=hs[b];mat=transform(a,b)
            prove(c,hs,{p:[sum(polys[p][h] for h in s) for s in mat] for p in c[2]})


def main(complete=False):
    if complete:
        reps={tuple(map(int,s.split())) for s in (ROOT/'saturated-5-reps.txt').read_text().splitlines()}
        assert len(reps)==640
        allorders={(t,m,p) for t,m in reps for p in range(120)}
        file='five-cone-full-cover.txt.gz'
    else:
        catalogue={tuple(map(int,s.split())) for s in (ROOT/'five-after-cyclic.txt').read_text().splitlines()}
        assert len(catalogue)==236076
        file='five-cone-cover.txt.gz'
    seen=set();broad=set();counts=Counter()
    with gzip.open(ROOT/file,'rt') as cert:
        for line in cert:
            key=tuple(map(int,line.split()[:4]));assert key not in seen
            seen.add(key)
            t,m,k,r=key;assert 0<=k<120 and -1<=r<243
            if r==-1:broad.add(key[:3])
            else:counts[key[:3]]+=1
            if complete:assert key[:3] in allorders
            elif r>=0:assert key in catalogue
            it=iter(map(int,line.split()[4:]));node=parse(it,UNITS[0]);assert next(it,None) is None
            f=Evaluation(key)
            try:prove(node,UNITS[0],{o:f.polynomial(o) for o in node[2]})
            except Exception as e:raise RuntimeError(key) from e
    if complete:
        assert broad.isdisjoint(counts) and broad|counts.keys()==allorders and set(counts.values())=={243}
        total=len(allorders)*243
    else:
        assert all((k[:3] in broad)^(k in seen) for k in catalogue)
        assert broad <= {k[:3] for k in catalogue}
        total=len(catalogue)
    print('VERIFIED',total,'sectors;',len(broad),'whole orders;',len(seen)-len(broad),'residue trees;',dict(STATS))


if __name__=='__main__':
    import argparse
    arg=argparse.ArgumentParser();arg.add_argument('--all',action='store_true')
    main(arg.parse_args().all)
