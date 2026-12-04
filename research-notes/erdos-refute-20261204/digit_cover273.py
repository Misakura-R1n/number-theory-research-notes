"""Generate and check covers on a product of prime digits without expanding the period."""
from argparse import ArgumentParser
from functools import cache
from math import prod
from pathlib import Path
from random import Random
import json
from sympy import divisors,factorint,isprime


class Digits:
    def __init__(self,period,extra):
        # Put newly introduced high prime digits first so their individual sheets
        # branch into a shared copy of the earlier search.
        self.base_period=period
        factors={int(p):int(e) for p,e in factorint(period).items()}
        start=[]
        for e in range(max(factors.values())):
            for p,k in sorted(factors.items()):
                if e<k:start.append((p,p**e))
        later=[]
        for p in extra:
            assert isprime(p)
            later.append((p,p**factors.get(p,0)))
            factors[p]=factors.get(p,0)+1
        self.digits=later[::-1]+start
        self.start=len(later)
        self.radices=[p for p,pow_ in self.digits]
        self.n=len(self.digits)
        self.vol=[1]*(self.n+1)
        for i in range(self.n-1,-1,-1):self.vol[i]=self.vol[i+1]*self.radices[i]
        self.nodes=[(self.n,()),(self.n,())]
        self.mass=[0,1]
        self.lookup={}

    def volume(self,node,i):
        return self.mass[node]*(self.vol[i]//self.vol[self.nodes[node][0]])

    def make(self,i,children):
        if all(x==children[0] for x in children):return children[0]
        key=(i,tuple(children))
        n=self.lookup.get(key)
        if n is None:
            n=len(self.nodes)
            self.nodes.append(key)
            self.mass.append(sum(self.volume(x,i+1) for x in children))
            self.lookup[key]=n
        return n

    def from_residues(self,R):
        def tree(i,points):
            if not points:return 0
            if i==self.n:return 1
            p,d=self.digits[i]
            by=[[] for _ in range(p)]
            for x in points:by[(x//d)%p].append(x)
            return self.make(i,[tree(i+1,part) for part in by])
        return tree(self.start,R)

    @cache
    def fixed(self,m):
        indices=tuple(i for i,(p,d) in enumerate(self.digits) if m%(p*d)==0)
        assert prod(self.radices[i] for i in indices)==m
        return indices

    def coordinates(self,m,z):
        return tuple((z//self.digits[i][1])%self.radices[i] for i in self.fixed(m))

    def residue(self,m,vals):
        pp={};pr={}
        for i,v in zip(self.fixed(m),vals):
            p,d=self.digits[i]
            pp[p]=max(pp.get(p,0),p*d)
            pr[p]=pr.get(p,0)+v*d
        return sum(pr[p]*(m//q)*pow(m//q,-1,q) for p,q in pp.items())%m

    def sample(self,node,rng):
        vals=[]
        for i,p in enumerate(self.radices):
            j,ch=self.nodes[node]
            if i<j:vals.append(rng.randrange(p));continue
            pos=rng.randrange(self.mass[node])
            for v,c in enumerate(ch):
                size=self.volume(c,i+1)
                if pos<size:
                    vals.append(v);node=c;break
                pos-=size
        return vals

    def cut(self,root,m,vals):
        fixed=self.fixed(m)
        @cache
        def remove(node,j):
            if not node or j==len(fixed):return 0
            i,ch=self.nodes[node]
            v=fixed[j]
            if v<=i:
                rows=list(ch) if v==i else [node]*self.radices[v]
                rows[vals[j]]=remove(rows[vals[j]],j+1)
                return self.make(v,rows)
            return self.make(i,[remove(c,j) for c in ch])
        ans=remove(root,0)
        remove.cache_clear()
        return ans

    def projected_mass(self,root,m,vals):
        fixed=self.fixed(m)
        @cache
        def rec(node,j):
            if not node:return 0
            if j==len(fixed):return self.mass[node]
            i,ch=self.nodes[node]
            while j<len(fixed) and fixed[j]<i:j+=1
            if j==len(fixed):return self.mass[node]
            def child(c,k):
                a=self.nodes[c][0]
                den=1
                while k<len(fixed) and fixed[k]<a:
                    den*=self.radices[fixed[k]];k+=1
                return (self.vol[i+1]//self.vol[a]//den)*rec(c,k)
            if i==fixed[j]:return child(ch[vals[j]],j+1)
            return sum(child(c,j) for c in ch)
        i=self.nodes[root][0]
        first=prod(self.radices[v] for v in fixed if v<i)
        ans=rec(root,0)*(self.vol[0]//self.vol[i]//first)
        rec.cache_clear()
        return ans

    def compact(self,root):
        nodes=self.nodes
        self.nodes=nodes[:2];self.mass=[0,1];self.lookup={}
        @cache
        def copy(n):
            if n<2:return n
            i,ch=nodes[n]
            return self.make(i,[copy(c) for c in ch])
        r=copy(root)
        copy.cache_clear()
        return r


def controls():
    rng=Random(6543)
    L=60;D=Digits(L,[2,3,7])
    N=D.vol[0];base={x for x in range(L) if rng.randrange(3)==0}
    root=D.from_residues(base);truth={x for x in range(N) if x%L in base}
    for j in range(220):
        m=rng.choice(divisors(N)[1:]);r=rng.randrange(m);vals=D.coordinates(m,r)
        assert D.residue(m,vals)==r
        hits={x for x in truth if x%m==r}
        assert D.projected_mass(root,m,vals)==len(hits)
        if j%3==0:
            root=D.cut(root,m,vals);truth-=hits
            assert D.volume(root,0)==len(truth)
        if j%11==0:root=D.compact(root)
        if truth:
            vs=D.sample(root,rng)
            assert D.residue(N,vs) in truth
    print('220 exact digit checks passed')


def search(path,ban,extra,samples,rng_seed,maxm,max_nodes):
    rows=[tuple(map(int,s.split())) for s in path.read_text().splitlines()]
    L,mode,missing=rows[0];L*=2 if mode==2 else 1
    assert mode in (1,2)
    initial=dict(rows[1:])
    hits=bytearray(L)
    for m,a in initial.items():
        assert m not in ban and isprime(2*m+1) and L%m==0
        hits[a::m]=b'1'*(1+(L-1-a)//m)
    R=[x for x in range(L) if not hits[x]]
    assert len(R)==missing
    D=Digits(L,extra);root=D.from_residues(R);mult=D.vol[0]//L
    rng=Random(rng_seed);added=[];used=set(initial);stages=[]
    for p in extra:
        L*=p;mult//=p
        ms=[m for m in divisors(L) if 2<=m<=maxm and m not in used and m not in ban and isprime(2*m+1)]
        before=D.volume(root,0)//mult
        for m in ms:
            if not root:break
            fixed=D.fixed(m)
            vs={tuple(row[i] for i in fixed) for row in (D.sample(root,rng) for _ in range(samples))}
            best=max(vs,key=lambda z:D.projected_mass(root,m,z))
            prev=D.volume(root,0)
            nr=D.cut(root,m,best);gain=prev-D.volume(nr,0)
            assert gain==D.projected_mass(root,m,best) and gain>0
            root=nr;used.add(m);added.append((m,D.residue(m,best)))
            if len(D.nodes)>max_nodes:
                root=D.compact(root)
                if len(D.nodes)>max_nodes:
                    print('node limit',len(D.nodes),'period',L,'remaining',D.volume(root,0)//mult,flush=True)
                    return
        root=D.compact(root)
        left=D.volume(root,0)//mult
        stages.append(dict(factor=p,period=L,left=left,nodes=len(D.nodes)))
        print('p',p,'L',L,'before',before,'left',left,'nodes',len(D.nodes),'used',len(used),flush=True)
        if not root:break
    dest=path.with_name(path.stem+'-digits-'+'-'.join(map(str,extra))+'-'+str(rng_seed)+'.json')
    dest.write_text(json.dumps(dict(seed=path.name,stages=stages,added=added,ban=sorted(ban),complete=not root)))


if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('seed',type=Path,nargs='?');ap.add_argument('factors',type=int,nargs='*')
    ap.add_argument('--ban',type=int,nargs='*',default=[]);ap.add_argument('--rng',type=int,default=8143)
    ap.add_argument('--samples',type=int,default=12);ap.add_argument('--max-m',type=int,default=10**10)
    ap.add_argument('--max-nodes',type=int,default=60000)
    a=ap.parse_args()
    if a.seed:search(a.seed,set(a.ban),a.factors,a.samples,a.rng,a.max_m,a.max_nodes)
    else:controls()
