"""Replace only the private part of one congruence, with exact CRT SAT checks."""
from functools import cache
from itertools import chain
from math import gcd,lcm,prod
from pathlib import Path
import argparse,json,sys,os
from sympy import factorint,divisors,isprime
import networkx as nx
from thin import Solver,IDPool,CardEnc,EncType,HERE,ROOT

@cache
def factor(m):return tuple(factorint(m).items())
@cache
def elig(m):return tuple(int(d) for d in divisors(m) if d>1 and isprime(2*d+1))

class Universe:
    def __init__(self,rows):
        self.L=lcm(*(m for m,a in rows));self.pool=IDPool()
        self.s=Solver(name='cadical195');self.controls={}
        self.crt=[]
        for p,e in factor(self.L):
            q=p**e;co=self.L//q;self.crt.append((p,e,co*pow(co,-1,q)))
            for j in range(e):
                vs=[self.pool.id((p,j,i)) for i in range(p)]
                self.s.append_formula(CardEnc.equals(vs,1,vpool=self.pool,encoding=EncType.seqcounter).clauses)
        for i,(m,r) in enumerate(rows):
            on=self.pool.id(('cl',i));self.controls[m]=on
            self.s.add_clause([-on,*[-x for x in self.digits(m,r)]])
        assert not self.s.solve(assumptions=list(self.controls.values()))
    def digits(self,m,r):
        return [self.pool.id((p,j,r//(p**j)%p)) for p,e in factor(m) for j in range(e)]
    def model(self):
        ys=set(self.s.get_model());ret=0
        for p,e,mul in self.crt:
            x=sum(next(i for i in range(p) if self.pool.id((p,j,i)) in ys)*p**j for j in range(e))
            ret+=x*mul
        return ret%self.L
    def exact_hull(self,source,m,a,witnesses=None):
        g=gcd(m,self.L)
        assumptions=[c if d!=source else -c for d,c in self.controls.items()]+self.digits(g,a)
        if not self.s.solve(assumptions=assumptions):return None
        x=self.model();h=self.L
        if witnesses is not None:witnesses.extend([x,x+self.L])
        while h>g:
            digits=self.digits(h,x);v=self.pool.id()
            self.s.add_clause([-v,*[-i for i in digits]])
            ok=self.s.solve(assumptions=assumptions+[v])
            if ok:
                y=self.model()
                if witnesses is not None:witnesses.append(y)
            self.s.add_clause([-v])
            if not ok:break
            h=gcd(h,y-x)
        # Return all forced congruences, including primes split outside this cover's period.
        hh=lcm(h,m)
        c=gcd(h,m);k=m//c
        y=x+h*((a-x)//c*pow(h//c,-1,k)%k) if k>1 else x
        return hh,y%hh
    def close(self):self.s.delete()

def match(hulls,banned):
    graph=nx.Graph()
    for i,(g,r) in enumerate(hulls):
        options=[d for d in elig(g) if d not in banned]
        if not options:return
        graph.add_edges_from((~i,d) for d in options)
    if not hulls:return []
    found=nx.algorithms.bipartite.maximum_matching(graph,top_nodes=range(-len(hulls),0))
    if len(found)!=2*len(hulls):return
    return [(found[~i],r%found[~i]) for i,(g,r) in enumerate(hulls)]

def go(nosmall,other,tag):
    files=[HERE/nosmall,ROOT/other];classes=[dict(tuple(map(int,s.split())) for s in f.read_text().splitlines()) for f in files]
    steps=[];stats=[];initial_conflicts=classes[0].keys() & classes[1].keys()
    rules=[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,27,29,30,31,32,35,36,40,42,48,54,60,64]
    while True:
        banned=set(classes[0])|set(classes[1]);hit=None
        for side in (1,0):
            side_data=classes[side]
            U=Universe(list(side_data.items()))
            for m in sorted(set(classes[0])&set(classes[1]),reverse=True):
                a=side_data[m];base=U.exact_hull(m,m,a)
                if base is None:hit=(side,m,[],1);break
                G,R=base
                for q in rules:
                    # Cheap supersets of every possible relabeling, even before SAT solves.
                    if q>1 and not (set(elig(lcm(U.L,G*q)))-banned):continue
                    hs=[]
                    for j in range(q):
                        h=U.exact_hull(m,G*q,R+G*j) if q>1 else base
                        if h is not None:
                            if not (set(elig(h[0]))-banned):hs=None;break
                            hs.append(h)
                    if hs is None:continue
                    patch=match(hs,banned)
                    if patch is not None:hit=(side,m,patch,q);break
                if hit:break
                stats.append([side,m,G])
            U.close()
            if hit:break
        if not hit:break
        s,m,patch,q=hit
        a=classes[s].pop(m)
        assert all(d not in classes[0] and d not in classes[1] for d,r in patch)
        for d,r in patch:classes[s][d]=r
        u=Universe(list(classes[s].items()));u.close()
        steps.append(dict(side=s,m=m,a=a,q=q,patch=patch))
        print('exchange',s,m,q,patch,len(set(classes[0])&set(classes[1])),flush=True)
        (HERE/f'{tag}.json').write_text(json.dumps(dict(steps=steps,classes=[sorted(c.items()) for c in classes]),indent=2),encoding='utf8')
    out=dict(steps=steps,classes=[sorted(c.items()) for c in classes],residual=sorted(set(classes[0])&set(classes[1])),hulls=stats)
    (HERE/f'{tag}.json').write_text(json.dumps(out,indent=2),encoding='utf8')
    print('done',len(initial_conflicts),len(out['residual']),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('--other',default='checked-half-no3-5040.txt');p.add_argument('--no2',default='thin-001.txt')
    a=p.parse_args();go(a.no2,a.other,a.tag)
