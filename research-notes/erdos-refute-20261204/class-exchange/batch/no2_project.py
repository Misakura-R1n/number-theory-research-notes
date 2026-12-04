"""Finite projection SAT certificates for a lower bound on the size of no-2 half covers."""
import argparse,json,sys,os
from math import gcd,lcm
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from all_small_repairs import factors,primerange,isprime
from probe import HERE
from thin import Solver,IDPool,CardEnc,EncType
def possible(n,allow2=False):
    primes=list(primerange(2,n+1));rows=[]
    def rec(start,d,room):
        if d>=(2 if allow2 else 3) and isprime(2*d+1):rows.append(d)
        for j in range(start,len(primes)):
            q=primes[j]
            if q-1>room:break
            rec(j,d*q,room+1-q)
    rec(0,1,n-1)
    while True:
        keep=[m for m in rows if all(sum(h%(p**e)==0 for h in rows)>=p for p,e in factors(m))]
        if len(keep)==len(rows):return sorted(keep)
        rows=keep

def encode(n,B,scale):
    mods=possible(n);vs=IDPool();cnf=[];active={m:vs.id(('active',m)) for m in mods}
    location={};L=1;gs={}
    for m in mods:
        g=gcd(m,B);gs[m]=g;h=gcd(L,g)
        opts=[]
        for r in range(h):
            v=vs.id(('r',m,r));location[m,r]=v
            opts.append(v);cnf.append([-v,active[m]])
        cnf.append([-active[m],*opts])
        if len(opts)>1:cnf.extend(CardEnc.atmost(opts,1,vpool=vs,encoding=EncType.seqcounter).clauses)
        L=lcm(L,g)
    if len(mods)>n:cnf.extend(CardEnc.atmost(list(active.values()),n,vpool=vs,encoding=EncType.seqcounter).clauses)
    powers=sorted({(p,p**i) for m in mods for p,e in factors(m) for i in range(1,e+1)})
    for p,pe in powers:
        ys=[active[m] for m in mods if m%pe==0]
        marker=vs.id(('high',pe))
        for v in ys:cnf.append([-v,marker])
        ca=CardEnc.atleast(ys,p,vpool=vs,encoding=EncType.seqcounter)
        cnf.extend([[-marker,*c] for c in ca.clauses])
    for x in range(B):
        whole=[];items=[]
        for m in mods:
            g=gs[m];v=location.get((m,x%g))
            if v is None:continue
            weight=(scale*g+m-1)//m
            if weight>=scale:whole.append(v)
            else:items.append((weight,v))
        items.sort(reverse=True)
        sums=[0]*(len(items)+1)
        for i in range(len(items)-1,-1,-1):sums[i]=sums[i+1]+items[i][0]
        @lru_cache(None)
        def node(i,t):
            if t<=0:return True
            if sums[i]<t:return False
            w,var=items[i]
            a=node(i+1,t-w);b=node(i+1,t)
            if a==b:return a
            v=vs.id()
            # v implies b without selecting the item, or a when selecting it.
            if a is not True:cnf.append(([-v,-var] if a is False else [-v,-var,a]))
            if b is not True:cnf.append(([-v,var] if b is False else [-v,var,b]))
            return v
        end=node(0,scale)
        if end is not True:cnf.append(whole+([] if end is False else [end]))
    return cnf,vs.top,mods

def run(n,B,scale,budget,proof):
    cnf,v,mods=encode(n,B,scale)
    print('built',n,B,scale,v,len(cnf),flush=True)
    tag=HERE/f'no2-{n}-{B}-{scale}'
    with Solver(name='cadical195',bootstrap_with=cnf,with_proof=proof) as sat:
        sat.conf_budget(budget);ans=sat.solve_limited()
        rec=dict(size=n,B=B,scale=scale,variables=v,clauses=len(cnf),result=ans,pool=mods,stats=sat.accum_stats())
        if proof and ans is False:
            raw=sat.get_proof()
            tag.with_suffix('.cnf').write_text(f'p cnf {v} {len(cnf)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cnf),encoding='ascii')
            tag.with_suffix('.drat').write_text('\n'.join(raw)+'\n',encoding='ascii')
        tag.with_suffix('.json').write_text(json.dumps(rec,indent=2),encoding='ascii')
        print(n,B,scale,ans,rec['stats'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',type=int);p.add_argument('B',type=int);p.add_argument('--scale',type=int,default=30)
    p.add_argument('--budget',type=int,default=100000);p.add_argument('--proof',action='store_true')
    a=p.parse_args();run(a.n,a.B,a.scale,a.budget,a.proof)
