"""Search for thin residuals on 4t+2 with at most k new half-moduli."""
import argparse,json,os,sys
from fractions import Fraction
from math import gcd,lcm
from pathlib import Path
from itertools import product
from sympy import divisors,isprime
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def search(L,k,holes,banned,old,limit_overlap,conflicts,hole_mod=0,exact_holes=None):
    if hole_mod:
        assert L%hole_mod==0
        holes=L//hole_mod
    by={}
    for d in divisors(L):
        for m in {d,2*d}:
            if m>2 and m not in banned and m//gcd(2,m)==d and isprime(2*m+1):
                by[m]=d
    ranked=sorted(by, key=lambda h:by[h])
    def top(ms,k,t):
        val=count=over=0
        for m in ms:
            if count>=k:break
            if m in old and over==t:continue
            val+=L//by[m];count+=1;over+=m in old
        return val
    if top(ranked,k,limit_overlap)<L-holes:return None,'density'
    by={m:d for m,d in by.items() if (m not in old or limit_overlap>0) and
        top((s for s in ranked if s!=m),k-1,limit_overlap-int(m in old))+L//d>=L-holes}
    pool=IDPool()
    var={(m,a):pool.id((m,a)) for m,d in by.items() for a in range(d)}
    active={m:pool.id(('use',m)) for m in by}
    fixed=[]
    for m in sorted(by,key=lambda m:by[m]):
        if exact_holes is None and (not hole_mod or gcd(by[m],hole_mod)==1) and all(gcd(by[m],by[t])==1 for t in fixed):fixed.append(m)
    def atmost(sat,vs,c):
        if c<len(vs):sat.append_formula(CardEnc.atmost(vs,c,vpool=pool,encoding=EncType.seqcounter).clauses)
    with Solver(name='cadical195') as sat:
        for m,d in by.items():
            vs=[var[m,j] for j in range(d)]
            for v in vs:sat.add_clause([-v,active[m]])
            atmost(sat,vs,1)
            if m in fixed:
                for v in vs[1:]:sat.add_clause([-v])
            if exact_holes:
                for x in exact_holes:sat.add_clause([-var[m,x%d]])
        atmost(sat,list(active.values()),k)
        atmost(sat,[v for m,v in active.items() if m in old],limit_overlap)
        if exact_holes is not None:
            for x in range(L):
                if x not in exact_holes:sat.add_clause([var[m,x%d] for m,d in by.items()])
        elif hole_mod:
            for x in range(L):
                if x%hole_mod:sat.add_clause([var[m,x%d] for m,d in by.items()])
        else:
            allowed=[pool.id(('hole',x)) for x in range(L)]
            atmost(sat,allowed,holes)
            for x in range(L):sat.add_clause([var[m,x%d] for m,d in by.items()]+[allowed[x]])
        sat.conf_budget(conflicts)
        res=sat.solve_limited()
        if not res:return None,'UNSAT' if res is False else 'undecided'
        model=set(sat.get_model());choices=sorted((m,r) for (m,r),v in var.items() if v in model)
        per=lcm(*(by[m] for m,r in choices))
        bad=[x for x in range(per) if all(x%by[m]!=r for m,r in choices)]
        assert len(bad)*(L//per)<=holes and len(choices)<=k
        assert len(set(m for m,_ in choices)&old)<=limit_overlap
        half=[(2,0)]+[(m,(2*r+1)%m) for m,r in choices]
        realP=lcm(*(m for m,a in half))
        leftover=[x for x in range(realP) if all(x%m!=a for m,a in half)]
        assert len(leftover)==len(bad) and realP==2*per
        return dict(input=L,index_period=per,index_holes=bad,classes=half,half_period=realP,
                    half_holes=leftover,overlap=sorted(set(dict(half))&old)), 'SAT'

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('period',type=int,nargs='+');a.add_argument('--k',type=int,default=10)
    a.add_argument('--holes',type=int,default=2);a.add_argument('--ban',nargs='*',type=int,default=[3]);a.add_argument('--max-overlap',type=int,default=10);a.add_argument('--conflicts',type=int,default=5000)
    a.add_argument('--output',type=Path);o=a.parse_args()
    old={int(s.split()[0]) for s in Path('witness-half-no2.txt').read_text().splitlines()};found=[]
    for L in o.period:
        r,msg=search(L,o.k,o.holes,set(o.ban),old,o.max_overlap,o.conflicts)
        if r:found.append(r)
        print(L,msg,r,flush=True)
    if o.output:o.output.write_text(json.dumps(found,indent=2))
