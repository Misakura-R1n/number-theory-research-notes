"""Direct SAT on an optional residual progression of one parity."""
from math import gcd,lcm
import argparse,json,os,sys
from pathlib import Path
from collections import defaultdict
from sympy import divisors,isprime,factorint
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def search(T,base,banned,conflicts):
    # base 2 means that m=2 already covers the even numbers in this parity;
    # remaining classes must cover the integers 1+2t. Base 1 covers all t.
    available=defaultdict(list)
    for d in divisors(T):
        for m in sorted({d,base*d}):
            if m<=1 or m==base or m in banned or not isprime(2*m+1):continue
            if m//gcd(m,base)==d:available[d].append(m)
    reduced=True
    while reduced and available:
        reduced=False
        period=lcm(*available)
        for q,v in factorint(period).items():
            high=[d for d in available if d%(q**v)==0]
            if sum(len(available[d]) for d in high)<q:
                for d in high:del available[d]
                reduced=True
                break
    L=lcm(*available);mass=sum(len(ms)/d for d,ms in available.items())
    result=dict(input=T,period=L,banned=sorted(banned),base=base,mass=mass)
    if mass<1-1e-10:
        return result|dict(status='insufficient density')
    fixed=[]
    for d in sorted(available):
        if all(gcd(d,f)==1 for f in fixed):fixed.append(d)
    rows=[x for x in range(L) if all(x%d for d in fixed)]
    pool=IDPool(); var={}
    with Solver(name='cadical195') as sat:
        for d,ms in available.items():
            cap=len(ms)-(d in fixed)
            if cap==0: continue
            for r in {x%d for x in rows}: var[d,r]=pool.id((d,r))
            vs=[v for (e,r),v in var.items() if e==d]
            if cap<len(vs):
                sat.append_formula(CardEnc.atmost(vs,cap,vpool=pool,encoding=EncType.seqcounter).clauses)
        for x in rows:
            sat.add_clause([var[d,x%d] for d in available if (d,x%d) in var])
        sat.conf_budget(conflicts)
        ok=sat.solve_limited()
        result['status']='SAT' if ok else ('UNSAT' if ok is False else 'undecided')
        if ok:
            model=set(sat.get_model())
            pairs=[]
            for d,ms in available.items():
                residues=([0] if d in fixed else [])+[r for (e,r),v in var.items() if e==d and v in model]
                pairs.extend((m,(base*r+(1 if base==2 else 0))%m) for m,r in zip(ms,residues))
            if base==2:pairs.append((2,0))
            per=lcm(*(m for m,a in pairs))
            for m,a in sorted(pairs):
                pairs.remove((m,a))
                if not all(any(x%k==b for k,b in pairs) for x in range(a,per,m)):pairs.append((m,a))
            assert all(any(x%m==a for m,a in pairs) for x in range(per))
            result['cover']=sorted(pairs)
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('T',type=int,nargs='+');ap.add_argument('--base',default=2,type=int)
    ap.add_argument('--ban',type=int,nargs='*',default=[3]);ap.add_argument('--conflicts',type=int,default=20000)
    a=ap.parse_args()
    for t in a.T:
        print(json.dumps(search(t,a.base,set(a.ban),a.conflicts)),flush=True)
