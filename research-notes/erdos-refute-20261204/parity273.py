"""Search a parity cover directly by residue classes, without a substitution tree."""
import argparse, json, os, sys
from pathlib import Path
from math import gcd
from sympy import divisors, isprime
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def covers(L, budget, conflicts=100000):
    ds=[m for m in divisors(L) if m>1 and isprime(2*m+1)]
    pool=IDPool()
    var={(m,a):pool.id((m,a)) for m in ds for a in range(m)}
    active={m:pool.id(('active',m)) for m in ds}
    weights={m:L//m for m in ds}
    norms=[]
    for m in ds:
        if all(gcd(m,v)==1 for v in norms):
            norms.append(m)
    with Solver(name='cadical195') as sat:
        for m in ds:
            vs=[var[m,a] for a in range(m)]
            for v in vs: sat.add_clause([-v,active[m]])
            sat.append_formula(CardEnc.atmost(vs,1,vpool=pool,encoding=EncType.seqcounter).clauses)
            if m in norms:
                for v in vs[1:]:sat.add_clause([-v])
        for x in range(L):
            sat.add_clause([var[m,x%m] for m in ds])
        best = None
        unknown=0
        pending = [frozenset(ds)]
        visited = set()
        while pending and len(visited)<budget:
            enabled=pending.pop()
            if enabled in visited or sum(weights[m] for m in enabled)<L: continue
            visited.add(enabled)
            sat.conf_budget(conflicts)
            ans=sat.solve_limited(assumptions=[-active[m] for m in ds if m not in enabled])
            if ans is None:
                unknown+=1
            if not ans:
                continue
            model=set(sat.get_model())
            res={m:a for (m,a),v in var.items() if v in model}
            for m in sorted(tuple(res)):
                a=res.pop(m)
                if not all(any(x%k==b for k,b in res.items()) for x in range(a,L,m)):
                    res[m]=a
            assert all(any(x%m==a for m,a in res.items()) for x in range(L))
            mass=sum(weights[m] for m in res)
            if best is None or best[0]>mass: best=(mass,res)
            for m in sorted(res,reverse=True):
                pending.append(enabled-{m})
        return dict(period=L,queries=len(visited),unknown=unknown,exhausted=not pending and unknown==0,
                    units=best[0] if best else None,cover=best[1] if best else None)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('period',type=int);p.add_argument('--budget',type=int,default=1000)
    args=p.parse_args();print(json.dumps(covers(args.period,args.budget)))
