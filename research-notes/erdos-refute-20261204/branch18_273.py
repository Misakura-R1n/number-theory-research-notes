"""Complete the remaining t=15 (mod 18), reserving small moduli for the other parity."""
import argparse, json, os, sys
from math import gcd, lcm
from pathlib import Path
from sympy import divisors, isprime

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

CORE=[(2,0),(3,1),(6,5),(9,0),(18,3)]


def solve(L, reserve, conf, stop, old):
    banned=set(dict(CORE))|set(reserve)
    ds={d: [d*g for g in divisors(18) if gcd(d*g,18)==g and d*g not in banned
            and d*g>1 and isprime(2*d*g+1)] for d in divisors(L)}
    ds={d:sorted(v,key=lambda m:(m in old,-m)) for d,v in ds.items() if v}
    pool=IDPool(); vs={d:[pool.id((d,a)) for a in range(d)] for d in ds}
    with Solver(name='cadical195') as sat:
        for d,c in ds.items():
            if len(c)<d:
                sat.append_formula(CardEnc.atmost(vs[d],len(c),vpool=pool,encoding=EncType.seqcounter).clauses)
        fix=[]
        for d in ds:
            if stop is None and all(gcd(x,d)==1 for x in fix):fix.append(d);sat.add_clause([vs[d][0]])
        for i in range(L):sat.add_clause([vs[d][i%d] for d in ds])
        if stop is not None:
            sat.append_formula(CardEnc.atmost([v for d in ds for v in vs[d]],stop,vpool=pool,encoding=EncType.seqcounter).clauses)
        sat.conf_budget(conf); ok=sat.solve_limited()
        if not ok:return ('UNSAT' if ok is False else 'undecided'), None
        mdl=set(sat.get_model()); picks=[]
        for d, ms in ds.items():
            for m,r in zip(ms,(j for j,v in enumerate(vs[d]) if v in mdl)):
                picks.append((m,(15+18*r)%m))
        for m,a in sorted(picks,key=lambda p:p[0] not in old):
            other=[s for s in picks if s!=(m,a)]
            if all(any((15+18*x)%u==v for u,v in other) for x in range(L)):
                picks=other
        full=CORE+picks
        assert len({m for m,r in full})==len(full) and all(isprime(2*m+1) and m not in reserve for m,r in full)
        assert all(any(t%m==a for m,a in full) for t in range(18*L))
        return 'SAT',full


if __name__=='__main__':
    cli=argparse.ArgumentParser(); cli.add_argument('L',nargs='+',type=int);cli.add_argument('--reserve',nargs='*',type=int,default=[])
    cli.add_argument('--budget',type=int);cli.add_argument('--conf',type=int,default=8000);cli.add_argument('--out',type=Path)
    o=cli.parse_args();old={int(s.split()[0]) for s in Path('witness-half-no2.txt').read_text().splitlines()};sols=[]
    for L in o.L:
        status,r=solve(L,o.reserve,o.conf,o.budget,old); print(L,status, sorted(r or []),flush=True)
        if r:
            sols.append(dict(base=L,system=r));
            if o.out:o.out.write_text(json.dumps(sols,indent=2))
