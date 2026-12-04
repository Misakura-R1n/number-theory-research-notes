"""Pull a complete covering back to an arithmetic progression and reassign its labels."""
from argparse import ArgumentParser
from collections import defaultdict
from functools import cache
from math import gcd, lcm
from pathlib import Path
from sympy import divisors, isprime
from portfolio273 import CardEnc, EncType, IDPool, Solver, read_rows


@cache
def labels(m):
    return tuple(t for t in divisors(m) if t>=2 and isprime(2*t+1))


def contract(rows,k,b):
    result=set()
    for m,a in rows:
        g=gcd(m,k)
        if (a-b)%g:
            continue
        t=m//g
        z=((a-b)//g*pow(k//g,-1,t))%t
        result.add((t,z))
    return result


def assign(projected,ban):
    choices=[]
    for m,r in projected:
        options=[(d,r%d) for d in labels(m) if d not in ban]
        if not options:
            return None
        choices.append(options)
    ids=IDPool();by=defaultdict(set)
    with Solver(name='cadical195') as sat:
        for opts in choices:
            clause=[]
            for d,r in opts:
                v=ids.id((d,r));clause.append(v);by[d].add(v)
            sat.add_clause(clause)
        for vs in by.values():
            if len(vs)>1:sat.append_formula(CardEnc.atmost(list(vs),1,vpool=ids,encoding=EncType.seqcounter).clauses)
        if not sat.solve():return None
        model=set(sat.get_model())
        found=sorted(ids.obj(v) for vs in by.values() for v in vs if v in model)
        assert len(found)==len(dict(found))
        assert all(any(d in dict(found) and dict(found)[d]==z for d,z in opts) for opts in choices)
        return found


def search(file,folder,primes,limit,ban):
    rows=read_rows(file)
    period=lcm(*dict(rows))
    tested=0;best=None;how=None
    for k in divisors(period):
        if k>limit or k<=1 or not any(k%p==0 for p in primes):continue
        for a in range(k):
            tested+=1
            result=assign(contract(rows,k,a),ban)
            if result is None:continue
            rank=(len(result),sum(m for m,_ in result))
            if best is None or rank<best:
                best=rank;how=(k,a)
                folder.write_text(''.join(f'{m} {r}\n' for m,r in result))
                print('construction',k,a,len(result),flush=True)
    print('tested',tested,'best',best,'at',how,flush=True)


if __name__=='__main__':
    p=ArgumentParser();p.add_argument('file',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--limit',type=int,default=120);p.add_argument('--ban',type=int,nargs='*',default=[])
    p.add_argument('--other',type=Path)
    a=p.parse_args();ban=set(a.ban)
    if a.other:ban.update(dict(read_rows(a.other)))
    search(a.file,a.output,[2,3,5,7,11,13,17,19,23,29],a.limit,ban)
