"""Transfer full covers by independently embedding CRT digit alphabets."""
from argparse import ArgumentParser
from collections import defaultdict
from functools import cache
from math import gcd, lcm
from pathlib import Path
from random import Random
import json

from sympy import divisors, factorint, isprime, primerange
from portfolio273 import read_rows, CardEnc, EncType, IDPool, Solver


@cache
def choices(m):
    return tuple(d for d in divisors(m) if d >= 2 and isprime(2*d+1))


def describe(rows):
    digits = []
    for m, a in rows:
        row = []
        for p, e in factorint(m).items():
            for i in range(e):
                row.append((p, i, a//(p**i)%p))
        digits.append(row)
    return digits, factorint(lcm(*(m for m, _ in rows)))


def maps(powers, rng):
    result = {}
    changed = False
    # A common destination prime for two independent source primes is permitted.
    pmodify = rng.uniform(.12,.85)
    cmodify = rng.uniform(.02,.40)
    for p, e in powers.items():
        q = rng.choice(list(primerange(2,p+1))) if rng.random()<pmodify else p
        j = 0
        for i in range(e):
            if rng.random()<cmodify:
                digit = rng.randrange(p)
                result[p,i] = (0,0,{digit:0})
                changed = True
            else:
                sample = rng.sample(range(p),q)
                result[p,i] = (q,j,dict(zip(sample,range(q))))
                j += 1
                changed = changed or q != p
    return result, changed


def project(digits, mapping):
    result = set()
    for row in digits:
        positions = {}
        for p, i, val in row:
            q, j, inj = mapping[p,i]
            if val not in inj:
                break
            if q:
                bit = inj[val]
                if positions.setdefault((q,j),bit) != bit:
                    break
        else:
            if not positions:
                return None
            axes = defaultdict(lambda:[1,0])
            for (q,j),val in positions.items():
                axes[q][0] = max(axes[q][0],q**(j+1))
                axes[q][1] += val*q**j
            m = 1
            a = 0
            for h,b in axes.values():
                a += m*((b-a)*pow(m,-1,h)%h)
                m *= h
            result.add((m,a))
    return result


def assign(rows,ban,soft,budget):
    ids = IDPool(); by = defaultdict(set); clauses = []
    for m,r in sorted(rows):
        opts = [(d,r%d) for d in choices(m) if d not in ban and (budget or d not in soft)]
        if not opts:
            return None
        clause = []
        for d,a in opts:
            v=ids.id((d,a))
            clause.append(v); by[d].add(v)
        clauses.append(clause)
    with Solver(name='cadical195',bootstrap_with=clauses) as sat:
        for vs in by.values():
            if len(vs)>1:
                sat.append_formula(CardEnc.atmost(list(vs),1,vpool=ids,encoding=EncType.seqcounter).clauses)
        used = []
        for m in set(by)&soft:
            u=ids.id(('used',m)); used.append(u)
            for v in by[m]:sat.add_clause([-v,u])
        if used and len(used)>budget:
            sat.append_formula(CardEnc.atmost(used,budget,vpool=ids,encoding=EncType.seqcounter).clauses)
        if not sat.solve():return None
        sol=set(sat.get_model())
        selected=sorted(ids.obj(v) for vs in by.values() for v in vs if v in sol)
        assert len(selected)==len(dict(selected)) and len(soft&dict(selected).keys())<=budget
        assert all(any(m%d==0 and r%d==a for d,a in selected) for m,r in rows)
        return selected


def run(args):
    rng=Random(args.seed)
    files=[Path(p) for p in args.inputs]
    data=[describe(read_rows(p)) for p in files]
    ban=set(args.ban)
    soft=set(dict(read_rows(args.other))) if args.other else set()
    counters=defaultdict(int);best=None;seen=set()
    for n in range(args.trials):
        ix=rng.randrange(len(files)); digits, powers=data[ix]; mapping,changed=maps(powers,rng)
        if not changed:continue
        counters['maps']+=1
        rows=project(digits,mapping)
        if rows is None:continue
        counters['nonconstant']+=1
        unavailable=ban if args.budget else ban|soft
        if any(not(set(choices(m))-unavailable) for m,r in rows):continue
        counters['rowwise']+=1
        key=frozenset(rows)
        if key in seen:continue
        if len(seen)<20000:seen.add(key)
        counters['submitted']+=1
        answer=assign(rows,ban,soft,args.budget)
        if answer is None:continue
        counters['certificates']+=1
        rank=(len(set(dict(answer))&soft),len(answer),sum(m for m,r in answer))
        if best is None or rank<best:
            best=rank
            args.out.with_suffix('.txt').write_text(''.join(f'{m} {r}\n' for m,r in answer))
            print('cover',n,str(files[ix]),best,flush=True)
    report=dict(inputs=args.inputs,ban=args.ban,other=str(args.other),budget=args.budget,
                trials=args.trials,seed=args.seed,counters=dict(counters),best=best)
    args.out.with_suffix('.json').write_text(json.dumps(report,indent=2))
    print(report,flush=True)


if __name__=='__main__':
    a=ArgumentParser();a.add_argument('out',type=Path);a.add_argument('inputs',nargs='+')
    a.add_argument('--ban',type=int,nargs='*',default=[]);a.add_argument('--other',type=Path)
    a.add_argument('--budget',type=int,default=0);a.add_argument('--trials',type=int,default=50000)
    a.add_argument('--seed',type=int,default=273462)
    run(a.parse_args())
