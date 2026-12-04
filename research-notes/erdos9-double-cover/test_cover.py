"""Exact finite CRT-obstruction search on pairs of powers of 2."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import json
import os
import sys
import time

import sympy

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


def check(period, budget, engine, out):
    start = time.monotonic()
    factors = sympy.factorint(2**period - 1)
    assert all(sympy.isprime(p) for p in factors)
    primes = sorted(factors)
    base = list(combinations_with_replacement(range(period), 2))
    by_pair = [[] for _ in base]
    formula = CNF()
    names = IDPool()
    assignment = {}
    diagonal_capacity = 0
    for p in primes:
        powers = [pow(2, i, p) for i in range(period)]
        residues = {(powers[i] + powers[j]) % p for i, j in base}
        mapping = {v: names.id((p, v)) for v in sorted(residues)}
        for index, (i, j) in enumerate(base):
            by_pair[index].append(mapping[(powers[i] + powers[j]) % p])
        # A prime whose CRT class is unused may be assigned arbitrarily.
        # A constraint enforcing at most one represented class suffices.
        formula.extend(CardEnc.atmost(list(mapping.values()), bound=1, vpool=names,
                                     encoding=EncType.seqcounter).clauses)
        assignment[p] = mapping
        diagonal_capacity += period // len(set(powers))
    formula.extend(by_pair)
    # Simultaneous increment of both exponents multiplies all CRT choices by 2.
    # The two nonzero residues of 3 are in one orbit.
    if 3 in assignment and 2 in assignment[3]:
        formula.append([-assignment[3][2]])
    with Solver(name=engine, bootstrap_with=formula) as sem:
        sem.conf_budget(budget)
        result = sem.solve_limited()
        stat = sem.accum_stats()
        witness = None
        if result:
            positive = set(x for x in sem.get_model() if x > 0)
            witness = {p:v for p, mp in assignment.items() for v, x in mp.items() if x in positive}
            assert all(any((pow(2,i,p)+pow(2,j,p)) % p == v for p,v in witness.items())
                       for i,j in base)
    report = dict(period=period, primes=primes, pairs=len(base), diagonal_capacity=diagonal_capacity,
                  variables=formula.nv, clauses=len(formula.clauses), result=result, engine=engine,
                  budget=budget, stat=stat, witness=witness, seconds=round(time.monotonic()-start,3))
    print(json.dumps(report),flush=True)
    if out:
        with Path(out).open("a",encoding="utf8") as file:
            print(json.dumps(report),file=file)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("period",type=int,nargs="+")
    parser.add_argument("--budget",type=int,default=20000)
    parser.add_argument("--engine",default="g4")
    parser.add_argument("--out")
    args=parser.parse_args()
    for period in args.period:
        check(period,args.budget,args.engine,args.out)
