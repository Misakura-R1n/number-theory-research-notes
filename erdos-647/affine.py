import argparse
import collections
import functools
import json
import math
from pathlib import Path
import time

from sympy import factorint, isprime, primerange

BASE = 151200
J = 64


@functools.cache
def tau(a):
    return math.prod(int(e) + 1 for e in factorint(a).values())


def profiles(a, b, length):
    for j in range(1, length + 1):
        g = math.gcd(a - j, b)
        yield j, g, (j + 2) // tau(g)


def score(a, b):
    # Estimate only for selecting residue classes. All finalists are factored.
    value = 0.0
    for j, g, cap in profiles(a, b, J):
        if cap == 0 or cap == 1:
            return -1e10
        budget = cap.bit_length() - 1
        costs = (50, 3.2, 1.42, 0.62, 0.23, 0.067, 0.015)
        cost = costs[min(budget, len(costs) - 1)]
        value -= cost / (1.0 + j / 65.0)
    return value


def construct(top, width, keep):
    classes = [0]
    b = BASE
    for p in primerange(11, top + 1):
        b1 = b * p
        trials = sorted(((score(x, b1), x) for a in classes for k in range(p)
                         for x in [a + b * k]), reverse=True)
        classes = [x for s, x in trials[:width] if s > -1e9]
        b = b1
    nonzero = [x for x in classes if x]
    return b, nonzero[:keep]


def sieve(base, modulus, first_t, span, hard_js, primes):
    survivors = bytearray([1]) * span
    for j in hard_js:
        g = math.gcd(base - j, modulus)
        u, v = (base - j) // g, modulus // g
        # Since gcd(u,v)=1 each sifted prime gives at most one forbidden class.
        for p in primes:
            if v % p:
                start = (-u * pow(v, -1, p) - first_t) % p
                survivors[start::p] = bytes((span + p - 1 - start) // p)
    return survivors


def assess(n, length):
    trace = []
    for j in range(1, length + 1):
        factors = {int(p):int(e) for p, e in factorint(n - j).items()}
        value = math.prod(e + 1 for e in factors.values())
        trace.append((j, value, factors))
        if value > j + 2:
            break
    return trace


def run(args):
    b, aa = construct(args.top, args.width, args.classes)
    seeds = list(primerange(2, args.sieve_limit))
    records = Path(__file__).resolve().parent
    out = records / args.output
    best = 0
    for index, a in enumerate(aa):
        t0 = max(0, (10 ** 22 - a) // b + 1) + args.skip
        forms = [(j, g) for j, g, cap in profiles(a, b, args.prefix) if cap <= 3]
        if any(cap < 2 for _, _, cap in profiles(a, b, args.prefix)):
            continue
        exact = 0
        distribution = collections.Counter()
        started = time.monotonic()
        local_best = 0
        for block_start in range(t0, t0 + args.span, args.block):
            block = min(args.block, t0 + args.span - block_start)
            ok = sieve(a, b, block_start, block, [j for j, g in forms], seeds)
            pos = ok.find(1)
            while pos != -1:
                n = a + b * (block_start + pos)
                if all(isprime((n - j) // g) for j, g in forms):
                    exact += 1
                    trace = assess(n, args.limit)
                    prefix = len(trace) - (trace[-1][1] > trace[-1][0] + 2)
                    distribution[prefix] += 1
                    if prefix > local_best:
                        local_best = prefix
                    if prefix > best or prefix >= args.record:
                        best = max(best, prefix)
                        entry = dict(n=str(n), a=str(a), b=str(b), t=block_start + pos,
                                     prefix=prefix, trace=trace)
                        with out.open("a", encoding="utf-8") as f:
                            f.write(json.dumps(entry) + "\n")
                        print("record", n, prefix, flush=True)
                pos = ok.find(1, pos + 1)
        print(json.dumps(dict(index=index, a=str(a), b=str(b), first=t0,
              span=args.span, forms=forms, survivors=exact,
              hits=dict(distribution), best=local_best,
              seconds=round(time.monotonic()-started, 1))), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for name, default in [("top", 37), ("width", 30), ("classes", 8), ("span", 3000000),
                          ("skip", 0), ("block", 3000000), ("sieve-limit", 3500),
                          ("prefix", 6), ("limit", 100), ("record", 11)]:
        parser.add_argument("--" + name, type=int, default=default)
    parser.add_argument("--output", default="affine-records.jsonl")
    run(parser.parse_args())
