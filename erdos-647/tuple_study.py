import argparse
import collections
import json
import math
from pathlib import Path
import subprocess
import time

from sympy import isprime, primerange
from affine import assess, construct, profiles, sieve

HERE = Path(__file__).resolve().parent


def hard_forms(a, b, depth):
    return [(j, g) for j, g, cap in profiles(a, b, depth) if cap <= 3]


def run_sieve(a, b, first, span, path, forms):
    args = [HERE / "tuple_sieve.exe", a, b, first, span, path, *(j for j, _ in forms)]
    subprocess.run(list(map(str, args)), check=True)


def cross_check():
    b, aa = construct(19, 5, 2)
    primes = list(primerange(2, 20012))
    for a, offset in zip(aa, [0, 37]):
        forms = hard_forms(a, b, 3)
        first = (10**22 - a) // b + 1 + offset
        path = HERE / "wheel-test.txt"
        span = 1103017
        run_sieve(a, b, first, span, path, forms)
        hits = list(map(int, path.read_text().split()))
        expected = sieve(a, b, first, span, [j for j, _ in forms], primes)
        assert hits == [first+i for i, valid in enumerate(expected) if valid]
        print("cross-check", len(hits), "of", span, flush=True)


def study(opts):
    b, aa = construct(opts.top, 40, opts.classes)
    if b >= 2**64:
        raise ValueError("progression modulus too large for native sieve")
    folder = HERE / opts.tag
    folder.mkdir(exist_ok=True)
    for i, a in enumerate(aa):
        first = max(0, (10**22 - a) // b + 1) + opts.skip
        forms = hard_forms(a, b, opts.prefix)
        if any((a+b*first-j)//g <= 20012 for j,g in forms):
            raise ValueError("rough-prime sieve requires the cofactors to exceed its limit")
        raw = folder / f"rough-{i}.txt"
        begin = time.monotonic()
        run_sieve(a, b, first, opts.span, raw, forms)
        hist = collections.Counter()
        best = 0
        rough = 0
        with raw.open() as f:
            for line in f:
                rough += 1
                t = int(line)
                n = a + b*t
                if any(not isprime((n-j)//g) for j,g in forms):
                    continue
                tr = assess(n, 150)
                pref = len(tr) - int(tr[-1][1] > tr[-1][0] + 2)
                hist[pref] += 1
                if pref > best or pref >= 11:
                    best = max(best, pref)
                    data = dict(n=n, a=a, b=b, t=t, prefix=pref, trace=tr)
                    with (folder / "records.jsonl").open("a") as fp:
                        fp.write(json.dumps(data)+"\n")
        row = dict(class_index=i, a=a, b=b, first=first, span=opts.span, forms=forms,
                   rough=rough, prime_tuples=sum(hist.values()), prefixes=hist,
                   best=best, seconds=round(time.monotonic()-begin,2))
        with (folder / "families.jsonl").open("a") as f:
            f.write(json.dumps(row)+"\n")
        print(json.dumps(row), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    for name, default in [("top",37),("classes",4),("span",500000000),("skip",12000000),("prefix",10)]:
        parser.add_argument("--"+name, type=int, default=default)
    parser.add_argument("--tag", default="native37")
    opts = parser.parse_args()
    if opts.check:
        cross_check()
    else:
        study(opts)
