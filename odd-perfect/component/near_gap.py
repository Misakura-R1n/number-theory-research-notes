"""Search the positive-side Euler gap after a sequence of bounded negative gaps."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from math import prod
from pathlib import Path
from sympy import isprime, primerange


def search(max_gap, max_bits, max_primes):
    counts = Counter()
    candidates = []

    def visit(S, R, F):
        counts[len(S)] += 1
        d = F - R
        if len(S) >= 7:
            upper = (len(S) + 1 + S[0] - 2) // 2
            for delta in range(1, upper + 1, 2):
                q, rem = divmod(F - delta, d)
                if rem or q <= S[-1] or not isprime(q):
                    continue
                P = S + [q]
                rad = R * q
                powers = []
                for p in P:
                    t = p
                    while t < 2 * rad:
                        t *= p
                    powers.append(t)
                h = prod(Fraction(p * (t - 1), (p - 1) * t) for p, t in zip(P, powers))
                lower = [h * Fraction(t - p, t - 1) for p, t in zip(P, powers)]
                candidates.append(dict(support=P, radical=rad, delta=delta,
                                       obstruction=next((p for p, h1 in zip(P, lower)
                                                         if h1 >= 2), None)))
        if len(S) + 1 >= max_primes:
            return
        p_low = max(S[-1] + 1 if S else 3, F // d + 1)
        p_high = min((F + max_gap) // d, (2**max_bits - 1) // R)
        left = max_primes - len(S)
        p_high = min(p_high, (left*F - 1) // d)
        if p_low > p_high:
            return
        for p in primerange(p_low, p_high + 1):
            p = int(p)
            if R * p**left <= F * (p - 1)**left:
                break
            visit(S + [p], R * p, F * (p - 1))

    visit([], 1, 2)
    return dict(max_gap=max_gap, max_prefix_bits=max_bits, max_primes=max_primes,
                prefix_counts=dict(counts), candidates=candidates)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("gap", type=int)
    ap.add_argument("bits", type=int)
    ap.add_argument("k", type=int)
    args = ap.parse_args()
    result = search(args.gap, args.bits, args.k)
    path = Path(__file__).with_name(f"near-{args.gap}-{args.bits}-{args.k}.json")
    path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
    print(result["prefix_counts"],len(result["candidates"]),
          [s for s in result["candidates"] if s["obstruction"] is None])
