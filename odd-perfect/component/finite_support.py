"""Exhaustively test odd squarefree supports of a fixed size for Zelinsky's 2R bound."""

import json
import math
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

from sympy import divisors, isprime, primerange


def enumerate_supports(k):
    counts = Counter()
    classified = []
    largest_prefix = 0
    largest_factor_input = 0

    def classify(support, R, delta):
        powers = []
        for p in support:
            t = p
            while t < 2 * R:
                t *= p
            powers.append(t)
        abundance = math.prod(Fraction(p * (t - 1), (p - 1) * t)
                              for p, t in zip(support, powers))
        witness = next((p for p, t in zip(support, powers)
                        if abundance * Fraction(t - p, t - 1) >= 2), None)
        classified.append(dict(support=support, radical=R, delta=delta,
                               powers=powers, divisor_witness=witness))

    def recur(support, R, F):
        nonlocal largest_prefix, largest_factor_input
        counts["prefixes"] += 1
        left = k - len(support)
        first = support[-1] + 1 if support else 3
        gap = F - R
        assert gap > 0
        if left == 2 and support:
            counts["two_tail_prefixes"] += 1
            largest_prefix = max(largest_prefix, R)
            limit = (k + support[0] - 2) // 2
            # Before the final prime the Euler-product ratio is strictly below 2.
            lo = max(first, F // gap + 1)
            # If p<q cross 2, then p/(p-1) squared must cross already.
            hi = (F + math.isqrt(F * R)) // gap
            if lo > hi:
                return
            if hi - lo <= 1500:
                for p in primerange(lo, hi + 1):
                    p = int(p)
                    last_gap = gap * p - F
                    last_F = F * (p - 1)
                    for delta in range(1, limit + 1, 2):
                        q, rem = divmod(last_F - delta, last_gap)
                        if rem == 0 and q > p and isprime(q):
                            classify(support + [p, q], R * p * q, delta)
            else:
                for delta in range(1, limit + 1, 2):
                    product = F * R - gap * delta
                    if product <= 0:
                        continue
                    counts["factorizations"] += 1
                    largest_factor_input = max(largest_factor_input, product)
                    for x in divisors(product):
                        if x * x >= product:
                            break
                        p, r = divmod(F + x, gap)
                        if r or p < lo or not isprime(p):
                            continue
                        q, r = divmod(F + product // x, gap)
                        if r == 0 and q > p and isprime(q):
                            classify(support + [p, q], R * p * q, delta)
            return

        if left == 1:
            # This case is only reached for k=2.
            limit = (k + support[0] - 2) // 2
            for delta in range(1, limit + 1, 2):
                p, r = divmod(F - delta, gap)
                if r == 0 and p >= first and isprime(p):
                    classify(support + [p], R * p, delta)
            return
        # R*p^left > F*(p-1)^left is necessary. Bernoulli gives p < left*F/gap.
        upper = (left * F - 1) // gap
        for p in primerange(first, upper + 1):
            p = int(p)
            if R * p**left <= F * (p - 1)**left:
                break
            if gap * p > F:
                recur(support + [p], R * p, F * (p - 1))

    recur([], 1, 2)
    return dict(k=k, counts=dict(counts), largest_prefix=largest_prefix,
                largest_factor_input=largest_factor_input, supports=classified)


if __name__ == "__main__":
    for token in sys.argv[1:]:
        report = enumerate_supports(int(token))
        outfile = Path(__file__).with_name(f"support-{token}.json")
        outfile.write_text(json.dumps(report, indent=2) + "\n", encoding="utf8")
        print(token, report["counts"], len(report["supports"]),
              [s for s in report["supports"] if s["divisor_witness"] is None],
              flush=True)
