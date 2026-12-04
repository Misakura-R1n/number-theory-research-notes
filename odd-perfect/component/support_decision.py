"""Decide whether a specified prime support admits a primitive counterexample."""

import argparse
import heapq
import json
import math
from fractions import Fraction


def prime(p):
    """Exact trial division. Callers doing bulk searches may supply a proved oracle."""
    if p <= 3:
        return p >= 2
    if p % 2 == 0 or p % 3 == 0:
        return False
    return all(p % d and p % (d + 2) for d in range(5, math.isqrt(p) + 1, 6))


def component(p, a):
    return Fraction(p ** (a + 1) - 1, (p - 1) * p**a)


def priority(p, a):
    """The step from exponent a-1 to a multiplies abundance by 1+1/priority."""
    return p * (p**a - 1) // (p - 1)


def witness(primes, exponents, threshold):
    """Check a proposed witness directly using integer divisor sums."""
    powers = [p**a for p, a in zip(primes, exponents)]
    local_sigma = [(p * power - 1) // (p - 1) for p, power in zip(primes, powers)]
    n = math.prod(powers)
    sigma = math.prod(local_sigma)
    if sigma < 2 * n:
        return None
    gaps = []
    for p, power, s in zip(primes, powers, local_sigma):
        if p * power < threshold:
            return None
        sigma_div_p = (sigma // s) * ((power - 1) // (p - 1))
        gap = 2 * (n // p) - sigma_div_p
        if gap <= 0:
            return None
        gaps.append(gap)
    return dict(n=n, exponents=list(exponents), sigma=sigma, deletion_gaps=gaps)


def decide_support(primes, multiplier=2, *, construct=True, primality_test=prime):
    """Decide using exact integers/rationals. Input is a nonempty distinct prime support.

    Set construct=False to stop after the single divisor-sum comparison.
    multiplier is a positive integer. For large inputs a proved primality test
    such as PARI isprime may be passed instead of the default trial division.
    """
    primes = sorted(primes)
    if (type(multiplier) is not int or multiplier < 1 or not primes
            or any(type(p) is not int or not primality_test(p) for p in primes)
            or len(set(primes)) != len(primes)):
        raise ValueError("expected distinct primes and a positive integer multiplier")
    radical = math.prod(primes)
    totient = math.prod(p - 1 for p in primes)
    threshold = multiplier * radical
    report = dict(support=primes, radical=radical, multiplier=multiplier,
                  delta=radical - 2 * totient, possible=False)
    if radical <= 2 * totient:
        return dict(report, reason="Euler product at most two")

    floor = []
    for p in primes:
        a = 1
        while p ** (a + 1) < threshold:
            a += 1
        floor.append(a)
    return _complete_above_floors(primes, floor, threshold, report, construct=construct)


def _complete_above_floors(primes, floor, threshold, report, *, construct=True):
    """Requires the common threshold to be at least the largest support prime and H>2."""
    initial = math.prod(component(p, a) for p, a in zip(primes, floor))
    steps = [priority(p, a) for p, a in zip(primes, floor)]
    pivot = max(range(len(primes)), key=steps.__getitem__)
    cutoff = steps[pivot]
    largest_deletion = initial * Fraction(cutoff, cutoff + 1)
    report["minimum_exponents"] = floor
    report["pivot_prime"] = primes[pivot]
    report["deletion_abundance"] = [largest_deletion.numerator, largest_deletion.denominator]
    if largest_deletion >= 2:
        return dict(report, reason="minimum vector has a non-deficient divisor")
    report["possible"] = True
    if not construct:
        return dict(report, reason="pivot deletion is deficient")
    if initial >= 2:
        exponents, reason = floor, "minimum vector is primitive"
    else:
        exponents, reason = _construct(primes, floor, initial)
    result = witness(primes, exponents, threshold)
    if result is None:
        raise ArithmeticError("construction failed the independent divisor-sum check")
    return dict(report, reason=reason, witness=result)


def _construct(primes, floor, current):
    exponents = floor.copy()
    queue = [(priority(q, a + 1), i) for i, (q, a) in enumerate(zip(primes, exponents))]
    heapq.heapify(queue)
    while current < 2:
        t, i = heapq.heappop(queue)
        previous = current
        current = previous * Fraction(t + 1, t)
        exponents[i] += 1
        heapq.heappush(queue, (primes[i] * (t + 1), i))

    last_steps = [priority(q, a) for q, a in zip(primes, exponents)]
    j = max(range(len(primes)), key=last_steps.__getitem__)
    weakest = last_steps[j]
    if current * weakest < 2 * (weakest + 1):
        return exponents, "first crossing in order of decreasing increments"

    # Undo the crossing and increase the untouched prime with the smallest last gain.
    exponents[i] -= 1
    current = previous
    while current < 2:
        t = priority(primes[j], exponents[j] + 1)
        current *= Fraction(t + 1, t)
        exponents[j] += 1
    return exponents, "first crossing after switching to an untouched prime"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes", type=int, nargs="+")
    parser.add_argument("--multiplier", type=int, default=2)
    parser.add_argument("--decision-only", action="store_true")
    args = parser.parse_args()
    print(json.dumps(decide_support(args.primes, args.multiplier,
                                    construct=not args.decision_only), indent=2))
