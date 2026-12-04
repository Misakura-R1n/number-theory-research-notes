"""Find local obstructions to Phi_l(p)/l being a square, for prime p, l | p-1."""

import argparse
from collections import Counter
from math import isqrt


def primes_upto(bound):
    flags = bytearray(b"\1") * (bound + 1)
    flags[:2] = b"\0\0"
    for n in range(2, isqrt(bound) + 1):
        if flags[n]:
            flags[n * n::n] = b"\0" * ((bound - n * n) // n + 1)
    return flags


def local_square(value, index, prime):
    if prime == index:
        return True  # Local quotient is 1 modulo the index.
    residue = value % prime
    if residue == 1:
        return True  # Geometric sum is the index modulo prime.
    # The geometric sum divided by index has the same quadratic character
    # as (value^index-1)(value-1)index, since the two differ by a square.
    reduced = (pow(residue, index, prime) - 1) * (residue - 1) * index % prime
    return pow(reduced, (prime - 1) // 2, prime) in (0, 1)


def verify_local_square():
    for index in (3, 5, 7, 11, 13):
        for value in range(1, 200, index):
            quotient = sum(value**i for i in range(index)) // index
            for modulus in (3, 5, 7, 11, 13, 17, 19):
                assert local_square(value, index, modulus) == any(
                    k*k % modulus == quotient % modulus for k in range(modulus)
                )
    assert (313**2 + 313 + 1) == 3 * 181**2
    assert all(local_square(313, 3, r) for r in (3, 5, 11, 17, 19, 181))


def search(bound):
    prime = primes_upto(max(1009, bound))
    trials = [r for r in range(3, 1010, 2) if prime[r]]
    histogram = Counter()
    survivors = []
    total = 0
    for index in range(7, (bound-1)//2 + 1, 2):
        if not prime[index]:
            continue
        for value in range(2*index+1, bound+1, 2*index):
            if not prime[value]:
                continue
            total += 1
            # value^2 = 1 mod 8, and an odd square is 1 mod 8. This
            # yields 16 | (index-1)(value-1) directly from the geometric sum.
            if (index-1)*(value-1) % 16:
                histogram[8] += 1
                continue
            for modulus in trials:
                if not local_square(value, index, modulus):
                    histogram[modulus] += 1
                    break
            else:
                survivors.append((value, index))
    assert total == sum(histogram.values()) + len(survivors)
    print(f"prime p <= {bound}, prime l >= 7 dividing p-1; pairs {total}")
    print("first excluding modulus and count", sorted(histogram.items()))
    print("survivors", survivors)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--bound", type=int, default=10_000_000)
    args = parser.parse_args()
    verify_local_square()
    search(args.bound)
