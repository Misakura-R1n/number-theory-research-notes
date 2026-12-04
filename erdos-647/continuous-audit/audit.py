"""Independent divisor certificates for the Erdős 647 continuous search."""

import argparse
import json
import math
from pathlib import Path

BASE = 360360
MODULUS = BASE * 17 * 19
LOW = 10**22


def require(test, description):
    if not test:
        raise ValueError(description)


def divisors_from_factors(factors):
    result = [1]
    for p, exponent in factors.items():
        old = list(result)
        power = 1
        for _ in range(exponent):
            power *= p
            result.extend(d * power for d in old)
    return sorted(result)


def factor_small(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = 1
    return result


def make_wheel():
    ds = divisors_from_factors(factor_small(MODULUS))
    counts = {d: sum(d % a == 0 for a in ds) for d in ds}
    excluded, remaining = [], []
    for residue in range(MODULUS // BASE):
        for j in range(1, 2 * counts[MODULUS] - 2):
            d = math.gcd(BASE * residue - j, MODULUS)
            if 2 * counts[d] > j + 2:
                excluded.append([residue, j, d, counts[d]])
                break
        else:
            remaining.append(residue)
    result = {"base": BASE, "modulus": MODULUS, "lower": LOW,
              "excluded": excluded, "remaining": remaining}
    check_wheel(result)
    return result


def check_wheel(data):
    require((data["modulus"], data["base"], data["lower"]) == (MODULUS, BASE, LOW), "header")
    all_rows = set()
    for residue, j, d, tau in data["excluded"]:
        require(residue not in all_rows and 0 <= residue < MODULUS // BASE, "residue")
        all_rows.add(residue)
        require(0 < j < LOW and d > 0 and MODULUS % d == 0, "offset or modulus")
        require((BASE * residue - j) % d == 0 and d**2 < LOW - j, "uniform divisibility")
        require(tau == math.prod(e + 1 for e in factor_small(d).values()), "divisor count")
        require(2 * tau > j + 2, "uniform divisor lower bound")
    require(len(all_rows) == 282, "unexpected number of exclusions")
    complement = sorted(set(range(MODULUS // BASE)) - all_rows)
    require(complement == data["remaining"] and len(complement) == 41, "complement")
    # Independently search in the opposite order: D first, then all offsets
    # at which the divisor pair count for this D could suffice.
    for d in divisors_from_factors(factor_small(MODULUS)):
        tau = math.prod(e + 1 for e in factor_small(d).values())
        for residue in complement:
            least_offset = (BASE * residue) % d or d
            require(least_offset + 2 >= 2 * tau, "missing exclusion")


def check_point(row):
    n, j = row["n"], row["j"]
    require(0 < j < n, "offset not inside the required domain")
    m = n - j
    ds = row["divisors"]
    require(ds == sorted(set(ds)) and all(0 < d and m % d == 0 for d in ds), "divisor list")
    if row["kind"] == "mirror":
        d = row["D"]
        require(d > 0 and m % d == 0 and d*d < m, "mirror divisor")
        require(all(d % a == 0 for a in ds) and 2*len(ds) > j+2, "paired count")
    else:
        require(row["kind"] == "direct" and len(ds) > j+2, "direct count")


def witness(n, j, factors):
    m = n - j
    # These are certified divisors of the known smooth part even if some
    # factors were not extracted. Primality is unnecessary for replay.
    if math.prod(e + 1 for e in factors.values()) * 2 <= j+2:
        return None
    ds = divisors_from_factors(factors)
    required = (j+2)//2 + 1
    for d in ds:
        if d*d >= m:
            break
        if len(ds) < required:
            break
        small = [a for a in ds if a <= d and d % a == 0][:required]
        if len(small) == required:
            row = {"n": n, "j": j, "kind": "mirror", "D": d, "divisors": small}
            check_point(row)
            return row
    if len(ds) > j+2:
        row = {"n": n, "j": j, "kind": "direct", "divisors": ds[:j+3]}
        check_point(row)
        return row
    return None


def primes_to(limit):
    flags = bytearray(b'\1') * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, math.isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return [i for i, enabled in enumerate(flags) if enabled]


def find_point(n, bound, small_primes, exact):
    # Sieve the interval of offsets using residue classes, independently of
    # the GPU sieve over possible values of n.
    factors = [{} for _ in range(bound+1)]
    for p in small_primes:
        for j in range(n % p or p, bound+1, p):
            v, a = n-j, 0
            while v % p == 0:
                v //= p
                a += 1
            factors[j][p] = a
    for j in range(1, bound+1):
        found = witness(n, j, factors[j])
        if found:
            return found
    if exact:
        from sympy import factorint
        for j in range(1, bound+1):
            full = {int(p): int(e) for p, e in factorint(n-j).items()}
            if math.prod(e+1 for e in full.values()) > j+2:
                return witness(n, j, full)
    return {"n": n, "kind": "unresolved", "max_offset": bound, "complete_factorizations": exact}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    tasks = parser.add_subparsers(dest="command", required=True)
    for command in ("wheel", "check-wheel", "check-points"):
        tasks.add_parser(command).add_argument("path", type=Path)
    points = tasks.add_parser("points")
    points.add_argument("input", type=Path)
    points.add_argument("output", type=Path)
    points.add_argument("--max-offset", type=int, default=192)
    points.add_argument("--trial-prime", type=int, default=997)
    points.add_argument("--quick", action="store_true",
                        help="skip exact factorizations for unresolved short intervals")
    args = parser.parse_args()
    if args.command == "wheel":
        data = make_wheel()
        args.path.write_text(json.dumps(data, separators=(",", ":")) + "\n", encoding="utf8")
        print(len(data["excluded"]), len(data["remaining"]))
    elif args.command == "check-wheel":
        check_wheel(json.loads(args.path.read_text(encoding="utf8")))
        print("282 mirror obstructions and 41 remaining residues verified")
    elif args.command == "check-points":
        counts = {"excluded": 0, "unresolved": 0}
        for line in args.path.read_text(encoding="utf8").splitlines():
            row = json.loads(line)
            if row["kind"] == "unresolved":
                counts["unresolved"] += 1
            else:
                check_point(row)
                counts["excluded"] += 1
        print(json.dumps(counts))
    else:
        require(args.max_offset > 0 and args.trial_prime >= 2, "search bounds")
        require(args.input.resolve() != args.output.resolve(), "input equals output")
        small_primes = primes_to(args.trial_prime)
        counts = {"excluded": 0, "unresolved": 0}
        with args.input.open(encoding="utf8") as src, args.output.open("x", encoding="utf8") as dst:
            for line in src:
                for word in line.split():
                    n = int(word)
                    require(n >= LOW and n % BASE == 0 and n > args.max_offset, "unexpected input integer")
                    row = find_point(n, args.max_offset, small_primes, not args.quick)
                    key = "unresolved" if row["kind"] == "unresolved" else "excluded"
                    counts[key] += 1
                    print(json.dumps(row, separators=(",", ":")), file=dst)
                    if key == "unresolved":
                        print("Unresolved candidate:", n, flush=True)
        print(json.dumps(counts))


if __name__ == "__main__":
    main()

