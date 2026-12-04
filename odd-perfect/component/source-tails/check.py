"""Replay the OEIS checks and append up to two primes to each eLhmr frontier prefix."""

import hashlib
import json
import math
import subprocess
from functools import cache
from pathlib import Path
import sys

import numpy as np
import requests
from sympy import factorint, isprime

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from support_decision import decide_support

OEIS = "https://raw.githubusercontent.com/oeis/oeisdata/121d610dbf46e5f606ed23e9c690c56002720808/seq/"
ELHMR = "https://raw.githubusercontent.com/creelie/eLhmr/0cccef6b11f5a504da8a5500af06894d9e343aed/"
DEFECTS = {1, 3, 5, 7, 9, 11}
GP = 'gp'


@cache
def proven_prime(p):
    if p < 2**64:
        return bool(isprime(p))
    checked = subprocess.run([GP, '-fq'],
                             input=f'print(isprime({p}))\n'.encode('ascii'), capture_output=True, check=True)
    reply = checked.stdout.decode('ascii').strip()
    if reply not in {'0', '1'}:
        raise RuntimeError((reply, checked.stderr))
    return reply == '1'


def get(url, name, sources):
    path = HERE / name
    if not path.is_file():
        response = requests.get(url, timeout=60)
        response.raise_for_status()
        path.write_bytes(response.content)
    data = path.read_bytes()
    sources[name] = dict(url=url, sha256=hashlib.sha256(data).hexdigest())
    return data


def audit(primes, expected):
    primes = sorted(map(int, primes))
    assert all(proven_prime(p) for p in primes)
    radical = math.prod(primes)
    delta = radical - 2 * math.prod(p - 1 for p in primes)
    assert expected == delta and len(primes) == len(set(primes))
    result = decide_support(primes, construct=False, primality_test=proven_prime)
    if result["possible"]:
        result = decide_support(primes, primality_test=proven_prime)
    return dict(radical=radical, delta=delta, support=primes,
                passes_necessary=2*delta < len(primes)+primes[0]-1,
                possible=result["possible"], pivot=result.get("pivot_prime"),
                deletion_abundance=result.get("deletion_abundance"), witness=result.get("witness"))


def primes_up_to(n):
    sieve = np.ones(n // 2 + 1, dtype=np.bool_)
    sieve[0] = False
    for p in range(3, math.isqrt(n) + 1, 2):
        if sieve[p // 2]:
            sieve[p*p//2::p] = False
    return (2*np.flatnonzero(sieve).astype(np.int32) + 1)


def pref_bounds(s):
    a = math.prod(s)
    c = 2 * math.prod(p - 1 for p in s)
    d = c - a
    assert d > 0 and list(s) == sorted(set(s))
    return a, c, d, max(s[-1]+1, c//d+1), (c+math.isqrt(a*c))//d


def main():
    sources = {}
    oeis = {}
    for number in ["A233466", "A350777", "A050474"]:
        text = get(OEIS+number[:4]+"/"+number+".seq", number+".seq", sources).decode()
        values = "".join(s.split(" ", 2)[2] for s in text.splitlines()
                         if s.startswith(("%S", "%T", "%U"))).strip(",")
        oeis[number] = list(map(int, values.split(",")))
    odd = get("https://oeis.org/A083255/b083255.txt", "b083255.txt", sources).decode()
    oeis["A083255"] = [int(s.split()[1]) for s in odd.splitlines()
                        if s.strip() and not s.startswith("#")]
    rows = {}
    for name, values in oeis.items():
        findings = []
        for n in values:
            if n <= 1 or n % 2 == 0:
                continue
            factors = factorint(n)
            if any(v != 1 for v in factors.values()):
                continue
            delta = n - 2*math.prod(p-1 for p in factors)
            if delta in DEFECTS:
                findings.append(audit(factors, delta))
            if name == "A050474":
                assert delta == -1
        rows[name] = dict(listed=len(values), selected=findings)
    raw = json.loads(get(ELHMR+"data/k15/frontier.json", "k15-frontier.json", sources))
    public = {tuple(x[0]) for x in raw}
    # Include lower-rank prefixes as well as the supplied twelve-prime sets.
    prefixes = sorted({s[:i] for s in public for i in range(1, len(s)+1)})
    # Very large companion one-/two-prime tails are handled by divisor enumeration
    # in the separate exact companion audit (see companion.py).
    seen_primes = {p for s in prefixes for p in s}
    assert max(seen_primes) < 2**64 and all(isprime(p) for p in seen_primes)
    maxp = max(pref_bounds(s)[4] for s in prefixes)
    primes = primes_up_to(maxp)
    counts = dict(prefixes=len(prefixes), public_rows=len(raw), tested_middle_primes=0,
                  one_tail_congruences=0, two_tail_congruences=0)
    completions = []
    for s in prefixes:
        a, c, d, lo, hi = pref_bounds(s)
        for delta in DEFECTS:
            q, r = divmod(c-delta, d)
            if r == 0 and q > s[-1]:
                counts["one_tail_congruences"] += 1
                if isprime(q):
                    completions.append(audit(s+(q,), delta))
        if lo > hi:
            continue
        left = int(np.searchsorted(primes, np.int32(lo)))
        right = int(np.searchsorted(primes, np.int32(hi), side="right"))
        counts["tested_middle_primes"] += right - left
        for p_np in primes[left:right]:
            p = int(p_np)
            dx, cx = d*p-c, c*(p-1)
            r = cx % dx
            if r > max(DEFECTS):
                continue
            for delta in range(r, max(DEFECTS)+1, dx):
                if delta not in DEFECTS:
                    continue
                q = (cx-delta)//dx
                if q <= p:
                    continue
                counts["two_tail_congruences"] += 1
                if isprime(q):
                    completions.append(audit(s+(p,q), delta))
    out = dict(defects=sorted(DEFECTS), sources=sources, oeis=rows,
               elhmr=dict(counts=counts, max_middle_bound=maxp, completions=completions))
    (HERE/"source-audit.json").write_text(json.dumps(out, indent=2)+"\n", encoding="utf8")
    print(json.dumps(out["elhmr"], default=int), flush=True)
    for name, v in rows.items():
        print(name, v["listed"], len(v["selected"]), sum(x["possible"] for x in v["selected"]))


if __name__ == "__main__":
    main()
