"""Cross-check all reported pairs, including positive cases, against direct enumeration."""

import ast
import json
from math import gcd, isqrt, prod
from pathlib import Path
import re
import subprocess

from sympy import isprime, primerange


HERE = Path(__file__).resolve().parent


def main():
    cases = []
    expected = {}
    prefixes = [[3,5,17,257], [3,5,17,353,929], [3,5,17,277,3527],
                [3,5,19], [3,5,23], [3,5,29], [3,7,13], [3,7,13,31]]
    for S in prefixes:
        R = prod(S)
        F = 2 * prod(s-1 for s in S)
        g = F-R
        if g <= 0:
            continue
        lo = max(S[-1]+1, F//g+1)
        # Include exact real supports as well as many residue classes.
        ds = set(range(1,62,2))
        for p in primerange(lo, min(lo+240,(F+isqrt(F*R))//g+1)):
            z = g*p-F
            hi = (F*(p-1)-1)//z
            if hi > lo+500000:
                continue
            for q in primerange(max(p+1,hi-150), hi+1):
                ds.add(F*(p+q-1)-g*p*q)
        for D in sorted(ds):
            if D <= 0 or D%gcd(R,F) or F*R-g*D <= 0:
                continue
            last = (F + isqrt(F*R-g*D-1))//g
            if last-lo > 150000:
                continue
            result = []
            for p in primerange(lo,last+1):
                q, rem = divmod(F*(p-1)-D, g*p-F)
                if rem == 0 and q>p and isprime(q):
                    result.append([*S,p,q])
            idx = len(cases)
            expected[idx] = sorted(result)
            cases.append(f'print("CASE {idx}");reset_counts();finish_pair({S},{R},{F},{D});print("STATS ",direct_tests," ",trace_tests," ",factors);')
    batch = HERE/"validation.gp"
    batch.write_text("\n".join(cases+["quit()"])+"\n", encoding="ascii")
    cmd = ["gp", "-q", str(HERE/"trace.gp"), str(batch)]
    result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
    output = result.stdout.decode("ascii")
    found = {}
    totals = [0,0,0]
    for line in output.splitlines():
        if line.startswith("CASE "):
            idx = int(line[5:])
            found[idx] = []
        elif line.startswith("SUPPORT "):
            found[idx].append(ast.literal_eval(line[8:line.index(" D=")]))
        elif line.startswith("STATS "):
            totals = [a+b for a,b in zip(totals,map(int,line[6:].split()))]
        elif line.strip():
            raise ValueError(line)
    found = {k:sorted(v) for k,v in found.items()}
    if found != expected or output.count("STATS ") != len(cases):
        raise ValueError("Direct oracle and split-pair output differ.")
    report = dict(comparisons=len(cases), positive_cases=sum(bool(v) for v in found.values()),
                  matched_pairs=sum(map(len,found.values())), direct_tests=totals[0],
                  trace_tests=totals[1], factorizations=totals[2])
    (HERE/"validation.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    print(report)


if __name__ == "__main__":
    main()
