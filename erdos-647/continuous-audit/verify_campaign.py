"""Verify the complete candidate list against class files and explicit divisors."""

import argparse
from collections import Counter
import hashlib
from itertools import zip_longest
import json
from pathlib import Path

B = 360360
W = 116396280


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def verify(folder, certificates, wheel, low, high):
    wheel_rows = json.loads(wheel.read_text(encoding="utf8"))
    roots = set(wheel_rows["remaining"])
    class_files = list(folder.glob("class-*.json"))
    seen_roots, generated = set(), set()
    raw_count = 0
    for path in class_files:
        meta = json.loads(path.read_text(encoding="utf8"))
        a = meta["a"]
        root = a // B
        need(a == root * B and root in roots and root not in seen_roots, path)
        need(meta["modulus"] == W, path)
        seen_roots.add(root)
        first = (low - a) // W + 1
        last = (high - a) // W
        need((meta["first"], meta["last"], meta["count"]) == (first, last, last - first + 1), path)
        raw_count += last - first + 1
        ts = [int(t) for t in (folder / f"rough-{meta['root']}.txt").read_text().split()]
        need(len(ts) == meta["rough"] and len(ts) == len(set(ts)), path)
        for t in ts:
            need(first <= t <= last, path)
            n = a + t * W
            need(n not in generated, path)
            generated.add(n)
    need(seen_roots == roots, "missing classes")
    source = folder / "candidates.txt"
    kinds = Counter()
    offsets = Counter()
    previous = 0
    unresolved = []
    max_d = 0
    with source.open(encoding="utf8") as numbers, certificates.open(encoding="utf8") as rows:
        for line_no, (sn, sr) in enumerate(zip_longest(numbers, rows), 1):
            need(sn is not None and sr is not None, f"input length differs at {line_no}")
            n = int(sn)
            row = json.loads(sr)
            need(n == row["n"] and low < n <= high and previous < n, line_no)
            need(n in generated, line_no)
            generated.remove(n)
            previous = n
            kind = row["kind"]
            kinds[kind] += 1
            if kind == "unresolved":
                unresolved.append(n)
                continue
            j = row["j"]
            need(0 < j < n, line_no)
            m = n - j
            ds = row["divisors"]
            need(ds == sorted(set(ds)), line_no)
            if kind == "mirror":
                d = row["D"]
                need(0 < d and d*d < m and m % d == 0 and d * (m // d) == m, line_no)
                need(all(a > 0 and d % a == 0 and a * (d // a) == d for a in ds), line_no)
                max_d = max(d, max_d)
                ds = ds + [m // a for a in ds]
            else:
                need(kind == "direct", line_no)
            need(len(set(ds)) == len(ds) and all(0 < a and a * (m // a) == m for a in ds), line_no)
            need(len(ds) > j + 2 and m + len(ds) > n + 2, line_no)
            offsets[j] += 1
    need(not generated, "class list contains candidates absent from input")
    return {"low_exclusive": low, "high_inclusive": high, "class_count": len(roots),
            "terms_before_gpu_sieve": raw_count, "candidate_count": sum(kinds.values()),
            "kinds": dict(kinds), "unresolved": unresolved, "offset_counts": dict(sorted(offsets.items())),
            "max_mirror_divisor": max_d, "candidates_sha256": digest(source),
            "certificates_sha256": digest(certificates), "wheel_sha256": digest(wheel)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--wheel", type=Path, default=Path(__file__).with_name("wheel.json"))
    parser.add_argument("--low", type=int, default=10**22)
    parser.add_argument("--high", type=int, default=10**22 + 10**19)
    args = parser.parse_args()
    report = verify(args.folder, args.certificates, args.wheel, args.low, args.high)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf8")
    print(json.dumps({k: v for k, v in report.items() if k != "offset_counts"}))

