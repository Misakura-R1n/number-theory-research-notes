"""Audit the contiguous GPU campaign in nine windows. Each certificate is replayed."""

import argparse
from collections import Counter
import hashlib
import json
import os
from itertools import zip_longest
from pathlib import Path

from audit import BASE, LOW, MODULUS, check_wheel, find_point, primes_to
from verify_campaign import digest, need

HERE = Path(__file__).resolve().parent
WIDTH = 10**19
WHEEL_PATH = HERE / "wheel.json"
SOURCE = HERE.parent / "continuous-fast" / "windows"
OUTPUT = HERE / "windows"


def save_json(path, data):
    tmp = path.with_suffix(f".{os.getpid()}.tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n", encoding="utf8")
    tmp.replace(path)


def interval_counts(low, high, roots):
    # n = BASE*r + MODULUS*k for each of the 41 admissible r.
    return sum((high - BASE*r)//MODULUS - (low - BASE*r)//MODULUS for r in roots)


def replay(n, row):
    if row["n"] != n:
        raise ValueError(f"different certificate row for {n}")
    if row["kind"] == "unresolved":
        return
    j = row["j"]
    need(0 < j < n, n)
    m = n - j
    ds = row["divisors"]
    need(len(ds) == len(set(ds)) and all(a > 0 for a in ds), n)
    if row["kind"] == "mirror":
        d = row["D"]
        need(0 < d and m//d*d == m and d*d < m, n)
        need(all(d//a*a == d for a in ds), n)
        # Form both ends of every divisor pair and verify the full finite set.
        ds = ds + [m//a for a in ds]
    else:
        need(row["kind"] == "direct", n)
    need(len(set(ds)) == len(ds) and all(m//a*a == m for a in ds), n)
    need(len(ds) > j+2 and m+len(ds) > n+2, n)


def source_counts(lines, low, high, roots):
    last = low
    for raw in lines:
        n = int(raw)
        need(raw == f"{n}\n".encode("ascii"), "noncanonical source line")
        need(last < n <= high and n % BASE == 0 and n//BASE % 323 in roots, n)
        last = n
        yield n


def run_window(index, replay_only):
    low, high = LOW + WIDTH*index, LOW + WIDTH*(index+1)
    folder = SOURCE / f"{low}-{high}"
    source = folder / "candidates.txt"
    done = json.loads((folder / "done.json").read_bytes())
    wheel = json.loads(WHEEL_PATH.read_bytes())
    check_wheel(wheel)
    roots = set(wheel["remaining"])
    out = OUTPUT / folder.name
    out.mkdir(parents=True, exist_ok=True)
    rows = out / "certificates.jsonl"
    source_hash = digest(source)
    need(done["low"] == low and done["width"] == high-low, "endpoints")
    need(done["high"] == high and done["left_open"] and done["right_closed"], "endpoint convention")
    need(done["prime_min"] == 23 and done["prime_max"] == 65521 and
         done["shifts"] == [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24], "recorded sieve scope")
    need(done["rough"] >= 0 and done["roots"] == len(roots), "input metadata")
    need(done["sha256_lf"] == source_hash, "candidate hash")
    if not rows.exists() and not replay_only:
        primes = primes_to(997)
        tmp = out / f"certificates.{os.getpid()}.part"
        with source.open("rb") as inp, tmp.open("wb") as dest:
            for n in source_counts(inp, low, high, roots):
                row = find_point(n, 192, primes, True)
                if row["kind"] == "unresolved":
                    print("UNRESOLVED", n, flush=True)
                dest.write((json.dumps(row, separators=(",", ":")) + "\n").encode("ascii"))
        tmp.replace(rows)
    kinds = Counter()
    offsets = Counter()
    candidates = 0
    unresolved = []
    largest_d = 0
    sha = hashlib.sha256()
    with source.open("rb") as inp, rows.open("rb") as cert:
        for n, record in zip_longest(source_counts(inp, low, high, roots), cert):
            need(n is not None and record is not None, "certificate/source lengths disagree")
            sha.update(record)
            row = json.loads(record)
            replay(n, row)
            kinds[row["kind"]] += 1
            candidates += 1
            if row["kind"] == "unresolved":
                unresolved.append(n)
            else:
                offsets[row["j"]] += 1
                largest_d = max(largest_d, row.get("D", 0))
    need(candidates == done["rough"], "completion-marker count")
    summary = {"low_exclusive": low, "high_inclusive": high, "class_count": len(roots),
               "terms_before_gpu_sieve": interval_counts(low, high, roots),
               "candidate_count": candidates, "unresolved": unresolved, "kinds": dict(kinds),
               "max_mirror_divisor": largest_d, "offset_counts": dict(sorted(offsets.items())),
               "source_sha256": source_hash, "certificates_sha256": sha.hexdigest(),
               "done_sha256": digest(folder / "done.json")}
    save_json(out / "audit.json", summary)
    print(index, candidates, len(unresolved), max(offsets, default=0), source_hash, flush=True)
    return summary


def combine():
    first = json.loads((HERE/"audit-1e19.json").read_bytes())
    reports = [first]
    for i in range(1, 10):
        low, high = LOW+WIDTH*i, LOW+WIDTH*(i+1)
        report = json.loads((OUTPUT/f"{low}-{high}"/"audit.json").read_bytes())
        need(report["low_exclusive"] == low and report["high_inclusive"] == high, "endpoint mismatch")
        need(reports[-1]["high_inclusive"] == low, "nonadjacent windows")
        reports.append(report)
    def scope(rs):
        offsets = Counter()
        for r in rs:
            offsets.update({int(j): c for j,c in r["offset_counts"].items()})
        return {"low_exclusive": rs[0]["low_exclusive"], "high_inclusive": rs[-1]["high_inclusive"],
                "candidate_count": sum(r["candidate_count"] for r in rs),
                "terms_before_gpu_sieve": sum(r["terms_before_gpu_sieve"] for r in rs),
                "unresolved": [n for r in rs for n in r["unresolved"]],
                "max_mirror_divisor": max(r["max_mirror_divisor"] for r in rs),
                "offset_counts": dict(sorted(offsets.items()))}
    summary = {"new": scope(reports[1:]), "all": scope(reports), "windows": reports}
    save_json(HERE/"audit-1e20.json", summary)
    print(json.dumps({k: {a:b for a,b in summary[k].items() if a!="offset_counts"} for k in ["new","all"]}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("window", choices=[str(i) for i in range(1, 10)] + ["combine"])
    parser.add_argument("--replay-only", action="store_true")
    args = parser.parse_args()
    if args.window == "combine":
        combine()
    else:
        run_window(int(args.window), args.replay_only)

