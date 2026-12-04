import argparse
import hashlib
import json
import subprocess
import tempfile
from bisect import bisect_right
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
CPU = HERE.parent / "continuous-independent/affine.exe"
MOD = 116396280


def run(folder, roots, span, threads):
    meta = json.loads((folder / "done.json").read_text())
    low, high = meta["low"], meta["high"]
    by_root = {r: [] for r in roots}
    for n in map(int, (folder / "candidates.txt").read_bytes().splitlines()):
        t, a = divmod(n, MOD)
        if a % 360360 or a // 360360 not in by_root:
            raise ValueError("invalid root")
        by_root[a // 360360].append(t)

    def check(task):
        r, first, side = task
        values = by_root[r]
        want = values[bisect_right(values, first - 1):bisect_right(values, first + span - 1)]
        with tempfile.TemporaryDirectory(dir=HERE) as temp:
            out = Path(temp) / "cpu.txt"
            cmd = [str(CPU), str(r), str(first), str(span), str(out)]
            subprocess.run(cmd, check=True, capture_output=True)
            got = list(map(int, out.read_bytes().splitlines()))
        if got != want:
            raise ValueError(f"{low} {r} {side}: expected {want}, independently computed {got}")
        digest = hashlib.sha256("".join(f"{t}\n" for t in got).encode("ascii")).hexdigest()
        return {"root": r, "side": side, "first_t": first, "count": span,
                "survivors": len(got), "sha256_lf": digest}

    jobs = []
    for r in roots:
        a = 360360 * r
        lo, hi = (low - a) // MOD + 1, (high - a) // MOD
        if 2 * span > hi - lo + 1:
            raise ValueError("edge controls overlap")
        jobs.extend(((r, lo, "first"), (r, hi - span + 1, "last")))
    with ThreadPoolExecutor(threads) as pool:
        items = list(pool.map(check, jobs))
    return {"low": low, "high": high, "parameters": span * len(jobs),
            "survivors": sum(x["survivors"] for x in items), "controls": items}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--span", type=int, default=8000000)
    ap.add_argument("--threads", type=int, default=2)
    args = ap.parse_args()
    baseline = HERE.parent / "continuous-independent"
    roots = sorted(json.loads(p.read_text())["r"] for p in baseline.glob("begin-*.json"))
    if len(roots) != 41 or len(set(roots)) != 41:
        raise ValueError("missing independent root data")
    folders = sorted(p.parent for p in (HERE / "windows").glob("*/done.json"))
    if len(folders) != 9:
        raise ValueError("campaign is incomplete")
    blocks = []
    for folder in folders:
        block = run(folder, roots, args.span, args.threads)
        blocks.append(block)
        print(block["low"], block["survivors"], flush=True)
    out = {"controls": sum(len(b["controls"]) for b in blocks),
           "parameters": sum(b["parameters"] for b in blocks),
           "survivors": sum(b["survivors"] for b in blocks), "blocks": blocks}
    (HERE / "edges.json").write_text(json.dumps(out, indent=2) + "\n", encoding="ascii")
