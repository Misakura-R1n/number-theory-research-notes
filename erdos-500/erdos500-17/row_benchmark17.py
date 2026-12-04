"""Single-process labelled-output comparison for native link engines."""
from collections import Counter
import argparse
import ctypes
import hashlib
from itertools import combinations
import json
from pathlib import Path
import random
from time import perf_counter, process_time

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "erdos500-14"
CALLBACK = ctypes.CFUNCTYPE(None, ctypes.POINTER(ctypes.c_uint))
LOWER = {13: 173, 14: 219}


def engine(name):
    dll = ctypes.CDLL(str(HERE / name))
    fn = dll.links
    fn.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int),
                   ctypes.POINTER(ctypes.c_uint), CALLBACK]
    fn.restype = None
    return fn


def read_masks(path):
    return [int(x, 16) for x in path.read_text(encoding="ascii").split()]


def brute_controls(engine_name):
    """Exhaust the labelled 6-point graph space without native pruning."""
    n = 6
    verts = range(n)
    pairs, triples = list(combinations(verts,2)), list(combinations(verts,3))
    pmask = [sum(1 << pairs.index(p) for p in combinations(t,2)) for t in triples]
    rng = random.Random(5001714)
    controls = [
        (set(), [0]*n, 7),
        (set(triples), [2]*n, 8),
        ({t for t in triples if 0 in t or 1 in t}, [1]*n, 7),
        ({t for t in triples if 0 in t or 1 in t}, [2,3,1,1,1,1], 8),
    ]
    for i in range(8):
        controls.append(({t for t in triples if rng.randrange(2)},
                         [rng.randrange(-1,4) for _ in verts], 4+i))
    native = engine(engine_name)
    models = 0
    for forbidden, lower, target in controls:
        expected = set()
        forbidden_edges = [m for t,m in zip(triples,pmask) if t in forbidden]
        for selected in combinations(range(len(pairs)),target):
            gm = sum(1<<j for j in selected)
            if any((gm & f) == f for f in forbidden_edges):
                continue
            rows = [0]*n
            for j in selected:
                a,b = pairs[j]
                rows[a] |= 1<<b
                rows[b] |= 1<<a
            if all(row.bit_count() >= low for row,low in zip(rows,lower)):
                expected.add(tuple(rows))
        table = (ctypes.c_uint*(n*n))()
        for a,b,c in forbidden:
            for i,j,k in ((a,b,c),(a,c,b),(b,c,a)):
                table[n*i+j] |= 1<<k
                table[n*j+i] |= 1<<k
        actual = []

        @CALLBACK
        def collect(ptr):
            actual.append(tuple(ptr[:n]))

        native(n,target,(ctypes.c_int*n)(*lower),table,collect)
        assert len(actual) == len(expected) and set(actual) == expected
        models += len(actual)
    print("brute controls", engine_name, "cases", len(controls), "models", models, flush=True)


def sample(n, per_level, seed):
    rng = random.Random(seed + n)
    masks = set(read_masks(PREVIOUS / f"level-{n}.txt"))
    if n == 13:
        # The first 16 fixed completed shards establish a reproducible pool at
        # 173 edges. level-13 from the earlier 14-point run covers all 174s.
        for begin in range(0, 256, 16):
            shard = HERE / f"order-13/parents-{begin:06}-{begin+16:06}.txt"
            masks.update(read_masks(shard))
    for edges in sorted({x.bit_count() for x in masks}):
        group = sorted(m for m in masks if m.bit_count() == edges)
        yield from rng.sample(group, min(per_level, len(group)))


def run_job(n, mask, engines, results, coverage, verbose=False, allowed_targets=None):
    triples = [t for i, t in enumerate(combinations(range(n), 3)) if mask >> i & 1]
    degrees = [sum(i in e for e in triples) for i in range(n)]
    table = (ctypes.c_uint * (n * n))()
    for a, b, c in triples:
        for i, j, k in ((a, b, c), (a, c, b), (b, c, a)):
            table[i*n+j] |= 1 << k
            table[j*n+i] |= 1 << k
    e = len(triples)
    record = {"order": n + 1, "parent": format(mask, "x"), "edges": e, "targets": []}
    for total in range(LOWER[n + 1], (n + 1) * e // (n - 2) + 1):
        if allowed_targets and total not in allowed_targets:
            continue
        d = total - e
        mins = (ctypes.c_int * n)(*(d - deg for deg in degrees))
        outputs = []
        times = {}
        wall_times = {}
        for name, fn in engines:
            rows = []

            @CALLBACK
            def capture(ptr):
                rows.append(tuple(ptr[:n]))

            start, wall_start = process_time(), perf_counter()
            fn(n, d, mins, table, capture)
            times[name] = process_time() - start
            wall_times[name] = perf_counter() - wall_start
            outputs.append(sorted(rows))
            if verbose:
                print("finished", n + 1, e, total, name, len(rows),
                      round(wall_times[name], 5), flush=True)
        if any(result != outputs[0] for result in outputs[1:]):
            raise AssertionError((n, mask, d, [len(result) for result in outputs]))
        distinct = set(outputs[0])
        assert len(distinct) == len(outputs[0])
        for rows in distinct:
            assert sum(row.bit_count() for row in rows) == 2*d
            for i, row in enumerate(rows):
                assert not row & (1 << i) and row < (1 << n) and row.bit_count() >= mins[i]
                for j in range(i + 1, n):
                    assert ((row >> j) & 1) == ((rows[j] >> i) & 1)
            for a, b, c in triples:
                assert not (rows[a] & (1 << b) and rows[a] & (1 << c) and rows[b] & (1 << c))
        model_hash = hashlib.sha256()
        for rows in outputs[0]:
            model_hash.update(b"".join(row.to_bytes(3, "little") for row in rows))
        records = {"target_edges": total, "models": len(distinct), "cpu_seconds": times,
                   "wall_seconds": wall_times,
                   "labelled_sha256": model_hash.hexdigest()}
        record["targets"].append(records)
        key = str(n + 1)
        coverage[key].update(jobs=1, models=len(distinct), positive=int(bool(distinct)))
        coverage[key].update(times)
        coverage[key].update({name + "_wall": val for name, val in wall_times.items()})
        if verbose:
            print("order", n + 1, "parent", format(mask,"x"), "target", total,
                  "models", len(distinct), "cpu", times, flush=True)
    results.append(record)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--samples", type=int, default=12, help="parents per edge stratum")
    ap.add_argument("--seed", type=int, default=50017)
    ap.add_argument("--orders", nargs="+", type=int, choices=tuple(LOWER), default=[13, 14])
    ap.add_argument("--engines", nargs="+", default=["links17.dll", "row_links17.dll"])
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--parent-edges", type=int, nargs="+")
    ap.add_argument("--target-edges", type=int, nargs="+")
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    engines = [(name, engine(name)) for name in args.engines]
    results, coverage = [], {str(k): Counter() for k in LOWER}
    for target in args.orders:
        old = target - 1
        for i, mask in enumerate(sample(old, args.samples, args.seed)):
            if args.parent_edges and mask.bit_count() not in args.parent_edges:
                continue
            run_job(old, mask, engines, results, coverage, verbose=args.verbose,
                    allowed_targets=args.target_edges)
            if i == 0 or (i + 1) % 4 == 0:
                print("parents", i + 1, "order", target, dict(coverage[str(target)]), flush=True)
        print("order", old + 1, coverage[str(old + 1)], flush=True)
    report = {"seed": args.seed, "parents_per_stratum": args.samples, "orders": coverage,
              "cpu_timing": "process_time, native enumeration and identical tuple callback",
              "parents": results}
    if args.out:
        args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
