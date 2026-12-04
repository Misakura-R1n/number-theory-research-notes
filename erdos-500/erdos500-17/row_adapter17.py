"""Drop-in native_links adapter and read-only replay of existing catalogue shards."""
import argparse
import ctypes
from functools import cache
from itertools import repeat
import json
from pathlib import Path
from time import perf_counter

import larger

HERE = Path(__file__).resolve().parent
ladder = larger.ladder
OrbitCallback = ctypes.CFUNCTYPE(None, ctypes.POINTER(ctypes.c_uint), ctypes.c_uint)


@cache
def _engine():
    fn = ctypes.CDLL(str(HERE / "row_orbits17.dll")).links_orbits
    fn.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int),
                   ctypes.POINTER(ctypes.c_uint), OrbitCallback]
    fn.restype = None
    return fn


def weighted_links(order, edges, deg, target):
    old = order - 1
    table = (ctypes.c_uint * (old * old))()
    mins = (ctypes.c_int * old)(*(target - v for v in deg))
    for a, b, c in edges:
        for i, j, k in ((a, b, c), (a, c, b), (b, c, a)):
            table[old*i+j] |= 1 << k
            table[old*j+i] |= 1 << k
    pairs = ladder.comb(old, 2)
    results, errors = [], []

    @OrbitCallback
    def add(rows, multiplicity):
        try:
            triples = edges + [(i,j,old) for i,j in pairs if rows[i] & (1 << j)]
            results.append((ladder.canonical(order, triples), multiplicity))
        except Exception as exc:
            errors.append(exc)

    _engine()(old, target, mins, table, add)
    if errors:
        raise errors[0]
    return results


def native_links(order, edges, deg, target):
    """Same canonical child multiset as ladder.native_links (ordering may differ)."""
    for mask, multiplicity in weighted_links(order, edges, deg, target):
        yield from repeat(mask, multiplicity)


def replay(order, left, right):
    """Compare with the original engine's saved models, canonical set and SHA-256."""
    metadata, data = larger.slice_paths(order, left, right)
    original = json.loads(metadata.read_text(encoding="utf-8"))
    assert original["output_sha256"] == larger.fingerprint(data)
    source = (larger.PREVIOUS if order == 13 else HERE) / f"level-{order-1}.txt"
    assert original["input_sha256"] == larger.fingerprint(source)
    seen, models, calls = set(), 0, 0
    start = perf_counter()
    for parent in larger.parents(order-1)[left:right]:
        edges = ladder.triples(order-1, parent)
        deg = [sum(i in edge for edge in edges) for i in range(order-1)]
        high = order * len(edges) // (order-3)
        if order == larger.ORDER:
            high = min(high, larger.TARGET)
        for total in range(larger.threshold[order], high+1):
            for key, multiplicity in weighted_links(order, edges, deg, total-len(edges)):
                calls += 1
                models += multiplicity
                seen.add(key)
    elapsed = perf_counter() - start
    expected = {int(x,16) for x in data.read_text(encoding="ascii").split()}
    assert seen == expected and models == original["models"] and len(seen) == original["outputs"]
    return {"order":order, "left":left, "right":right, "models":models, "canonical_calls":calls,
            "classes":len(seen), "input_sha256":original["input_sha256"],
            "output_sha256":original["output_sha256"], "original_wall":original["seconds"],
            "new_wall":elapsed}


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("left", type=int, nargs="+", help="starts of completed shards")
    args.add_argument("--order", type=int, default=13)
    args.add_argument("--width", type=int, default=16)
    args.add_argument("--out", type=Path)
    opt = args.parse_args()
    results = []
    for left in opt.left:
        entry = replay(opt.order,left,min(left+opt.width,len(larger.parents(opt.order-1))))
        results.append(entry)
        print(entry,flush=True)
    if opt.out:
        opt.out.write_text(json.dumps(results,indent=2)+"\n",encoding="utf-8")
