"""Exhaustive, labelled checks of both APIs, independent of canonical labelling.

For each native representative, reconstruct its normalized row splits directly
from that completed graph, then apply each indicated permutation.  Its precise
multiplicity, the disjointness of the reconstructed partition and equality
against all brute-force labelled links are checked as separate conditions.
"""
import argparse
import ctypes
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import random


HERE = Path(__file__).resolve().parent
SEED = 50017006
RAW = ctypes.CFUNCTYPE(None, ctypes.POINTER(ctypes.c_uint))
WEIGHTED = ctypes.CFUNCTYPE(None, ctypes.POINTER(ctypes.c_uint), ctypes.c_uint)


def digest(values):
    return sha256(b"".join(x.to_bytes(4, "little") for x in sorted(values))).hexdigest()


def incidence(n, forbidden):
    table = (ctypes.c_uint*(n*n))()
    for a,b,c in forbidden:
        for i,j,k in ((a,b,c),(a,c,b),(b,c,a)):
            table[n*i+j] |= 1<<k
            table[n*j+i] |= 1<<k
    return table


def swaps_for_parent(n, forbidden, lower):
    """Test each transposition directly by permuting the entire edge set."""
    all_twins = []
    for a,b in combinations(range(n),2):
        p = list(range(n))
        p[a],p[b] = b,a
        mapped = {tuple(sorted(p[i] for i in t)) for t in forbidden}
        if mapped == forbidden and lower[a] == lower[b]:
            all_twins.append((a,b))
    used, matched = set(), []
    for a,b in all_twins:
        if a not in used and b not in used:
            matched.append((a,b))
            used.update((a,b))
    return all_twins, matched


def normalized_splits(n, forbidden, lower, matched, edge_set):
    """Reconstruct all row decisions without reading state from the native search."""
    chosen = {i:{j for j in range(n) if tuple(sorted((i,j))) in edge_set} for i in range(n)}
    live, fixed, splits = set(range(n)), set(), []
    while any((u in live and v in live) for u,v in edge_set):
        can = {}
        need = {}
        for i in live:
            need[i] = max(0,lower[i] - len(chosen[i] & fixed))
            can[i] = {
                j for j in live if i != j and
                not any(tuple(sorted((i,j,k))) in forbidden for k in (chosen[i] & chosen[j] & fixed))
            }
        tight = {i for i in live if len(can[i]) == need[i]}

        def rank(i):
            free = len(can[i] - tight)
            return (3*free + min(free, 2*(len(can[i])-need[i])),i)

        r = min(live, key=rank)
        optional = can[r] - tight
        for a,b in matched:
            if {a,b} <= optional and (chosen[a] & fixed) == (chosen[b] & fixed):
                if (a in chosen[r]) != (b in chosen[r]):
                    assert a in chosen[r] and (a,b) not in splits
                    splits.append((a,b))
        fixed.add(r)
        live.remove(r)
    return splits


def check(dll, name, n, forbidden, lower, target):
    vertices = range(n)
    pairs = list(combinations(vertices,2))
    bits = {p:1<<i for i,p in enumerate(pairs)}
    triangle_bits = [sum(bits[p] for p in combinations(t,2)) for t in forbidden]
    incident = [sum(bit for e,bit in bits.items() if i in e) for i in vertices]
    expected = set()
    for picked in combinations(bits.values(),target):
        m = sum(picked)
        if any((m & t) == t for t in triangle_bits):
            continue
        if all((m & row).bit_count() >= x for row,x in zip(incident,lower)):
            expected.add(m)

    def to_mask(ptr):
        rows = tuple(ptr[:n])
        mask = 0
        for i,j in pairs:
            assert ((rows[i]>>j)&1) == ((rows[j]>>i)&1)
            if rows[i] & (1<<j):
                mask |= bits[i,j]
        assert all(row < 1<<n and not (row&(1<<i)) for i,row in enumerate(rows))
        return mask

    labelled, reps, errors = [], [], []

    @RAW
    def raw(ptr):
        try:
            labelled.append(to_mask(ptr))
        except Exception as exc:
            errors.append(exc)

    @WEIGHTED
    def weighted(ptr, mul):
        try:
            reps.append((to_mask(ptr),int(mul)))
        except Exception as exc:
            errors.append(exc)

    mins = (ctypes.c_int*n)(*lower)
    table = incidence(n,forbidden)
    dll.links(n,target,mins,table,raw)
    dll.links_orbits(n,target,mins,table,weighted)
    if errors:
        raise errors[0]
    assert len(labelled) == len(expected) and set(labelled) == expected
    assert len({rep for rep,_ in reps}) == len(reps)
    assert sum(mul for _,mul in reps) == len(expected)

    all_twins, matched = swaps_for_parent(n,forbidden,lower)
    rebuilt = set()
    max_mul = 0
    for rep, mul in reps:
        assert rep in expected
        edges = {p for p,b in bits.items() if rep & b}
        splits = normalized_splits(n,forbidden,lower,matched,edges)
        assert mul == 2**len(splits)
        family = set()
        for flags in range(1<<len(splits)):
            perm = list(vertices)
            for k,(a,b) in enumerate(splits):
                if flags & (1<<k):
                    perm[a],perm[b] = b,a
            transformed = sum(bits[tuple(sorted((perm[a],perm[b])))] for a,b in edges)
            assert transformed in expected and transformed not in family and transformed not in rebuilt
            family.add(transformed)
        assert len(family) == mul
        rebuilt.update(family)
        max_mul = max(max_mul,mul)
    assert rebuilt == expected
    return dict(case=name,n=n,forbidden=sorted(forbidden),lower=lower,target=target,
                twin_transpositions=len(all_twins), disjoint_twins=matched,
                labelled=len(expected),representatives=len(reps),max_multiplicity=max_mul,
                labelled_sha256=digest(expected), reconstructed_sha256=digest(rebuilt))


def cases():
    vertices = range(6)
    all_tri = set(combinations(vertices,3))
    yield "empty_parent_empty_link",6,set(),[0]*6,0
    yield "empty_parent_complete_link",6,set(),[0]*6,15
    yield "six_interchangeable",6,set(),[0]*6,7
    yield "six_interchangeable_complete_parent",6,all_tri,[2]*6,8
    yield "five_twins_and_fixed_point",6,{t for t in all_tri if 0 in t},[0,1,1,1,1,1],7
    tie = {t for t in all_tri if 0 in t or 1 in t}
    yield "two_and_four_twins",6,tie,[1]*6,7
    yield "fixed_by_degree_bounds",6,tie,[2,3,1,1,1,1],8
    yield "seven_vertices_four_twins",7,{t for t in combinations(range(7),3)
                                         if len(set(t)&{0,1,2,3}) == 2},[1,1,1,1,2,2,0],6
    yield "six_twins_fixed_center_three_splits",7,{t for t in combinations(range(7),3)
                                                   if 0 in t},[3,0,0,0,0,0,0],6
    yield "impossible_minimum",6,set(),[6,0,0,0,0,0],7
    rng = random.Random(SEED)
    for i in range(14):
        yield (f"random_{i}",6,{t for t in sorted(all_tri) if rng.randrange(2)},
               [rng.randrange(-1,4) for _ in vertices],4+i%8)
    for i,partition in enumerate(([3,2,1],[4,1,1],[3,3],[2,2,2],[5,1],[6],[2,1,1,1,1])*2):
        groups = [k for k,count in enumerate(partition) for _ in range(count)]
        rng.shuffle(groups)
        patterns = sorted({tuple(sorted(groups[v] for v in t)) for t in all_tri})
        active = {p for p in patterns if rng.randrange(2)}
        lower_group = [rng.randrange(3) for _ in partition]
        forbidden = {t for t in all_tri if tuple(sorted(groups[v] for v in t)) in active}
        yield f"planted_{i}",6,forbidden,[lower_group[groups[i]] for i in vertices],5+i%5


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    opts = parser.parse_args()
    path = HERE / "row_orbits17.dll"
    dll = ctypes.CDLL(str(path))
    prefix = [ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_uint)]
    dll.links.argtypes = prefix+[RAW]
    dll.links_orbits.argtypes = prefix+[WEIGHTED]
    dll.links.restype = dll.links_orbits.restype = None
    records = [check(dll,*case) for case in cases()]
    report = dict(seed=SEED,dll_sha256=sha256(path.read_bytes()).hexdigest(),
                  cases=len(records),labelled=sum(r["labelled"] for r in records),
                  representatives=sum(r["representatives"] for r in records),
                  maximum_multiplicity=max(r["max_multiplicity"] for r in records),records=records)
    assert report["maximum_multiplicity"] >= 8
    opts.out.write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    print({k:v for k,v in report.items() if k != "records"})
