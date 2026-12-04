"""Finite-order Gram matrices on the unlabelled tetrahedron-free six-point types.

The twenty least-to-most-significant mask bits index lexicographic triples of
range(6). six_types() returns the least integer in each orbit in increasing order.
gram_blocks(masks, n=14) returns float64 arrays indexed by supplied mask, row,
column. Root4 block totals equal the probability of the corresponding four-point
type. The single root2 block always totals one. Individual six-type matrices
need not be PSD. Their mixture under the six-point distribution of any n-vertex
tetrahedron-free host is PSD.
"""

import argparse
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, perm
from pathlib import Path

import numpy as np


TRIPLES = tuple(combinations(range(6), 3))
INDEX = {triple: i for i, triple in enumerate(TRIPLES)}
ROOT_TRIPLES = tuple(combinations(range(4), 3))
ROOT_PAIRS = tuple(combinations(range(4), 2))
PERMS = tuple(permutations(range(6)))


def _unordered_pair_code(c):
    swapped = (c & 12) | ((c & 1) << 1) | ((c & 2) >> 1)
    return min(c, swapped)


# Four bits are 01u, 01v, 0uv, 1uv; the two added vertices are unlabelled.
# Code 15 alone creates a tetrahedron. Codes are the row/column order.
ROOT2_CODES = tuple(sorted({_unordered_pair_code(i) for i in range(15)}))
_PAIR_ROW = np.array(
    [ROOT2_CODES.index(_unordered_pair_code(i)) for i in range(15)] + [-1],
    dtype=np.intp,
)


@lru_cache(maxsize=1)
def _tables():
    """Each column lookup maps ten input bits to their 720 relabelled images."""
    images = np.empty((720, 20), dtype=np.uint32)
    for pi, p in enumerate(PERMS):
        for bit, (i, j, k) in enumerate(TRIPLES):
            old = INDEX[tuple(sorted((p[i], p[j], p[k])))]
            images[pi, old] = 1 << bit
    tables = []
    for offset in (0, 10):
        table = np.zeros((720, 1024), dtype=np.uint32)
        for j in range(10):
            s = 1 << j
            table[:, s : 2 * s] = table[:, :s] | images[:, offset + j, None]
        tables.append(table)
    return tuple(tables)


def _orbit(mask):
    low, high = _tables()
    return low[:, mask & 1023] | high[:, mask >> 10]


@lru_cache(maxsize=1)
def _enumeration():
    labels = np.arange(1 << 20, dtype=np.uint32)
    valid = np.ones(1 << 20, dtype=bool)
    for four in combinations(range(6), 4):
        tetra = sum(1 << INDEX[t] for t in combinations(four, 3))
        valid &= (labels & tetra) != tetra
    classes = np.full(1 << 20, -1, dtype=np.int16)
    masks = []
    sizes = []
    for raw in np.flatnonzero(valid):
        if classes[raw] >= 0:
            continue
        mask = int(raw)
        orbit = np.unique(_orbit(mask))
        assert orbit[0] == mask and np.all(valid[orbit]) and np.all(classes[orbit] == -1)
        classes[orbit] = len(masks)
        masks.append(mask)
        sizes.append(len(orbit))
    assert np.array_equal(valid, classes >= 0)
    assert sum(sizes) == np.count_nonzero(valid)
    return tuple(masks), tuple(sizes), classes


def six_types():
    return list(_enumeration()[0])


def _bits(labelled, triples):
    code = np.zeros(len(labelled), dtype=np.intp)
    for bit, triple in enumerate(triples):
        code |= (((labelled >> INDEX[tuple(sorted(triple))]) & 1).astype(np.intp) << bit)
    return code


def _pair_flag(labelled, u, v):
    code = _bits(labelled, ((0, 1, u), (0, 1, v), (0, u, v), (1, u, v)))
    return _PAIR_ROW[code]


def _hist(a, b, dim):
    return np.bincount(a * dim + b, minlength=dim * dim).reshape(dim, dim)


def gram_blocks(masks, n=14):
    """Generate the order-n two-independent-extension flag kernels (n >= 6).

    For type e use canonical root edges the first e lexicographic root triples.
    Its multiplicity C(4,e) counts all root orientations, guaranteeing the four
    block masses sum to one. A 4-root extension has six adjacency bits given by
    ROOT_PAIRS, least significant first. ROOT2_CODES specifies the 2-root flags.
    """
    if n < 6:
        raise ValueError("the host order must be at least six")
    masks = tuple(int(mask) for mask in masks)
    classes = _enumeration()[2]
    if any(not 0 <= mask < len(classes) or classes[mask] < 0 for mask in masks):
        raise ValueError("expected tetrahedron-free six-vertex masks")
    blocks = {f"root4_{e}": np.empty((len(masks), 64, 64)) for e in range(4)}
    d = len(ROOT2_CODES)
    blocks["root2"] = np.empty((len(masks), d, d))
    for i, mask in enumerate(masks):
        images = _orbit(mask)
        roots = _bits(images, ROOT_TRIPLES)
        f = _bits(images, [(a, b, 4) for a, b in ROOT_PAIRS])
        g = _bits(images, [(a, b, 5) for a, b in ROOT_PAIRS])
        for e in range(4):
            use = roots == (1 << e) - 1
            counts = _hist(f[use], g[use], 64)
            numerator = (n - 5) * counts + np.diag(counts.sum(axis=1))
            blocks[f"root4_{e}"][i] = numerator * comb(4, e) / (720 * (n - 4))
        u = _pair_flag(images, 2, 3)
        v = _pair_flag(images, 4, 5)
        w = _pair_flag(images, 2, 4)
        disjoint = _hist(u, v, d)
        single = _hist(u, w, d)
        same = np.diag(disjoint.sum(axis=1))
        numerator = comb(n - 4, 2) * disjoint + 2 * (n - 4) * single + same
        blocks["root2"][i] = numerator / (720 * comb(n - 2, 2))
    return blocks


def export_six(n=14):
    masks, sizes, _ = _enumeration()
    moments = {
        "edge_count": np.array([mask.bit_count() for mask in masks], dtype=np.uint8),
        "orbit_size": np.array(sizes, dtype=np.uint16),
    }
    return np.array(masks, dtype=np.uint32), moments, gram_blocks(masks, n)


def _direct_host(n, occupied, blocks):
    """Compute independent positive controls by full enumeration of actual roots."""
    def has(*vs):
        return int(tuple(sorted(vs)) in occupied)

    probabilities = np.zeros(len(_enumeration()[0]), dtype=float)
    classes = _enumeration()[2]
    for vertices in combinations(range(n), 6):
        mask = sum(has(*(vertices[x] for x in t)) << k for k, t in enumerate(TRIPLES))
        index = classes[mask]
        assert index >= 0
        probabilities[index] += 1
    probabilities /= comb(n, 6)
    expected = {k: np.tensordot(probabilities, b, axes=1) for k, b in blocks.items()}
    rows = {e: [] for e in range(4)}
    for root in permutations(range(n), 4):
        rootmask = sum(has(*(root[x] for x in t)) << k for k, t in enumerate(ROOT_TRIPLES))
        e = rootmask.bit_count()
        if rootmask != (1 << e) - 1:
            continue
        flags = [
            sum(has(root[a], root[b], v) << k for k, (a, b) in enumerate(ROOT_PAIRS))
            for v in range(n) if v not in root
        ]
        rows[e].append(np.bincount(flags, minlength=64) / (n - 4))
    direct = {}
    for e, values in rows.items():
        matrix = np.asarray(values, dtype=float).reshape(-1, 64)
        direct[f"root4_{e}"] = (matrix.T @ matrix) * (comb(4, e) / perm(n, 4))
    pair_rows = []
    for a, b in permutations(range(n), 2):
        rest = [v for v in range(n) if v not in (a, b)]
        flags = [
            has(a, b, u) | (has(a, b, v) << 1) | (has(a, u, v) << 2) | (has(b, u, v) << 3)
            for u, v in combinations(rest, 2)
        ]
        pair_rows.append(np.bincount(_PAIR_ROW[flags], minlength=len(ROOT2_CODES)) / comb(n - 2, 2))
    matrix = np.array(pair_rows)
    direct["root2"] = (matrix.T @ matrix) / perm(n, 2)
    errors = {k: float(np.max(np.abs(a - expected[k]))) for k, a in direct.items()}
    assert max(errors.values()) < 1e-12, errors
    return errors


def validate(masks, moments, blocks, n=14):
    edge_counts = moments["edge_count"]
    assert int(masks[0]) == 0 and max(edge_counts) == 14
    assert np.allclose(sum(blocks[f"root4_{e}"].sum(axis=(1, 2)) for e in range(4)), 1)
    assert np.allclose(blocks["root2"].sum(axis=(1, 2)), 1)
    for key, block in blocks.items():
        assert block.dtype == np.float64 and block.flags.c_contiguous
        assert np.array_equal(block, block.swapaxes(1, 2)) and np.all(block >= 0)
        assert block[0, 0, 0] == (key in ("root4_0", "root2"))
    parts = [v % 3 for v in range(n)]
    occupied = set()
    for edge in combinations(range(n), 3):
        colors = [parts[v] for v in edge]
        for color in range(3):
            if len(set(colors)) == 3 or (colors.count(color) == 2 and (color + 1) % 3 in colors):
                occupied.add(edge)
                break
    errors = _direct_host(n, occupied, blocks)
    return len(occupied), errors


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, default=14)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    masks, moments, blocks = export_six(args.order)
    edges, errors = validate(masks, moments, blocks, args.order)
    if args.out:
        np.savez_compressed(args.out, masks=masks, **moments, **blocks,
                            root2_codes=np.array(ROOT2_CODES), order=args.order)
    print("types", len(masks), "labelled", int(moments["orbit_size"].sum()))
    print("edge-count histogram", np.bincount(moments["edge_count"]).tolist())
    print("blocks", {k: a.shape for k, a in blocks.items()})
    print("Turan host edge count", edges, "maximum absolute discrepancies", errors)
