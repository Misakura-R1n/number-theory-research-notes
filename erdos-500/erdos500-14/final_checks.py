"""Verify the two lower bounds and distinguish all 138 terminal parents without BLISS."""
from itertools import combinations
from math import comb
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def tetrahedra(n, triples):
    return sum(all(t in triples for t in combinations(q, 3)) for q in combinations(range(n), 4))


def turan_witness(classes):
    colors = [c for c, size in enumerate(classes) for _ in range(size)]
    out = set()
    for t in combinations(range(len(colors)), 3):
        count = [sum(colors[v] == c for v in t) for c in range(3)]
        if count == [1, 1, 1] or any(count[c] == 2 and count[(c+1)%3] == 1 for c in range(3)):
            out.add(t)
    return out


def invariant(vertices, edges):
    degree = [sum(i in t for t in edges) for i in vertices]
    def point_color(i):
        neighbors = [(degree[j], sum(i in t and j in t for t in edges)) for j in vertices if i != j]
        return degree[i], tuple(sorted(neighbors))
    return tuple(sorted(point_color(i) for i in vertices))


def main():
    witness = {}
    for classes, expected in [((4,5,5),220), ((5,5,5),275)]:
        n = sum(classes)
        edges = turan_witness(classes)
        k4 = tetrahedra(n, edges)
        assert len(edges) == expected and k4 == 0
        witness[n] = dict(classes=classes, triples=len(edges), quadruples_checked=comb(n,4), tetrahedra=k4)
    assert 15 * 220 // 12 == witness[15]["triples"]
    assert not (ROOT / "level-14.txt").read_bytes()
    vertices = range(13)
    order = list(combinations(vertices, 3))
    masks = [int(s,16) for s in (ROOT / "level-13.txt").read_text().split()]
    assert len(masks) == 138 and len(set(masks)) == 138
    invariants = set()
    for mask in masks:
        assert mask.bit_length() <= len(order)
        edges = {t for index,t in enumerate(order) if mask >> index & 1}
        assert len(edges) == 174 and tetrahedra(13, edges) == 0
        invariants.add(invariant(vertices,edges))
    assert len(invariants) == len(masks)
    print(json.dumps(dict(witness=witness, order13_classes=len(masks),
                          order13_invariants=len(invariants),
                          order13_pairs_eliminated_by_invariant=comb(len(masks),2)),indent=2))


if __name__ == "__main__":
    main()
