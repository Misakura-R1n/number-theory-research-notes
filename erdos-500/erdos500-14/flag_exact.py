"""Exact finite sampling identities for six-vertex distributions of 3-graphs.

Bit i is the i-th triple in itertools.combinations(range(6), 3). Matrix
columns may be labelled graphs or isomorphism representatives, with p giving
their total probabilities. Rows are invariant under relabelling. Impose
p >= 0 separately. No independence assumption is made about induced flags.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, lcm
from operator import index

import numpy as np


VERTICES = tuple(range(6))
TRIPLES = tuple(combinations(VERTICES, 3))
TRIPLE_BITS = {t: 1 << i for i, t in enumerate(TRIPLES)}
ROOT_TYPES = tuple((m, b) for m in range(4) for b in range(2) if (m, b) != (3, 1))
INDEX = {t: i for i, t in enumerate(ROOT_TYPES)}


def _mask(triples):
    return sum(TRIPLE_BITS[tuple(sorted(t))] for t in triples)


FOURS = tuple(combinations(VERTICES, 4))
TETRAHEDRA = tuple(_mask(combinations(f, 3)) for f in FOURS)
VERTEX_STARS = tuple(_mask(t for t in TRIPLES if v in t) for v in VERTICES)
PAIR_STARS = tuple(_mask(t for t in TRIPLES if a in t and b in t)
                   for a, b in combinations(VERTICES, 2))
PAIR_TOTALS = (10, 90, 90, 20)


def _rooted_observations():
    for four in FOURS:
        outside = tuple(i for i in VERTICES if i not in four)
        for root in four:
            inside = tuple(i for i in four if i != root)
            star = _mask((root, x, y) for x, y in combinations(inside, 2))
            opposite = _mask([inside])
            cross = _mask((root, x, y) for x in inside for y in outside)
            outer = _mask([(root, *outside)])
            yield star, opposite, cross, outer


ROOTED_OBSERVATIONS = tuple(_rooted_observations())


@lru_cache(maxsize=8192)
def _counts(mask):
    mask = index(mask)
    if not 0 <= mask < 1 << len(TRIPLES):
        raise ValueError("A six-vertex mask must fit in 20 bits.")
    if any(mask & tetrahedron == tetrahedron for tetrahedron in TETRAHEDRA):
        raise ValueError("Mask contains a tetrahedron.")
    edges = mask.bit_count()
    overlap2 = sum(comb((mask & star).bit_count(), 2) for star in PAIR_STARS)
    overlap1 = sum(comb((mask & star).bit_count(), 2) for star in VERTEX_STARS) - 2 * overlap2
    overlap0 = comb(edges, 2) - overlap1 - overlap2
    counts = [0] * len(ROOT_TYPES)
    cross_sum = [0] * len(ROOT_TYPES)
    outer_sum = [0] * len(ROOT_TYPES)
    for star, opposite, cross, outer in ROOTED_OBSERVATIONS:
        i = INDEX[((mask & star).bit_count(), int(bool(mask & opposite)))]
        counts[i] += 1
        cross_sum[i] += (mask & cross).bit_count()
        outer_sum[i] += int(bool(mask & outer))
    return (overlap0, overlap1, overlap2, edges), tuple(counts), tuple(cross_sum), tuple(outer_sum)


@dataclass(frozen=True)
class Statistics:
    pair_densities: tuple
    edge_density: Fraction
    edge_density_squared_estimate: Fraction
    root_degree: Fraction
    root_degree_squared: Fraction
    rooted_type_probabilities: tuple
    rooted_type_degree_masses: tuple


def statistics(mask, *, n_vertices=14):
    """Per-column rational coefficients; indexed rooted outputs follow ROOT_TYPES.

    The squared estimates are unbiased for the host's squared edge density
    and its mean squared vertex degree, after averaging over six-sets.
    """
    n = index(n_vertices)
    if n < 6:
        raise ValueError("Need at least six host vertices.")
    pairs, counts, cross, outer = _counts(index(mask))
    q = tuple(Fraction(a, b) for a, b in zip(pairs, PAIR_TOTALS))
    triples = comb(n, 3)
    star_size = comb(n-1, 2)
    # Two independent uniformly sampled host triples meet in exactly j points
    # with probability C(3,j) C(n-3,3-j) / C(n,3).
    square_density = sum(Fraction(comb(3, j)*comb(n-3, 3-j), triples) * q[j]
                         for j in range(4))
    # Two triples through a uniform root meet in j+1 points when their
    # two other pairs overlap in j. Multiply by star_size squared.
    square_degree = star_size * sum(comb(2, j)*comb(n-3, 2-j) * q[j+1]
                                    for j in range(3))
    probs = tuple(Fraction(c, 60) for c in counts)
    degree_masses = []
    for i, (inside_edges, _) in enumerate(ROOT_TYPES):
        # Condition on an induced four-set and its root. Exactly two of the
        # n-4 outside vertices are observed. Each crossing edge is visible
        # with probability 2/(n-4), and each outside pair with 1/C(n-4,2).
        mass = (inside_edges * counts[i] + Fraction(n-4, 2) * cross[i]
                + comb(n-4, 2) * outer[i])
        degree_masses.append(Fraction(mass, 60))
    return Statistics(q, q[3], square_density, star_size*q[3], square_degree,
                      probs, tuple(degree_masses))


def _parameters(n_vertices, edges, min_degree):
    n, e, base = map(index, (n_vertices, edges, min_degree))
    if n < 6 or not 0 <= e <= comb(n, 3) or not 0 <= base <= comb(n-1, 2):
        raise ValueError("Invalid order, size, or minimum degree.")
    excess = 3*e - n*base
    if excess < 0:
        raise ValueError("The specified degrees already exceed the edge count.")
    capacity = comb(n-1, 2) - base
    lo, remainder = divmod(excess, n)
    low_sq = (n-remainder)*lo**2 + remainder*(lo+1)**2
    full, remainder = divmod(excess, capacity) if capacity else (0, 0)
    high_sq = full*capacity**2 + remainder**2
    return n, e, base, excess, min(excess, capacity), low_sq, high_sq


def constraint_names(*, surplus_squares=None, **host_parameters):
    """Names in exactly the order returned by linear_data."""
    eq = ["normalization", "root_degree_mean_equivalently_edge_density",
          "independent_edge_pair_density"]
    ub = []
    if surplus_squares is None:
        ub += ["root_degree_second_moment_lower", "root_degree_second_moment_upper"]
    else:
        eq += ["root_degree_second_moment"]
    for m, b in ROOT_TYPES:
        ub.extend((f"root4_{m}_{b}_degree_lower", f"root4_{m}_{b}_degree_upper"))
    return eq, ub


def _integer_rows(rows, width):
    matrix, rhs = [], []
    for coeffs, value in rows:
        values = [*coeffs, Fraction(value)]
        scale = lcm(*(x.denominator for x in values))
        integers = [x.numerator*(scale // x.denominator) for x in values]
        common = gcd(*integers) or 1
        matrix.append([a // common for a in integers[:-1]])
        rhs.append(integers[-1] // common)
    # Preserve exact Python integers even for hosts outside int64 range.
    small = all(abs(a) < 2**63 for row in matrix for a in row) and all(abs(a) < 2**63 for a in rhs)
    dtype = np.int64 if small else object
    return np.asarray(matrix, dtype=dtype).reshape(len(rows), width), np.asarray(rhs, dtype=dtype)


def linear_data(masks, *, n_vertices=14, edges=221, min_degree=47, surplus_squares=None):
    """Return (Aeq, beq, Aub, bub) as integer arrays, with Aub @ p <= bub.

    With the default parameters the five nonnegative surplus units have
    squared sum in {5,7,9,11,13,17,25}. By default use its convex hull.
    Pass one value to impose that individual second-moment branch.
    """
    n, e, base, excess, max_surplus, lo, hi = _parameters(n_vertices, edges, min_degree)
    columns = [statistics(mask, n_vertices=n) for mask in masks]
    eq = [([Fraction(1)] * len(columns), 1),
          ([c.root_degree for c in columns], Fraction(3*e, n)),
          ([c.edge_density_squared_estimate for c in columns], Fraction(e, comb(n, 3))**2)]
    ub = []
    offset = n*base**2 + 2*base*excess
    d2 = [c.root_degree_squared for c in columns]
    if surplus_squares is None:
        ub += [([-x for x in d2], -Fraction(offset+lo, n)), (d2, Fraction(offset+hi, n))]
    else:
        square_sum = index(surplus_squares)
        if not lo <= square_sum <= hi or (square_sum-excess) % 2:
            raise ValueError("Incompatible squared surplus.")
        eq.append((d2, Fraction(offset+square_sum, n)))
    for i in range(len(ROOT_TYPES)):
        freq = [c.rooted_type_probabilities[i] for c in columns]
        mass = [c.rooted_type_degree_masses[i] for c in columns]
        ub += [([base*f - z for f, z in zip(freq, mass)], 0),
               ([z - (base+max_surplus)*f for f, z in zip(freq, mass)], 0)]
    aeq, beq = _integer_rows(eq, len(columns))
    aub, bub = _integer_rows(ub, len(columns))
    return aeq, beq, aub, bub
