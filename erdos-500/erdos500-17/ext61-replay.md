# No 61-edge link extends a 275-edge parent on 15 vertices

For each of the eight extremal 15-vertex parents in `maximum-chain/level-15.txt`, there is no tetrahedron-free extension on sixteen vertices having 336 edges. This conclusion removes candidates having at least one 275-edge vertex deletion. The finite calculation uses the previously computed bounds ex(14) = 220 and ex(15) = 275.

## Necessary conditions

Let P be an extremal parent and let L be the link graph of the new vertex. Write d_i for its vertex degrees and c_ij for the codegree of i and j in P. Each parent has 275 triples and is 55-regular, which the input readers check directly. The target is |E(L)| = 61, so the sum of the d_i is 122. Deleting an old vertex gives a 15-vertex graph with 336−55−d_i edges. Thus d_i ≥ 6. Deleting two old vertices gives a 14-vertex graph with 336−110−d_i−d_j+c_ij+[ij∈L] edges. Thus

    d_i + d_j ≥ 6 + c_ij + [ij∈L].

Tetrahedron-freeness holds exactly when each old triple of P contains a pair absent from L.

## Two independent checks

`sat_extension61.py` uses one Boolean variable per old pair, so 105 link variables. It encodes 61 true variables by a cardinality network and forbids the three pairs of any old triple being simultaneously present. For each old vertex, it constructs a table of exact Boolean thresholds for the number of its incident true pairs. Its recurrence for the first m variables is T(m,k) iff T(m−1,k) or (x_m and T(m−1,k−1)). The formula asserts d_i ≥ 6 and all the pair inequalities above, using those threshold tables.

For each of up to 12 explicitly verified parent automorphisms, the formula may retain the lexicographically greater labeling of the vector of degrees followed by the pair-incidence string. A globally maximal labeling in any parent-automorphism orbit satisfies every such restriction. The formulas for all eight parents were unsatisfiable. Each proof was checked against its DIMACS formula with drat-trim. Inputs, proofs and checker reports are under `ext61/sat-*-min6-sym12.*`.

`degree_extension61.cpp` takes a different route. If a vertex v has degree 6, summing the pair inequalities at v shows equality for every j distinct from v. Both sides sum to 116 because the old codegrees through v sum to 110. Hence d_j = c_vj + [vj∈L]. Choosing v and its six neighbours determines the full degree vector. If every degree is at least 7, enumerate the set A of vertices at degree 7. It contains no pair of old codegree 9. Set the other vertices initially to 8 and distribute exactly |A|+2 nonnegative increments. For each resulting vector, discard pairs whose degree sum is too small and forbid pairs at equality. The link search settles an entire row at a time. It chooses exactly the prescribed number of neighbours from the remaining allowed pairs. Selecting two neighbours j,k of the settled vertex i forbids jk whenever ijk belongs to P. Every fixed-degree candidate is covered.

The full run without any point-symmetry reductions discarded all candidates at both minimum-degree branches. It passed 8,985 degree vectors with a distinguished degree-six neighbourhood and 5,308,263 degree vectors of minimum at least seven to the row search. The two branches visited 18,737 and 153,605,798 search nodes respectively. Some selections of a distinguished degree-six vertex may represent the same final link, which is harmless for this exclusion. A positive control with 56 link edges was also found.

## Consequences

A 338-edge 16-vertex graph would have a deletion with at least ceil(13·338/16) = 275 edges. From that parent, discard two triples through the deleted vertex to get a 61-link extension, contradicting the check above. Deletion averaging already gives ex(16) ≤ 338, hence ex(16) ≤ 337 and ex(17) ≤ floor(17·337/14) = 409. Any 337-edge candidate has no 275-edge deletion, so all old degrees in the full 16-vertex graph are at least 63. The total excess over 63 is three, forcing at least thirteen deletions of size 274. The 336- and 337-edge cases having no 275-edge deletion are still outstanding at the time of this calculation.

## Replay (Windows, one process)

The 15-point masks record the lexicographically ordered increasing triples, least-significant bit first. The SAT generator uses python-sat 1.9.dev25, and the optional input-generation step uses igraph 1.0.0. The original environment puts the bundled drat-trim executable and python-sat in the erdos963-sat-runtime directory under the TEMP environment variable.

```powershell
python -X utf8 prepare_extension61.py
python -X utf8 sat_extension61.py 0 1 2 3 4 5 6 7 --sym 12 --conflicts 160000 --proof
g++ -std=c++20 -O3 -mpopcnt -static degree_extension61.cpp -o degree_extension61.exe
foreach ($p in 0..7) {
    ./degree_extension61.exe "ext61/parent-$p.txt" 4000000000 6 61 raw
    ./degree_extension61.exe "ext61/parent-$p.txt" 4000000000 7 61 raw
}
```

All eight DIMACS inputs and DRAT proofs can also be checked directly using the recorded pairs of files. For example, `drat-trim.exe ext61/sat-0-min6-sym12.cnf ext61/sat-0-min6-sym12.drat` prints `s VERIFIED`.
