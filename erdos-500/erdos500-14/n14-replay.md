# Exact tetrahedron-free triple counts at orders 14 and 15

An exhaustive finite calculation gives 220 triples at order 14 and 275 at order 15 for a 3-uniform simple hypergraph containing no complete 3-graph on four vertices. This note concerns these finite instances of the Erdős problem [#500](https://www.erdosproblems.com/500). The all-orders conjecture remains open. The verification here uses integer programs in Python and C++ and has not been formalized in Lean.

## Upper bound

If a 14-vertex example had at least 221 edges, discarding excess edges would give a 221-edge example. Write q(14) = 221. For an n-vertex graph with m edges, each edge survives n−3 vertex deletions. Some deletion therefore leaves at least ceil((n−3)m/n) edges. Equivalently, deleting a vertex of minimum degree gives a largest deletion. Define q(n−1) = ceil((n−3)q(n)/n) recursively. Any 14-vertex example would induce a chain of graphs with at least q(n) edges at each stage down to a single triple on three vertices.

Suppose the catalogue contains all tetrahedron-free graphs on n−1 vertices with at least q(n−1) edges, up to relabeling. For each representative P with e edges, attach a new vertex by choosing a simple undirected link graph L on the old vertices. Let d = |E(L)| and m = e+d. The new graph is tetrahedron-free if and only if every edge of P is missing at least one of its three pairs in L. The new vertex has minimum degree if and only if deg_P(i)+deg_L(i) ≥ d for every old vertex i. The inequality nd ≤ 3m follows from minimum degree and the sum of degrees. Enumerate all L meeting these conditions and m ≥ q(n), restricting m to exactly 221 at the terminal stage. The largest-deletion argument proves coverage inductively. The sole starting triple has no tetrahedron. An empty terminal list proves the upper bound.

Each representative is a hexadecimal bit mask. Bit i records membership of the ith increasing triple of 0,...,n−1, enumerated by lexicographic order starting at zero. BLISS labels the two-coloured bipartite point–triple incidence graph, using missing triples if they form the smaller colour class. Both implementations turn the returned point ordering into an explicit point permutation before writing the relabeled triple mask. Thus equality of two output masks implies an actual relabeling, even if a labeling scheme were to retain redundant representatives.

| Vertices | Minimum edges | Labeled extensions across listed parents | Representatives |
| ---: | ---: | ---: | ---: |
| 3 | 1 | seed | 1 |
| 4 | 3 | 3 | 1 |
| 5 | 7 | 6 | 1 |
| 6 | 13 | 35 | 8 |
| 7 | 22 | 949 | 90 |
| 8 | 35 | 2,067 | 349 |
| 9 | 52 | 6,690 | 1,365 |
| 10 | 74 | 8,754 | 1,174 |
| 11 | 101 | 16,350 | 2,772 |
| 12 | 134 | 28,840 | 4,974 |
| 13 | 174 | 1,036 | 138 |
| 14 | 221 | 0 | 0 |

At order 12 the catalogue has 4,881 examples with 134 edges, 89 with 135 and four with 136. At order 13 all 138 examples have 174 edges. Independent of BLISS, they have 138 different isomorphism invariants. Give i the colour consisting of its degree and the sorted list of pairs (degree of j, number of triples containing i and j) over j distinct from i. Take the sorted list of all vertex colours. The 138 signatures distinguish all 9,453 pairs of representatives.

The first search propagates unavailable pairs after selecting an edge, repeatedly forces saturated degree requirements, and branches over the remaining choices for a selected row. The second search fixes an entire row of the link at once and recomputes the degrees and available pairs of the unsettled vertices. The second implementation independently generates completions and checks every emitted link for forbidden triangles, target size, minimum degree and coverage by an explicit representative. Its per-level sets and labeled extension counts agree with the first at all eleven steps.

## Lower bounds and the order-15 upper bound

Partition the vertices cyclically into A, B, C. Include all triples meeting each class once, as well as triples of types AAB, BBC and CCA. On four vertices, if three fall in one class their common triple is missing. For a 2+2 split one of the two orientations is missing. For a 2+1+1 split at least one triple made from the doubled class and one of the two singletons is missing. Thus the construction is tetrahedron-free. Its edge count is abc + binom(a,2)b + binom(b,2)c + binom(c,2)a, where a,b,c are class sizes.

Sizes 4,5,5 yield 220 and sizes 5,5,5 yield 275. The file `final_checks.py` directly verifies these counts and examines all 1,001 and 1,365 four-vertex subsets respectively. In any 15-vertex example, summing the edge count across its 15 deletions counts each edge 12 times. Each deletion has at most 220 edges, so 12m ≤ 15·220, giving m ≤ 275.

## Reproduce locally

The recorded environment used 64-bit Python 3.13.17, igraph 1.0.0, python-sat 1.9.dev25, and MinGW-w64 GCC 16.2.0 on Windows. Run these commands from a fresh extracted copy in PowerShell. The two compiled libraries included in the archive can also be rebuilt from source. Use ordinary Python with assertions enabled.

```powershell
python -m pip install igraph==1.0.0 python-sat==1.9.dev25
g++ -std=c++20 -O2 -mpopcnt -mstackrealign -static -shared link_search.cpp -o link_search.dll
g++ -std=c++20 -O2 -mpopcnt -mstackrealign -static -shared link_recheck.cpp -o link_recheck.dll
$env:LADDER_NATIVE = '1'
python -X utf8 ladder.py 4 11
python -X utf8 parallel_ladder.py 12 14 --workers 6 --block 20
python -X utf8 recheck.py 4 14 --workers 6
python -X utf8 final_checks.py
```

For a shorter independent replay, start from the archived text catalogues and run the last two commands only. The rechecker verifies every transition starting from the one specified 3-vertex graph. On the recorded machine the first generator took 19.79 seconds for order 12, 274.76 seconds for order 13 and 0.23 seconds for order 14. The second implementation took 9.09, 71.21 and 0.31 seconds respectively. The Windows byte-level SHA-256 of `level-13.txt` is `3e06eeb73591f0595f9b88e16bae91a1d45fa985a521e542bc89dd6a8dbab7af`. The included manifest fingerprints the source, catalogues and recorded results.

## References

- Jing Zou determined the order-13 extremal value in her 1992 thesis. The finite upper-bound computation here starts from order three and does not use this value as an input. [Computational techniques in Turan problems](https://repository.rit.edu/theses/651/)
- Andrew Frohmader gives families of different constructions that match the conjectured number of triples. The search allows all links at each order. [More Constructions for Turán’s (3,4)-Conjecture](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v15i1r137)
- A public note dated 6 September 2026 records the one-edge gap at 14 and the consequence for 15. The present literature search found no prior public complete proof for these two orders. Priority has not been independently established. [Vertex-deletion averaging ladder](https://slopdealer.com/research/papers/mf-194/)
