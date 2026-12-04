# Finite certificate for the 14-vertex tetrahedron problem

This proof establishes that the maximum number of edges in a 14-vertex 3-uniform hypergraph containing no complete 4-vertex 3-uniform hypergraph is 220.

## Replay

Keep this directory next to the catalogues `level-3.txt` through `level-13.txt` and the directories `cert-12-13` and `cert-13-14`. From this directory on Windows, run

```powershell
python replay.py --checker ./drat-trim.exe --output replay-report.json
```

The reader uses the Python standard library. Each UNSAT certificate is plain-text DRAT. The matching checker source accompanies the executable and retains its original license. On a Unix system, compile the source with `cc -O2 drat-trim.c -o drat-trim` and use `--checker ./drat-trim`. Each run checks the catalogue triples, reconstructs every CNF, checks every witness permutation directly on triples, and compares the certificate and CNF hashes with the generation records. The checker verifies each reconstructed CNF against its corresponding DRAT proof. Omitting `--checker` runs only the data and hash checks. The options `--lo` and `--hi` restrict replay to specified destination vertex counts.

The lower-level archives use the pattern `to-NN-XXXXX.zip`. They cover 3→12 and the additional targets of 175 and 176 edges on 13 vertices. The two sibling certificate directories contain the 174-edge targets on 13 vertices and the 221-edge test on 14 vertices. `generate.py` is the optional producer. Its SAT searches and graph canonization can be replaced without changing the reader or its coverage argument.

## Deletion induction

Set `R[14] = 221` and define `R[n-1] = ceil((n-3) R[n] / n)`. For sizes 3 through 14, the thresholds are 1, 3, 7, 13, 22, 35, 52, 74, 101, 134, 174, and 221. A graph with at least 221 edges on 14 vertices can be thinned to exactly 221 edges while preserving the forbidden-subgraph condition.

For a graph with E edges on n vertices, choose a vertex of minimum degree d. The degree sum is 3E, so deleting the chosen vertex leaves a graph with e = E − d ≥ (n−3)E/n. If E ≥ R[n], this parent has e ≥ R[n−1]. Conversely the candidate child size E lies in the inclusive range from R[n] to floor(ne/(n−3)). The three-vertex base graph with at least one edge has the unique mask 1.

For each listed parent on n−1 vertices and each candidate E, the free variables describe which pairs fail to form an edge with the new vertex. Each old edge requires at least one of its pairs to be missing. This prevents precisely the tetrahedra through the new vertex. With d = E−e, the total number of missing pairs must be C(n−1,2)−d. At an old vertex of degree g the number of incident missing pairs must be at most g+n−2−d. This gives every old vertex degree at least d in the child.

The CNF expresses each upper bound by a unary prefix counter. If the first i literals contain at least j true literals, propagation forces the jth counter bit for that prefix. The final bit corresponding to limit+1 is forced false. Conversely, whenever the input literals satisfy the bound, assigning the bits to their actual prefix threshold values satisfies all counter clauses. A lower bound follows by applying the same upper-bound encoding to the negated literals.

Each stored witness supplies the exact missing pair set and a bijection to a child in the next catalogue. The reader checks the degree, cardinality and edge image. Every member of each next catalogue is tetrahedron-free. The certificate for the parent and E excludes all unlisted links after adding one clause per witness that forbids its missing pair set. Since every missing set at that E has the same size, each blocking clause forbids exactly its corresponding set. Induction therefore covers every eligible graph up to relabeling without assuming the producer's canonization algorithm is correct.

At size 13 every surviving catalogue member has exactly 174 edges. At size 14 the thinned graph would have minimum degree 47, since every deletion has at most 174 edges and floor(3·221/14)=47. The final parent formulas allow at least 47 added link edges while requiring all old vertices to reach degree at least 47. All are unsatisfiable. For the matching lower bound the reader constructs the cyclic three-class example with class sizes 4,5,5 and verifies its 220 edges against all 1001 quadruples.
