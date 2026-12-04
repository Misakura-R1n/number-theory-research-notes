# Independent exclusion test for 336 triples on sixteen points

The input catalogue `level-15.txt` comprises 23,712 parents with 273 triples, 280 with 274, and eight with 275. Its SHA-256 is `9d585eaca01200c78bc0921ca712cdc56d294a41242d6697eac4ffa8fcd15132`. The verification below uses the completeness of that catalogue and the previously computed bound of 220 at order fourteen.

## Reduction to prescribed degrees

Suppose a 16-point tetrahedron-free triple system has exactly 336 triples. Delete a vertex of minimum degree, obtaining a parent P of maximum size e. Every triple survives 13 of the 16 deletions, so e ≥ ceil(13·336/16) = 273. The upper bound at order 15 gives e ≤ 275. Let A_i be the degree of point i in P and c_ij its codegree with point j. Let L be the link of the deleted vertex, with degree d_i at i and pair indicators x_ij. The original degrees at old points are D_i = A_i+d_i. The new vertex has degree 336−e. All D_i are at least this number. Deleting the old pair i,j leaves at most 220 triples, hence

    D_i + D_j ≥ 116 + c_ij + x_ij.

For prescribed D_i, if the left side is below 116+c_ij the vector is impossible. At equality the pair ij is forbidden in the link. All other pairs initially remain available.

- If e = 273, the deleted vertex has degree 63. The average degree of the full system is also 63, so D_i = 63 for every old point. There is only one link-degree vector, d_i = 63−A_i.
- If e = 274, the deleted vertex has degree 62. Put s_i = D_i−62. The s_i are nonnegative and sum to 16. The zero set Z contains no pair of codegree greater than eight. Enumerate its possibilities. For each point outside Z, start s_j at the largest of 1, A_j−62, and the numbers c_ij−8 over i in Z. Distribute the remaining surplus among those points in all possible ways consistent with d_j ≤ 14. Finally, check all degree-pair constraints directly. The lower starting values follow from the necessary conditions above, ensuring every candidate is covered.
- If e = 275, the separate search in `ext61-replay.md` excludes every possible 61-edge link to any of these eight parents. That part also has independently checked SAT certificates.

For each viable vector, the implementation fixes one complete row of L at a time, selecting exactly the remaining required number of neighbours. Whenever j and k are both selected as neighbours of i and ijk belongs to P, forbid the pair jk. Any unsettled vertex needing every still-available neighbour forces the corresponding edge in the row being settled. A branch is pruned if an unmet degree exceeds the available choices. A finished link satisfies the degree requirements and avoids all triangles supported on parent triples, equivalent to tetrahedron-freeness of the extension. These searches over the 273- and 274-edge families use no graph-isomorphism or symmetry reduction.

## Reproduce

The main search writes a record for each parent consisting of its hexadecimal input mask, number of degree vectors, number passing initial capacity checks, number of search nodes and existence bit. The auditor checks all masks against the input, records hashes, verifies the presence of the eight checked DRAT certificates and validates the 335-edge lower construction by checking every four-set.

```powershell
g++ -std=c++20 -O3 -mpopcnt -static all_parents336.cpp -o all_parents336.exe
./all_parents336.exe level-15.txt 273 ext61/all-273.txt
./all_parents336.exe level-15.txt 274 ext61/all-274.txt
python -X utf8 check_336_audit.py
```

The standard cyclic three-part construction of sizes 5,5,6 attains 335 edges. Any graph with at least 336 edges contains a subgraph on the same vertices with exactly 336, by discarding surplus triples. Therefore exclusion at 336 together with the lower construction gives the exact value at sixteen vertices.
