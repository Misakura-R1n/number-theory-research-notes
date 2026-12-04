# 17-point seeds containing a 335-edge deletion

The input is the classified list of 958 tetrahedron-free 16-point 3-graphs on 335 edges. The output covers every tetrahedron-free 17-point 3-graph on 405 edges **with at least one such 16-point deletion**. Graphs for which every 16-point deletion has at most 334 edges fall outside this catalogue.

`level-17-high16.txt` contains 1736 nonisomorphic masks in increasing numerical order. Each hexadecimal number uses bit 0 for the first triple in Python's `combinations(range(17),3)` and proceeds in that order. The file is ASCII with CRLF line endings. Its SHA-256 is `0183a5579ea8195fe5cbd78ce541edaff52ccc41c0bbd2f8f490b6a6da915ba8`. The input SHA-256 is recorded in `manifest.json`.

## Extension argument

Fix the 335-edge deletion P and designate the seventeenth vertex x. Its link on the 16 points of P has exactly 70 graph edges. Every vertex of the full graph has degree at least 70 since a 16-point deletion has at most 335 edges. We use the previously established 15-point maximum 275. If l(i), d(i), c(i,j) are respectively the link degree, old vertex degree, and old pair-codegree, deletion of i and j gives the necessary bound

    l(i)+l(j) >= 130-d(i)-d(j)+c(i,j)+1[ij is a link edge].

* If x is the sole degree-70 vertex, every old vertex has degree at least 71. A row-by-row recursion enumerates each simple link graph with 70 edges subject to these necessary bounds. When placing the neighbors of a row vertex i, a pair of those neighbors j,k is forbidden whenever ijk belongs to P. This enforces precisely the tetrahedra involving x. The initial upper bound on a link vertex degree is the full 15.
* Otherwise choose a second degree-70 vertex v. Deleting v gives another 335-edge graph on the 15 common vertices plus x. The 15-point cache consists of all 16 deletions from each of the 958 cores. Closing each group of pointed links under the full automorphism group of its common core gives all labelled possibilities for the two deletions. Write S for the common vertices i with vxi present. Its size must be 70-d(v), allowed throughout 0 through 15. S must be independent in the intersection of the two graphs linking the distinguished vertices individually to the 15 common points. This condition excludes precisely the tetrahedra meeting both v and x. Each common vertex with degree 69 before adding its possible edge vxi must belong to S. Duplicate labelled links from alternate choices of v are removed.

Across the 958 labelled base representatives there are 9755 links. Of these 1505 give a unique degree-70 vertex and 8250 give multiple such vertices. Canonicalization uses the bipartite incidence graph of missing triples, with separate colors for original vertices and triple vertices. The resulting counts by number of degree-70 vertices, and the independent checks, are in `manifest.json`. All 1736 outputs have maximum pair-codegree 11.

## Reproduction in the private workspace

The Python scripts require Python 3 and `igraph`. The adjacent `../fixed-extremal-18/` supplies `pivot88.cpp`, the 15-core cache builder and its index, the independently constructed Kostochka graphs, and the Python graph helpers. The 958 input masks are at `../../erdos500-17/level-16.txt`. The two DLLs can be rebuilt on Windows using MinGW-w64.

~~~powershell
g++ -std=c++20 -O3 -mpopcnt -mstackrealign -static -shared collect.cpp -o collect.dll
g++ -std=c++20 -O3 -mpopcnt -mstackrealign -static -shared check_pivots.cpp -o check_pivots.dll
python ../fixed-extremal-18/core15_cache.py
python seeds.py --start 0 --stop 480
python seeds.py --start 480 --stop 958
python check_cores.py 0 497 957
python check_cores.py 11 24 37
python audit.py
~~~

Each production command resumes its matching `part-*.jsonl` file. To run from scratch, copy the scripts to a fresh sibling workspace with the indicated dependencies, leaving the output files out of the copy. Each completed part contains one row per parent and a concrete link witness for each of its child classes. The audit materializes the merged masks when absent and checks them when present.

The audit tests every child for size and tetrahedron-freeness; verifies distinctness with the incidence graph of present triples; reconstructs every one of the 15328 cached 16-to-15 deletions; and, for each child H, identifies every one of its degree-70 deletions. The per-parent labelled counts are checked by orbit-stabilizer. For parent P and child H the total number of such links is |Aut(P)| times the number of distinguished vertices v with H-v isomorphic to P, divided by |Aut(H)|. Every one of 3581 parent-child incidences and one explicit witness for each passes these checks. The maximum-degree pivot replays use the complete 9 through 15 range and compare their full labelled link sets with both production branches combined. They share the row search kernel. Independent positive controls recover all 288 vertex deletions of the 16 local 18-point Kostochka constructions, spanning 48 classes.
