# Maximal 484-edge extensions of the 1736 rich 17-point seeds

Each seed P has 405 triples. An 18-point extension H with 484 triples is determined by the 79 ordinary edges of the new vertex's link L. A missing link edge ij can be added precisely when the sets of existing neighbors of i and j have no common vertex k with ijk in P. Each missing triple of P already completes a tetrahedron inside P, since the 17-point maximum is 405. Thus testing the link's missing pairs suffices for inclusion maximality of H.

## Enumeration

The search selects every neighbor of a chosen live row in one step. Earlier selections remain fixed; when the row v selects both i and j, the pair ij becomes unavailable if vij is in P. The closure test requires a possible common neighbor for each missing pair. A pair with no possible common neighbor must be selected; the branch is rejected if that pair is unavailable. At a leaf this necessary condition tests exact maximality.

For every subset U of the old vertices, the search computes an upper bound C(U) on the number of link edges inside U. It starts with the smaller of the complete-graph bound and the established tetrahedron-free maximum on |U|+1 points minus the number of triples of P contained in U. The entire 17-point subset has the stated exact target of 79. Summing C(U minus i) over i gives another upper bound after division by |U|-2 and rounding down. When s edges are still needed inside the live subset U, the additional degree at i must be at least s-C(U minus i). All initial single- and double-deletion bounds use the known maxima 405 and 335. There is no imposed maximum link vertex degree or node cutoff.

The input is `../high16-seeds/level-17-high16.txt`. Each completed seed writes an atomic record under `seeds/`. The record includes every nonisomorphic result from that seed, the labelled count, and a SHA-256 digest of its sorted labelled links. Reusing the command skips completed records. The final masks in `level-18-maximal484-high16.txt` use lexicographic triple indexing, least significant bit first, with one lowercase hexadecimal number per LF-terminated line.

~~~powershell
g++ -O3 -std=c++20 -mpopcnt -mstackrealign -shared -static maximal.cpp -o maximal.dll
python run.py --seeds 3 5 6 --workers 3 --compare
python run.py --workers 3
python audit.py
~~~

The audit checks tetrahedron-freeness and maximality for every result by an explicit common-neighbor test on all triples. It compares the six completed historical 484 searches after filtering their results for maximality, and checks containment for the two historically incomplete searches. The three labelled controls compare the full link sets from an independent historical enumerator before canonicalizing. Distinctness of all reported classes is verified with positive triple incidence, while production uses missing-triple incidence. For every child H, all 405-edge vertex deletions are independently classified. For each input seed P the number of labelled links yielding H is |Aut(P)| times the number of vertices v in H with H-v isomorphic to P, divided by |Aut(H)|. These counts and parent-child incidence sets are compared with every production record. Encountered 405-edge deletions outside the 1736 input classes, if any, are saved as `other-405-deletions.txt`.

All code, evidence, and output in this directory are private. The exhaustive scope is the specified 1736 input seeds and does not imply a classification of all 484-edge systems on 18 points.
