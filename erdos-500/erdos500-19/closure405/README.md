# Closure at 405-edge deletions

The bipartite graph has 17-point tetrahedron-free systems with 405 edges on one side and 18-point systems with 484, 485 or 486 edges on the other. A 484-edge system is included only if it is inclusion-maximal. Incidence means that deleting one vertex of the larger system yields the smaller system. All systems are taken up to isomorphism.

All 173 supplied seeds belong to one connected component. This component is closed and contains 1779 systems on 17 points and, at edge counts 484, 485 and 486 respectively, 10152, 823 and 16 systems on 18 points. These totals are relative to the stated incidence relation.

Reconstructing all 405-edge deletions from the previous 10995 parent systems produced exactly the expected 173 seeds beyond the 1736 original ones. Forward enumeration from those 173 produced 399 labelled maximal links at 484 and zero links at 485 or 486. Among the 340 seed-parent pairs, 26 distinct 484-edge parents were new. Deleting every eligible vertex in each new parent returned no new seed. The 26 masks are in `all-new-parents-484.txt`, SHA-256 `2ed3ec104f2f5aec71098fc0be6c87bb44dc560bdc8de5c46318c521e796f265`. Each is the hexadecimal bit mask of the triples in lexicographic order, starting with bit 0.

The SQLite tables preserve each canonical mask, all forward counts, and all distinct incidences with the number of concrete deletable vertices. The database covers the main component and 117 other components reached from the original 1736 seeds. Each seed expansion and each parent reversal is committed individually. The commands below resume from completed jobs.

~~~powershell
python close.py --workers 3
python audit_closure.py
python check_examples.py
~~~

The workspace dependencies are the adjacent `maximal484` link generator, `project17.py` and its library, the earlier per-seed records, and the Python igraph runtime used by those programs. Deletions are computed directly via the labelled triple sets and then canonicalized. The audit checks the 18242 nonisomorphic incidences and the associated total of 24803 vertex deletions using the automorphism groups of the two endpoints and the observed labelled forward counts. The two sample replays additionally compare complete labelled 484 link sets against the earlier unrestricted enumerator. Results and computation remain local.
