# Saturated remainders in Erdős 719

Write a clique for an \((r+1)\)-vertex set all of whose \(r\)-faces are edges. A packing is a collection of cliques with pairwise disjoint sets of \(r\)-faces. The least number of pieces in the proposed decomposition of \(H\) is \(|H|-r\nu(H)\), where \(\nu(H)\) is the maximum size of a packing.

## A structural exclusion for every uniformity

**Lemma.** Let \(r\ge2\), let \(P\) be a maximum packing of \(H\), and remove all edges of its members to obtain \(F\). Suppose every edge of a member of \(P\), when added individually to \(F\), completes a clique. Then all cliques of \(H\) lie within the private \((r+2)\)-vertex sets described below. The cliques can be hit by at most \(\lceil(r+2)/2\rceil |P|\le r|P|\) edges.

**Proof.** The maximality of \(P\) makes \(F\) clique-free. For \(Q\in P\) and an \(r\)-face \(e\subset Q\), an individually completed clique is \(e\cup\{x\}\), with \(x\notin Q\) and all other edges in \(F\). Call it a private witness. If two different faces of \(Q\) had witnesses with different outside points, the two witnesses would intersect in exactly \(r-1\) points. Both avoid every other member of \(P\) on their edges. Replacing \(Q\) by the two would increase the packing. As every face has a witness, there is a single \(x_Q\) for all faces and all choices of witnesses. Consequently \(S_Q=Q\cup\{x_Q\}\) is complete, and every one of its edges outside the edge set of \(Q\) belongs to \(F\). Any clique meeting just \(Q\) among the packed edge sets is either \(Q\) or a private witness, hence a facet of \(S_Q\).

Suppose some clique \(C\) meets the edge sets of at least two members \(Q_i\) of \(P\). Write \(Q_i=(C\setminus\{a_i\})\cup\{y_i\}\). The \(a_i\) are distinct and so are the \(y_i\), by disjointness of the packed edge sets. Put \(x_i=x_{Q_i}\). The only point of \(C\) outside \(Q_i\) is \(a_i\). If \(x_i=a_i\), then \(C\subset S_{Q_i}\), contrary to \(C\)'s containing an edge of a different member of \(P\). For \(j\ne i\), \(x_i=y_j\) would put \((C\setminus\{a_i,a_j\})\cup\{y_j\}\) in both \(F\) and the edge set of \(Q_j\), again impossible. Thus every \(x_i\) lies outside \(C\) and all the \(y_j\).

Fix a cyclic permutation \(\sigma\) of the \(r+1\ge3\) points of \(C\). Replace each conflicting \(Q_i\) by the facet

\[
R_i=(C\setminus\{a_i,\sigma(a_i)\})\cup\{y_i,x_i\}
\]

of \(S_{Q_i}\). Each \(R_i\) avoids \(C\) on its \(r\)-edges. All but one of its \(r\)-edges belong to \(F\), and the exception belongs to \(Q_i\), so \(R_i\) avoids all unchanged packed cliques. If \(x_i\ne x_j\), the exterior pairs of \(R_i\) and \(R_j\) are disjoint, leaving at most \(r-1\) common points. If \(x_i=x_j\), then the exterior pairs meet once. Their omitted pairs in \(C\) are different since \(\sigma\) has no two-cycle. Their common part in \(C\) therefore has size at most \(r-2\). The replacements are pairwise edge-disjoint. Adjoining \(C\) now increases the packing, a contradiction.

All cliques consequently belong to the facets of some \(S_Q\). In any \((r+2)\)-set take an edge cover of the complete ordinary graph on its points with \(\lceil(r+2)/2\rceil\) pairs. The complements of the pairs are \(r\)-edges and meet every facet on an edge. Applying this in each \(S_Q\) proves the bound. Removing these edges leaves a clique-free subgraph of the required size. ∎

**Search consequence.** In a counterexample, every maximum packing leaves an \(F\) for which at least one face of a packed clique can be added back and \(F\) remains clique-free. This identifies a clique-free parent with one extra edge inside the putative hypergraph.

## A one-edge improvement of the catalogue reduction

Let \(E_*=\operatorname{ex}_r(n,K_{r+1}^{(r)})\). Always \(t\le\binom nr/(r+1)\le E_*\). The first inequality counts edges of the packing. For the second, randomly bipartition the vertices and keep the edges with exactly \(\lfloor r/2\rfloor\) vertices in the first part. This is clique-free and an edge is kept with probability \(\binom r{\lfloor r/2\rfloor}/2^r\ge1/(r+1)\).

From any counterexample with packing size \(t\), preserve a witnessing maximum packing and delete edges outside it to reach exactly \(E_*+rt+1\) edges. The remaining clique-free core has \(E_*-t+1\) edges. By the lemma there is a clique-free parent \(B\) with \(E_*-t+2\) edges obtained by restoring one packed edge \(e\). The resulting graph is \(B\) plus \(t-1\) edge-disjoint blue cliques in the complement of \(B\), and the missing edges of one more clique whose only red edge in \(B\) is \(e\). These \(t\) cliques have pairwise disjoint edge sets.

For \(r=3,n=10\), the input extremal value is 75. For \(t=5\), it suffices to inspect 72-edge parents. The private order-ten catalogue lists 4,883,336 such parents. The code additionally checks the alternative where the deleted parent edge stays outside the packed cliques. The same numerical exclusion therefore works if one knows only that the core has a one-edge extension somewhere.

Use a Steiner quadruple system on ten points with 30 blocks. A uniformly random permutation makes the expected number of its blocks contained in any clique family \(U\) equal to \(30|U|/210\). Thus \(|U|\le 7t\). Within a clique-free core, adding an originally blue clique forces that clique itself and all originally single-missing cliques on its \(r\)-edges. For edge-disjoint blue cliques these compulsory cliques are distinct. This supplies the cheap lower bound in the streaming check. The full incidence count is taken for each surviving combination.

The four-clique scan of 72-edge cores reached two possible additions after this bound, both producing at least 46 cliques, whereas the permitted maximum is 28. The five-clique scan of their one-edge deletions reached 120 possible additions, all producing at least 53 cliques, whereas the permitted maximum is 35. These counts include repeated cores when different parent deletions yield the same graph. The same 4,883,336 parent types were streamed in each run.

There is no additional order-ten window with \(t\ge6\). At the minimal violating edge count there are \(d=44-3t\) missing triples and hence at least \(210-7d\) surviving quadruples. For \(t\ge8\) this exceeds \(7t\). For \(t=7\) the two are equal but the \(3d=69\) incidences of missing triples with pairs have only 45 available pairs. Two missing triples therefore hit the same quadruple, giving strict inequality. For \(t=6\), the 26 missing triples give 78 pair incidences. By convexity there are at least 33 unordered pairs of missing triples meeting on two points. A quadruple containing \(j\) missing triples loses \(j-1\) from the naive incidence count of distinct hit quadruples and accounts for \(\binom j2\) such pairs. Since \(\binom j2\le2(j-1)\) for \(1\le j\le4\), the loss is at least 17. There are at least \(210-7\cdot26+17=45>42\) surviving cliques.

## A test before selecting any blue clique

In any clique-free core, let a private witness for a face \(e\) be a clique completed by adding \(e\) alone. A blue clique \(Q\) that can belong to the proposed maximum packing cannot have two private witnesses on different faces of \(Q\) with different outside vertices. The two witnesses would augment the packing by one. Thus either only one face of \(Q\) has witnesses, or each nonempty face has exactly one witness and the outside point is constant across them. This test applies to individual blue cliques even when the core admits single-edge extensions.

At order eleven \(E_*=102\). In the 9,150,050 catalogue classes of size 99, every parent contained at least four blue cliques. None contained four eligible blue cliques after the private-witness test. For the five-clique case, consider deleting a red edge \(e\) of such a parent. An old blue clique failing the test can become eligible only if \(e\) belongs to one of a conflicting pair of witnesses. This gives at most six possible deletions to check for that blue clique. Every newly blue clique contains \(e\), so at most one of them can be selected. The complete scan found no deletion retaining or creating five eligible pairwise edge-disjoint cliques, even before the disjointness test for old cliques. The saturated-remainder lemma permits this one-edge search to cover every possible counterexample with \(t=5\).
