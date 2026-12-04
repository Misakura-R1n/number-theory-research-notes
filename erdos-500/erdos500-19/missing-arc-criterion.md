# Arbitrary missing arcs with enough isolated triples

Fix a partition of the vertices into independent sets of sizes \(w_i\). Orient any selection of the cross pairs, and let \(k\) be the number of cross pairs left unoriented. Let \(I\) count triples that meet more than one part and have an isolated vertex in this oriented graph. A triple belongs to \(H\) if it has neither an isolated vertex nor a vertex sending two arcs. Put \(t=\lfloor n/3\rfloor\).

**Criterion.** If \(I\ge tk\) and the orientation between some two largest parts is acyclic, then \(|H|\le T(n)\). The orientation on other pairs of parts is arbitrary. If the sum of the sizes outside those two parts exceeds the second part in size, the acyclicity hypothesis may be dropped.

Let \(d_v\) be the outdegrees after omitting the \(k\) pairs. The two reasons that exclude a triple are disjoint. The exact count of missing triples is
\[
 F=\sum_i\binom{w_i}3+I+\sum_v\binom{d_v}2.
\]
The total degree is \(\binom n2-\sum_i\binom{w_i}2-k\). After subtracting and adding the threshold term \(h\sum_v d_v\) as in (1) of the [complete multipartite proof](full-multipartite-proof.md), the only additional term outside the nonnegative degree costs is \(I-hk\). It is nonnegative at both thresholds used there, \(h=t,t-1\).

In the two-large-part case, order their vertices topologically. If \(j\) opposite vertices remain to be read, and the total residual part size is \(s\), then \(d_v\le j+s\). Consequently its degree cost at threshold \(t\) is bounded below by \(\binom{(t-j-s+1)_+}2\). This low-degree hinge is discrete convex. Its sum in this order is at least the sorted-word value by the same adjacent-interchange calculation as (4). It is exactly the hinge used in (5). The other cases use only nonnegativity of degree costs. In the exceptional nine-point configuration \((6,1,1,1)\), using \(h=2\) gives the old bound 35 plus the nonnegative \(I-2k\). This proves the criterion for all orders.

For an explicit sufficient condition, write \(k_{v,j}\) for the number of omitted pairs joining \(v\) to part \(j\). Counting just triples meeting exactly two parts gives
\[
 I\;\ge\; \sum_{xy\ \mathrm{omitted}}(w_{i(x)}+w_{i(y)}-2)
      -\sum_{v,j}\binom{k_{v,j}}2 .
\]
Each omitted pair makes all triples obtained by adding another point of either endpoint part isolated. A triple is counted twice precisely when both its cross pairs, sharing the singleton vertex, are omitted. Triples meeting three different parts may provide further isolated vertices.

In particular, if the omitted pairs form a matching, it suffices that the average endpoint-part-size sum of the omitted pairs is at least \(t+2\) (with the empty matching immediate). More generally, suppose the missing degree of each vertex is at most \(\Delta\ge1\). The correction is at most \(k(\Delta-1)\), since \(\sum_{v,j}k_{v,j}=2k\). It suffices that the average part-size sum is at least \(t+\Delta+1\). These conditions bound arbitrary numbers of missing pairs, irrespective of the orientation elsewhere.
