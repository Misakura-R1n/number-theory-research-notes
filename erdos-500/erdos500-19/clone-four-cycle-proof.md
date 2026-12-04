# A tetrahedron-free extension through directed four-cycles

Fix an orientation $\Gamma$ of a complete multipartite graph. Let $U(\Gamma)$ contain the triples with no isolated vertex and no vertex of outdegree two. No restriction on directed four-cycles is imposed on $\Gamma$. Write $H\subseteq U(\Gamma)$ for a tetrahedron-free 3-graph. Define $T(n)$ as in [the complete multipartite bound](full-multipartite-proof.md).

**Theorem.** It suffices that, between some two largest parts of $\Gamma$, every nontrivial strongly connected component is a blow-up of the directed four-cycle. Then $|H|\le T(n)$ for all $n$. All orientations between the remaining parts are arbitrary.

For example the hypothesis holds if one of the two largest parts has at most two different rows in its adjacency matrix to the other. With two row types, the columns either send arcs to both row types, receive arcs from both, or belong to one of the two crossed types. Only the two crossed column types can lie in a directed cycle. They and the two row types form a blown-up directed four-cycle. Another consequence applies to a uniform template with no edges inside an individual type. If the pairs having neither repeated-type edge $iij$ nor $ijj$ form a matching and each other pair has exactly one repeated-type direction, merge the pairs of this matching into parts. Every valid triple in the template has neither an isolated vertex nor an outgoing fork in the resulting complete multipartite orientation. Every two parts have at most two row types apiece. This includes all positive integer blow-ups of such templates. When starting from a finite hypergraph, a repeated type must be realized at least twice or the corresponding template choices must be explicitly specified to guarantee validity under blow-ups.

## The charge for one component

Write the sizes round a directed four-cycle in order as $x,y,z,w$, with $x,z$ in its first part. Using one vertex from each block yields a tetrahedron in $U(\Gamma)$. At least one of its faces is missing from $H$. Any one deleted face accounts for at most $\max(x,y,z,w)$ such quadruples. Thus at least
\[
D=\min(xyz,yzw,zwx,wxy)
\]
triples supported on the component are missing. These contributions are disjoint between components.

For the finite counting proof, put $h=\lfloor n/3\rfloor$, or use any integer threshold required by the small-order argument. If $s$ is the size of all parts other than the two largest, let
\[
g(j)=\min_{j\le d\le j+s}\{\tbinom d2-hd+\tbinom{h+1}2\}.
\]
This has integer first differences and second differences in $[0,1]$. In particular $g$ is an affine function plus a sum of lower hinges $(t-j)_+$ with coefficients in $[0,1]$. For a proof, evaluate its explicit formula $\binom{(j-h)_+}2+\binom{(h-j-s+1)_+}2$ on the nonnegative integers. Every interval used below is finite.

Choose a topological order of the strongly connected components in the bipartite orientation. A vertex in the first part has a fixed contribution $b_0$ to its cross-degree from vertices of the second part in later components. The analogous offset for a vertex in the second part is $a_0$. Reorder the vertices *within* the four-block component using the acyclic interleaving that puts larger remaining labels first, labeling the first part from $a_0+x+z$ down to $a_0+1$ and the second from $b_0+y+w$ down to $b_0+1$. This order simultaneously minimizes the cost for every lower hinge. For adjacent opposite-side vertices the difference between the two orderings is the difference of two consecutive increments of the hinge, exactly as in equation (4) of the multipartite proof.

For a threshold $t$, put $U=\max(0,\min(x+z,t-a_0))$ and $V=\max(0,\min(y+w,t-b_0))$. Subtract any constant coming from a threshold that lies outside the degree interval in one part. The minimum acyclic hinge cost inside the component is then $UV$. To see this, regard its last $U$ first-part vertices and last $V$ second-part vertices as marked. Each pair of marked vertices contributes one unit upon deleting its later endpoint. Any extra cost would require an unmarked endpoint to be deleted after an opposite marked endpoint. The prescribed label order deletes all unmarked vertices ahead of marked vertices. If an entire part is marked, the clipping only subtracts the constant $|\text{part}|\cdot(t-\text{offset}-|\text{opposite part}|)_+$ with the appropriate threshold for its degree.

The difference between this acyclic minimum and the actual hinge cost is therefore
\[
h(U,V)=UV-x(V-y)_+-y(U-z)_+-z(V-w)_+-w(U-x)_+.
\]
Since $U\le x+z$, we have $z(V-w)_++w(U-x)_+\ge V(U-x)_+$. For $V>w$ this follows by multiplying $z\ge(U-x)_+$ by $V-w$. Also $x\ge\min(U,x)$. Consequently
\[
h(U,V)\le \min(U,x)\min(V,y)-y(U-z)_+
\le y\bigl(\min(U,x)-(U-z)_+\bigr).
\]
The right side is nonnegative and vanishes when $U=0$ or $U=x+z$. As $t$ traverses the integers, each intermediate $U$ occurs exactly once. The sum of the factor in parentheses is $xz$, since its value at $U$ counts pairs $0\le i<x$, $0\le j<z$ with $i+j=U-1$. The affine parts of the two cost sums agree because both operations preserve the cross-edge count. As the hinge coefficients are in $[0,1]$, the excess acyclic cost for $g$ is at most $xyz$. Rotating the names of the four blocks bounds it by $D$.

After doing this in every nontrivial component, the missing triples already counted pay for the entire increase to one acyclic order. Its cost is at least the unrestricted acyclic minimum (4). Equation (1) in the multipartite proof for $U(\Gamma)$ is an exact identity for every complete multipartite orientation. For $H$ its right side gains one for each allowed triple that is absent. The compensated inequality (4) is precisely the bound used later in that proof, including its small-order checks. This proves the theorem.

## A finite criterion that gives bounds for all equal blow-ups

Let the orientation between the two largest parts be the common $q$-fold blow-up of a fixed $a$-by-$b$ zero-one matrix. Write $r_i$ for its row outdegrees and $c_j$ for its column outdegrees in the bipartite orientation. At threshold $t$ from $0$ through $\min(a,b)$, define
\[
h(t)=t^2-\sum_i(t-r_i)_+-\sum_j(t-c_j)_+.
\]
For higher thresholds, the acyclic-minus-actual hinge cost is nonpositive. If the base matrix has at least $\sum_{t=1}^{\min(a,b)-1}h(t)_+$ directed rectangles with pairwise disjoint three-vertex faces, then every $q\ge1$ satisfies the Turán bound. Any one base rectangle forces $q^3$ omitted faces in its blow-up. As its four face types are disjoint from the others, the charges add.

For the hinge cost, its positive deficit at the integer level $j$ in the blow-up is $q^2 h(j/q)_+$. On each unit interval of the base, $h$ is convex because all degree breakpoints are integers and its quadratic term is $t^2$. Its positive part is also convex. The endpoint positive deficits at $0$ and $\min(a,b)$ vanish. Summing the linear chord upper bounds on the $1/q$ grid therefore gives at most $q^3\sum h(t)_+$. This pays the acyclic cost as in the preceding theorem. Equivalently, the finite packing criterion is sufficient in every order. A fractional packing also suffices when its total weight exceeds or equals the deficit.

Every matrix in each of the formats $4\times4$, $4\times5$ and $5\times5$ passes the integral criterion. There are respectively 317, 1,053 and 5,624 row-and-column permutation classes; direction reversal was not used. The independent checker recomputes all deficit scores, enumerates each permitted rectangle, tests disjointness of their three-vertex faces, and checks complete coverage of all row-sorted binary matrices. The certificates use 546, 2,424 and 24,304 rectangles in total.

~~~powershell
python verify_rectangle_base.py rectangle-base-4x4.json.gz rectangle-base-4x5.json.gz rectangle-base-5x5.json.gz
~~~


The [width reduction and complete small-side certificates](rectangle-arbitrary-width.md) extend the packing result to every matrix with at most five rows or at most five columns, for arbitrary size of the other side. The same note gives two further structural sufficient conditions valid in every dimension and an exact mixed-cover formula.

## Examples outside the whole FDF family

The smallest example recorded here has [seven vertices and fifteen edges](clone-nonfdf-general-7.json). It is obtained by retaining seven specified vertices of the twelve-vertex construction and then deleting three edges. Deleting any further one of its remaining edges allows an FDF embedding. Its nonembedding certificate uses 63 variables and 384 clauses, and also passed external DRAT checking.

[An eight-vertex example](clone-nonfdf-general-8.json) has 29 edges and [a twelve-vertex example](clone-nonfdf-general-12.json) has 112. Both have the matching-of-missing-pairs representation above. Each has an independently checked certificate that no orientation of any underlying graph takes it into the usual induced-directed-four-cycle-free FDF construction. The constraint formula has one of three states at every unordered pair, excludes a double outward fork or an isolated vertex on each required triple, and forbids every induced directed four-cycle. The option for arbitrary underlying graphs imposes no transitivity of missing edges. The eight-vertex formula has 84 variables and 706 clauses, and the twelve-vertex formula has 198 variables and 3906 clauses. Both DRAT proofs return VERIFIED in the sibling certificate checker. Blow-ups containing the example as an induced subgraph also have no such FDF embedding, by heredity. The examples fall below the proposed Turán bound.

~~~powershell
python clone_fdf_boundary.py 8 1 --general
python clone_fdf_boundary.py 6 2 --general
../erdos500-14/cert-chain-3-14/drat-trim.exe clone-nonfdf-general-8.cnf clone-nonfdf-general-8.drat
../erdos500-14/cert-chain-3-14/drat-trim.exe clone-nonfdf-general-12.cnf clone-nonfdf-general-12.drat
~~~

## Direct pair cloning

For vertices $u,v$, put $W=V\setminus\{u,v\}$ and denote the two link graphs restricted to $W$ by $A,B$. Write $S$ for the codegree neighborhood of $uv$. With both links on $W$ fixed to $A$, choosing the pair neighborhood $T$ gives a tetrahedron-free graph exactly when $T$ is independent in $A$. The four-sets containing exactly one clone inherit the original link restriction, and a four-set containing both clones forms a tetrahedron exactly at an edge of $A[T]$. The best edge gain for that directed cloning is $|A|-|B|+\alpha(A)-|S|$.

The 16 stored 18-vertex Kostochka models all resist cloning at fixed edge count. On each model every directed cloning of non-twins has strictly negative best gain. For each existing twin pair, the maximum independent set is unique and equals its present pair neighborhood. Hence every nondecreasing operation of this form leaves that particular model unchanged. The word RRBRBR has just three existing twin pairs. [Computation](clone_pairs.py) · [Full table](clone-pairs-18.json)

Razborov's treatment of the induced-four-cycle-free Fon-der-Flaass construction supplies the background definition. [Primary source](https://arxiv.org/abs/1008.4707)
