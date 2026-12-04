# A finite bound for complete multipartite Fon-der-Flaass constructions

Let \(\Gamma\) be an orientation of a complete multipartite graph with no induced directed four-cycle. Put a triple in \(H\) when it contains no isolated vertex of \(\Gamma\) and no vertex of outdegree two in the induced triple. For every \(n\), the greatest possible size of \(H\) is
\[
T(n)=ABC+\binom A2 B+\binom B2 C+\binom C2 A,
\quad (A,B,C)=(\lfloor n/3\rfloor,\lfloor(n+1)/3\rfloor,\lfloor(n+2)/3\rfloor).
\]
The balanced cyclic orientation of three parts attains this value by counting the four types of triples. Each \(H\) is tetrahedron-free by the Fon-der-Flaass construction. The literature gives the asymptotic extremal density for this family. Here the argument is a finite counting bound. The research desk quantifies over all tetrahedron-free 3-graphs. [Razborov, Theorem 2.3](https://arxiv.org/abs/1008.4707) · [Erdős problem 500](https://www.erdosproblems.com/500)

For a direct check of tetrahedron-freeness, suppose all four triples on four vertices lie in \(H\). Every vertex must have undirected degree at least two within those four, since two non-neighbors and the vertex would give a triple containing an isolated vertex. Every outdegree is at most one. The degree sum forces exactly four arcs, undirected degree two and outdegree one at each vertex. These arcs form an induced directed four-cycle, contrary to the assumption.

The integer polynomial expansion, the lower bound in the two-large-part case outside its one exception, and the uniform loss bound in the split case are checked in Lean. The graph counting and ordering arguments are given below. [Lean arithmetic lemmas](MultipartiteArithmetic.lean)

## Counting missing triples

Write \(w_i\) for the part sizes, \(d_v\) for outdegrees, \(M=\binom n2-\sum_i\binom{w_i}2\) for the number of arcs, and \(F=\binom n3-|H|\). A triple with an isolated vertex must lie entirely in one part. A triple with a vertex of outdegree two is counted once at its unique such vertex. Consequently
\[
F=\sum_i\binom{w_i}3+\sum_v\binom{d_v}2.
\]
For integer \(h\ge0\) let \(\phi_h(w)=\binom w3-h\binom w2\) and \(G_h(d)=\binom d2-hd+\binom{h+1}2\). The latter is nonnegative and vanishes at \(d=h,h+1\). Since \(\sum_v d_v=M\),
\[
F=h\binom n2-n\binom{h+1}2+\sum_i\phi_h(w_i)+\sum_v G_h(d_v).
\tag{1}
\]
Write \(n=3t+r\), \(0\le r\le2\). In the balanced cyclic example every degree is \(t\) or \(t+1\), so the first three terms in (1) with \(h=t\) give exactly \(F_0=\binom n3-T(n)\).

In polynomial identities below \(P(z)=z(z-1)(z-2)/6\) also for negative \(z\). The finite difference formula
\[
\phi_h(h+z)=\phi_h(h)+z\,[\phi_h(h+1)-\phi_h(h)]+P(z)
\tag{2}
\]
holds identically. Further,
\[
\phi_h(u+v)-\phi_h(u)-\phi_h(v)=uv((u+v-2)/2-h).
\tag{3}
\]

## Two large parts

Take the two largest parts of sizes \(a\ge b\) and set \(s=n-a-b\). Between these parts the orientation has a topological order. A shortest directed cycle in a complete bipartite orientation, if it exists, has length four: a chord shortens any longer cycle. That four-cycle would be induced. Read a topological order from sources to sinks. At an occurrence whose opposite part still has \(j\) vertices, the full degree belongs to \([j,j+s]\).

Define \(g(j)=\min_{j\le d\le j+s}G_h(d)\). It is a discrete convex function. With \(\binom{z_+}2=\binom{\max(z,0)}2\), it is
\[
g(j)=\binom{(j-h)_+}2+\binom{(h-j-s+1)_+}2.
\]
The least possible sum of these costs over the order is
\[
(a-b)g(b)+\sum_{j=1}^{b}[g(j)+g(j-1)].
\tag{4}
\]
Indeed, label the vertices of each part in reverse order of occurrence by its size down to one, so the next label is the number remaining in that part. When the two next labels are \(i,j\), the cost difference between choosing the first part then the second, and choosing the second then the first, is
\((g(j)-g(j-1))-(g(i)-g(i-1))\). An adjacent inversion of decreasing label order can therefore be sorted without increasing cost. The sorted order gives (4).

First suppose \(s\le b\). Group the smaller parts into a single term \(\phi_t(s)\). This gives a lower bound by (3), as \(s\le t\). Write \(a=t+x,\ b=t+z,\ s=t-y\), where \(x,y\ge0\), \(z\ge-y\) and \(x+z-y=r\). In (4) keep just the cost of a degree below \(t\). If \(b\ge y\), summing the triangular numbers gives \(y(y+1)(2y+1)/6\). If \(b<y\), put \(d=y-b>0\). The truncated sum loses \(d(d+1)(2d+1)/6\) and the first term in (4) contributes \((a-b)d(d+1)/2\). This compensates the loss since \(a-b\ge d\ge(2d+1)/3\).

By (1) and (2), affine terms cancel against the balanced sizes. The resulting inequality is
\[
F-F_0\ \ge\ P(x)+P(z)+P(-y)+y(y+1)(2y+1)/6
=P(x)+P(z)+P(y+1).
\tag{5}
\]
If \(z\ge0\) this is nonnegative. If \(z=-u<0\), then \(y\ge u\) and \(x=r+y+u\ge2u\). For \(u\ge2\), the right side is at least \(\binom{2u}3-\binom{u+1}2\ge0\). For \(u=1\), either \(y\ge2\) or \(x\ge3\) compensates \(P(-1)=-1\). The remaining case has \(r=0\) and \((a,b,s)=(t+2,t-1,t-1)\). Set \(h=t-1\) in (1), use (3) for the small parts, and drop the nonnegative \(G_h\). The balanced degrees are \(t=h+1\); the deviations from \(h\) in (2) are \((3,0,0)\) against \((1,1,1)\). The lower bound exceeds \(F_0\) by \(P(3)=1\).

## When the remaining parts together exceed the second part

For \(n\le2\) there are no triples. Hence take \(t\ge1\). The function \(\phi_t\) is discretely concave on the integers from 0 through \(t+1\), since its second forward difference at \(j\) is \(j-t\). Among bounded parts of fixed sum, transferring one unit from a smaller part to a larger part, within that range, does not increase their sum of \(\phi_t\).

If the largest part is at most \(t\), the decreasing rearrangement of \((t,t,t,r)\) majorizes the original vector. In the small case \(t=1,r=2\) its largest entry is two and still belongs to the interval of concavity. The first three terms of (1) consequently exceed or equal \(F_0\), because the difference is \(\phi_t(r)-r[\phi_t(t+1)-\phi_t(t)]\ge0\) for \(r=0,1,2\).

Suppose \(a>t\) and \(s>b\). Put \(n-a=2h+e\) with \(e=0,1\). Then \(h\le t\), \(2b<2h+e\) and there are at least three remaining parts. Their sizes are majorized by \((h,h+e-1,1)\): the largest is at most \(h\), and the sum of the two largest is at most \(2h+e-1\). All entries lie in the interval of concavity. Hence their contribution is at least the sum of \(\phi_t\) on this vector.

Write \(u=t-h\), \(x=a-t=2u+r-e\), \(j=h+e-1\). Combining the last two pieces of the vector would change their cost by \(\phi_t(j+1)-\phi_t(j)\); keeping them split gives a gain \(j(2t-j+1)/2\ge t\) since \(1\le j\le t\). After that comparison the three sizes are \((a,h,h+e)\). By (2) their difference from the balanced contribution equals
\[
P(x)-\binom{u+2}3-\binom{u-e+2}3 .
\tag{6}
\]
This is at least \(-4\). For \(u=0\) it is nonnegative. For \(e=0\), replacing \(x\) by \(2u\) gives \(u^2(u-3)\). For \(e=1\) and \(u\ge1\), replacing \(x\) by \(2u-1\) gives \((2u^3-9u^2+7u-2)/2\). Its first three values are \(-1,-4,-4\), and at \(u=4+v\) it is \(v^3+15v^2/2+31v/2+5\). The splitting gain \(t\ge4\) pays for (6), proving \(F\ge F_0\).

## The small splitting gains

If \(t<4\), the same expressions suffice. For \(e=0\) we have \(h\ge2\), hence \(u=1\) gives \(t\ge3\) against a possible deficit of two, and \(u=2\) already implies \(t\ge4\). For \(e=1\), \(h\ge1\). Thus \(u=1\) costs at most one, and \(u\ge3\) implies \(t\ge4\). For \(u=2,t<4\), necessarily \(t=3,h=1\). The splitting gain is three. If \(r\ge1\) then \(x\ge4\), improving (6) by at least three over its value at \(x=3\). The sole remaining partition has \(r=0,n=9\) and sizes \((6,1,1,1)\). Its first summand in the formula for \(F\) is 20, and its nine degrees sum to 21. The minimum of their binomial sum is 15, attained by six twos and three threes. This gives \(F\ge35>30=F_0\). The argument now covers every order without a computational assumption.

## Computational cross-check

For \(n=0\) the conclusion is immediate. For \(1\le n\le11\) the following finite check uses just the degree sum and (4). For each integer partition, first minimize \(\sum_v\binom{d_v}2\) over nonnegative degrees of sum \(M\) by taking the two nearest integers to \(M/n\). If this does not suffice, test the integer thresholds \(0\le h\le n\) in (1), adding (4). The numbers of partitions requiring this extra test, in order, are \(0,0,0,1,1,1,3,3,2,5,5\). Every test closes. The one-part case has \(H\) empty.

```powershell
python multipartite500.py 1 2 3 4 5 6 7 8 9 10 11
```

The proof also bounds every subgraph of a member of this family. It imposes no bound on the number of parts or the size of a part.

## Part sizes at equality

For \(t\ge5\) equality forces exactly three nonempty parts. The possible decreasing deviations from \(t\) are

| \(r\) | Deviations |
|---|---|
| 0 | \((0,0,0),(1,0,-1)\) |
| 1 | \((1,0,0),(2,0,-1),(1,1,-1)\) |
| 2 | \((1,1,0),(2,0,0),(2,1,-1)\) |

In the \(s>b,a>t\) case the gain is at least \(t-4>0\). In the \(a\le t\) case with \(r>0\), the baseline difference is positive. If \(r=0\), strict concavity on \([0,t]\) forces three equal sizes for equality there. In the \(s\le b\) case, (3) is strict if two positive small parts were combined. With \(z\ge0\), (5) forces \(x,z\le2,\ y\le1\). With \(z=-u<0\), the bound for \(u\ge2\) is strictly positive. For \(u=1\) the only further possible equality case, after excluding the exceptional partition with \(r=0\), is \(r=1,x=3,y=1\).

That extra case has sizes \((t+3,t-1,t-1)\). By (1) and (2) equality would require \(\sum_vG_t(d_v)=1\). In the topological word for the large and either small part, the last vertex has degree at most \(t-1\). It must therefore be the unique vertex \(v\) contributing one, with degree exactly \(t-1\). Both choices of the small part give this same last vertex, so \(v\) belongs to the large part and has no outgoing arc toward either small part. This gives \(d_v=0\), a contradiction.

The balanced rows are attained by cyclic orientation. The five unbalanced rows have finite seeds at \(t=2\) in [equality-clones.json](high16-triangle/color-covers/equality-clones.json). Here is a reproducible description. In each of the three matrices a 1 means an arc in the indicated direction and a 0 means an arc in the opposite direction. A slash separates rows. The first vertex of each part is marked.

| Sizes | \(A\to B\) | \(B\to C\) | \(C\to A\) |
|---|---|---|---|
| \((3,2,1)\) | 11/00/11 | 1/1 | 101 |
| \((4,2,1)\) | 11/00/01/11 | 1/1 | 1001 |
| \((3,3,1)\) | 101/000/001 | 1/0/1 | 100 |
| \((4,2,2)\) | 11/11/11/00 | 10/10 | 1110/0000 |
| \((4,3,1)\) | 101/000/001/111 | 1/0/1 | 1001 |

The rows of each matrix have nested supports. Formula (1) or direct counting gives \(T(n)\) in each seed. Every vertex has exactly one outgoing arc toward the three marked vertices; each marked vertex has degree \(t\) or \(t+1\). Clone each marked vertex once in its own part with the same adjacencies as its original. This preserves the chain property, adds one to every old degree, and gives each clone one more outgoing arc than its original had before enlargement. The marked set retains the stated properties. Equation (2) shows that the size-dependent difference from the balanced example is unchanged, and \(G_{t+1}(d+1)=G_t(d)\) for all old vertices. Each new vertex contributes zero. Thus equality propagates to every larger \(t\).
