# Threefold periodic lifts and the horizontal-translation cut

The frozen cut `L-no-three-in-line-cut-40c8af1a1302be5846d0f218` asks for three points in every column and a nonvertical triple weight at most ((27/16-ε)n²) on unbounded grids. The weight is the sum, over the (n) cyclic horizontal shifts, of the number of ordinary collinear triples outside a single column after that shift. This note gives a necessary condition on a family of candidates. It leaves the unrestricted cut open.

Fix an odd prime (p≥5), (n=3p), and a permutation (f) of the residues modulo (p). Place a point at every ((x,y)) with (0≤x,y<n) and (y≡f(x)\pmod p). There are three points in each column and each row. For a primitive direction ((a,b)), let (D_{a,b}) count unordered pairs of distinct points of the graph of (f) over the field that lie on a common line in direction ((a,b)). Write (D_1=D_{1,1}+D_{1,-1}) and (D_2=D_{1,2}+D_{1,-2}+D_{2,1}+D_{2,-1}). Then its weight satisfies

```
W ≥ (5/3) n² + n (20 D₁ + 4 D₂).
```

To verify the estimate, fix any horizontal shift. Each base point still gives the nine integer points ((s+pi,t+pj)) with (0≤i,j≤2), for some (0≤s,t<p). Each horizontal line contributes one triple. Each of the two diagonals contributes one triple within each of the (p) separate nine-point blocks. These give (n+2p) triples.

For a residue pair counted by (D_{a,b}), intersect its two nine-point blocks with the parallel lines (ay-bx=c). On the first block their populations are given by the function (h(u)=\#\{(i,j)\in\{0,1,2\}²:aj-bi=u\}). Those of the second block are (h(u-v)), with an integer (v) satisfying (|v|<|a|+|b|), since the two base points use residues in ([0,p)). Count the triples taking points from both blocks via

```
M(v) = Σᵤ [C(h(u),2) h(u−v) + h(u) C(h(u−v),2)].
```

For either diagonal, (M(0)=26) and (M(1)=M(-1)=20). In the four other directions the values for (|v|=0,1,2) are (8,4,6). Reflection or swapping axes gives the same count. Each such triple has a unique unordered pair of residue blocks and a unique ordinary direction. The residue collision counts are invariant under the horizontal shift. Summing the lower bound over the (n) shifts proves it.

In particular, a successful threefold lift must satisfy (20D_1+4D_2<n/48), and thus (D_1<p/320). For the inversion permutation (f(0)=0, f(x)=c/x), (c≠0), the nonzero pairs in either diagonal direction correspond to pairs (r,t) with (rt=c) or (rt=-c). Each involution has at most two fixed points among the (p-1) nonzero residues. Thus (D_1≥p-3), giving (W/n²≥5/3+20(p-3)/(3p)). This excludes every field size (p≥5) and every nonzero (c), including choices depending on (p).

The seven directions alone do not exclude all permutation lifts. For all sufficiently large (p), take a linear permutation whose slope avoids the six listed nonhorizontal slopes. Its (D_1,D_2) vanish; triples in further directions must be counted to decide its full weight.
