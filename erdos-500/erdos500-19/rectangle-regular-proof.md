# The mixed-cover bound for every regular square matrix

Let $M$ be an $N\times N$ zero-one matrix with exactly $d$ ones in every row and column, for any $0\le d\le N$. An alternating rectangle is a two-by-two submatrix with diagonally opposite ones. A face of a rectangle is a set of any three of its four row and column vertices. Every face cover of all alternating rectangles has size at least the positive-hinge bound $D$ of the arbitrary-width note. The half-degree case $N=2s,d=s$ is developed first. It has $D=(2s^3+s)/3$ and an explicit lower bound of $(2/3+1/15000)s^3$ on its fractional packing weight for every $s$. The section on varying the regular degree proves the theorem for the other cases.

## Fractional packing

For each pair of rows write $u$ for half their Hamming distance, and for each column pair write $v$ for its half distance. For a rectangle on these pairs assign weight $1/\max(u,v)$. A face using both rows belongs to exactly $u$ alternating rectangles because the two opposite patterns each occur $u$ times. A face using both columns belongs to exactly $v$ rectangles. Hence the total weight $W$ is a lower bound on every cover, including mixed covers.

Let $p,q$ be the probability distributions of $z=u/s$ and $w=v/s$ on uniformly chosen ordered pairs of rows and columns, respectively, including repetitions. Both have mean $1/2$. For example, the expected Hamming distance between two rows is $s$ since in every column the probability of distinct bits is $1/2$. For each distribution the third centered sign moment is nonnegative. To see this, write $X_{ij}\in\{-1,1\}$ for the cell signs. Then $1-2z=(2s)^{-1}\sum_j X_{ij}X_{kj}$, and on averaging its cube over $i,k$ we obtain

$$\frac{1}{(2s)^5}\sum_{j,l,m}\left(\sum_i X_{ij}X_{il}X_{im}\right)^2\ge0.$$

Place mass $1/(2s^4)$ at $(z,w)$ for every alternating rectangle and call the resulting measure $\gamma$. Its marginals are $z^2 p(dz)$ and $w^2 q(dw)$. Indeed each unordered pair of rows belongs to $u^2$ rectangles, while its mass in $p$ is $1/(2s^2)$. Thus

$$\frac W{s^3}=2\int\frac1{\max(z,w)}\,d\gamma.$$

Set $f(x)=\min(2/3,1/x-2/3)$ for $x>0$ and $f(0)=2/3$. The residual $e(z,w)=1/\max(z,w)-f(z)-f(w)$ is nonnegative. For example, if $z\ge w>0$, bound $f(z)$ by $1/z-2/3$ and $f(w)$ by $2/3$. Write

$$g(x)=4x^2 f(x)+2/3-(8/3)x-(2/3)(1-2x)^3.$$

Direct expansion gives $g(x)=(4/3)x(1-2x)^2$ on $[0,3/4]$ and $g(x)=(16/3)x(1-x)^2$ on $[3/4,1]$. In particular $g\ge0$ with zeros just at $0,1/2,1$. Substitution of the two marginals gives the identity

$$\frac W{s^3}-\frac23=2\int e\,d\gamma+\frac12\int g\,d(p+q)+\frac13\int(1-2x)^3\,d(p+q).$$

Each term on the right is nonnegative, so $W\ge2s^3/3$ for every $s$.

## Exclusion of equality and near equality

Suppose there is a sequence of matrices with $W/s^3\longrightarrow2/3$. Along a subsequence their measures $p,q,\gamma$ have weak limits on the compact interval and its square. Their masses are bounded and the marginal identities pass to the limit. The three nonnegative terms above tend separately to zero. Continuity of $g$ forces both limiting distributions to be supported on $\{0,1/2,1\}$. Their means force the mass at zero to equal the mass at one in each. The second moments coincide, since each equals the total mass of $\gamma$. Therefore both limiting distributions have the same mass $t$ at one.

The limiting marginals of $\gamma$ give zero mass to zero, so $\gamma$ is supported on $\{1/2,1\}^2$. On the two diagonal points of that set $e$ is continuous and strictly positive. Since $\int e\,d\gamma$ tends to zero, the limiting measure is supported on $\{(1/2,1),(1,1/2)\}$. As the two marginals coincide, their masses at $1/2$ and at $1$ must now agree. This gives $t=(1-2t)/4$, or $t=1/6$.

To exclude this apparent equality configuration, fix $\eta=1/1000$ and take the sets $R,C$ of unordered row and column pairs with normalized half distance greater than $1-\eta$. The preceding limits imply $|R|/s^2, |C|/s^2\to1/3$. For each pair in $R$, its two rows agree at fewer than $2\eta s$ columns. These columns lie in at most $4\eta s^2$ unordered column pairs. For each pair in $C$ the corresponding estimate holds with rows and columns exchanged. Consequently at least

$$|R||C|-4\eta s^2(|R|+|C|)$$

of the combinations of pairs are alternating rectangles. Indeed a two-by-two matrix in which each of its two rows and each of its two columns has distinct entries must alternate. Dividing by $2s^4$ gives a strictly positive lower limit for the mass $\gamma$ assigns to $[1-\eta,1]^2$. This closed square has zero mass under the limiting measure. The contradiction proves a uniform $\epsilon>0$.

Finally, $h(t)=\min(t,2s-t)^2$ on $0\le t\le2s$. Summing the positive integer thresholds gives $(2s^3+s)/3$. The uniform gap covers the extra $s/3$ for sufficiently large $s$.

## Exact certificates for all orders

Fix a distance threshold $1-\eta$ and call a row or column pair high when its normalized distance is at least that threshold. Write $P,Q$ for their respective masses in the ordered distributions $p,q$. The counting argument above, using $|R|=2s^2P$ and $|C|=2s^2Q$, gives

$$\gamma(\mathrm{high},\mathrm{high})\ge 2PQ-4\eta(P+Q).$$

Take a constant $c>0$. If either mass is at most $c$, transpose the matrix if needed so that $P\le c$. This is the small branch. In the large branch $P,Q\ge c$, hence $2PQ\ge c(P+Q)$. Set $K_R(x)=1_{\mathrm{high}}(x)$ and $K_C(x)=0$ on the small branch. Set both functions to $(c-4\eta)1_{\mathrm{high}}(x)$ on the large branch. Write $I$ for the indicator of two high coordinates on the large branch, and $I=0$ on the small branch. Then $\int K_R\,dp+\int K_C\,dq-\int I\,d\gamma$ is at most $B$, where $B=c$ on the small branch and $B=0$ on the large branch.

Each certificate specifies seven rational numbers $(a_R,b_R,d_R,a_C,b_C,d_C,L)$ with $d_R,d_C,L\ge0$. Put $P_j(x)=a_j+b_jx+d_j(1-2x)^3-LK_j(x)$. The certificates verify $P_j(0)\le0$ and the rational pointwise bound

$$P_R(z)/z^2+P_C(w)/w^2+LI(z,w)\le 2/\max(z,w) \qquad(z,w>0).$$

Integrating against $\gamma$, using its two marginals, and adding the nonpositive omitted contributions at zero gives

$$W/s^3\ge a_R+a_C+(b_R+b_C)/2-LB.$$

This follows from the nonnegative third sign moments. The proof does not assume any pointwise restriction on an individual row or column pair beyond the regularity hypotheses.

For $3\le s\le110$ take $\eta=0$ and $c=1/16$. Each of the [finite rational duals](regular-dual-finite.json) gives $W>D-1$. The cover has integer cardinality, so it is at least $D$. For $s=1,2$, rounding $2s^3/3$ up suffices. For the remaining orders the [continuous rational duals](regular-dual-continuous.json) take $\eta=1/50$ and $c=1/10$. They certify the pointwise inequalities over the entire unit square. Their respective excesses over $2/3$ exceed $0.00007869$ and $0.00050503$. In particular their lower bounds exceed $D/s^3$ for $s\ge111$.

The independent checker uses only exact rational arithmetic for all acceptance decisions. The finite cases use ordered-coordinate prefix maxima to check every pair of possible half distances. For the continuous cases the checker splits into both coordinate orders and both sides of the high-distance threshold. It clears the nonnegative denominators, maps each domain to the unit square and bounds the resulting polynomial by its exact tensor Bernstein coefficients. Dyadic de Casteljau subdivision certifies all cases in a total of 279 terminal boxes. The search used SciPy to propose coefficients. The verification uses Python and SymPy and does not call the optimizer.

```powershell
python verify_regular_dual.py
```

## Varying the regular degree

Complementing every cell preserves the directed rectangle set and exchanges the two regular degrees $d,N-d$ in the deficit, so assume $d\le N/2$. If $d=0$ there is no positive gap. For $d>0$ and $N\ge4d$, the function

$$h(t)=t^2-N(t-d)_+-N(t-(N-d))_+$$

is symmetric under $t\mapsto N-t$, decreases on $[d,N/2]$, and is nonpositive on $[2d,N/2]$. Therefore $D\le2\sum_{t=1}^d t^2+2(d-1)d^2\le8d^3/3$. Every face belongs to at most $d$ rectangles, and an unordered row pair of half distance $u$ accounts for exactly $u^2$ rectangles. Since $\sum u=Nd(N-d)/2$, Cauchy gives a packing of weight at least $Nd(N-d)^2/(2(N-1))\ge 9d^3/2$ by assigning each rectangle weight $1/d$.

It remains to consider $N/4\le d\le N/2$. The middle quadratic $t^2-N(t-d)$ has minimum $N(d-N/4)\ge0$, so all thresholds are nonnegative and direct summation yields

$$D=Nd(N-d)-N(N^2-1)/6.$$

Put $s=N/2$, allowing half-integers, and $m=1-2d/N$. The packing of weight $1/\max(u,v)$ and all its marginal formulas continue to hold. Each of $p,q$ now has mean $(1-m^2)/2$, because each column and each row contains a fraction $d/N$ of ones. The cubic sign moments remain nonnegative by the same sum-of-squares identity. Thus the algebraic decomposition with $f,g,e$ gives

$$W/s^3\ge 2/3-(4/3)m^2,\qquad D/s^3=2/3-2m^2+1/(3s^2).$$

Whenever $N-2d\ge2$, the first expression is at least the second. When $N-2d=0$ the preceding section resolves all orders. When $N-2d=1$, the [odd-order finite witnesses](regular-dual-odd.json) cover $N=3,5,\ldots,221$. These use $c=\eta=0$. No pair has normalized distance one, so the small branch always applies. The checker evaluates the actual means and the exact support $z=2i/N$ for $1\le i\le\lfloor N/2\rfloor$, proving $W>D-1$. For odd $N\ge223$ use the same continuous certificates as above. Their objective at the actual mean is the half-degree objective minus $(b_R+b_C)m^2/2$. The checker verifies $b_R+b_C\le4$, so the loss is at most $2m^2$, exactly the reduction in the target $D/s^3$ from the half-degree formula. The $N=1$ cases both have $D=0$.

For the general regular-degree theorem $D$ is the centered deficit defined at a common threshold on both sides. For the half-degree case it also bounds independently shifted thresholds inside a component. Indeed $h(U,V)=UV-f_0(U)-f_0(V)$ with $f_0(x)=N(x-s)_+$. By $2UV\le U^2+V^2$, the positive part is bounded by half the sum of $h(U,U)_+$ and $h(V,V)_+$. Each clipped offset threshold traverses all interior integers exactly once, and the two endpoint positive deficits vanish. Summation bounds the total by $D$. This last argument applies whenever the row and column outdegree multisets coincide on a square component.

## Stability under variation of degrees

For any $2s$ square matrix let $E$ be the sum of $|d-s|$ over all row and column degrees. Changing at most $2E$ cells suffices to make the matrix regular. First adjust each row to size $s$. This costs its absolute deviation, and increases the sum of column deviations by at most the number of changes. Next pair a surplus column with a deficit column and move a one between these columns in some row. Such a row exists because the surplus column has larger degree. This preserves all row degrees and reduces the sum of column deviations by two at a cost of two cell changes. The resulting regular matrix differs from the original at at most $2E$ cells.

In its fractional packing the total weight of rectangles through any fixed cell is at most $2s$, by summing over the faces using that cell's column and its row together with one other row. Discarding all rectangles meeting changed cells costs at most $4sE$. One cell change affects its two directed degrees in opposite ways by one each. Thus every threshold $h(t)$ changes by at most one and $D$ changes by at most $2s$ per cell. The original matrix therefore has a packing with excess over its own $D$ of at least $\epsilon s^3-s/3-8sE$. This proves the bound, for example, for all sufficiently large $s$ with $E\le\epsilon s^2/16$.

The rational margins permit the explicit choices $s\ge100$ and $E\le s^2/240000$, since then $s/3\le s^3/30000$.
