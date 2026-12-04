# Four translated parabolas and ordinary collinear triples

The archived finite row-count table covers the 28 primes from 5 through 113. For each prime its last two columns are the minimum and maximum numbers of unoccupied rows over offsets $(0,1,u,v)$ with $2\le u<v<p$, for both square classes of the common coefficient. Run `python check_parabola_rows.py` to check all entries. [Finite row counts](four-parabola-row-check.txt)

The frozen statement is saved in [the official task record](96cb2e179e5c84ee1f38d4dd.json). Write $h$ for a nonresidue modulo $p$. Its $4p$ sites have integer coordinates $(x,[x^2+jh]_p)$ for $0\le x<p$ and $0\le j<4$. A cap is a set with no three ordinary collinear points.

## The slope restriction and ranking

The statement is equivalent to the existence of $\delta>0$ and unbounded primes $p\equiv1,49\pmod{120}$ for which some such carrier contains a cap of size at least $(3/2+\delta)p$.

To see this, suppose three sites are on an ordinary nonvertical line with primitive integer direction $(a,b)$, $a>0$. In increasing order of $x$ their horizontal increments are $ua,va$ for positive integers $u,v$. Their labels are $j_1,j_2,j_3$. The collinearity relation, reduced modulo $p$, gives

$$
(u+v)uv a^2=h\big[(u+v)j_2-vj_1-uj_3\big].
$$

If $(K+2)a\ge p$, then $(u+v)a\le p-1$ implies $u+v\le K+1$. All of $u,v,u+v$ are nonzero modulo $p$ and square by the task hypothesis. The bracket has absolute value at most $3(K+1)\le6K$. If it vanishes modulo $p$ the left side is nonzero. Otherwise it too is square, so multiplication by $h$ gives a nonresidue. Thus all triples must have a primitive direction among those checked by the task, except vertical lines which are already capped at two selected sites.

Deleting the exceptions leaves a cap: the earliest member of a purported triple in the injective order would have two later members on the same line. Conversely, extend any cap on the carrier to exactly two sites per column, which is possible because the original cap already has at most two per column and the four labels are distinct. Declare every added site exceptional and rank all added sites before the cap. The exception budget is precisely the size threshold above. This argument works with $K=1$ when the six nonzero signed integers of either sign through 6 are squares. Quadratic reciprocity gives exactly $p\equiv1,49\pmod{120}$ for $p>5$; smaller primes cannot supply the required nonresidue and squares. For $K>1$ the hypotheses already include the $K=1$ conditions.

## Independent and identically distributed two-label choices

Suppose the two labels in each column are sampled independently across columns, from any common distribution on the six pairs. The distribution may depend on $p$ and $h$. Write $\pi_j$ for the probability of selecting label $j$, so $\sum\pi_j=2$. Let $F$ be the sum over horizontal rows of the excess of the selected row population over two, truncated below by zero. Every successful ranking requires $F\le(1/2-\delta)p$.

For an ordinary row $y$ outside the four tangencies, each label with nonzero square $y-jh$ gives two possible points in distinct columns. Different active labels also use disjoint columns. In a uniformly chosen row the four indicator bits for active labels converge to independent fair bits, uniformly in $h$. In fact rescaling by $h$ makes them four consecutive Legendre signs with the same sign reversal. Expanding the indicator of a fixed word and applying the squarefree-polynomial character sum bound gives an error $O(\sqrt p)$ in the row count, uniformly for every word. [Burgess, Lemma 2 and the character-sum method](https://www.cs.umd.edu/~gasarch/TOPICS/res/burgess.pdf)

Thus the limiting row population $R$ is the sum of four independent variables. For label $j$ its variable vanishes with probability $A_j=1-\pi_j+\pi_j^2/2$ and is one with probability $B_j=\pi_j(1-\pi_j)$. Since $\mathbb E R=2$,

$$
\mathbb E (R-2)_+=\mathbb E(2-R)_+
 =2\prod_j A_j+\sum_j B_j\prod_{i\ne j}A_i \ \ge\ \tfrac12.
$$

Here is an exact certificate of the last inequality. Sort the four marginals in descending order. The ordered polytope has the five vertices

$$
(1,1,0,0),\ (1,1/2,1/2,0),\ (1,1/3,1/3,1/3),\
(2/3,2/3,2/3,0),\ (1/2,1/2,1/2,1/2).
$$

At a vertex all interior coordinates must form one equal run; two distinct interior runs could be perturbed in opposite directions while preserving their sum and order. This and the endpoint runs give the list. Substitute any convex combination of these vertices into twice the displayed expression minus one, homogenize to degree eight and multiply by $72^4$. Among its 495 possible monomials in the five nonnegative weights, 494 have strictly positive integer coefficients. The only zero coefficient belongs to the eighth power of the first weight. [Independent integer coefficient check](parabola96_certificate.py)

For fixed $\delta>0$ the success probability is at most $\exp(-(\delta-o(1))^2p/2)$. Indeed $\mathbb E F\ge p/2-O(\sqrt p)$, uniformly over the distributions, and changing a column changes $F$ by at most two. The bounded differences inequality applies even if the ranking is chosen after seeing the entire sample. For the uniform choice of pairs, the limiting deletion proportion is $1125/2048$, so even the relaxed exception threshold $p/2$ has exponentially small success probability.

For a fixed deterministic pair of labels the horizontal obstruction alone is exact up to one point. The rows with four sites are those where both shifted values are nonzero squares. Their difference is a nonresidue, since all signed label differences are small squares. The standard quadratic correlation sum is $-1$, and the two possible zero terms both vanish in the indicator product. Thus there are $(p-1)/4$ such rows. At least $(p-1)/2$ deletions are required.

## Coordinating the twin columns

For one elementary construction pair $x$ with $p-x$, outside $x=0$, and choose complementary label pairs in each pair of columns. Each available nonzero square root pair then contributes exactly one selected point for each active label. The row occupancy converges to $\mathrm{Bin}(4,1/2)$, and the total horizontal excess is $(3/8+o(1))p$ for every choice of the complementary pairs. Meeting the task would require controlling the additional oblique triples within the remaining budget of $(1/8-\delta+o(1))p$.

For context the largest possible size with only the horizontal and vertical caps enforced is $(7/4+o(1))p$, uniformly in $h$. After normalizing rows by $h$, each twin pair gives a start $z=x^2/h$ among the nonzero nonresidues. It supplies up to four points in consecutive cyclic rows $z,z+1,z+2,z+3$. The single $x=0$ column changes the optimum by at most two. A bipartite flow from starts to rows has source capacities 4, start-to-row capacities 2, and final row capacities 2. Divide all capacities by two and use integral maximum flow. Each start now supplies two jobs, each row accepts one, and an assignment of a job to a row is realized by taking both twin points there.

On a linear interval schedule jobs greedily into their earliest free slot at or after release subject to the four-slot window. An exchange with a later-release job justifies greediness since release times and deadlines increase together. With $Q$ the backlog after the previous slot, a nonresidue sends $Q$ to $\min(3,Q+1)$ and a residue sends it to $\max(0,Q-1)$. A slot is unused only at $Q=0$ with no new jobs. For independent fair signs the reflecting walk on $\{0,1,2,3\}$ has uniform stationary law, so the utilized fraction is $7/8$. To pass to the Legendre sequence, sum over all cyclic windows of fixed length $H$. Cross-boundary jobs affect at most three accepted slots per boundary, and the optimal output on a window changes by at most three when its initial backlog changes. Every fixed sign word has frequency $2^{-H}+O_H(p^{-1/2})$ by the same character bound; the exceptional residue zero affects only $O(H)$ windows. First take $p$ to infinity and then $H$ to infinity to recover the stationary utilization. Doubling the jobs gives the claimed $7/4$.

The December 2026 preprint by Kamenetsky proves a super-polylogarithmic additive excess for a different family of sides. It does not supply the fixed positive linear margin required here. Neither the axis construction nor the random obstruction settles whether some coordinated subset avoids all oblique triples. [Preprint](https://arxiv.org/abs/2612.02903)
