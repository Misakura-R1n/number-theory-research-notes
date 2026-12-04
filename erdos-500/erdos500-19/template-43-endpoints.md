# Endpoint reduction for the four-type pattern (43,13)

Let T(m) be the balanced cyclic three-part count and Q(m)=binom(m,2). The ratio T(m)/Q(m) is nondecreasing for m≥2. To see this without residue calculations, take the balanced m-point extremal FDF construction and duplicate a vertex of maximum hypergraph degree within its part. The duplication preserves the absence of induced directed four-cycles and creates at least 3T(m)/m new triples. By the finite complete multipartite bound, T(m+1)≥(1+3/m)T(m). For m≥3 the right side is at least (m+1)T(m)/(m−1); the initial T(2)=0 also suffices.

Fix C≥0 and set f(j)=T(j)−C Q(j). For every 0≤j≤Y we have

$$f(j)\leq\max(0,f(Y)).$$

Indeed f(0)=f(1)=0. For other j where f(j)>0, both nonnegative factors Q(j) and T(j)/Q(j)−C increase with j.

In pattern (43,13) the score with Y=B+D is

$$S(A,Y,C)+f(D),\qquad
S(A,Y,C)=AYC+Q(A)Y+Q(Y)C+Q(C)A.$$

At the first endpoint, S is a complete three-part cycle and has at most T(A+Y+C) edges. The other endpoint is

$$AYC+Q(A)Y+Q(C)A+T(Y).$$

This is the three-type path C→A→Y, with its transversal present and with a recursive extremal graph inside its sink Y. It lies in the established three-type bound. Both endpoint estimates therefore apply to every intermediate positive weight D, independently of the size of C.
