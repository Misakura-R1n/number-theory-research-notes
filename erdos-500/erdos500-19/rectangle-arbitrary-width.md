# Directed rectangles with one side of size at most five

Consider a bipartite orientation represented by an $a\times b$ zero-one matrix. A row's outdegree $r_i$ counts its ones. A column's outdegree $c_j$ counts its zeroes. Let $D$ be the sum over $1\le t<\min(a,b)$ of the positive parts of

$$h(t)=t^2-\sum_i(t-r_i)_+-\sum_j(t-c_j)_+.$$

A directed rectangle consists of two rows and two columns forming a checkerboard. Its four faces are all the triples of its four vertices. When $\min(a,b)\le5$, there exist $D$ directed rectangles with pairwise disjoint sets of faces. In particular every set of faces meeting every directed rectangle has size at least $D$. The preceding hinge argument in [the mathematical note](clone-four-cycle-proof.md) proves the corresponding bound for all common integer blow-ups of such matrices.

## Width reduction

Exchange the two sides if necessary, replacing the matrix by its complemented transpose. This preserves all the directed outdegrees up to relabeling. Assume $a\le b$. While $b>a$, delete a column if every row having a one there has degree at least $a$. For all thresholds in the definition of $D$, the row deficits stay fixed since each changed degree remains at least $a-1$. All other columns retain their degrees. Removing a column thus weakly increases every $h(t)$. A face-disjoint packing at termination is still a packing in the original matrix and suffices for its original $D$.

At termination either we have a square or every column contains a one in some row of degree at most $a-1$. Denote the number of such rows by $\ell$. Every column can be charged one of those incidences, hence $b\le\ell(a-1)\le a(a-1)$. Relabel the low-degree rows first. Each of the $2^a-1$ nonzero column types is specified by its set of ones. Types disjoint from the first $\ell$ rows have multiplicity zero. Each other type has multiplicity at most $a-1$, and the total incidence per low-degree row is at most $a-1$. Those bounded type multisets, subject to the remaining rows having degrees at least $a$, contain every nonsquare kernel. A matrix with $a\le1$ has $D=0$.

## Finite certificate

The square verifier covers all $a\times a$ matrices for $2\le a\le5$. For the nonsquare kernels the counts below sum over all $1\le\ell\le a$. The orbit equivalence permutes rows within the low and high groups and permutes columns. The certificate stores one representative for every positive-gap orbit, followed by its gap and the four vertices of each selected rectangle.

| $a$ | Positive nonsquare orbits | Certified rectangles |
| --- | ---: | ---: |
| 2 | 0 | 0 |
| 3 | 12 | 35 |
| 4 | 1,077 | 6,425 |
| 5 | 466,797 | 5,853,083 |

The independent nonsquare checker enumerates all labeled-row column multisets in reverse type order to count the positive cases for each $\ell$. It verifies the deficit, checks all four cells and all four vertex triples of every listed rectangle, rejects repeated faces and repeated representatives, and checks that the sum of the orbit sizes agrees with that independent exhaustive count. It checks the canonical conditions and calculates the orbit size from the full group and the representative's stabilizer. Both checkers ran successfully.

```powershell
python verify_rectangle_base.py rectangle-base-2x2.json.gz rectangle-base-3x3.json.gz rectangle-base-4x4.json.gz rectangle-base-5x5.json.gz
g++ -std=c++20 -O3 verify_rectangle_kernels.cpp -o verify_rectangle_kernels.exe
foreach ($sideSize in 2..5) {
    foreach ($lowRows in 1..$sideSize) {
        .\verify_rectangle_kernels.exe $sideSize $lowRows rectangle-kernels
        if ($LASTEXITCODE -ne 0) { throw 'Replay failed' }
    }
}
```

To regenerate the nonsquare witnesses, compile `rectangle_kernels.cpp` with the same flags, create a new output directory and use that directory as the third argument to the generator for each pair of parameters. Cases with zero deficit need no packing. The empty `*.missing` files are generator diagnostics. The independent checker establishes completeness through its own positive-case counts.

## Two further criteria for arbitrary side sizes

Order rows so that $r_1\le\cdots\le r_a$ and write $P_i$ for the set of ones in row $i$. Let $u$ be an integer from $1$ through $a-1$. For any $v$ in the row-degree range the expression $uv-\sum_i(v-r_i)_+$ is at most $\sum_{i\le u}r_i$ by retaining just the first $u$ summands and using $(v-r_i)_+\ge v-r_i$. Taking $u=v=t$ gives $h(t)\le F(t)$, where $F(u)=\sum_{i\le u}r_i-\sum_j(u-c_j)_+\ge0$. The last inequality holds columnwise because at most $c_j$ of the first $u$ entries can be zero. Summing $F$ counts, for each column, pairs consisting of a one earlier than a zero. Indeed if the ones of a column occur at positions $i_1<\cdots<i_m$, its contribution is $\sum_{k=1}^m(c_j+k-i_k)$, since each displacement from the bottom-packed column accumulates once across every earlier prefix. Therefore

$$ D\le R=\sum_{i<k}|P_i\setminus P_k|=\sum_{i<k}\min(|P_i\setminus P_k|,|P_k\setminus P_i|).$$

If each column has at most one one, rectangles for different row-pairs cannot share a column-pair face. The two columns in a directed rectangle identify their two unique one-rows. Within each row pair, match the smaller of its two exclusive column sets into the larger, obtaining $R$ face-disjoint rectangles.

A separate sufficient condition is that for each incomparable row-pair $i,k$, the larger of its two exclusive column sets has size at least $4(a-2)$. To construct a packing of size $R$, process row-pairs in any order. At the current pair match the smaller exclusive column set into the larger. Previously chosen matchings with either current row can forbid at most $2(a-2)$ partners at any individual column, since each of the previous row pairs sharing a row contributes at most one. Write $d=2(a-2)$ and $q$ for the size of the larger set. In the bipartite graph of allowable choices each small-side vertex has at least $q-d$ neighbors. Any nonempty small-side subset of size at most $q-d$ satisfies Hall's condition. If its size exceeds $q-d\ge d$, every opposite vertex has a neighbor in it, so Hall's condition again holds. Matching this row pair creates no collisions with earlier triples. Processing all pairs gives the claimed packing.

For mixed covers there is an exact formula useful in searching larger matrices. Fix any set $X$ of removed faces consisting of two rows and one column. For each column pair $j,k$ form a bipartite graph on rows with column patterns $10$ and $01$. Keep a graph edge exactly when neither two-row face of its rectangle belongs to $X$. A one-row face on those columns is a vertex cover choice in this graph. Each such face belongs to a unique column pair, so after fixing $X$ the minimum residual cost is the sum of maximum matching sizes by König's theorem. Minimizing this cost plus $|X|$ over $X$ gives the exact mixed-cover size. For an arbitrary matrix with both side sizes greater than five, the claimed lower bound on this minimum remains open in this argument.

An explicit packing also exists for any finite abelian group $G$ with a subset $S=c-S$, when the rows and columns are labeled by $G$ and $M_{ij}=1$ exactly when $j-i\in S$. For two rows $i,k$ and a column $j$ of pattern $10$, take the opposite column $l=i+k+c-j$. Central symmetry gives pattern $01$ at $l$ and reflection is an involution. A three-vertex face determines the fourth vertex uniquely by $j+l=i+k+c$, ensuring disjointness across all these rectangles. This packs the full $R$. On an elementary abelian group of exponent two this applies to every subset, taking $c=0$.

The [regular and near-regular matrix argument](rectangle-regular-proof.md) proves the mixed-cover bound for every square matrix with a common number of ones per row and column, for every order and every common degree, and for $2s$ square matrices with $s\ge100$ and total degree deviation from half degree at most $s^2/240000$.
