# One missing cross-part pair in the finite Fon-der-Flaass construction

For every n, let T(n) be the balanced cyclic Turán count in full-multipartite-proof.md. Let D be an oriented simple graph obtained from a complete multipartite underlying graph by removing one cross-part pair. Assume that D contains no induced directed four-cycle. The FDF three-graph of D has at most T(n) edges. This permits arbitrary part sizes, arbitrary other arc directions, and any choice of the missing pair.

## The missing-pair formula

In the two affected parts the underlying bipartite graph is complete except for one pair. A shortest directed cycle would have length four: every bipartite cycle of length at least six has at least three potential cross-part chords, and a present chord in either direction yields a shorter directed cycle. Any directed four-cycle on these two parts is induced. Thus the affected pair of parts has a topological order, which gives a direction for the missing pair. In the resulting full multipartite orientation every induced undirected four-cycle lies on two parts. The completion consequently has no induced directed four-cycle.

Suppose the added arc is u→v with respective part sizes p,q. In the incomplete orientation let d′ denote outdegree and write F′ for the number of missing FDF triples. The additional isolated-vertex triples are precisely those containing the missing pair and a third vertex from either affected part. As triples with a vertex of outdegree two have a unique such vertex,

$$F'=\sum_i\binom{w_i}{3}+p+q-2+\sum_v\binom{d'_v}{2},
\qquad \sum_v d'_v=M-1.$$

Equivalently the number of FDF edges after removing u→v increases by exactly d(u)−p−q+1, where d is the original outdegree. For any integer h, the lower-bound formula (1) for the original vertex orders therefore applies to F′ with part term increased by p+q−h−2 and degrees replaced by d′. The low-degree contribution used in (4) and (5) remains valid even if an affected vertex belongs to the chosen two largest parts: at its occurrence its new degree is still at most j+s.

## Orders n≥12

Use the notation n=3t+r, a≥b the two largest parts, s=n−a−b, F₀=binom(n,3)−T(n). Let k be the sum of the two smallest part sizes. Replacing p+q by k gives a uniform lower bound. If k≥t+2, the original proof directly gives F′≥F₀, including its single use of the smaller threshold t−1. Hence assume k≤t+1. The required extra contribution at h=t is t+2−k≤t. With two parts k=n, so there are at least three parts.

If s≤b and at least four parts occur, the tail of total size s≤t contains two positive pieces c,d. Merging them gains cd(2t+2−c−d)/2≥t in the lower bound for the original unmerged sizes. For c=d=1 the gain is t; when cd≥2 and c+d≤t the gain is at least t+2. This supplies the entire required correction alongside (5). In its exceptional configuration (t+2,t−1,t−1) after grouping, choose h=t−1 as in the original proof. The initial strict gain is 1 and a positive merge supplies at least t−1.

For exactly three parts, s is the smallest part and k=b+s. Write a=t+x, b=t+z, s=t−y. We have k=2t+r−x and x≥t+r−1. The target extra is x−t−r+2. If z≥0 the lower bound (5) is at least binom(x,3). If z=−u<0 then y≥u and x≥2u, so (5) gives at least binom(x,3)−binom(⌊x/2⌋+1,2). For x≥5 this is at least x−2: it holds at x=5 and successive increments are at least one. This settles all such x since t≥4. If x=3, necessarily t=4,r=0; for negative z necessarily u=1,y=2, and (5) gives 1 as required. For x=4 the rough bound is 1. The only case needing 2 has t=4,r=0. For u≤1 the bound is at least 3. The remaining sizes are (8,2,2). Here the new arcs sum to 35, so the 12 new degrees contribute at least 34 missing triples. Thus F′≥56+2+34=92≥F₀=84.

Suppose s>b and a≤t. At r=1,2 the original part majorization gains t(t+1)/2 and t² respectively; each is at least t. For r=0 there must be at least four parts, now majorized by (t,t,t−1,1), which gains (t−1)(t+2)/2≥t relative to the balanced vector.

Suppose s>b and a>t; write n−a=2h+e as in the proof of (6). Its original comparison gives first a splitting gain at least t, then a possible loss at most 4. If there are at least five parts, at least four remain after removing a. When h+e−2≥1, they are majorized by (h,h+e−2,1,1): the largest is at most h, and the sums of the two and three largest leave at least two and one vertices, respectively. Compared with (h,h+e−1,1), splitting off one more singleton gains at least t. When h+e−2<1 the four remaining vertices are all singletons, and splitting the 2 in (2,1,1) has the same gain. Thus the original lower bound has extra at least 2t−4≥t.

With exactly four parts, s=k. For k≥6 the one splitting gain and (6) give t−4≥t+2−k. For 3≤k≤5, the second largest b is at least ⌈k/2⌉ and b<k, hence j=h+e−1≥2. Its splitting gain j(2t−j+1)/2 is at least 2t−1. Subtracting 4 leaves at least t−1 as required. Finally k=2 gives (a,1,1,1), h=1,e=1,u=t−1. For t≥5 expression (6) is nonnegative. For t=4,r>0 its larger x raises it above zero. At t=4,r=0 the partition is (9,1,1,1), whose 84 internal triples already give F₀. This completes every case with n≥12.

## Small orders and the separate 19-point diagnostic

For 1≤n≤11, multipartite_one_arc.py scans each integer partition and each distinct source-part size of a completing arc. It uses the smallest possible target part, so a successful estimate applies to every target. Given the completion with total arc count M it minimizes the separable cost den·binom(d,2)−h·d, subtracting an additional den·d at the distinguished source. This is an integer lower bound for den·F′ after the constant den·(Σ binom(w,3)+p+q−1)+hM is restored. The optional two-part dynamic program allows the distinguished source at any position in its topological word. For each occurrence it minimizes the corresponding cost over [j,j+s]; outside the two parts it uses [0,n−w]. Each successful comparison is saved with its integer or half-integer threshold.

The remaining orders are n=4,5,7. In these cases multipartite_one_arc_small.py directly examines all orientations of each unresolved underlying graph for every choice of affected part sizes. It computes F′ using actual outdegrees, and checks each underlying chordless four-cycle for either cyclic orientation. There are 32, 128 and 57,344 orientations respectively across the unresolved choices. The largest admissible edge counts are at most 3, 7 and 23, equal to T(4), T(5), T(7). For n=0,1 the required pair does not exist.

An independent diagnostic at n=19 enumerates 1,596 partition/source-size cases and proves F′≥396 for all of them. Of these, 25 are settled by the isolated count alone, 1,541 by the separable degree estimate and 30 by the two-part order. Per-case data are in one-arc-multipartite/19.json. The finite bound in the preceding sections applies only to this family of orgraphs.
