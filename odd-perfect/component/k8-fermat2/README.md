# Corner bounds and exact residual rectangles

These files cover the five-prime prefix 3, 5, 17, 257, 65537 on the eight-prime branch D=3.

Write F=2^32, A=F−1, G=AF, H=G(2F−1)−3, T(u)=Gu²+Hu+G². The tail variables are p=F+u, q=F+(G+v)/u and r=1+(Apq−3)/v. The original equation Apqr−F(p−1)(q−1)(r−1)=3 implies both u|(G+v) and v|T(u). It also gives (q−F)(p−F)=G+v, (r−F)(p−F)=G+T(u)/v and R=Apqr.

## Why the pruning condition works

For the eight support primes s_i, let e_i be least with s_i^e_i≥2R and set w_i=2R/s_i^e_i. The baseline has component exponents e_i−1. On deleting s_j, the normalized abundance divided by R/φ(R) is the product of 1−1/s_i^e_i, with its j-th reciprocal replaced by s_j/s_j^e_j. This product is at least one minus the sum of those reciprocals. Consequently, Σw_i+min_j((s_j−1)w_j)≤2D ensures one baseline deletion has abundance at least two. This excludes a primitive counterexample on the given support.

## Exact corner monotonicity

The rectangle [a,b]×[c,d] is wholly ordered when b²≤G+c and d²≤T(a). These inequalities imply p≤q≤r throughout. All new boxes have c≥3. The function T increases for positive arguments.

* Holding v fixed, pq=F²+G+v+F(u+(G+v)/u) decreases with u when u²≤G+v. Then r=1+(Apq−3)/v decreases and R decreases.
* Holding u fixed, let B=F(p−1). We have q=(B+v)/u and r=(B+T(u)/v)/u, hence qr=[B²+T(u)+B(v+T(u)/v)]/u² decreases when v²≤T(u).
* For fixed prefix primes s, the weight 2R/s^e decreases in both arguments. The same holds for 2R/p^e since p increases only in u.
* For q the weight increases in u and decreases in v for e≥2. At fixed v it is 2Ap[(1−3/v)q^(1−e)+(A/v)p q^(2−e)], where p increases and q decreases as u grows. At fixed u write it as 2Ap r/q^(e−1), where q increases and r decreases as v grows.
* For r the weight increases in both arguments for e≥3. At fixed u this follows from 2Ap q/r^(e−1). At fixed v put m=pq. The derivative of m/[1+(Am−3)/v]^(e−1) has the sign of v−3−(e−2)Am, which is negative since r≥q≥3 implies Am=(r−1)v+3≥2v. The variable m decreases with u.

The inequality r≤Apq follows from v≥1 and Apq≥3. Each support prime s therefore satisfies s²≤r²≤R<2R, so e_i≥3. For each prime compute e≥3 least with the corner minimum of 2R/s^e at most one. Every true e_i is at least e. The corner maximum of 2R/s^e, capped at one, then upper bounds w_i everywhere. The rational computations round upward in units 10^−7. A floating logarithm supplies only an initial exponent guess, corrected by exact integer comparisons in both directions. For partially ordered boxes the prior conservative bounds apply. A full box is empty if a²>G+d or c²>T(b).

## Fixed discriminant sieve

If a prime ℓ not dividing 2G divides v, then (2Gu+H)²≡H²−4G³ modulo ℓ. In particular ℓ cannot have Legendre character −1 for the fixed discriminant 3³·167·75467368776168593615915284652221021. The final large factor is proved prime by PARI's isprime. Also gcd(G,v)|3, from the identity G(2F−1+u+(G+v)/u)≡3 mod v. The divisor loop for fixed v factors G+v. For fixed u it factors T(u). Both use proven prime factors.

## Files

* boxes.py reconstructs the original 3389 rectangles and checks their count.
* exact_axes.py prepares the two exact GP runs. The recorded first formal run covers complete v rows up to the stated boundary, and cross-v-1048576-4194304.gp covers the one straddling v row. The current generator folds this last strip into the main run. The previous u≤10000 and v≤100001 checks are in the sibling directory k8-independent.
* tighten.py applies the corner inequalities and recursively quarters open rectangles. merge_cells.py merges adjacent intervals without changing their lattice-point sets. sharp-merged-5.json gives 7290 pairwise disjoint closed rectangles with original box IDs; the five-level corner test has 541 original IDs still present.
* short.cpp and wheel.cpp enumerate selected rectangles by p and y=q−F with v=uy−G, dividing the exact unsigned 128-bit Apq−3 by v. The segmented primality test for p is exact. The wheel additionally treats residues modulo 3,5,7,11,13. If v is zero modulo a wheel prime, the numerator must vanish. Otherwise q must be a unit and 1+(Apq−3)/v must be a unit. These are necessary conditions on every prime tail, independently of any primality heuristic.
* make_short.py T lo enumerates each rectangle of v width in (lo*u_lo,T*u_lo]. The three production direct runs emit every surviving integral hit. All three logged zero; q and r primality certification would only be needed for hits. For the toy F=256 both C++ implementations report u=1,v=51627 and the actual prime triple (257,117163,148727). All production tail primes exceed every wheel prime.

## Trace test and terminal divisor checks

For a fixed u put B=F(p−1). Set t=q+r. The original equation gives uqr=B(t−1)−3, hence t≡1+(3/g)(B/g)^−1 mod (u/g), where g=gcd(B,u)=gcd(G,u) divides 3. Both primes imply t even, giving a single residue modulo 2u/g. Compute the possible range using t=(2B+v+T/v)/u, decreasing for v²≤T. At a rectangle crossing v=√T, use the integer floor of 2√T. In fact 4T=J²−u(u+12), J=2Fp−F−p. For 1≤u≤2F−1, F=2³², one has 0<u(u+12)<2J−1 since 2J−1−u(u+12)=4F²−4F−1+u(4F−14−u)>0. Thus floor(2√T)=J−1 exactly. For each candidate t the integer t²−4qr must be a square. The test uses modular square filters, an approximate square root followed by exact integer corrections and a final equality of integers.

The program uses three 64-bit limbs for T, which can exceed 2^128. All terminal discriminants tested in the selected rectangles have t<2^43; the implementation also checks t fits 64 bits, and computes t² in 128 bits. The 201 rectangles chosen by terminal_plan.py were checked at 1,836,327,769 traces without a hit. A 36,224-weight independent Fraction audit tested corner and exponent bounds at interior points of 1132 wholly ordered starting rectangles in audit-corners.py.

The additional 3315 rectangles project to 26,731,638 integer u values, split into 25 exact runs under factor-chunks/. Each visits every admissible prime p=F+u in its intervals and enumerates every positive divisor v of T(u) greater than 4194304, checks u|(G+v), the ordering of q and r, the exact division by v and primality by PARI. They inspect all v above the cutoff for each p, including v outside the retained rectangles. For reproducibility, retain and inspect all numbered COMPLETE records, including the last solution-count field, before treating the Fermat branch as exhausted.

Fixed-modulus admissibility itself cannot eliminate this branch. For every prime power l^e with l not dividing A, the residues p=q=1 and r=3/A solve the cubic and are units because 3 divides A. If l divides A, take p=q=2 and r=(3−F)/(4A−F), using invertibility of the denominator. Modulo l the latter residue is −2. In both cases the derivative with respect to r is a unit. The Chinese remainder theorem supplies a unit solution for every fixed modulus.

## Cover of the outer domain

The first omitted prime p satisfies F<p<3F. If p<F then Ap−F(p−1)=F−p>0. Appending any further prime s sends a positive defect d to ds+F_pre, so the final defect cannot be 3. The endpoint p=F is even. Since the final defect is positive and p≤q≤r, we also have 1−3/p≤(1−1/p)^3≤(1−1/p)(1−1/q)(1−1/r)<1−1/F. Thus 1≤u≤2F−1. The coefficient of r−1 in the transformed equation is v=(Apq−3)/(r−1)>0. With B=F(p−1) we have T=B²−u(B+3)<B², and q<r gives v²<T. The original outer range 1≤v≤F(F+u−1)−1 therefore contains every candidate. The parity of the three primes makes v odd.

## Replaying the certificate

1. Run python -X utf8 verify_precut.py. The independent implementation uses trial division on the short prime intervals, integer power threshold searches, and the alternative vertex formula q=(B+v)/u, r=(Bv+T)/(uv). It checks equality of all 3389 starting rectangles and all 147565 level-five atomic rectangles with the recorded files. The prior corner calculus is used by both implementations.
2. Run python -X utf8 verify_coverage.py --partial. This compares exact horizontal cross sections of the merged and unmerged rectangles, compares input streams to their rectangles, checks two-axis run boundaries, establishes the tested integer widths and compares the divisor projection with the 25 disjoint embedded PARI input lists. Both primality sieves have a trial prime table through 100000. All terminal rectangle columns sent to these C++ programs satisfy sqrt(p)<100000.
3. With PARI/GP installed, run each numbered GP file from factor-chunks with gp -q -s 64M and keep its COMPLETE and SOLUTION records. The files set factor_proven=1. On this Windows machine run_chunks.py 3 handles that step through its locally available WSL PARI executable. The Python wrapper needs its executable path set for other machines.
4. Run python -X utf8 reconcile_logs.py followed by python -X utf8 verify_coverage.py after all 25 GP jobs finish. The counts of primes and eligible factorizations are cross-checked against the independent segmented C++ program refcount.cpp using factor-chunks/all.txt. The final branch-certificate.json contains checksums and terminal counts.

The final claim covers the search for primitive counterexamples supported on eight distinct odd primes with the given fixed prefix and defect 3. The weight bound can discard supports where a normalized baseline deletion is already at least two, so it does not count all prime solutions to the cubic. This is a privately replayable integer computation.


## Completed counts

All 25 exact factor blocks finished. They covered 1,204,861 prime values of p and fully factored T(u) for 843,600 eligible p. Exactly six divisors v>4194304 satisfied u|(G+v). None yielded a strict ordered integer r after q had been tested prime. On the 3774 directly enumerated rectangles the three loops checked 229,315,803, 1,164,171,483 and 8,809,954,114 candidates respectively. The 201 trace rectangles checked 1,836,327,769 traces. The direct and trace integral-hit totals are all zero. These exhaustive terminal checks, the exact two-axis work and the independent corner pruning exclude this five-prime prefix on the D=3, eight-prime primitive-counterexample branch.
