# Eight-prime residual supports for the primitive non-deficient component bound

Use the prior reduction D=R-2*phi(R), 0<D<=(k+p_min-2)/2 and the strictly deficient Euler product on proper prefixes. For k=8 and an odd radical, p_min is 3 or 5 since the eight smallest primes starting at 7 have Euler product below 2. On a prefix write F=2*phi(R), g=F-R>0. For any completion, gcd(R,F) must divide D.

The D=1 branch with 3 in the support is impossible modulo 3. All primes q after 3 would have to be 2 modulo 3 because phi(R) is coprime to R, but then R-2*phi(R) is 2 modulo 3. For D=3 and 3 absent, phi(R) must be a unit modulo 3, so all 8 primes would be 2 modulo 3; this again gives R-2*phi(R)=2 modulo 3. All D=5 possibilities begin with 5.

The remaining finite computations show that an eight-prime failure must have D=3 and start with (3,5,17) or (3,5,19). They do not settle these two branches. The generic scripts use the monotone prime bound R*p^t > F*(p-1)^t and p<t*F/g. With two primes p<q remaining, g*p-F>0 and (g*p-F)(g*q-F)=F*R-g*D. Factorization and primality testing in the GP replay use factor_proven=1 and isprime.

## Completed branches

* verify-small.gp checks D=1 and D=5 starting at 5 (12 and 26 nodes), and D=3 starting at 3 with 5 absent (15955 two-tail nodes). There are zero supports.
* third23.gp checks D=3 starting 3,5,23. It visits 163382 nodes and has zero supports.
* third29.gp checks all D=3 branches starting 3,5 with the third prime at least 29. The exact elementary upper bound for this prime is below 96. It visits 54422 nodes and has zero supports.
* fourth19-capped.gp explicitly records incomplete prefixes with SKIP; its COMPLETE lines refer to completion of the pass allowing recorded exceptions. No reported support was found in the covered part. The surviving fourth prime after 3,5,19 is one of 97,103,107,109,113,127,137,139,149,157,163,167,173,179,193,197.

## Analytic pruning of the Fermat branch

For prefix primes 3,5,17,257,65537 let R0=2^32-1, F0=R0+1. For the three tail primes p<q<r define u=p-F0, v=u*q-F0*(p-1). Then

    p=F0+u,   q=F0+(F0*R0+v)/u,   r=1+(R0*p*q-3)/v.

We have 0<u<2F0 and 0<v<F0*(p-1). Conversely integer candidates must satisfy u dividing F0*R0+v and v dividing R0*p*q-3. The scripts fermat-first10000.gp and fermat-gap2.gp use these complementary directions and find zero supports where u<=10000 or v<=100001, respectively.

For the total radical R and the least prime power T_i>=2R at each component, let w_i=2R/T_i. If sum(w_i)+min_i((p_i-1)*w_i)<=2D, then the least-exponent vector already has a non-deficient proper divisor. This follows by applying the product lower bound 1-sum(x_i) to the Euler factors, with 1/T_i at ordinary coordinates and p_i/T_i at the lowered coordinate.

fermat_boxes.py uses positive integer rectangles in u,v. For p_i lying between l and h and total R between L and U, let e be the smallest exponent with h^e>=2L. Then w_i<=min(1,2U/l^e). Upper bounds are rounded upward in fixed point arithmetic. At relative box width 1/16, 194427 of 197816 boxes were eliminated. These are box statistics, not the fraction of admissible prime supports. A sharper direct balanced-tail inequality and full integer radical subintervals are in fermat3.py.

rational-obstruction.py gives an exact rational example with p and q prime and r nonintegral which passes both the D=3 equality and every proper-divisor test in the continuous relaxation. This shows why inequalities alone in that relaxation do not discard all the boxes.
