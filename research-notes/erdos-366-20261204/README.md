# Erdős 366. Descent with bounded kernels and arbitrary height

Write a putative solution uniquely as

    n = d^3 x^2,           n+1 = U^4 V^5 z^3,           R = UV.

Here d,U,V are positive squarefree integers and gcd(U,V)=1. In n, primes with an odd exponent contribute to d. In n+1, positive exponents congruent to 1 and 2 modulo 3 contribute to U and V, respectively. These decompositions follow from the definitions of squarefull and cubefull.

The computation excludes every positive solution with d <= 30 and R <= 100, with arbitrary x and z. The same conclusion for R <= 100 holds for d equal to 43, 67 or 163. The search uses PARI's unconditional Thue solver. This is a computational result for the stated kernels. It leaves other kernels open. No remote task or repository was changed.

## Quadratic descent

Put y=d*x, work in the integer ring of K=Q(sqrt(-d)), and put alpha=(1+y sqrt(-d))/k. When 1+d*y^2 is odd take k=1. For an even cubefull value, d and x are odd. The valuation at 2 rules out d=1,3,5 modulo 8, so d=7 modulo 8, and we take k=2. The element alpha then lies in the full integer ring and its trace equals 1. In the odd-norm case, any ideal common to alpha and its conjugate divides 2, which is coprime to the norm. In the trace-one case the two principal ideals are also relatively prime.

Factor (alpha)=a^3 S. For odd primes above R the exponent in S is 4 or 5. Every such rational prime splits, since a ramified prime divides d and thus cannot divide n+1 (and the only other possible ramified prime is 2), while an inert prime dividing alpha would also divide its conjugate. In the k=2 case the prime 2 splits and occurs in only one orientation in alpha. If v2(n+1) is 0,1,2 modulo 3, its exponent in S can be chosen to be 1,2,0, respectively. This accounts for the two powers removed on passing from n+1 to Norm(alpha). The relevant residual norm H is Norm(S). In the odd-norm case H=U^4 V^5.

Let c be an integral ideal in the inverse class of a and C=Norm(c). Write (delta)=a*c. Then (alpha)*(C)^3=(delta)^3*S*conjugate(c)^3. The last two ideal factors S*conjugate(c)^3 form a principal integral ideal with a generator gamma, and a choice of unit makes

    C^3 alpha = gamma delta^3,  Norm(gamma)=C^3 H.

Minkowski's ideal bound permits C <= (2/pi)*sqrt(abs(disc(K))). The program uses the slightly larger integral cutoff floor((2/3)*sqrt(abs(disc(K)))). It enumerates every integer C in the range. Extra C or gamma can add cases only. For the nine class-number-one imaginary quadratic fields one may take C=1 and obtain gamma by multiplying generators of the requisite split prime ideals. Minkowski's bound itself verifies the class-number-one cases as all primes in the bound are inert or the bound is below 2.

For the remaining fields, qfbsolve with both flag bits set enumerates all representations of C^3 H by the principal norm form, including imprimitive representations. Its equivalence on output is multiplication by norm-one units. In these fields the only units are +/-1. We take all conjugates up to reflection and sign, which preserve solvability and the absolute value of y. The code independently enumerates the norm equations with right side at most 50000 by integer squares for comparison. In the class-number-one d=3 case the code includes all three unit classes modulo cubes.

Put s=2 if d=3 modulo 4, and s=1 otherwise. Write gamma=(A+B sqrt(-d))/s and delta=(u+v sqrt(-d))/s. For s=2 each coordinate pair has matching parity. Taking the real part gives the integral binary cubic

    A*u^3 - 3*d*B*u^2*v - 3*d*A*u*v^2 + d^2*B*v^3 = C^3*s^4/k.

The imaginary numerator equals y times the right side. A valid reconstruction requires y divisible by d and Norm(delta) divisible by C. All recovered candidates are tested for integrality, parity, positivity and the exact norm identity. In fields with C=1 and odd norm, the original code uses the equivalent identity directly.

## Reproduction

The GP binary used here is 2.15.4, extracted privately from Ubuntu's signed package index, package pari-gp_2.15.4-2.1build1_amd64.deb, SHA-256 55a95d51afe87688fe0fcfe1bca74bf8c5474533e2a42d3af45c87c1ae0d86fa.

1. Run python heegner.py 100, run gp -f -q heegner-100.gp and write standard output to heegner-100.log, then run python heegner-results.py 100. Of 368 forms, 247 are eliminated by congruences and 121 are fully solved.
2. Run python odd7.py, run gp -f -q odd7.gp with output odd7.log, then run python odd7-results.py. This covers the even norm in the d=7 field. Of 69 forms, 55 are eliminated by congruences and 14 are fully solved.
3. Run python ideals.py blocks 30 100. Run gp -f -q ideals-30-100-norm.gp into ideals-30-100-norm.log. Run python ideals.py setup 30 100, then gp -f -q ideals-30-100-thue.gp into ideals-30-100-thue.log and python ideals.py finish 30 100. This covers the 13 remaining squarefree d through 30 in 2408 norm computations and 7525 binary forms. Of those, 585 reach the unconditional PARI Thue solver and together give 33 points before coordinate recovery. None yield a positive solution.
4. For an independent bounded-height check of a different selected collection of cubic forms, run python search.py. Its root isolation, continued-fraction and integer evaluations exclude the 728 indicated twists up to denominator 10^40.

The positive algebraic control nonprincipal-control.json recovers 1+125*10^2=463*3^3 through the nonprincipal ideal of norm 3 in Q(sqrt(-5)), using C=2. Its prime 463 has exponent one, making this an arithmetic control for the descent.

Sources for the computation are the PARI/GP documentation for qfbsolve and thueinit/thue, https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html and https://pari.math.u-bordeaux.fr/dochtml/html-stable/Quadratic_number_fields_and_binary_quadratic_forms.html . The public finite-search comparison is https://github.com/techno-optimist/erdos-frontier-atlas/tree/main/certificates/erdos-366 .

## Complementary diagonal-cubic calculation

Write n=a*Z^3 and n+1=h*Y^3 with cubefree a=A1*A2^2 and h=U*V^2. Within each kernel the two factors are squarefree and coprime. The squarefull condition is exactly A1 dividing Z. The cubefull condition is exactly U*V dividing Y. Thus any prospective solution with fixed a,h is an integer solution of h*Y^3-a*Z^3=1 satisfying these two divisibility conditions. This formulation imposes no bound on either height or the squarefree odd-exponent kernel d above.

For rad(a)<=30 and rad(h)<=100, 6819 coprime ordered pairs of kernels occur. Local solvability with the mandatory divisibility conditions excludes 5390 pairs. Swapping a,h and negating and interchanging the coordinates shares the remaining Thue computations. PARI solves the 1230 distinct surviving forms in unconditional mode. All 58 positive integral points from the surviving cases fail at least one of the mandatory divisibilities. There are no timeouts. Reproduce by running python diagonal.py start 30 100, gp -f -q diagonal-30-100.gp into diagonal-30-100.log, and python diagonal.py finish 30 100. This is a second finite kernel rectangle with both variables unbounded.
