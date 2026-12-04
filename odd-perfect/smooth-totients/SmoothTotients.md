# Near the equation R = 2φ(R) for smooth totients

For a positive primitive non-deficient n write R = rad(n), k = ω(R), M = φ(R), and b = R − 2M. The frozen inequality asks that min p^(vₚ(n)+1) < 2R. The independent branch in `../component` already rules out all k ≤ 8 and all R ≤ 10²⁶. The original paper proves the general upper bound 2kR. [Zelinsky, JIS 29 (2026)](https://cs.uwaterloo.ca/journals/JIS/VOL29/Zelinsky/zel14.html)

## Unbounded structural restriction

**Proposition.** Let R be odd and squarefree with R/φ(R)>2. Then φ(R) is not a power of 2. If φ(R)=2ᵃuᶜ with c≥1 and one odd prime u, then 3 divides R. Every Fermat number Fⱼ=2^(2ʲ)+1 with Fⱼ≤u must be a prime factor of R. In particular u < 4,294,967,297.

Every prime p dividing R has p−1 dividing φ(R). If p−1 is a power of two, the primality of p forces p=Fⱼ. The finite telescoping identity

    ∏_(j=0)^t (1+2^(−2ʲ)) = 2(1−2^(−2^(t+1)))

shows that all such local factors multiply to less than 2. If one specific Fⱼ is absent, their product is at most 2(Fⱼ−1)/Fⱼ.

All remaining p have p−1=2ⁱuʲ for i,j≥1. For u≥5 their reciprocals 1/(p−1) sum to at most

    s = 1/(3(u−1))                 if u≡1 mod 3
    s = (2u+1)/(3(u²−1))          if u≡2 mod 3.

Indeed 1+2ⁱuʲ>3 cannot be divisible by 3. In the first case i is even. In the second case i and j have the same parity. Summing the respective geometric series gives the bounds. Both are strictly below 1/u. For positive numbers x with sum at most s < 1, expanding the product shows ∏(1+x)≤1/(1−s). Hence if Fⱼ≤u were absent the total local product would be strictly below

    2(Fⱼ−1)/Fⱼ · u/(u−1) ≤ 2.

For u≥5 this also forces 3|R. For u=3 assume instead that 3 is absent. The Fermat portion is at most 4/3. In the square 1≤i,j≤5, the prime values of 2ⁱ3ʲ+1 are 7,13,19,37,73,97,109,163,433,487,1297,2593 and 3889. Their local factors have product 22197430640635644006027626029 / 15471637197735803319257923584. Outside the square the sum of all 1/(2ⁱ3ʲ), retaining composites as well, is 137/7776. Thus the entire product is at most 22197430640635644006027626029 / 11399289791040104316725624832 < 2. This proves 3|R in the final case. Finally F₅ = 4,294,967,297 = 641·6,700,417 is composite.

It follows in particular that if u≥5 then 3 does not divide b. If u is itself a Fermat prime then u divides b, so the primitive-counterexample inequality 2b<k+2 would force k≥2u−1. The first consequence uses 3|R and 3∤M.

## Finite inverse-totient search

`smooth_inverse.py` tests all 53 odd primes 3≤u≤251 and all 10²⁶ < R ≤ 10¹¹⁰ with M=2ᵃuᶜ and k≥9, retaining the counterexample necessity 0<2b<k+2. As 3|R, the smallest prime is three. Also k≤a, and the product of the first k odd primes gives a height-dependent upper bound on k. Those two bounds make the range of b explicit independently of the desired factorization.

For each u the program lists all integers p=1+2ⁱuʲ≤10¹¹⁰ that pass SymPy's primality filter. This is a superset of all admissible primes. It checks membership of the small prime factors of R up to 1024 by division and upper bounds the remaining abundancy by 1/(1−∑1/(p−1)), summed over all retained larger p. Every surviving R is then divided by the listed factors in ascending order and tested for squarefreeness and exact φ(R)=M. A possible false-positive pseudoprime in the construction of the list cannot discard a real solution. Its actual prime factors, if they were factors of a valid R, would already have been processed before it in the ordered list. No positive radical survives the final arithmetic comparison.

The run considered 2,323,644 gap candidates, of which 11,815 passed the abundancy test. Rows and command outputs are in `inverse-110.txt`. Run `python smooth_inverse.py --digits 110 --floor-digits 26 --u-max 251`. This finite calculation only concerns φ(R) with at most one odd prime divisor.

## Removing the cutoff on the odd prime

**Finite result.** For all odd squarefree R in (10²⁶,10¹¹⁰] with k≥9, 3|R, and φ(R) divisible by at most one odd prime, there is no b=R−2φ(R)>0 with 2b<k+2. Consequently the original frozen inequality holds on this entire range and totient class, for every choice of u. The preceding proposition handles the case in which 3 does not divide R.

Only F₀ through F₄ can be Fermat prime factors in this height window. The composite F₅,F₆,F₇,F₈ have the respective divisors 641, 274177, 59649589127497217, 1238926361552897, and F₉ already exceeds the height. Accordingly φ(R)=2ᵃuᶜ must have c≥4, since at most five of the at least nine distinct support primes have a pure power of two as predecessor.

If u>65537, all five Fermat primes are mandatory by the proposition. Their product P=2³²−1 divides R. Their contribution to a is 31, and the four or more other primes give a≥35. The base u is a prime smaller than F₅=P+2, so its residue modulo P determines u uniquely in the relevant interval. For a given c,b, and a modulo 32 solve

    uᶜ ≡ −b·2^(−a−1) modulo P.

For each prime f dividing P, the multiplicative group modulo f is cyclic of order f−1, a power of two. A table of powers of a generator turns this equation into a linear congruence in the discrete logarithm of u. The program checks that each table has f−1 distinct entries, solves all the linear congruences, and combines all roots by CRT. The possible values of c are 4 through 20 here. For u≤65537 the program iterates primes directly and applies the corresponding divisibility conditions from all mandatory Fermat factors.

There are 140,669 candidate tuples (u,a,c,b) after the mandatory Fermat-divisibility, squarefreeness on those factors, and basic size conditions. The upper bound on the remaining local factors leaves 7,310 candidates. For each, every putative factor p has p−1=2ⁱuʲ dividing M; ordinary division finds all candidate factors. Every retained p is certified prime by the full-factorization Lucas criterion. The exact products ∏p and ∏(p−1) yield zero valid radicals. The routine also reconstructs the known squarefree support 5187=3·7·13·19 with φ(5187)=2592=2⁵3⁴. The small CRT control enumerates residues of every unit modulo 255 independently.

Reproduce the result with `python smooth_crt.py --digits 110`. See `crt-all-u-110.txt`. For a separate check up to 10⁴², `smooth_all_u.py` sieves all 3,660,410 odd prime bases up to its height-dependent bound, with no discrete logarithms. Both implementations return exactly 5,514 post-congruence candidates at 10⁴², independently of the abundancy pruning. The logs are `all-u-42.txt` and `crt-all-u-42.txt`. Radicals with two or more odd prime divisors of φ(R), and larger R with just one, remain outside this computation.

There is a shorter independent base enumeration for the entire 10¹¹⁰ interval. Let A be the product of the Fermat primes in the support. Every remaining p is 1 modulo u, so b≡R≡A modulo u. There are only 16 possible Fermat sets containing 3. If A≠b, factor the small integer |A−b| to obtain every possible u. If A=b then A divides R and 2M, forcing A=u=3 because A is odd and squarefree and contains 3. For each surviving pair (A,b), k≥max(9,2b−1); the known exact number of Fermat primes gives lower bounds for both a and c. This approach yields 50 distinct possible bases, 197 triples (A,b,u) after the mandatory-Fermat test, 90,992 exact parameter candidates and 3,697 after the abundancy upper bound. Direct exact products again give no radical. Run `python smooth_fermat.py --digits 110`; the log is `fermat-all-u-110.txt`.
