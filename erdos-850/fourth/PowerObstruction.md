# Power neighbours and generalised Makowski pairs

For a positive integer m write rad(m) for the product of its distinct prime divisors, with rad(1)=1. Erdős #850 asks whether different positive x<y can satisfy rad(x+i)=rad(y+i) for i=0,1,2. Makowski's published note gives (75,1215) at i=0,1. [Makowski (1968)](https://doi.org/10.5169/seals-42349) [Erdős Problems #850](https://www.erdosproblems.com/850)

## An elementary classification

For integers w≥2 and 1≤r<s the following are equivalences.

1. rad(wʳ−1)=rad(wˢ−1) precisely when r=1, s=2 and w+1 is a power of two.
2. rad(wʳ+1)=rad(wˢ+1) precisely when (w,r,s)=(2,1,3).

Write g=gcd(r,s), W=wᵍ, R=r/g and S=s/g. Then R<S and gcd(R,S)=1. For (1), the gcd of Wᴿ−1 and Wˢ−1 is W−1. Thus all primes of Wˢ−1 divide W−1. If an odd prime ℓ divides S, then Φℓ(W)=1+W+⋯+W^(ℓ−1) divides Wˢ−1. Any prime t dividing Φℓ(W) must now divide W−1 and hence ℓ, since Φℓ(W)≡ℓ modulo t. Moreover when W≡1 modulo ℓ and ℓ is odd, binomial expansion gives Φℓ(W)≡ℓ modulo ℓ². Thus Φℓ(W) would be ℓ, whereas it is larger. It follows that S is a power of two. If 4|S then W²+1 divides Wˢ−1. Any prime dividing W²+1 and W−1 can only be 2. For W even this gives no prime; for W odd, W²+1≡2 modulo 8 and W²+1>2. So S=2, R=1, and W+1 is a power of two since gcd(W+1,W−1) divides 2. Accordingly W is odd. If g were even, W+1 would be 2 modulo 8 and larger than 2. If g>1 were odd, (wᵍ+1)/(w+1) would be an odd integer exceeding one. Hence g=1. Conversely, w+1 a power of two with w≥2 forces w odd, and multiplying w−1 by w+1 introduces no new prime.

For (2), first suppose one of R,S is even. The other is odd. An odd prime dividing both Wᴿ+1 and Wˢ+1 would give opposite values 1 and −1 for W^(RS) modulo that prime. Therefore both terms have only the prime 2 if their radicals are equal. When W is even they are odd and greater than one; when W is odd the even-exponent term is 2 modulo 8 and exceeds two. Both possibilities fail.

For odd coprime R,S, the gcd of the two sums is W+1. Indeed, for a common divisor d, W is invertible modulo d and Bezout gives jR+kS=1 with j+k odd. Thus W≡−1 modulo d, and the reverse divisibility follows from oddness. Now every prime divisor of Wˢ+1 divides W+1. For any prime ℓ dividing S, the integer

    (W^ℓ+1)/(W+1) = 1 + W(W−1)(1+W²+⋯+W^(ℓ−3))

divides Wˢ+1. The preceding binomial argument applied at −W shows this integer can have no prime other than ℓ and that its ℓ-adic valuation, when divisible, is one. The displayed sum is at least ℓ, with equality only at W=2, ℓ=3. Thus W=2 and S is a positive power of three. If 9|S then 19 divides 2⁹+1 and hence 2ˢ+1, but 19 does not divide W+1=3. Therefore S=3, R=1 by oddness, and w=2, g=1. The exceptional equality is rad(3)=rad(9).

## Consequences for a triple

At each i∈{0,1,2} the pair (x+i,y+i) in a putative triple is multiplicatively independent. Multiplicatively dependent integers larger than one are wʳ,wˢ for some common integer w≥2 and 1≤r<s, by their prime-exponent vectors. x=1 already forces y=1.

* At i=0 or i=1, the following matched radicals and part (2) force the coordinate pair to be (2,8). At the first position the last coordinates would be 4 and 10. At the middle position the initial coordinates would be 1 and 7. Neither works.
* At i=2, the preceding matched radicals and part (1) require the last coordinates to be w,w² with w odd, w+1 a power of 2. The initial coordinates w−2,w²−2 have gcd dividing 2, hence gcd 1. Their radicals cannot agree because the latter exceeds one.

In particular all three coordinates of either block must have at least two distinct prime factors. If x is odd the three supports are disjoint, so the gap y−x has at least six distinct prime factors. If x is even the two endpoint supports intersect only at 2, giving at least five.

The same classification characterizes all two-term Benelux pairs with a multiplicatively dependent corresponding pair. Dependence at the first position gives (2,8). Dependence at the second gives y+1=(x+1)² and x+2 a power of two. Conversely every x=2ʰ−2 and y=2ʰx for h≥2 meets the two conditions and has dependent second coordinates. Thus the complete rank-one case consists of the already known Erdős family, also including (2,8).

Write (y+1)/(x+1)=A/B in lowest terms, A>B>0. The identities B y−A x=A−B and B(y+2)−A(x+2)=B−A show every endpoint prime divides A−B. When the ratio is 2ʰ, rad(y+1)=rad(x+1) forces x odd, and therefore 2ʰ−1 must have at least four different prime factors. Also, h cannot be any positive power of an odd prime ℓ: every p dividing 2ʰ−1 has order of 2 modulo p a nontrivial power of ℓ, hence p≡1 modulo ℓ. Then x and x+2 would both be 1 modulo ℓ.

## Finite search in crossed powers

Let x=uᵃvᵇ and y=uᶜvᵈ with u,v≥2, 0<a<c, 0<d<b and x<y. Set E=bc−ad. The first radicals agree automatically. For every prime p dividing both x+1 and y+1, raising the two congruences to powers d and b eliminates v and yields uᴱ≡(−1)^(b−d) modulo p. Thus, if the second radicals agree, y+1 only involves primes dividing N=uᴱ−(−1)^(b−d). Further, v^(b−d)<u^(c−a), and y+1≡1 modulo uᶜ.

`cross_powers.py` factors N by its cyclotomic decomposition and enumerates all such y+1. It halves the prime support of N, enumerates products of each half up to the exact upper bound for y+1, and joins mutually inverse residue classes modulo uᶜ. Each survivor is checked by exact arithmetic. The method places no independent cutoff on v or the centre ratio. Primes under 2⁶⁴ pass SymPy's deterministic primality test; larger claimed primes are checked by the full-factorization Lucas criterion. A separate brute-force check in `check_cross.py` agrees on 465 parameter boxes.

For the original pattern (a,b,c,d)=(1,2,5,1), every 2≤u≤1600 was tested, including values for which the allowed y range extends above 10²⁸. Among 9,767,487 component products only (u,v)=(3,5) gives a compatible smooth y+1 and congruence in range. It recovers the published pair and fails both possible extensions, at x−1 and x+2. The log is `makowski-1600.json`.

A second run tested every positive exponent matrix with a<c, d<b and E≤9, and every 2≤u≤500. There are 55 matrices, as follows directly by enumerating positive a,d,c−a,b−d in E=b(c−a)+a(b−d)≤9. Among 19,654,946 component products and 10,540 modular candidates, only the same Makowski pair passes both matched radicals. The log is `all-matrices-9-u500.jsonl`. These bounds leave other exponent patterns, larger u and the full frozen proposition open.
