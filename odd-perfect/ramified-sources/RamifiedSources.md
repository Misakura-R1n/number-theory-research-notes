# Ramified singleton sources in an odd perfect number

The frozen target is `L-odd-perfect-rough-ramified-singleton-count` in the official odd-perfect blue factor-chain route. It asks for absolute integers D ≥ 5 and K > 0 bounding the number of special sources by K times one plus the number of targets reached by some edge of order 1 through D. A source p is special when ℓ = vₚ(n)+1 is a prime exceeding D, p ≡ 1 modulo ℓ, there is one target q reached at order exceeding D, q has just p as its incoming source, and v_q(n) is even.

## Exact arithmetic consequences

Since n is odd and perfect and the divisor sum is multiplicative, the odd number Φℓ(p) divides n. Every prime s dividing it has order ℓ for p modulo s, unless p ≡ 1 modulo s, in which case s = ℓ. Expansion about p = 1 modulo ℓ shows that the ℓ-adic valuation of Φℓ(p) equals one. Thus the singleton hypothesis forces Φℓ(p) = ℓ qᵉ. The incoming condition and σ(n)=2n give e=v_q(n)>0, which is even. The prime ℓ itself is a short target. Distinct special sources have distinct q because each q receives from just one source. The frozen brief already gives the cyclotomic identity.

The following restrictions also hold.

* **The source must satisfy p ≡ 1 modulo 4.** Apply Rotkiewicz's Theorem R1(2) as stated by Luca and Walsh to the Lehmer pair α=p, β=1. Its parameters L=(p+1)² and M=p are coprime, L−4M=(p−1)²>0, and the Jacobi symbol (L/M) is 1. If p ≡ 3 modulo 4 then (L,M) ≡ (0,3) modulo 4, so R1(2) forbids Φℓ(p)=ℓ times a square. [Luca and Walsh, p. 48](https://www.impan.pl/shop/publication/transaction/download/product/83508)
* **The exact transfer law is vℓ(p−1)=vℓ(q−1)+vℓ(e).** Write h=p−1. In Φℓ(1+h)/ℓ, the linear coefficient is (ℓ−1)/2, an ℓ-adic unit. Every higher correction has valuation strictly larger than vℓ(h). The term h^(ℓ−1)/ℓ also satisfies that inequality because ℓ≥7. Hence vℓ(Φℓ(p)/ℓ−1)=vℓ(h). On the other side q≡1 modulo ℓ since the order is ℓ, so lifting the exponent in qᵉ−1 gives the claimed equality. In particular the ℓ-adic depth of q−1 cannot increase along this edge.
* **The prime power strictly decreases.** We have qᵉ = Φℓ(p)/ℓ < p^(ℓ−1)·p/(ℓ(p−1)) < p^(ℓ−1). Therefore the edges from special sources have no directed cycle.
* **When ℓ = 7, 11, 13, 17, no such p exists at any height.** These are exactly the four indices verified in the cited paper and its references. Ivorra posed the general rational-point statement for the curves Dℓ as Question 2. For each individual ℓ≥7 the rational points form a finite set by Faltings, but the assertion about special sources needs an absolute constant, independent of ℓ. [Ivorra, Theorem 2 and Question 2](https://www.impan.pl/shop/publication/transaction/download/product/88117)
* **An odd-exponent class-number obstruction.** If an odd prime r different from ℓ divides e, Dupuy's Theorem 1.1 forces r to divide the relative class number of the ℓth cyclotomic field. This follows by writing qᵉ=(q^(e/r))ʳ. The theorem leaves powers of two open. [Dupuy, Theorem 1.1](https://www.impan.pl/shop/en/publication/transaction/download/product/83678)

If e = ℓ−1 and the successor q is another special source of index ℓ, the equality e(q−1)/ℓᵗ ≡ ((ℓ−1)/2)(p−1)/ℓᵗ modulo ℓ, with t=vℓ(p−1), gives 2(q−1)/ℓᵗ ≡ (p−1)/ℓᵗ modulo ℓ. This stronger congruence follows from the same linear terms.

## A necessary consequence of failure

Fix D≥5. Suppose no K works for this D. For each m≥1 take n with more than m times one plus the number of short targets in special sources. Each index ℓ belongs to the short targets. Pigeonholing gives an ℓ with strictly more than m different special sources of precisely that index. Every such source supplies four distinct rational points on Dℓ. They are (p,±y) and (1/p,±y/p^((ℓ−1)/2)), where y=q^(e/2). The reciprocal pairs use the palindromicity of Φℓ and are disjoint between sources. Including (1,±1) gives at least 4(m+1)+2 points. Since each fixed Dℓ has finitely many rational points, the requisite indices ℓ tend to infinity along a subsequence.

Consequently, a uniform bound on the number of positive prime integral abscissae of Dℓ for all sufficiently large ℓ would already suffice for the frozen statement. The irreducibility of Φℓ and the absence of cycles alone do not supply such a bound. Failure of the frozen statement would force unboundedly many distinct prime integral abscissae on individual members of Ivorra's family, on an unbounded sequence of indices.

## Reproducible finite exclusion

Run `python square_sieve.py --bound 10000000`. The script sieves the primes p ≤ 10,000,000 and all prime divisors ℓ≥7 of p−1. Among the 1,293,192 eligible pairs, none has Φℓ(p)/ℓ a square. Every rejection is witnessed modulo 8 or by a prime at most 73. The full histogram is in `sieve-10M.txt`. The filter is also checked against direct integer evaluation on small inputs and the ramified positive control 313²+313+1 = 3·181².

To justify the mod-8 stage, use p² ≡ 1 modulo 8. Then Φℓ(p) ≡ 1 + ((ℓ−1)/2)(1+p) modulo 8. Agreement with ℓ times an odd square requires 16 to divide (ℓ−1)(p−1). For an odd test prime r differing from ℓ and p not congruent to 1 modulo r, the quotient has the same quadratic character as (p^ℓ−1)(p−1)ℓ. The other two cases give residue 1 directly. A fixed list of moduli cannot settle all p because the class p ≡ 1 modulo their product times ℓ passes every test.

These restrictions leave the uniform count of sources over all large ℓ open. The verified finite exclusion only bounds source primes, and the descending prime-power property does not give a uniform bound on a chain length.
