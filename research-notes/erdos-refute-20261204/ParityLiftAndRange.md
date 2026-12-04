# Distinct prime-minus-one coverings

For every eligible prime (p≥5), write (m=(p-1)/2). A complete instance of Erdős 273 asks for two covers of the integers by classes of eligible (m), with disjoint sets of moduli. Applying the maps (t↦2t) and (t↦2t+1) gives the two parities of the original system.

## An explicit half-cover omitting modulus 2

The 665 classes in `witness-half-no2.txt` cover the integers. Their moduli are distinct, all satisfy (m≥3) and (2m+1) prime, and their common period is (15,437,822,400). The construction is recorded in `walk2-no2-332640.txt` and `sparse-no2-332640.json`. The independent verifier uses the Python standard library.

```text
python check_lift273.py sparse-no2-332640.json --ban 2
```

The verifier tests eligibility by trial division. The initial period 332640 has 1107 uncovered residues. Each time the period (L) is enlarged to (qL), the verifier replaces every remaining representative (r) by all (r+jL, 0≤j<q), then removes exactly the representatives lying in a newly assigned class. The residue counts after adding the factors (2,3,5,7,13,17) are respectively 1907, 2563, 2371, 7002, 3849 and zero. Thus the finite computation covers all integers. The smallest moduli left to a second cover are 2, 23, 29, 41 and 53.

Complete half-covers containing 2 and omitting 3 are in the files `checked-half-no3-*.txt`. Some also omit another prescribed small modulus, including 5, 8 or 9; see `checked-walk-no3-*-15120.txt`. These half-covers share moduli with the 665-class system. A pair with disjoint moduli remains to be found.

## A necessary unrestricted range condition

**Every full covering uses a prime (p>3300).** The proof tests all allowable primes up to 3300 and allows arbitrary residues in both parities.

1. Start with the pool of all (m=(p-1)/2) in this range. On a given half, a class of modulus (m) divisible by (q) pins one residue of the (q)-coordinate modulo (q^{v_q(m)}). When the sum of (q^{-v_q(m)}) over all the current (q)-divisible moduli is less than one, the coordinate can avoid them simultaneously. A residue escaping the other moduli would extend to an escaping residue by CRT. Thus those moduli can all be discarded in each half. Several different coordinates can be discarded together. Iterate the certified waves in `finite273-witness-3300.json`.
2. In the remaining pool choose the certified disjoint lists (D_q) for (q=7,11,13,17). For each half independently condition the uniform measure to avoid the listed classes on coordinate (q). The retained fraction is at least (1-c_q), where (c_q=\sum_{m∈D_q}q^{-v_q(m)}<1); the restriction may include arbitrary representatives for classes assigned to the other half. A surviving modulus (m) now has mass at most (m^{-1}\prod_{q\mid m}(1-c_q)^{-1}), with the product running only over these four coordinates.
3. Use core period (B=60). Enumerate which half uses each core modulus (m\mid B), and its actual residue; omitted moduli may be added freely. For a given half let (R) be its uncovered residues modulo (B). Translating a configuration preserves feasibility. If another allowed arrangement of the same core moduli leaves a subset of a translate of (R), use that easier arrangement. For every remaining modulus with (g=\gcd(B,m)), conditioning the base coordinate on (R) costs at most (h_R(g)=g\max_j\#\{r∈R:r≡j\pmod g\}/|R|). This coordinate is independent of those in step 2.
4. Group the remaining moduli by (g). Write (A_g) for the sum of their step-2 upper masses. If the two halves both cover, then for every (0≤t≤1) the necessary inequality

```
1 ≤ Σ_g A_g max(t h_R₀(g), (1−t) h_R₁(g))
```

   holds, since each modulus is available to at most one half. The function in (t) is piecewise linear and its minimum occurs at 0, 1, or when one pair of weighted profiles is equal. In the 288 profile pairs the largest of these minima is (174052982387/174260696400<1). This excludes a complete cover in the stated range.

```text
python check_range273.py finite273-witness-3300.json
```

This second standard-library verifier builds the initial pool itself, checks each sieve inequality as a rational number, enumerates all core configurations up to translation before removing dominated configurations, and calculates each final bound as a fraction. A second smaller-period certificate excludes (p≤3000) using (B=30). The earlier public research note obtained (p>877) by a distortion sieve. [Research note and certificates](https://github.com/idealombrer/erdos-273-covering-pm1)

## Infinite smooth pools

The same projection bound excludes all 11-smooth half moduli in an arbitrary complete covering, without an exponent bound. Fixing Selfridge's odd half further excludes completions using only 43-smooth (m). For the latter test use `python smooth273.py 43 1 --selfridge --limit 100000000`. Its upper bound is approximately 0.991281. In these tests the unexamined tail is included: the conditioned mass of **all** smooth numbers is given by an Euler product with local factor (1+M_q/(q-1)) if divisibility by (q) costs multiplier (M_q). Subtract the exact masses of verified unavailable integers up to the cutoff. Finite tests of primality in this part use SymPy. The simple check for the finite unrestricted 3300 bound above is independent of SymPy.
