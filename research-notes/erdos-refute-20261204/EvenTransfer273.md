# Reassigning the even part of Erdős 273

Write the original prime-minus-one modulus as `2m`. An allowable half-modulus satisfies `m≥2` and `2m+1` prime. For even original integers use the variable `t=n/2`. With `t=0 mod 2` occupied, write the remaining odd values as `t=2x+1`. The odd original integers must be covered separately with half-moduli unused by the even construction.

## Sparse transfer classes

The six pairs `(3,1), (6,3), (8,1), (9,8), (18,11), (36,23)` together with `(2,0)` leave precisely `t=5 mod 72`. The eight pairs `(3,1), (6,5), (8,1), (9,0), (18,3), (36,15), (48,45), (96,21)` together with `(2,0)` leave precisely `t=69 mod 288`. The three additional pairs `(576,69), (128,101), (384,165)` cover that last progression. The complete even system has period 1152.

A second construction keeps more small half-moduli available for the odd part. Start with `(2,0), (3,1), (6,5), (9,0), (18,3)`. Checking eighteen residues gives exactly `t=15 mod 18` as the uncovered integers. Write `t=15+18z`. A new residue class modulo `m` that meets this progression selects one class of `z` modulo `m/gcd(m,18)`. Assigning eleven further half-moduli covers the progression. All 16 pairs are in `even-closed-4320.txt`. The complete system has period 4320 and its only half-moduli at most 35 are 2, 3, 6, 9 and 18. The file `branch18_273.py` searches these single-progression completions. All sixteen source pairs are checked independently over the full period.

```text
python check_even_transfer273.py
```

## Cost of reserving 3 or 6

If either half-modulus 3 or 6 is retained for the odd part, ten further even classes, with arbitrary moduli, leave uncovered at least **19/270** of the `x`-integers. Both half-moduli induce the same modulus 3 on `x`, and either can implement each of its three residues. Consequently, with ten classes the entire remaining set cannot lie in one residue modulo 15 or larger, or in two residues modulo 29 or larger, in `x` coordinates.

To verify the bound, use the base `B=180`. Select as the core the available half-moduli with effective modulus `d=m/gcd(2,m)` dividing 180 and at most 15. With 3 reserved, the core half-moduli are 6, 8, 5, 9, 18, 20, 15 and 30. Enumerate all subsets and all their residues, retaining the number selected. Translation is harmless. For configurations with the same number of selected classes at the same stage, one can discard any residual containing a translate of a smaller residual. Every later choice can be translated and applied to the easier configuration, where it leaves no more holes. For a resulting residual `R` modulo `B`, an outside class with effective modulus `d` and `g=gcd(B,d)` covers at most

```text
(g / (B*d)) * max_j |{r in R : r = j mod g}|
```

of all integers in `R`. Subtract the largest `10-k` such upper bounds when `k` core classes were used. For `m>4000` each class has density below `1/2000`, so the bound also accounts for arbitrary larger eligible moduli. The exact minimum lower bound over the enumerated states is `19/270`. The checker uses integer arithmetic and Python's `Fraction`.

```text
python even_density273.py 180 10 15
```

## Exactly optimal six-, seven- and eight-class prefixes

For `k=6,7,8`, the minimum possible density left among `x` by `k` distinct additional half-moduli is respectively `1/36, 1/72, 1/144`. The extremal sets of half-moduli are as follows.

| k | Forced half-moduli |
|---:|---|
| 6 | 3, 6, 8, 9, 18, 36 |
| 7 | the preceding six and 48 |
| 8 | the preceding seven and one of 96 or 288 |

Apply the preceding conditional-density enumeration with one half-modulus reserved. The entries in each row below are lower bounds on the uncovered fraction of `x`. Every bound exceeds the corresponding claimed minimum. Half-moduli 3 and 6 have identical effective modulus on `x`, as do 9 and 18.

| k | 3 or 6 reserved | 9 or 18 reserved | 36 reserved |
|---:|---:|---:|---:|
| 6 | 3/14 | 7/90 | 7/135 |
| 7 | 1/6 | 8/189 | 13/540 |
| 8 | 11/90 | 2/189 | 31/3780 |

Thus any extremizer must use 3, 6, 9, 18 and 36. On `x`, these five have effective moduli `3,3,9,9,18`. They cover at most `17/18`, and preserve at least one entire progression `x=a mod 18`, which has the form `t=b mod 36`. Any further eligible half-modulus meeting this progression covers a single class of it of relative modulus `d=m/gcd(m,36)`. The unused half-moduli include none with `d=1`, only 8 with `d=2`, and only 54 with `d=3`. This follows by testing `m=d*g` for each divisor `g` of 36. Therefore for six terms the last class must be 8 to cover at least one half of that progression. For seven terms without 8 the remaining two can cover at most `1/3+1/4<3/4` of it. For eight terms without 8 the remaining three can cover at most `1/3+1/4+1/4<7/8`. In each case 8 is forced, and at least one progression `t=c mod 72` survives. The only new local modulus of relative index 2 on this progression comes from 48. For seven terms the last class must eliminate one half. For eight terms the last two must eliminate three quarters, and without 48 they eliminate at most two thirds. Finally, on the surviving `t mod 144` a last class can eliminate one half only with `m=96` or `m=288`. All these bounds apply to the surviving progression even when additional progressions have been left elsewhere. The displayed examples attain the stated densities. For `k=8`, interchanging 96 and 288 in the final bisection gives both modulus sets.

Adding `(288,69)` to the eight-term example which uses 96 produces a complete cover with nine additional classes and `(2,0)`, hence ten half-moduli in total. This is the minimum over **all** single-side covers, with no upper bound on the half-moduli. Indeed, the result above excludes any complete system of at most nine containing 2, up to translation. Omitting 2, even ten arbitrary classes leave uncovered at least `197/4620` by the same conditional-density argument on the original half coordinate with base 30 and no reserved `m≥3`.

The modulus set of a shortest complete system is **unique**. With nine extra classes, forbidding 3 or 6 leaves density at least `7/90` on `x` using the base-90 check. Once both are used, one entire `t mod 6` survives since those two classes each cover one of the three odd residues modulo 6. On this progression seven further classes are available. The checker now uses effective moduli `m/gcd(6,m)` on base 60. Omitting 9 or 18 gives remaining relative density at least `1/15`. Omitting 36 gives a lower bound `4/315`. Hence the same five core moduli are forced. Consider one surviving `t mod 36`. If the four remaining classes omit 8, their relative moduli include at most one 3 and one 4, with the others at least 5. Their total mass is at most `1/3+1/4+2/5=59/60`. On the surviving `t mod 72`, omitting 48 leaves only two possible classes of relative index 3, from 54 and 216, and all others have index at least 4. Three such classes cannot cover. Finally, the last two classes must each cover half of some `t mod 144` and therefore use 96 and 288. The unique modulus set is `{2,3,6,8,9,18,36,48,96,288}`. The uniqueness here concerns the modulus set. Each corresponding original prime-minus-one modulus is twice its displayed half-modulus.

```text
python check_optimal273.py
```

## Independently selected odd classes

Fix the first complete even system, of period 1152. An odd completion then needs at least one half-modulus with a prime factor at least 29. For each prime `q≤23` select the disjoint list of eligible half-moduli `D[q]` recorded in `check_even_transfer273.py`. Whatever the chosen residues for this list, its projections onto the `q`-coordinate eliminate at most `c[q]=sum(q^(-v_q(m)) for m in D[q])<1` of that coordinate. Condition on avoiding these projected residues independently for each prime. A remaining modulus `m` can then cover at most `prod(1/(1-c[q]) for q dividing m)/m`. The total weighted mass of all 23-smooth positive integers is the Euler product with local factors `1+1/((q-1)*(1-c[q]))`. Subtract the exact masses of provably unavailable integers up to `10^8`, the even system, and the chosen lists. The exact remaining upper bound is less than `0.998206`. The unexamined tail is included in the Euler product. The independent verifier above calculates this bound using the Python standard library.

For the period-4320 even system, a separate run of `odd_sieve273.py` gives a 19-smooth upper bound below `0.939793`. The 23-smooth test for this system returned an upper bound greater than one. A direct independent odd search left 2,003 holes modulo 5,040 and 8,568 modulo 27,720. In the lifted trial `odd-after4320-5040-search-6655.json`, using factors 11 and 13 left 178,750 residues out of 720,720. In `odd-after4320-growth-23.json`, using factors 23 and 13 starting at 27,720 left 1,863,436 residues out of 8,288,280. These concrete odd assignments and both complete even systems give no pair with disjoint half-moduli covering both parities. Full problem #273 remains open in this work.

The public problem record gives Selfridge's example when the original prime 3 is allowed. A public computation shows that all eleven half-moduli in Selfridge's fixed example are needed if one only considers subsets of those eleven. A separate research note gives a lower bound on the largest prime of a hypothetical solution. Neither of those statements gives the unrestricted shortest single-side classification proved above. [Problem record](https://www.erdosproblems.com/273), [public computation](https://lemmapark.com/programs/erdos-open/challenges/Lemma.erdos_273), [research note](https://github.com/idealombrer/erdos-273-covering-pm1/blob/master/PAPER_273.tex).
