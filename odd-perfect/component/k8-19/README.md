# Eight odd primes with prefix 3, 5, 19

There are no sorted eight-prime supports with this prefix satisfying the necessary proper-prefix and D = R − 2φ(R) = 3 conditions. This closes the 1,989 SKIP records in ../k8-independent/fourth19-capped.log. The old pass covers its other branches.

| Fourth prime | Historical five-prime prefixes | Six-prime prefixes | Factored leaves | C integer hits |
|---|---:|---:|---:|---:|
| 97 | 1,693 | 6,941,055 | 16,483 | 1 |
| 103 | 146 | 1,309,017 | 39,332 | 1 |
| 107 through 197 | 150 | 195,285 | 564 | 0 |
| Total | 1,989 | 8,445,357 | 56,379 | 2 |

For a six-prime prefix with radical R and F = 2φ(R), set h = gcd(R,F) = 3, A = F/h, a = R/h, g = A−a, d = 3/h = 1. An increasing prime tail p,q must have g p q = A(p+q−1)−d. Therefore x = gp−A is positive, N = Aa−gd, N/x = gq−A, and x² < N. Across all the five-prime prefix lines, simple substitution gives A < 2·10^15 and g p6 < 4·10^15, with p6 denoting the last prefix prime. The C intermediate products fit unsigned 128 bits and the listed search indices fit unsigned 64 bits.

For x ≤ floor(sqrt(N/g)), tail.c directly enumerates odd p. On the complementary interval the trace s = p+q = (2A+x+N/x)/g is decreasing in x. Since p,q are odd, pq≡s−1 mod 4. Thus a(s−1)≡d mod 4g and gcd(a,4g)=1. For each such s test whether s²−4[A(s−1)−d]/g is a square. Splitting at the threshold is an efficiency choice. When the cost limit is exceeded, factor.gp instead enumerates all divisors x with x² < N. It checks the product of the proved prime powers and tests both resulting integers.

The three final logs are final97.log, final103.log, and final107.log. Running audit.py independently enumerates the divisor pairs in the compressed archives. This gives 14 integer pairs passing the divisibility and order conditions. Together with the two C hits, all 16 have explicit nontrivial factors in composites.json. The 104,207 distinct factors used in the three archives have a prime sieve and 237,855 recursive Lucas–Pratt certificates, verified using Python integer arithmetic in pratt.py. The 2,847 synthetic and random equation inputs in smoke.py produced all 2,064 expected ordered prime pairs.

## Replay

Run make_inputs.py to regenerate prefixes.txt from the stored prior pass. Compile tail.c with GCC supporting unsigned 128-bit integers (gcc -O3 tail.c -o tail.exe). Run:

    tail.exe prefixes.txt 170000 97 97 final97
    tail.exe prefixes.txt 170000 103 103 final103
    tail.exe prefixes.txt 25000 107 197 final107

The GP binary path for replay is defined in factor.py. To regenerate the three compressed factor archives use the following commands, passing the final deferred line lists.

    py factor.py proved97 0 1000000 --inputs final97-deferred.txt --save-factors
    py factor.py proved103 0 1000000 --inputs final103-deferred.txt --save-factors
    py factor.py proved107 0 1000000 --inputs final107-deferred.txt --save-factors

The checked archives already exist. Run py audit.py and py pratt.py to verify the divisor and factor-primality evidence without PARI. The divisors in composites.json are checked directly by verify_hits.py. To rerun the synthetic tests, compile smoke.c with the same compiler and run py smoke.py. This is a private finite computation. It has not been converted into a Lean proof.
