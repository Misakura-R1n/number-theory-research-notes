# Independent CPU replay for Erdős 647

The interval is 10^22 < n <= 10^22 + 10^19. The predicate under test requires tau(n-j) <= j+2 for all 1 <= j < n.

## Reduction to congruence classes

If d divides m=n-j, and d*d < m, each positive divisor x of d gives two distinct divisors x and m/x of m. The two sets are disjoint since x <= d < sqrt(m) < m/x. Thus 2*tau(d) > j+2 rules out n.

Run python wheel.py. Starting at modulus 1, it adds the prime factors of 116396280 one by one. For a lifted residue a, a divisor d of the new modulus gives j = a mod d. If 0 < j <= 2*tau(d)-3, all n in that class fail. All d in this enumeration satisfy d*d < 10^22-j. Each discarded residue has its own witness in wheel-classes.json. The last step leaves 41 residues.

## Sieve and cross-check

Compile in this directory with g++ -O3 -march=native -std=c++20 affine.cpp -o affine.exe. Run python check.py ends and python check.py full. Each command reads the corresponding GPU survivor files in the neighbouring continuous-10000000000000000000000-10000000000000000000 directory to compare sorted parameter lists.

The CPU kernel uses only primes 23 through 65521 and shifts 1,2,3,4,5,6,8,9,10,12,18,20,24. For n in the 41 classes, j divides n for each such j. If p divides n-j, the coprimality of p and j gives d=p*j dividing n-j with 2*tau(d)=4*tau(j)>j+2. The interval guarantees d*d<n-j. Test bit masks correspond to actual residues of n=A+B*t. The output stores t in ascending order and excludes the upper endpoint of each parameter count.

Run python direct.py to recheck a positive control and its neighbours in all 41 classes, using direct modular reduction and trial division to construct the list of primes.

## Final witness replay

The source witnesses are in the neighbouring continuous-audit/points-1e19.jsonl. Run python end-to-end.py --full after check.py full. For each n in that file the checker takes the supplied positive divisors x of n-j and builds the set of x and (n-j)/x, checking exact divisibility and distinct cardinality > j+2. It also reconstructs the candidate set from all 41 CPU output files and compares both sets exactly.

The JSON files with each class include the lower t, count and SHA-256 of the survivor list encoded as ASCII decimal integers separated by single LF. The check consists of a finite CPU computation with separately replayable witnesses. The original unbounded existence question remains open.
