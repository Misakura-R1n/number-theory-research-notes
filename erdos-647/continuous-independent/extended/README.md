# Nine adjacent windows

The range is 10^22+10^19 < n <= 10^22+10^20. Each window has width 10^19. The parent directory contains the congruence certificate for reducing to 41 classes.

For a class n = 360360*r + 116396280*t, extended-profiles.json supplies pairs (j,d). At start replay.py checks that d divides 116396280 and 360360*r-j, that 4*tau(d)>j+2, and that (65521*d)^2 < n-j throughout the search interval. Every p from 23 to 65521 is coprime to d. Consequently p dividing n-j gives a divisor dp of n-j, and each divisor of dp and its complementary factor are distinct, proving tau(n-j)>=4*tau(d). Each original shift belongs to the expanded profile.

Build affine-fast.cpp with g++ -O3 -march=native -std=c++20 affine-fast.cpp -o affine-fast.exe. The CPU utility accepts the residue r, starting t, count, output filename and shift list. Its dense sieve uses combined periodic tables for multiple primes. Only the first six tables are applied to all words. The other tables are evaluated only for words which still have active bits. Large prime divisions are evaluated using an unsigned 128-bit product and a 64-bit reciprocal.

Run python replay.py boundary before python replay.py full --workers 6. The first command covers both sides of the original interval endpoint for all classes. It compares the enhanced output with the output of the original CPU implementation after checking the explicit additional exclusions. The second command scans nine windows on CPU. For each window it compares the entire output with the GPU list after applying the extra necessary conditions. Each difference is saved as (n,j,p,d) in extra-witnesses.tsv.gz.

Run python point-replay.py after the CPU and candidate-point audit complete. It rebuilds the CPU candidate set from the class lists. For each candidate it checks j+3 distinct positive divisors of n-j and writes the explicit witnesses to point-witnesses.tsv.gz. independent-9e19.json appears once all nine windows have been replayed.

The CPU pass covers every parameter in the window for the enhanced conditions. Thus every hypothetical solution must appear in its own output, independently of the separate J13 GPU lists. Each complete point audit then excludes all members of this output.

After the per-window explicit witnesses have been created, python verify-archives.py checks both sets of stored TSV witnesses against the CPU files and the J13 files. It hashes each individual computation output and both witness archives. To force all verification steps to run again, use python verify-archives.py --fresh.
