# Local congruence exchanges for Erdős problem 273

All moduli here are half-moduli, so their admissibility criterion is primality of 2d+1, with d at least 2. Combining independent covers of the two parities would require their half-modulus sets to be disjoint.

## Constructive exchanges

The supplied cover excluding d=2 reduces from 665 classes to 583 in `thin-001.txt`. The incremental SAT check represents every residue modulo the common period 15,437,822,400 by its prime-power digits. The solver verified completeness before and after deletion.

Using this cover on one side and `checked-half-no3-5040.txt` on the other starts with 23 shared half-moduli. The latter file has period 10080. Deleting d=168 from it leaves 8 base residues uncovered. Applying the successive factors 31, 19, 23 and 3 to this base period gives period 409,661,280. Exactly 185 fresh admissible half-moduli repair every residual class. The two complete covers `thin-001.txt` and `mixed-168-half.txt` now share 22 moduli. The explicit residue-by-residue quotient-slice audit checked all 325,128 affected positions.

A second construction starts with `checked-half-no3-3780.txt`, of period 7560. Deleting 135, 1260 and 3780 simultaneously leaves 3 base residues. Adding 100 new classes completes the cover with period 29,733,480. For this pair the number of shared half-moduli drops from 29 to 26. The audit checked 11,799 affected positions. The second covered side is in `alt-triple-half.txt`.

Each patch is tested twice, using unsatisfiability in CRT digit variables and by independently intersecting every added congruence with each residual progression. The latter check only stores one Boolean array per progression. Both constructions preserve a full cover on each side and still have repeated moduli across sides.

## Obstructions to simpler exchanges

The starting 583- and 24-class covers have a set of 49 old congruences for which the only possible single replacement labels come from a set of size 26, if each replacement must preserve all points formerly private to its own old class. For each of the 49 classes, `hall-certificate.json` lists explicit private integers. A proposed replacement modulus must divide all pairwise differences in that list. Trial division of those greatest common divisors gives the 26 labels. Thus this model requires at least 23 repeated assignments. Translations of a complete side preserve the difference obstruction, as do affine automorphisms modulo its period: the period and the gcds of the differences with the period are preserved. The constructive replacements above use multiple labels for one class.

For the original 665- and 24-class covers there is a separate mass obstruction to dedicated substitutions of entire congruence classes. With common half-period T=15,437,822,400 the total old masses are 31,258,179,036/T and 24,458,534,100/T. All admissible d dividing T have combined mass 38,977,424,870/T. Dedicated disjoint groups replacing each full old class therefore have insufficient mass within T.

~~~powershell
python thin.py witness-half-no2.txt thin-001 1
python verify_patch.py mixed-168
python verify_patch.py alt-triple
python verify_hall.py
~~~

The first command uses PySAT/CaDiCaL; the two patch audits use NumPy and SymPy. The Hall certificate verifier uses only the Python standard library. The residue refinements were generated with `mixed_sheets.py`. All results are private.
