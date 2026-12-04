# Development of the cubic eighth-moment estimates

## save partial bounds and residual

Bound the eighth moment by the size of the index difference set times
M^epsilon Z^4. This proves the target for Z <= M^(7/16), and the
ordinary eighth-moment estimate also proves it for epsilon > 1/8.
Control bounded-span collisions by overlapping windows. Bound slices
with small differences between cross-side two-term index sums by
shifted correlation. Separate the homogeneous height-one collisions.

The remaining count has distinct subset sums and all cross-side
two-term index sums separated by more than floor(M^(7/8)). Its
uniform bound is open in this checkout. This is a local progress
commit. The full frozen theorem is not claimed.

Sources:
* Hughes and Wooley, Discrete restriction for (x,x^3) and related topics,
  Section 4, https://doi.org/10.1093/imrn/rnab113
* Althofer, Chen, Perelli and Pintz, Section 3 (the task source),
  https://arxiv.org/html/2611.09386v1#S3
* Support sumset argument in Theorem A of
  https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5542
* guino-yang, divisor, mixed energy and Fourier counts, in the verified
  modules Taskdda5bdac590d63962e81a07e and Task03400ed3c3aedc6b6eaf1e6b,
  commits 04f59920a and 8a18d33a1. Adapted under Apache-2.0.
* p60src, fixed height-one affine collisions, Taskfce4f897e7865b76996c44a5
  (55bcab847), and zsc907, shifted fiber correlations,
  Task3fe8f4b6a312c7250b2be3b3 (d8b48cc51).

## count fixed-size supports and isolate vertex links

For every fixed cubic, bound the mean eighth moment over the uniform
Z-subsets of [1,M] by C M^epsilon Z^5. Distinct-index residual
collisions have exactly eight support vertices. Bipartite incidence
counting gives their exact hypergeometric retention factor, and the
full-interval eighth moment then bounds their mean contribution by
C M^epsilon Z^8 / M^3.

For the pointwise problem, a light vertex in every induced residual
family suffices by deleting vertices. Conversely the desired pointwise
bound forces a light vertex with at most an eightfold change of constant.
The needed uniform estimate on a vertex link has not been proved.
This commit records private progress, not the frozen theorem.

References: Hughes and Wooley, Section 4, https://doi.org/10.1093/imrn/rnab113
and the verified modules Taskdda5bdac590d63962e81a07e (full interval)
and Taskfce4f897e7865b76996c44a5 (bounded affine-relation family).
Fixed-size double counting uses Mathlib Finset.card_filter_powersetCard_subset
and Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow.

## Bound the cubic eighth moment on rational frequency grids

Sum the translated character over complete residue classes and count the
nonzero four-versus-four value differences by their divisors. This bounds
the total eighth moment on arcs of radius M^{-3} and denominators up to
M^{11/8}, for every support of size at most M^{5/8}. The complement of
those arcs still requires a bound before the frozen theorem can be submitted.

The character expansion uses Task03400ed3c3aedc6b6eaf1e6b by guino-yang.
The full eighth moment and divisor estimate are from that author's
Taskdda5bdac590d63962e81a07e. Earlier reductions and sources are
recorded in the task file.

## Control the contribution from large four-term representation counts

Group octuples by the common difference of their two pairs of polynomial
values. Test the large representation counts against themselves and bound
the resulting pair kernel by the number of representations of a nonzero
polynomial difference. This bounds the entire high tail in terms of the
sixth moment and isolates the remaining intermediate representation counts.

References: guino-yang, Task03400ed3c3aedc6b6eaf1e6b, sixth moment;
zsc907, Task3fe8f4b6a312c7250b2be3b3, polynomial pair differences;
Bruedern and Wooley, The Hasse principle for pairs of diagonal cubic forms,
Section 3, for the related exceptional-set testing method with smooth sums.
The frozen statement still needs a uniform bound for the middle range.

## Bound the middle-layer energy on translates of the polynomial differences

Project a collision of two shifted signed triples onto a four-term row.
Cauchy-Schwarz bounds the number of such collisions uniformly in the
shift by the same-support sixth moment. Charge squared multiplicities to
overlapping translated subsets with arbitrary nonnegative weights, and
identify the resulting label energy with the octuple count on those rows.

References: guino-yang, Task03400ed3c3aedc6b6eaf1e6b, for the cubic
sixth-moment bound used at the critical scale. The translated counting
argument is a finite autocorrelation inequality. This does not bound the
cost of a cover for an arbitrary middle layer.

## Bound the sparse eighth moment near independently translated prime grids

For a prime q at least M not dividing the leading coefficient, each residue
has at most three preimages in A. Freeze seven coordinates of the eight-term
congruence and count the eighth with this fiber bound. Sum the character
orthogonality estimates over the grids and integrate over arcs of half-width
M^(-3). If |A| <= M^(5/8) and the denominators sum to at most M^2, the
result is at most 6 M^(7/8) |A|^4, uniformly in every separate grid shift.

References
- Mathlib, Polynomial.card_roots' and ZMod.natCast_eq_natCast_iff, for
  the root count and injectivity of the residues of the input interval.
- The grid expansion already in this file follows the character moment
  identity of guino-yang in the verified community module at
  https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Cuts/Task03400ed3c3aedc6b6eaf1e6b.lean

The unrestricted real-frequency eighth moment is still open in this file.

## Bound cubic collisions with a small reduced linear defect

For fixed linear defect d and nonzero cubic label k, factor the remaining
three variables after pinning the first coordinate. The signed divisor bound
controls the nonzero residual. A finite difference root bound handles zero
residuals. This gives O_P,epsilon(M^epsilon |A|) representations.

Count possible d using the signed divisors of k when |d / gcd(d,k)| <= Q.
The resulting selected octuples obey the requested bound for Q |A| <= M^(7/8).
The energy for the other rows is still unresolved. No submission.

Source for signed divisors and finite difference bounds: guino-yang,
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Cuts/Taskdda5bdac590d63962e81a07e.lean
Background on the unrestricted weighted estimate: Hughes and Wooley, section 4,
https://www.math.purdue.edu/~twooley/publ/20210304kdv.pdf
