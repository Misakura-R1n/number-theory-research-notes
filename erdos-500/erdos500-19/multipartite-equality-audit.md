# Equality part sizes in the finite complete multipartite bound

Use the notation and equations (1)–(6) of full-multipartite-proof.md. For n=3t+r and t≥2, the following are precisely the unordered triples of part sizes attaining the balanced value. The entries in the table are offsets to t.

| r | Offsets |
|---|---|
| 0 | (0,0,0), (1,0,−1) |
| 1 | (1,0,0), (2,0,−1), (1,1,−1) |
| 2 | (1,1,0), (2,0,0), (2,1,−1) |

## Necessity

In the case s≤b, merging two positive parts among those forming s strictly decreases their contribution by (3), since s≤t. Hence equality requires at most three nonempty parts. If z≥0 in (5), equality requires x,z≤2 and y≤1. If z=−u<0 with u≥2, the lower bound C(2u,3)−C(u+1,2) is strictly positive. For u=1 and y≥2, x≥3 and both P(x) and P(y+1) are at least one, overcoming P(−1)=−1 strictly. For u=y=1, x=r+2. The alternate h=t−1 estimate is strict for r=0, and (5) is strict for r=2. At r=1 the only additional possibility is (t+3,t−1,t−1).

This last tuple cannot attain the bound. Equations (1) and (2) require ΣG_t(d)=1. In a topological order of the largest part A together with small part B, the last vertex has outdegree ≤t−1, since all its outneighbors lie in the other small part. It is therefore the unique vertex of degree t−1. The same holds for A and the other small part C. These two last vertices must coincide in A and have no outneighbors in either B or C. This contradicts t≥2.

When s>b and a≤t, the lower bound from (t,t,t,r) is strict for r>0. For r=0 a nontrivial transfer between distinct parts of sizes at most t gives strict concavity, so equality requires three parts each of size t. When s>b and a>t the splitting gain is ≥t. For t≥5 this strictly dominates the possible loss 4. For smaller t, if e=0 then h≥2. The only possible cancellation is u=2,t=4,r=0. The remaining four vertices must form four singletons as b<2, and replacing them by (2,1,1) strictly lowers their contribution. When e=1, h≥1. At u=1 the possible loss 1 is smaller than t. At u=2 only t=3,4 need examination. For t=4, j=2 and the splitting gain is 7. For t=3, r>0 the loss is at most 1, and r=0 gives the partition (6,1,1,1) on 9 vertices. Its 20 internal triples and at least 15 missing triples from the 21 arcs give 35>30. At u=3 the only possible cancellation has t=4,r=0 and gives (9,1,1,1). Its 84 internal triples already equal F₀, and the sum of outdegrees is 30>12, giving additional missing triples. This exhausts the exceptional parameters in (6).

## Constructions

The balanced profiles use the cyclic three-part construction. For the remaining profiles, at t=2 take the orientations below. Each of the three entries lists a Boolean matrix by rows, with one indicating an arc from the row vertex to the column vertex. The first vertex of each part is marked.

| Sizes | A to B | B to C | C to A | Degrees by part |
|---|---|---|---|---|
| (3,2,1) | 11/00/11 | 1/1 | 101 | (2,1,2), (2,2), (2) |
| (4,2,1) | 11/00/01/11 | 1/1 | 1001 | (2,1,2,2), (3,2), (2) |
| (3,3,1) | 101/000/001 | 1/0/1 | 100 | (2,1,2), (3,3,2), (2) |
| (4,2,2) | 11/11/11/00 | 10/10 | 1110/0000 | (3,3,3,2), (2,2), (3,2) |
| (4,3,1) | 101/000/001/111 | 1/0/1 | 1001 | (2,1,2,3), (3,3,2), (3) |

The row neighborhoods of each matrix are nested, excluding directed four-cycles on those two parts. Any induced directed four-cycle in a complete multipartite graph uses exactly two parts. The marked vertices form a directed triangle. Every vertex has one outneighbor among those three vertices, and each marked vertex has degree 2 or 3. Substitution of the listed degrees into the missing-triple identity gives 14 edges at n=6, 23 at n=7 and 36 at n=8, as required for the respective rows.

Duplicate each marked vertex once within its own part, inheriting all arc orientations. Duplicating rows and columns preserves the nesting property. Every old vertex gains one outneighbor, and the new copies have one more outneighbor than the former marked vertices. Thus G_{t+1}(d+1)=G_t(d) preserves the contributions of the old vertices, and the three new contributions vanish. The difference of the part contributions from the balanced case is ΣP(wᵢ−t) by (2), and the three offsets are unchanged. The new configuration attains equality at t+1 and has the same marked triangle property. Induction proves attainability for every t≥2.
