import Mathlib
import Lean
open Lean
partial def canonBinders (e : Expr) (d : Nat := 0) : Expr :=
  let x := Name.mkSimple s!"x{d + 1}"
  match e with
  | .forallE _ t b bi => .forallE x (canonBinders t d) (canonBinders b (d + 1)) bi
  | .lam _ t b bi => .lam x (canonBinders t d) (canonBinders b (d + 1)) bi
  | .letE _ t v b nd => .letE x (canonBinders t d) (canonBinders v d) (canonBinders b (d + 1)) nd
  | .app f a => .app (canonBinders f d) (canonBinders a d)
  | .mdata m b => .mdata m (canonBinders b d)
  | .proj s i b => .proj s i (canonBinders b d)
  | e => e

/-- How a child is printed: full names, the types of binders and numerals, proofs in full. -/
def childPpOptions : Options := Id.run do
  let mut o : Options := {}
  for n in [`pp.fullNames, `pp.funBinderTypes, `pp.numericTypes, `pp.proofs,
            `pp.structureInstanceTypes, `pp.letVarTypes] do
    o := o.setBool n true
  return o


noncomputable def recoveredTerm0 : Prop := by
  classical
  exact (
∃ B : ℝ, ∀ x : ℝ, (46909074 : ℝ) ≤ x →
      |(∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log x) - B| ≤
        1 / (20 * Real.log x ^ 3) + 3 / (16 * Real.log x ^ 4)
)

noncomputable def recoveredTerm1 : Prop := by
  classical
  exact (
Filter.Tendsto
      (fun x : ℝ => (∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x)) Filter.atTop
      (nhds (Real.eulerMascheroniConstant + ∑' (p : Nat.Primes),
        (Real.log ((1 : ℝ) - (1 : ℝ) / ((p : ℕ) : ℝ)) + (1 : ℝ) / ((p : ℕ) : ℝ))))
)

noncomputable def recoveredTerm2 : Prop := by
  classical
  exact (
∀ (T F : Finset (ℕ × ℕ)) (r j : ℕ), F ⊆ T → j ≤ r →
      ((T.powersetCard r).filter (fun U => (U ∩ F).card = j)).card =
        F.card.choose j * (T.card - F.card).choose (r-j)
)

noncomputable def recoveredTerm3 : Prop := by
  classical
  exact (
let fiberCost (m r s : ℕ) :=
        ∑ j ∈ Finset.range (r+1), (j-2) * (s.choose j * (m-s).choose (r-j))
      let gbTriples (T : Finset (ℕ × ℕ)) :=
        (((T ×ˢ T) ×ˢ T).filter fun t =>
          t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧ t.1.1.2 ≠ t.1.2.2 ∧
            ((t.1.2.1 : ℤ) - t.1.1.1) * ((t.2.2 : ℤ) - t.1.1.2) =
              ((t.1.2.2 : ℤ) - t.1.1.2) * ((t.2.1 : ℤ) - t.1.1.1))
      ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ (T : Finset (ℕ × ℕ)) (r : ℕ),
        (∀ z ∈ T, z.1 < n ∧ z.2 < n) ∧ 3 ≤ r ∧ r < T.card ∧
        ((3 / 2 : ℝ) + δ) * (n : ℝ) * (T.card.choose r : ℝ) +
          (↑((∑ i ∈ Finset.range n, fiberCost T.card r (T.filter (fun z => z.1 = i)).card) +
             (∑ i ∈ Finset.range n, fiberCost T.card r (T.filter (fun z => z.2 = i)).card) +
             (gbTriples T).card * (T.card-3).choose (r-3)) : ℝ) ≤
          (r : ℝ) * (T.card.choose r : ℝ)
)

noncomputable def recoveredTerm4 : Prop := by
  classical
  exact (
∀ (x1 : ℝ),   (1 : ℝ) < x1 →     x1 < (5 / 4 : ℝ) →       Irrational x1 →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21
)

noncomputable def recoveredTerm5 : Prop := by
  classical
  exact (
∀ (x1 : ℝ),   (1 : ℝ) < x1 →     (5 / 4 : ℝ) ≤ x1 → x1 < (3 / 2 : ℝ) →       Irrational x1 →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21
)

noncomputable def recoveredTerm6 : Prop := by
  classical
  exact (
∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ X : ℕ, B < X ∧ c * (X:ℝ) ≤
      ∑ n ∈ Finset.range (2*X+1),
        if X < n ∧ 50*n < 51*X ∧ Nat.Prime n ∧ Nat.Prime (n+2) then
          Real.log (n:ℝ) * Real.log ((n+2 : ℕ) : ℝ)
        else 0
)

noncomputable def recoveredTerm7 : Prop := by
  classical
  exact (
∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → Real.log (2+(X:ℝ))^3 / Real.sqrt (X:ℝ) < ε
)

noncomputable def recoveredTerm8 : Prop := by
  classical
  exact (
let normal := fun (a b c d u v : ℝ) =>
        (u, v) = (a, b) ∨ (u, v) = (-a, -b) ∨
        (u, v) = (-b, a) ∨ (u, v) = (b, -a) ∨
        (u, v) = (c, d) ∨ (u, v) = (-c, -d) ∨
        (u, v) = (-d, c) ∨ (u, v) = (d, -c)
      let support := fun (a b u v : ℝ) => |a * u + b * v| + |-b * u + a * v|
      ∀ x y a b X Y c d : ℝ,
        a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 →
        (∀ P Q : ℝ,
          (|a * (P - x) + b * (Q - y)| < 1 / 2 ∧
            |-b * (P - x) + a * (Q - y)| < 1 / 2) →
          ¬ (|c * (P - X) + d * (Q - Y)| < 1 / 2 ∧
            |-d * (P - X) + c * (Q - Y)| < 1 / 2)) →
        ∃ u v : ℝ, normal a b c d u v ∧
          0 < u * (X - x) + v * (Y - y) ∧
          support a b u v + support c d u v ≤ 2 * (u * (X - x) + v * (Y - y))
)

noncomputable def recoveredTerm9 : Prop := by
  classical
  exact (
let I := Fin 17
      let E := {ij : I × I // ij.1 < ij.2}
      let normal := fun (a b c d u v : ℝ) =>
        (u, v) = (a, b) ∨ (u, v) = (-a, -b) ∨
        (u, v) = (-b, a) ∨ (u, v) = (b, -a) ∨
        (u, v) = (c, d) ∨ (u, v) = (-c, -d) ∨
        (u, v) = (-d, c) ∨ (u, v) = (d, -c)
      let support := fun (a b u v : ℝ) => |a * u + b * v| + |-b * u + a * v|
      ∀ (a b : I → ℝ) (u v : E → ℝ),
        (∀ i, a i ^ 2 + b i ^ 2 = 1) →
        (∀ e, normal (a e.1.1) (b e.1.1) (a e.1.2) (b e.1.2) (u e) (v e)) →
        (∃ x y : I → ℝ, ∀ e, 0 < u e * (x e.1.2 - x e.1.1) +
          v e * (y e.1.2 - y e.1.1)) →
        ∃ (A B C D : I → ℝ) (weight : E → ℝ),
          (∀ i, 0 ≤ A i ∧ 0 ≤ B i ∧ 0 ≤ C i ∧ 0 ≤ D i) ∧
          (∀ e, 0 ≤ weight e) ∧
          (∀ i, A i - B i =
            (∑ e, if e.1.1 = i then weight e * u e else 0) -
            ∑ e, if e.1.2 = i then weight e * u e else 0) ∧
          (∀ i, C i - D i =
            (∑ e, if e.1.1 = i then weight e * v e else 0) -
            ∑ e, if e.1.2 = i then weight e * v e else 0) ∧
          (∑ i, (B i + D i)) = 1 ∧
          2 * (467553 / 100000 : ℝ) <
            (∑ i, (A i + B i + C i + D i) * (|a i| + |b i|)) +
            ∑ e, weight e * (support (a e.1.1) (b e.1.1) (u e) (v e) +
              support (a e.1.2) (b e.1.2) (u e) (v e))
)

noncomputable def recoveredTerm10 : Prop := by
  classical
  exact (
let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    let G := fun N : ℕ => ∏ p ∈ N.primeFactors.filter (fun p => 2<p), (1+1/((p:ℝ)-2))
    ∃ c : ℝ, 0<c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N →
      c*(N:ℝ)*G N ≤ ((C N).card:ℝ)*(Real.log N)^2
)

noncomputable def recoveredTerm11 : Prop := by
  classical
  exact (
let H := fun N : ℕ => ((Finset.range N).product (Finset.range N)).filter (fun t =>
      t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ N < t.1^3 ∧
      N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
    let G := fun N : ℕ => ∏ p ∈ N.primeFactors.filter (fun p => 2<p), (1+1/((p:ℝ)-2))
    ∀ a b e : ℝ, 1/3<a → a<b → 0<e → ∃ T : ℕ, ∀ N ≥ T, Even N →
      (((H N).filter (fun t : ℕ × ℕ => (N:ℝ)^a < (t.1:ℝ) ∧ (t.1:ℝ) ≤ (N:ℝ)^b)).card:ℝ)
        * (Real.log N)^2 ≤ ((16384/3)*Real.log (b/a)+e)*(N:ℝ)*G N
)

noncomputable def recoveredTerm12 : Prop := by
  classical
  exact (
let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    let target := fun (N : ℕ) (b t : ℝ) => (Finset.Ico 2 N).filter
      (fun p => p.Prime ∧ N<3*p ∧ 3*p<2*N ∧
        0 < (((Finset.range N).product (Finset.range N)).filter
          (fun v : ℕ × ℕ => v.1.Prime ∧ v.2.Prime ∧ v.1<v.2 ∧
            (N:ℝ)^b ≤ (v.1:ℝ) ∧ (v.1:ℝ) ≤ (N:ℝ)^t ∧ (v.1*v.2).Coprime N ∧ N-p=v.1*v.2)).card)
    ∃ δ : ℝ, 0<δ ∧ ∀ b t : ℝ, 1/3<b → b<t → t<1/2 → ∃ T : ℕ, ∀ N ≥ T, Even N →
      ((target N b t).card:ℝ) ≤ (2/5-δ)*((C N).card:ℝ)
)

noncomputable def recoveredTerm13 : Prop := by
  classical
  exact (
(have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => (x5, x6) = (x1, x2) ∨ (x5, x6) = (-x1, -x2) ∨ (x5, x6) = (-x2, x1) ∨ (x5, x6) = (x2, -x1) ∨ (x5, x6) = (x3, x4) ∨ (x5, x6) = (-x3, -x4) ∨ (x5, x6) = (-x4, x3) ∨ (x5, x6) = (x4, -x3); have x2 : ℝ → ℝ → ℝ → ℝ → ℝ := fun (x2 x3 x4 x5 : ℝ) => |x2 * x4 + x3 * x5| + |-x3 * x4 + x2 * x5|; ∀ (x3 x4 : Fin (17 : ℕ) → ℝ) (x5 x6 : Fin (17 : ℕ) → Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x3 x7 ^ (2 : ℕ) + x4 x7 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → x1 (x3 x8) (x4 x8) (x3 x9) (x4 x9) (x5 x8 x9) (x6 x8 x9)) → (∀ (x9 : Fin (17 : ℕ)), x5 x9 x9 = (0 : ℝ) ∧ x6 x9 x9 = (0 : ℝ)) → (∀ (x100 : Fin (17 : ℕ)), x4 x100 = (0 : ℝ)) → ∃ (x10 : Fin (17 : ℕ) → ℝ) (x11 : Fin (17 : ℕ) → ℝ) (x12 : Fin (17 : ℕ) → ℝ) (x13 : Fin (17 : ℕ) → ℝ) (x14 : Fin (17 : ℕ) → Fin (17 : ℕ) → ℝ), (∀ (x15 : Fin (17 : ℕ)), (0 : ℝ) ≤ x10 x15 ∧ (0 : ℝ) ≤ x11 x15 ∧ (0 : ℝ) ≤ x12 x15 ∧ (0 : ℝ) ≤ x13 x15) ∧ (∀ (x15 x16 : Fin (17 : ℕ)), (0 : ℝ) ≤ x14 x15 x16) ∧ (∀ (x15 : Fin (17 : ℕ)), x10 x15 - x11 x15 = ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * x5 x15 x16 - ∑ x16 : Fin (17 : ℕ), x14 x16 x15 * x5 x16 x15) ∧ (∀ (x15 : Fin (17 : ℕ)), x12 x15 - x13 x15 = ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * x6 x15 x16 - ∑ x16 : Fin (17 : ℕ), x14 x16 x15 * x6 x16 x15) ∧ ∑ x15 : Fin (17 : ℕ), (x11 x15 + x13 x15) = (1 : ℝ) ∧ (2 : ℝ) * (467553 / 100000 : ℝ) ≤ ∑ x15 : Fin (17 : ℕ), (x10 x15 + x11 x15 + x12 x15 + x13 x15) * (|x3 x15| + |x4 x15|) + ∑ x15 : Fin (17 : ℕ), ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * (x2 (x3 x15) (x4 x15) (x5 x15 x16) (x6 x15 x16) + x2 (x3 x16) (x4 x16) (x5 x15 x16) (x6 x15 x16)))
)

noncomputable def recoveredTerm14 : Prop := by
  classical
  exact (
(have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => (x5, x6) = (x1, x2) ∨ (x5, x6) = (-x1, -x2) ∨ (x5, x6) = (-x2, x1) ∨ (x5, x6) = (x2, -x1) ∨ (x5, x6) = (x3, x4) ∨ (x5, x6) = (-x3, -x4) ∨ (x5, x6) = (-x4, x3) ∨ (x5, x6) = (x4, -x3); have x2 : ℝ → ℝ → ℝ → ℝ → ℝ := fun (x2 x3 x4 x5 : ℝ) => |x2 * x4 + x3 * x5| + |-x3 * x4 + x2 * x5|; ∀ (x3 x4 : Fin (17 : ℕ) → ℝ) (x5 x6 : Fin (17 : ℕ) → Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x3 x7 ^ (2 : ℕ) + x4 x7 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → x1 (x3 x8) (x4 x8) (x3 x9) (x4 x9) (x5 x8 x9) (x6 x8 x9)) → (∀ (x9 : Fin (17 : ℕ)), x5 x9 x9 = (0 : ℝ) ∧ x6 x9 x9 = (0 : ℝ)) → (∃ (x100 : Fin (17 : ℕ)), x4 x100 ≠ (0 : ℝ)) → ∃ (x10 : Fin (17 : ℕ) → ℝ) (x11 : Fin (17 : ℕ) → ℝ) (x12 : Fin (17 : ℕ) → ℝ) (x13 : Fin (17 : ℕ) → ℝ) (x14 : Fin (17 : ℕ) → Fin (17 : ℕ) → ℝ), (∀ (x15 : Fin (17 : ℕ)), (0 : ℝ) ≤ x10 x15 ∧ (0 : ℝ) ≤ x11 x15 ∧ (0 : ℝ) ≤ x12 x15 ∧ (0 : ℝ) ≤ x13 x15) ∧ (∀ (x15 x16 : Fin (17 : ℕ)), (0 : ℝ) ≤ x14 x15 x16) ∧ (∀ (x15 : Fin (17 : ℕ)), x10 x15 - x11 x15 = ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * x5 x15 x16 - ∑ x16 : Fin (17 : ℕ), x14 x16 x15 * x5 x16 x15) ∧ (∀ (x15 : Fin (17 : ℕ)), x12 x15 - x13 x15 = ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * x6 x15 x16 - ∑ x16 : Fin (17 : ℕ), x14 x16 x15 * x6 x16 x15) ∧ ∑ x15 : Fin (17 : ℕ), (x11 x15 + x13 x15) = (1 : ℝ) ∧ (2 : ℝ) * (467553 / 100000 : ℝ) ≤ ∑ x15 : Fin (17 : ℕ), (x10 x15 + x11 x15 + x12 x15 + x13 x15) * (|x3 x15| + |x4 x15|) + ∑ x15 : Fin (17 : ℕ), ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * (x2 (x3 x15) (x4 x15) (x5 x15 x16) (x6 x15 x16) + x2 (x3 x16) (x4 x16) (x5 x15 x16) (x6 x15 x16)))
)

noncomputable def recoveredTerm15 : Prop := by
  classical
  exact (
let x1 : ℕ → ℤ → ℤ → Prop := fun (x1 : ℕ) (x2 x3 : ℤ) => (3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∨ (3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x3 ∨ ¬(3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x2 ∨ ¬(3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ (3 : ℤ) ∣ (↑x1 : ℤ) - x2 - x3; have x2 : ℕ → ℤ → ℤ → Finset ℕ := fun (x2 : ℕ) (x3 x4 : ℤ) => {x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x2 - x5) ∧ (1 : ℤ) < (↑x5 : ℤ) + x3 ∧ (1 : ℤ) < (↑(x2 - x5) : ℤ) + x4 ∧ ((↑x5 : ℤ) + x3).toNat.primeFactorsList.length ≤ (2 : ℕ) ∧ ((↑(x2 - x5) : ℤ) + x4).toNat.primeFactorsList.length ≤ (2 : ℕ)}; ∀ (x3 : ℕ), Even x3 →   ∃ (x4 : ℝ),     (0 : ℝ) < x4 ∧       x4 < (1 : ℝ) ∧         ∃ (x5 : ℕ),           ∀ (x6 : ℕ),             x5 ≤ x6 →               ∀ (x8 x9 : ℤ),                 x8 ≠ (0 : ℤ) →                   x9 ≠ (0 : ℤ) →                     Even x8 →                       Even x9 →                         (↑x8.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                           (↑x9.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                             let x16 : ℕ → Prop := fun (x16 : ℕ) => Even x16 ∧ x1 x16 x8 x9 ∧ (x2 x16 x8 x9).card = (0 : ℕ);                             (↑(Finset.filter x16 (Finset.Icc (4 : ℕ) x6)).card : ℝ) ≤ (↑x6 : ℝ) ^ ((1 : ℝ) - x4)
)

noncomputable def recoveredTerm16 : Prop := by
  classical
  exact (
let x1 : ℕ → ℤ → ℤ → Prop := fun (x1 : ℕ) (x2 x3 : ℤ) => (3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∨ (3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x3 ∨ ¬(3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x2 ∨ ¬(3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ (3 : ℤ) ∣ (↑x1 : ℤ) - x2 - x3; have x2 : ℕ → ℤ → ℤ → Finset ℕ := fun (x2 : ℕ) (x3 x4 : ℤ) => {x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x2 - x5) ∧ (1 : ℤ) < (↑x5 : ℤ) + x3 ∧ (1 : ℤ) < (↑(x2 - x5) : ℤ) + x4 ∧ ((↑x5 : ℤ) + x3).toNat.primeFactorsList.length ≤ (2 : ℕ) ∧ ((↑(x2 - x5) : ℤ) + x4).toNat.primeFactorsList.length ≤ (2 : ℕ)}; ∀ (x3 : ℕ), Odd x3 →   ∃ (x4 : ℝ),     (0 : ℝ) < x4 ∧       x4 < (1 : ℝ) ∧         ∃ (x5 : ℕ),           ∀ (x6 : ℕ),             x5 ≤ x6 →               ∀ (x8 x9 : ℤ),                 x8 ≠ (0 : ℤ) →                   x9 ≠ (0 : ℤ) →                     Even x8 →                       Even x9 →                         (↑x8.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                           (↑x9.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                             let x16 : ℕ → Prop := fun (x16 : ℕ) => Even x16 ∧ x1 x16 x8 x9 ∧ (x2 x16 x8 x9).card = (0 : ℕ);                             (↑(Finset.filter x16 (Finset.Icc (4 : ℕ) x6)).card : ℝ) ≤ (↑x6 : ℝ) ^ ((1 : ℝ) - x4)
)

noncomputable def recoveredTerm17 : Prop := by
  classical
  exact (
∀ (e : ℝ), 0 < e → let E := fun (X H : ℕ) => (Finset.Icc (X - H) X).filter (fun n => Even n); let R := fun n : ℕ => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card; let S := fun (X H : ℕ) => ∑ n ∈ E X H, (R n : ℝ); let M := fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ 2; ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + e) ≤ (H : ℝ) → (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) → c * ((E X H).card : ℝ) * M X ≤ S X H
)

noncomputable def recoveredTerm18 : Prop := by
  classical
  exact (
∀ (e : ℝ), 0 < e → let E := fun (X H : ℕ) => (Finset.Icc (X - H) X).filter (fun n => Even n); let R := fun n : ℕ => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card; let S := fun (X H : ℕ) => ∑ n ∈ E X H, (R n : ℝ); let M := fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ 2; ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + e) ≤ (H : ℝ) → (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) → ∑ n ∈ E X H, ((R n : ℝ) - S X H / ((E X H).card : ℝ)) ^ 2 ≤ ((E X H).card : ℝ) * (M X) ^ 2 * (H : ℝ) ^ (-d)
)

noncomputable def recoveredTerm19 : Prop := by
  classical
  exact (
(have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → (ℕ → ℕ) → Set ℝ := fun (x3 x4 : ℕ) (x5 : ℕ → ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x5 x7) : ℝ) / ((↑x7 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → Set ℝ := fun (x4 x5 : ℕ) => x3 x4 x5 fun (x6 : ℕ) => x5; have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x4 x5 (x2 x5) ∧ (1 / 2 : ℝ) < (∑ x7 ∈ Finset.range (x1 x5), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x7 + (1 : ℕ)) * x6)) / (↑(x1 x5) : ℝ) ∧ x6 ∉ x4 x5 (x2 x5 ^ (2 : ℕ))} \ x4 x5 ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) =>   have x8 : ℕ := ⌊(↑x6 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x9 ∈ x7.divisors with x8 < x9 ∧ x8 < x7 / x9, (∑ x10 ∈ x9.divisors with x8 < x10, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℝ)) * if Nat.Prime (x7 / x9) ∧ x6.sqrt < x7 / x9 then Real.log (↑(x7 / x9) : ℝ) else (0 : ℝ); have x7 : ℕ → ℝ → ℂ := fun (x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x7 + (1 : ℕ)), (↑(x6 x7 x9) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x9 : ℝ) * x8)) : ℂ) * Complex.I); ∃ (x8 : ℕ),   ∀ x9 ≥ x8,     Even x9 →       ∀ (x12 : ℕ),         (2601 : ℕ) * x1 x9 < (10000 : ℕ) * x12 →           have x14 : ℝ := (2 : ℝ) ^ x12 * ((↑x9 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (4 : ℕ));           x14 < (↑x9 : ℝ) ^ (1601 / 1000 : ℝ) → x14 * ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), ((x5 x9 ∩ {x17 : ℝ | x14 / (2 : ℝ) < ‖x7 x9 x17‖ ^ (2 : ℕ) ∧ ‖x7 x9 x17‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x14}) \ x4 x9 ⌊(↑x9 : ℝ) ^ (2 / 5 : ℝ)⌋₊ ∩ x3 x9 ⌊(↑x9 : ℝ) ^ (829 / 2000 : ℝ)⌋₊ fun (x17 : ℕ) => ⌊Min.min ((↑x9 : ℝ) ^ (499 / 1000 : ℝ)) ((↑x9 : ℝ) ^ (829 / 1000 : ℝ) / (↑x17 : ℝ))⌋₊).indicator (fun (x17 : ℝ) => (1 : ℝ)) x16 ≤ (↑x9 : ℝ) / ((1600000 : ℝ) * ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ (2 : ℕ)))
)

noncomputable def recoveredTerm20 : Prop := by
  classical
  exact (
let L (n : ℕ) := max 1 (Nat.log 2 n / 2)
    let A (b : ℕ) (radius : ℕ → ℝ) : Set ℝ :=
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ radius q}
    let T (n : ℕ) (t : ℝ) :=
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      ∑ m ∈ Finset.range (n + 1),
        ((∑ a ∈ m.divisors with U < a ∧ U < m / a,
          (∑ d ∈ a.divisors with U < d, (ArithmeticFunction.moebius d : ℝ)) *
            if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601 * L n < 10000 * j →
      let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
      y < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      let b := max ((Nat.log 2 (n + 2)) ^ 4) ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      y * (∫ t in (0 : ℝ)..1,
        ((({s : ℝ | (1 / 2 : ℝ) <
            (∑ r ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * s)) / (L n : ℝ) ∧
            y / 2 < ‖T n s‖ ^ 2 ∧ ‖T n s‖ ^ 2 ≤ 4 * y} \
          A b (fun q => (b : ℝ) / ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ (fun q =>
            (⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊ : ℝ) /
              ((q : ℝ) * n))) ∩
          A ⌊(n : ℝ) ^ (3 / 20 : ℝ)⌋₊ (fun q =>
            1 / (30 * max ((n : ℝ) ^ (7 / 20 : ℝ))
              ((n : ℝ) ^ (1 / 5 : ℝ) * (q : ℝ) ^ 2)))).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2)
)

noncomputable def recoveredTerm21 : Prop := by
  classical
  exact (
let L (n : ℕ) := max 1 (Nat.log 2 n / 2)
    let A (b : ℕ) (radius : ℕ → ℝ) : Set ℝ :=
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ radius q}
    let T (n : ℕ) (t : ℝ) :=
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      ∑ m ∈ Finset.range (n + 1),
        ((∑ a ∈ m.divisors with U < a ∧ U < m / a,
          (∑ d ∈ a.divisors with U < d, (ArithmeticFunction.moebius d : ℝ)) *
            if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601 * L n < 10000 * j →
      let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
      y < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      let b := max ((Nat.log 2 (n + 2)) ^ 4) ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      y * (∫ t in (0 : ℝ)..1,
        ((({s : ℝ | (1 / 2 : ℝ) <
            (∑ r ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * s)) / (L n : ℝ) ∧
            y / 2 < ‖T n s‖ ^ 2 ∧ ‖T n s‖ ^ 2 ≤ 4 * y} \
          A b (fun q => (b : ℝ) / ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ (fun q =>
            (⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊ : ℝ) /
              ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (3 / 20 : ℝ)⌋₊ (fun q =>
            1 / (30 * max ((n : ℝ) ^ (7 / 20 : ℝ))
              ((n : ℝ) ^ (1 / 5 : ℝ) * (q : ℝ) ^ 2)))).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2)
)

noncomputable def recoveredTerm22 : Prop := by
  classical
  exact (
∀ (x y : Fin 17 → ℝ), (∀ i, 1/2 ≤ x i ∧ x i ≤ 4161/1000 ∧ 1/2 ≤ y i ∧ y i ≤ 4161/1000) → ∃ i j, i ≠ j ∧ |x j-x i| ≤ 3661/4000 ∧ |y j-y i| ≤ 3661/4000
)

noncomputable def recoveredTerm23 : Prop := by
  classical
  exact (
have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),   (∀ (x10 : Fin (17 : ℕ)),       have x11 : ℝ := x8 x10 + |x9 x10|;       x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x8 x10 ∧ |x9 x10| ≤ x8 x10 ∧ x11 ≤ (2 : ℝ) * x6 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x11 ≤ (2 : ℝ) * x7 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10)) →     (∀ (x11 x12 : Fin (17 : ℕ)), x11 ≠ x12 → x5 (x6 x12 - x6 x11) (x7 x12 - x7 x11) (x8 x11) (x9 x11) (x8 x12) (x9 x12)) → ∀ i j : Fin 17, i ≠ j → |x6 j-x6 i| ≤ 3661/4000 → |x7 j-x7 i| ≤ 3661/4000 → (109/100 < x8 i + |x9 i| ∨ 109/100 < x8 j + |x9 j|) → False
)

noncomputable def recoveredTerm24 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) =>
        |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧
        |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ);
      ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),
        (∀ (x6 : Fin (17 : ℕ)),
          x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) →
        (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ),
          x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 →
          ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) →
        (∃ (x8 : Fin (17 : ℕ)),
          (109 / 100 : ℝ) < |x4 x8| + |x5 x8| ∧
          (x2 x8 ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - x2 x8 ≤ (1 : ℝ) ∨
           x3 x8 ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - x3 x8 ≤ (1 : ℝ))) →
        False
)

noncomputable def recoveredTerm25 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) =>
        |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧
        |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ);
      ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),
        (∀ (x6 : Fin (17 : ℕ)),
          x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) →
        (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ),
          x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 →
          ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) →
        (∃ (x8 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x8| + |x5 x8|) →
        (∀ (x8 : Fin (17 : ℕ)),
          (109 / 100 : ℝ) < |x4 x8| + |x5 x8| →
          (1 : ℝ) < x2 x8 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x2 x8 ∧
          (1 : ℝ) < x3 x8 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x3 x8) →
        False
)

noncomputable def recoveredTerm26 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun u v => u ≤ v ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * u + (38311375 : ℝ) * v; have x2 : ℝ → ℝ → Prop := fun u v => (143 : ℝ) ≤ (100 : ℝ) * u ∧ x1 u v ∧ x1 u ((1169 / 250 : ℝ) - v); have x3 : ℕ → ℕ := fun k => k - 13000 * (k / 13000); have x4 : Fin 17 → ℝ → ℝ → Prop := fun i u v => if (i : ℕ) < 13 then have t : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / 28561000000000000 ^ (i : ℕ); (x3 t : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (x3 (t / 13000) : ℝ) ∧ (x3 (t / 169000000) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (x3 (t / 2197000000000) : ℝ) else if (i : ℕ) = 13 then x2 u v else if (i : ℕ) = 14 then x2 v u else if (i : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a b c d => have m : ℝ := (1 + |a * c + b * d| + |a * d - b * c|) / 2; m ≤ |a * dx + b * dy| ∨ m ≤ |-b * dx + a * dy| ∨ m ≤ |c * dx + d * dy| ∨ m ≤ |-d * dx + c * dy|; have x6 : ℝ → ℝ → Prop := fun w z => w ≤ 2 * z ∧ w ≤ 2 * (4661 / 1000 - z); ∀ (x y a b : Fin 17 → ℝ), (∀ i, have w := a i + |b i|; a i ^ 2 + b i ^ 2 = 1 ∧ |b i| ≤ a i ∧ x6 w (x i) ∧ x6 w (y i) ∧ x4 i (x i + 3 / 400) (y i + 3 / 400) ∧ ((i : ℕ) = 13 → b i ≤ 0 ∧ y i ≤ 4661 / 2000) ∧ ((i : ℕ) = 14 → b i ≤ 0)) → (∀ i j, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm27 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun u v => u ≤ v ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * u + (38311375 : ℝ) * v; have x2 : ℝ → ℝ → Prop := fun u v => (143 : ℝ) ≤ (100 : ℝ) * u ∧ x1 u v ∧ x1 u ((1169 / 250 : ℝ) - v); have x3 : ℕ → ℕ := fun k => k - 13000 * (k / 13000); have x4 : Fin 17 → ℝ → ℝ → Prop := fun i u v => if (i : ℕ) < 13 then have t : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / 28561000000000000 ^ (i : ℕ); (x3 t : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (x3 (t / 13000) : ℝ) ∧ (x3 (t / 169000000) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (x3 (t / 2197000000000) : ℝ) else if (i : ℕ) = 13 then x2 u v else if (i : ℕ) = 14 then x2 v u else if (i : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a b c d => have m : ℝ := (1 + |a * c + b * d| + |a * d - b * c|) / 2; m ≤ |a * dx + b * dy| ∨ m ≤ |-b * dx + a * dy| ∨ m ≤ |c * dx + d * dy| ∨ m ≤ |-d * dx + c * dy|; have x6 : ℝ → ℝ → Prop := fun w z => w ≤ 2 * z ∧ w ≤ 2 * (4661 / 1000 - z); ∀ (x y a b : Fin 17 → ℝ), (∀ i, have w := a i + |b i|; a i ^ 2 + b i ^ 2 = 1 ∧ |b i| ≤ a i ∧ x6 w (x i) ∧ x6 w (y i) ∧ x4 i (x i + 3 / 400) (y i + 3 / 400) ∧ ((i : ℕ) = 13 → b i ≤ 0 ∧ y i ≤ 4661 / 2000) ∧ ((i : ℕ) = 14 → 0 ≤ b i)) → (∀ i j, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm28 : Prop := by
  classical
  exact (
let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2;
      ∀ (L : ℕ) (k : Fin L → ℕ) (X Y : (ℓ : Fin L) → Fin (k ℓ) → ℚ) (w : (ℓ : Fin L) → Fin (k ℓ) → ℕ) (q : ℕ)
        (x y a b : Fin 17 → ℝ),
        (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*((4661/1000:ℝ) - x i) ∧ |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*((4661/1000:ℝ) - y i)) →
        (∀ i j, i ≠ j → ∀ X Y : ℝ, inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y) →
        (∀ i, q ≤ ∑ ℓ : Fin L, ∑ j : Fin (k ℓ), (if inside (x i) (y i) (a i) (b i) ((X ℓ) j) ((Y ℓ) j) then (w ℓ) j else 0)) →
        17 * q ≤ ∑ ℓ : Fin L, ∑ j : Fin (k ℓ), (w ℓ) j
)

noncomputable def recoveredTerm29 : Prop := by
  classical
  exact (
let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2;
      ∃ (L : ℕ) (k : Fin L → ℕ) (X Y : (ℓ : Fin L) → Fin (k ℓ) → ℚ) (w : (ℓ : Fin L) → Fin (k ℓ) → ℕ) (q : ℕ),
        (∀ x y a b : ℝ,
          (a ^ 2 + b ^ 2 = 1 ∧ |a| + |b| ≤ 2*x ∧ |a| + |b| ≤ 2*((4661/1000:ℝ) - x) ∧ |a| + |b| ≤ 2*y ∧ |a| + |b| ≤ 2*((4661/1000:ℝ) - y)) →
          q ≤ ∑ ℓ : Fin L, ∑ j : Fin (k ℓ), (if inside x y a b ((X ℓ) j) ((Y ℓ) j) then (w ℓ) j else 0)) ∧
        (∑ ℓ : Fin L, ∑ j : Fin (k ℓ), (w ℓ) j) < 17 * q
)

noncomputable def recoveredTerm30 : Prop := by
  classical
  exact (
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      0 < {x ∈ (Finset.range (N + 1)).product (Fintype.piFinset fun (_ : Fin 6) => Finset.range (N + 1)) |
        Nat.Prime x.1 ∧ Nat.Prime (N - (x.1 + ∑ i : Fin 6, 2 ^ (x.2 i + 1))) ∧
        ((∑ i : Fin 6, (2 : ℕ) ^ (x.2 i + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε}.card
)

noncomputable def recoveredTerm31 : Prop := by
  classical
  exact (
∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      0 < {x ∈ (Finset.range (N + 1)).product (Fintype.piFinset fun (_ : Fin 6) => Finset.range (N + 1)) |
        Nat.Prime x.1 ∧ Nat.Prime (N - (x.1 + ∑ i : Fin 6, 2 ^ (x.2 i + 1))) ∧
        ((∑ i : Fin 6, (2 : ℕ) ^ (x.2 i + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε}.card →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ,
        N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1) ∧ ((∑ i : Fin 6, (2 : ℕ) ^ (a i + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε
)

noncomputable def recoveredTerm32 : Prop := by
  classical
  exact (
(∃ (x y a b : Fin 17 → ℝ),
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧ |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
    ∀ i j, i ≠ j → ∀ X Y : ℝ,
      |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧ |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧ |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) →
    ∃ (x y a b : Fin 17 → ℝ),
    (2 * x 0 ≤ (467553 / 100000 : ℝ) ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧ |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
    ∀ i j, i ≠ j → ∀ X Y : ℝ,
      |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧ |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧ |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))
)

noncomputable def recoveredTerm33 : Prop := by
  classical
  exact (
¬ ∃ (x y a b : Fin 17 → ℝ),
    (2 * x 0 ≤ (467553 / 100000 : ℝ) ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧ |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
    ∀ i j, i ≠ j → ∀ X Y : ℝ,
      |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧ |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧ |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))
)

noncomputable def recoveredTerm34 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2
      have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3)
      have x3 : ℕ := (13000 : ℕ)
      have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>
        if (↑x4 : ℕ) < (13 : ℕ) then
          have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ)
          (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)
        else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6
      have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>
        have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ)
        x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|
      have s : ℝ := (4661 / 1000 : ℝ)
      ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),
        (∀ (i : Fin (17 : ℕ)),
          have w := x8 i + |x9 i|
          x8 i ^ (2 : ℕ) + x9 i ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 i| ≤ x8 i ∧
          |(2 : ℝ) * x6 i - s| ≤ s - w ∧ |(2 : ℝ) * x7 i - s| ≤ s - w ∧
          x4 i (x6 i + (3 / 400 : ℝ)) (x7 i + (3 / 400 : ℝ)) ∧
          ((↑i : ℕ) = 13 → (0 : ℝ) ≤ x9 i ∧ (4661 / 2000 : ℝ) ≤ x7 i ∧ x6 i ≤ (47 / 25 : ℝ)) ∧
          ((↑i : ℕ) = 15 → (0 : ℝ) ≤ x9 i ∧ x7 i ≤ (139 / 50 : ℝ)) ∧
          ((↑i : ℕ) = 14 → x9 i ≤ (0 : ℝ))) →
        (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x6 x13 - x6 x12) (x7 x13 - x7 x12) (x8 x12) (x9 x12) (x8 x13) (x9 x13)) →
        False
)

noncomputable def recoveredTerm35 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2
      have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3)
      have x3 : ℕ := (13000 : ℕ)
      have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>
        if (↑x4 : ℕ) < (13 : ℕ) then
          have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ)
          (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)
        else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6
      have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>
        have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ)
        x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|
      have s : ℝ := (4661 / 1000 : ℝ)
      ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),
        (∀ (i : Fin (17 : ℕ)),
          have w := x8 i + |x9 i|
          x8 i ^ (2 : ℕ) + x9 i ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 i| ≤ x8 i ∧
          |(2 : ℝ) * x6 i - s| ≤ s - w ∧ |(2 : ℝ) * x7 i - s| ≤ s - w ∧
          x4 i (x6 i + (3 / 400 : ℝ)) (x7 i + (3 / 400 : ℝ)) ∧
          ((↑i : ℕ) = 13 → (0 : ℝ) ≤ x9 i ∧ (4661 / 2000 : ℝ) ≤ x7 i ∧ x6 i ≤ (47 / 25 : ℝ)) ∧
          ((↑i : ℕ) = 15 → (0 : ℝ) ≤ x9 i ∧ x7 i ≤ (139 / 50 : ℝ)) ∧
          ((↑i : ℕ) = 14 → (0 : ℝ) ≤ x9 i)) →
        (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x6 x13 - x6 x12) (x7 x13 - x7 x12) (x8 x12) (x9 x12) (x8 x13) (x9 x13)) →
        False
)

noncomputable def recoveredTerm36 : Prop := by
  classical
  exact (
∀ (s : ℝ), (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) → (17 : ℝ) ≤ s ^ 2
)

noncomputable def recoveredTerm37 : Prop := by
  classical
  exact (
∀ (s : ℝ), s ≤ (4661 / 1000 : ℝ) → (17 : ℝ) ≤ s ^ 2 → ¬ (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm38 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2
      have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3)
      have x3 : ℕ := (13000 : ℕ)
      have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>
        if (↑x4 : ℕ) < (13 : ℕ) then
          have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ)
          (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)
        else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6
      have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>
        have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ)
        x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|
      have s : ℝ := (4661 / 1000 : ℝ)
      ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),
        (∀ (i : Fin (17 : ℕ)),
          have w := x8 i + |x9 i|
          x8 i ^ (2 : ℕ) + x9 i ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 i| ≤ x8 i ∧
          |(2 : ℝ) * x6 i - s| ≤ s - w ∧ |(2 : ℝ) * x7 i - s| ≤ s - w ∧
          x4 i (x6 i + (3 / 400 : ℝ)) (x7 i + (3 / 400 : ℝ)) ∧
          ((↑i : ℕ) = 13 → (0 : ℝ) ≤ x9 i ∧ (4661 / 2000 : ℝ) ≤ x7 i ∧ x6 i ≤ (47 / 25 : ℝ)) ∧
          ((↑i : ℕ) = 15 → (0 : ℝ) ≤ x9 i ∧ (139 / 50 : ℝ) ≤ x7 i) ∧
          ((↑i : ℕ) = 14 → x9 i ≤ (0 : ℝ))) →
        (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x6 x13 - x6 x12) (x7 x13 - x7 x12) (x8 x12) (x9 x12) (x8 x13) (x9 x13)) →
        False
)

noncomputable def recoveredTerm39 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2
      have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3)
      have x3 : ℕ := (13000 : ℕ)
      have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>
        if (↑x4 : ℕ) < (13 : ℕ) then
          have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ)
          (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)
        else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6
      have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>
        have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ)
        x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|
      have s : ℝ := (4661 / 1000 : ℝ)
      ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),
        (∀ (i : Fin (17 : ℕ)),
          have w := x8 i + |x9 i|
          x8 i ^ (2 : ℕ) + x9 i ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 i| ≤ x8 i ∧
          |(2 : ℝ) * x6 i - s| ≤ s - w ∧ |(2 : ℝ) * x7 i - s| ≤ s - w ∧
          x4 i (x6 i + (3 / 400 : ℝ)) (x7 i + (3 / 400 : ℝ)) ∧
          ((↑i : ℕ) = 13 → (0 : ℝ) ≤ x9 i ∧ (4661 / 2000 : ℝ) ≤ x7 i ∧ x6 i ≤ (47 / 25 : ℝ)) ∧
          ((↑i : ℕ) = 15 → (0 : ℝ) ≤ x9 i ∧ (139 / 50 : ℝ) ≤ x7 i) ∧
          ((↑i : ℕ) = 14 → (0 : ℝ) ≤ x9 i)) →
        (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x6 x13 - x6 x12) (x7 x13 - x7 x12) (x8 x12) (x9 x12) (x8 x13) (x9 x13)) →
        False
)

noncomputable def recoveredTerm40 : Prop := by
  classical
  exact (
∀ (q a n : ℕ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q →
      8000000000 ≤ n → n ≤ 10 ^ 12 →
        |(∑ k ∈ (Finset.range (n+1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) - (n:ℝ)/Nat.totient q|
          ≤ 4 * Real.sqrt (n : ℝ) + Real.log (n : ℝ)
)

noncomputable def recoveredTerm41 : Prop := by
  classical
  exact (
∀ (q a n : ℕ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q →
      10 ^ 12 ≤ n →
        |(∑ k ∈ (Finset.range (n+1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) - (n:ℝ)/Nat.totient q|
          ≤ (n : ℝ) / (3360 * Real.log (n : ℝ))
)

noncomputable def recoveredTerm42 : Prop := by
  classical
  exact (
have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → Real.log x2 ≤ (136 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ∧ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2
)

noncomputable def recoveredTerm43 : Prop := by
  classical
  exact (
∀ (M : ℕ) (η C D : ℝ) (A E : Finset ℕ) (F : ℕ → ℤ),
      let T := (M : ℝ) ^ (1 / 2 + η / 4 : ℝ)
      let K := fun S : Finset ℕ => ∫ t in Set.Icc (0 : ℝ) 1,
        ‖∑ n ∈ S, Complex.exp ((F n : ℂ) * (2 * Real.pi * Complex.I) * (t : ℂ))‖ ^ (8 : ℕ)
      2 ≤ M → 0 < η → 1 ≤ C → 1 ≤ D → (E.card : ℝ) ≤ C * T →
      (T < ((A \ E).card : ℝ) →
        ((A \ E).card : ℝ) ^ (8 : ℕ) ≤ D * (M : ℝ) ^ (2 + η) * K (A \ E)) →
      (A.card : ℝ) ^ (8 : ℕ) ≤ max ((2 * C) ^ (4 : ℕ)) (256 * D) *
        (M : ℝ) ^ (2 + η) * K A
)

noncomputable def recoveredTerm44 : Prop := by
  classical
  exact (
∀ (P : Polynomial ℤ) (k : ℕ) (η : ℝ),
      (P.natDegree = 4 ∧ 0 < P.leadingCoeff ∧ 0 < η) →
      ∃ (C D : ℝ) (M₀ : ℕ), 1 ≤ C ∧ 1 ≤ D ∧ ∀ (M X d a b : ℕ),
        (M₀ ≤ M ∧ 2 ≤ M ∧ M^4 ≤ X ∧ X ≤ 16 * (2 * P.leadingCoeff.natAbs + 1) * M^4 ∧
          2 ≤ d ∧ (d : ℝ) ≤ (1 + Real.log M)^k ∧ a < d ∧ b < d ∧ a.Coprime d ∧ b.Coprime d) →
        let T := (M : ℝ) ^ (1/2 + η/4 : ℝ)
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ C * T ∧
        ∀ B ⊆ Finset.Ico M (2*M), Disjoint B E → T < (B.card : ℝ) →
          (∀ n ∈ B, let m := 2 * P.eval (n : ℤ)
            (X : ℤ) < 2 * m ∧ m ≤ X ∧ (d : ℤ) ∣ m - a - b ∧
              ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a) →
          (B.card : ℝ) ^ (8 : ℕ) ≤ D * (M : ℝ) ^ (2 + η) * ∫ t in Set.Icc (0 : ℝ) 1,
            ‖∑ n ∈ B, Complex.exp (((-(2 * P.eval (n : ℤ)) : ℤ) : ℂ) *
              (2 * Real.pi * Complex.I) * (t : ℂ))‖ ^ (8 : ℕ)
)

noncomputable def recoveredTerm45 : Prop := by
  classical
  exact (
by
    classical
    exact (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, (((B X).filter (fun n => n % 3 = 0 ∧ (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)/3)
)

noncomputable def recoveredTerm46 : Prop := by
  classical
  exact (
by
    classical
    exact (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, (((B X).filter (fun n => n % 3 = 1 ∧ (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)/3)
)

noncomputable def recoveredTerm47 : Prop := by
  classical
  exact (
by
    classical
    exact (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, (((B X).filter (fun n => n % 3 = 2 ∧ (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)/3)
)

noncomputable def recoveredTerm48 : Prop := by
  classical
  exact (
∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑{x12 ∈ Finset.Icc (x7 - x8) x7 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4
)

noncomputable def recoveredTerm49 : Prop := by
  classical
  exact (
have x1 : ℕ → ℕ := fun (x1 : ℕ) =>   have x2 : ℕ := Min.min x1 (x1 ^ (3 : ℕ) / (2 : ℕ)).sqrt.sqrt;   have x3 : Finset ℕ := Finset.filter Nat.Prime (Finset.Icc (x1 - x2) x1);   have x4 : Finset ℕ := Finset.filter Nat.Prime (Finset.Icc x1 (x1 + x2));   (((∑ x5 ∈ x3, (Polynomial.monomial x5 : ℕ → Polynomial ℕ) (1 : ℕ)) * ∑ x5 ∈ x4, (Polynomial.monomial x5 : ℕ → Polynomial ℕ) (1 : ℕ)).coeff : ℕ → ℕ) ((2 : ℕ) * x1); ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑{x12 ∈ Finset.Icc (x7 - x8) x7 | Even x12 ∧ (0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card ∧ x1 (x12 / (2 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4
)

noncomputable def recoveredTerm50 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun u v => u ≤ v ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * u + (38311375 : ℝ) * v; have x2 : ℝ → ℝ → Prop := fun u v => (143 : ℝ) ≤ (100 : ℝ) * u ∧ x1 u v ∧ x1 u ((1169 / 250 : ℝ) - v); have x3 : ℕ → ℕ := fun k => k - 13000 * (k / 13000); have x4 : Fin 17 → ℝ → ℝ → Prop := fun i u v => if (i : ℕ) < 13 then have t : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / 28561000000000000 ^ (i : ℕ); (x3 t : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (x3 (t / 13000) : ℝ) ∧ (x3 (t / 169000000) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (x3 (t / 2197000000000) : ℝ) else if (i : ℕ) = 13 then x2 u v else if (i : ℕ) = 14 then x2 v u else if (i : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a b c d => have m : ℝ := (1 + |a * c + b * d| + |a * d - b * c|) / 2; m ≤ |a * dx + b * dy| ∨ m ≤ |-b * dx + a * dy| ∨ m ≤ |c * dx + d * dy| ∨ m ≤ |-d * dx + c * dy|; have x6 : ℝ → ℝ → Prop := fun w z => w ≤ 2 * z ∧ w ≤ 2 * (4661 / 1000 - z); ∀ (x y a b : Fin 17 → ℝ), (∀ i, have w := a i + |b i|; a i ^ 2 + b i ^ 2 = 1 ∧ |b i| ≤ a i ∧ x6 w (x i) ∧ x6 w (y i) ∧ x4 i (x i + 3 / 400) (y i + 3 / 400) ∧ ((i : ℕ) = 13 → 0 ≤ b i ∧ y i ≤ 4661 / 2000) ∧ ((i : ℕ) = 14 → b i ≤ 0)) → (∀ i j, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm51 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun u v => u ≤ v ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * u + (38311375 : ℝ) * v; have x2 : ℝ → ℝ → Prop := fun u v => (143 : ℝ) ≤ (100 : ℝ) * u ∧ x1 u v ∧ x1 u ((1169 / 250 : ℝ) - v); have x3 : ℕ → ℕ := fun k => k - 13000 * (k / 13000); have x4 : Fin 17 → ℝ → ℝ → Prop := fun i u v => if (i : ℕ) < 13 then have t : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / 28561000000000000 ^ (i : ℕ); (x3 t : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (x3 (t / 13000) : ℝ) ∧ (x3 (t / 169000000) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (x3 (t / 2197000000000) : ℝ) else if (i : ℕ) = 13 then x2 u v else if (i : ℕ) = 14 then x2 v u else if (i : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a b c d => have m : ℝ := (1 + |a * c + b * d| + |a * d - b * c|) / 2; m ≤ |a * dx + b * dy| ∨ m ≤ |-b * dx + a * dy| ∨ m ≤ |c * dx + d * dy| ∨ m ≤ |-d * dx + c * dy|; have x6 : ℝ → ℝ → Prop := fun w z => w ≤ 2 * z ∧ w ≤ 2 * (4661 / 1000 - z); ∀ (x y a b : Fin 17 → ℝ), (∀ i, have w := a i + |b i|; a i ^ 2 + b i ^ 2 = 1 ∧ |b i| ≤ a i ∧ x6 w (x i) ∧ x6 w (y i) ∧ x4 i (x i + 3 / 400) (y i + 3 / 400) ∧ ((i : ℕ) = 13 → 0 ≤ b i ∧ y i ≤ 4661 / 2000) ∧ ((i : ℕ) = 14 → 0 ≤ b i)) → (∀ i j, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm52 : Prop := by
  classical
  exact (
∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ (∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → ((B ∩ (Finset.Icc 1 X : Set ℕ)).ncard : ℝ) ≤ C*Real.sqrt (X:ℝ))
)

noncomputable def recoveredTerm53 : Prop := by
  classical
  exact (
∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (({n : ℕ | Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n} ∩ (Finset.Icc (X-H) X : Set ℕ)).ncard : ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A
)

noncomputable def recoveredTerm54 : Prop := by
  classical
  exact (
∀ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) → (∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → ((B ∩ (Finset.Icc 1 X : Set ℕ)).ncard : ℝ) ≤ C*Real.sqrt (X:ℝ)) → (∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (({n : ℕ | Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p+q=n} ∩ (Finset.Icc (X-H) X : Set ℕ)).ncard : ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A)
)

noncomputable def recoveredTerm55 : Prop := by
  classical
  exact (
∀ (x1 : ℝ),   (1 : ℝ) < x1 →     (3 / 2 : ℝ) ≤ x1 →       x1 < (13 / 8 : ℝ) →         Irrational x1 →           (∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (0 : ℕ) < x8 → ∀ (x10 : ℤ), x6 / ↑x8 ^ x7 ≤ |x1 - ↑x10 / ↑x8|) →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => Int.fract (↑x7 / x1);             have x8 : ℕ → Finset ℝ := fun (x8 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x8 + (1 : ℕ))).biUnion fun (x9 : ℕ) => {x7 x9, Int.fract (x7 x9 + (1 : ℝ) / x1)});             have x9 : ℝ → ℕ → Prop := fun (x9 : ℝ) (x10 : ℕ) => Int.fract (x9 - x7 x10) < (1 : ℝ) / x1;             ∃ (x10 : ℝ), (0 : ℝ) < x10 ∧ ∃ (x11 : ℕ), ∀ x12 ≥ x11, ∃ (x14 : Finset ℕ), ↑x14.card ≤ x10 * √↑x12 ∧ ∀ x15 ∈ Finset.Icc (4 : ℕ) x12, Even x15 → x15 ∉ x14 → ∀ x19 ∈ x8 x15, ∃ (x21 : ℕ) (x22 : ℕ), Nat.Prime x21 ∧ Nat.Prime x22 ∧ x21 + x22 = x15 ∧ x9 x19 x21 ∧ x9 x19 x22
)

noncomputable def recoveredTerm56 : Prop := by
  classical
  exact (
∀ (x1 : ℝ),   (1 : ℝ) < x1 →     (3 / 2 : ℝ) ≤ x1 →       (13 / 8 : ℝ) ≤ x1 → x1 < (7 / 4 : ℝ) →         Irrational x1 →           (∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (0 : ℕ) < x8 → ∀ (x10 : ℤ), x6 / ↑x8 ^ x7 ≤ |x1 - ↑x10 / ↑x8|) →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => Int.fract (↑x7 / x1);             have x8 : ℕ → Finset ℝ := fun (x8 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x8 + (1 : ℕ))).biUnion fun (x9 : ℕ) => {x7 x9, Int.fract (x7 x9 + (1 : ℝ) / x1)});             have x9 : ℝ → ℕ → Prop := fun (x9 : ℝ) (x10 : ℕ) => Int.fract (x9 - x7 x10) < (1 : ℝ) / x1;             ∃ (x10 : ℝ), (0 : ℝ) < x10 ∧ ∃ (x11 : ℕ), ∀ x12 ≥ x11, ∃ (x14 : Finset ℕ), ↑x14.card ≤ x10 * √↑x12 ∧ ∀ x15 ∈ Finset.Icc (4 : ℕ) x12, Even x15 → x15 ∉ x14 → ∀ x19 ∈ x8 x15, ∃ (x21 : ℕ) (x22 : ℕ), Nat.Prime x21 ∧ Nat.Prime x22 ∧ x21 + x22 = x15 ∧ x9 x19 x21 ∧ x9 x19 x22
)

noncomputable def recoveredTerm57 : Prop := by
  classical
  exact (
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (100 : ℝ) ≤ x → x ≤ (10 : ℝ) ^ (8 : ℕ) → 3 ≤ q → (q : ℝ) < Real.sqrt x →
        χ.IsPrimitive → χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod q → ℂ) (↑n : ZMod q)‖ ≤
          Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ))
)

noncomputable def recoveredTerm58 : Prop := by
  classical
  exact (
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (10 : ℝ) ^ (8 : ℕ) ≤ x → 3 ≤ q → (q : ℝ) < Real.sqrt x →
        χ.IsPrimitive → χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod q → ℂ) (↑n : ZMod q)‖ ≤
          Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ))
)

noncomputable def recoveredTerm59 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun u v => u ≤ v ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * u + (38311375 : ℝ) * v; have x2 : ℝ → ℝ → Prop := fun u v => (143 : ℝ) ≤ (100 : ℝ) * u ∧ x1 u v ∧ x1 u ((1169 / 250 : ℝ) - v); have x3 : ℕ → ℕ := fun k => k - 13000 * (k / 13000); have x4 : Fin 17 → ℝ → ℝ → Prop := fun i u v => if (i : ℕ) < 13 then have t : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / 28561000000000000 ^ (i : ℕ); (x3 t : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (x3 (t / 13000) : ℝ) ∧ (x3 (t / 169000000) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (x3 (t / 2197000000000) : ℝ) else if (i : ℕ) = 13 then x2 u v else if (i : ℕ) = 14 then x2 v u else if (i : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a b c d => have m : ℝ := (1 + |a * c + b * d| + |a * d - b * c|) / 2; m ≤ |a * dx + b * dy| ∨ m ≤ |-b * dx + a * dy| ∨ m ≤ |c * dx + d * dy| ∨ m ≤ |-d * dx + c * dy|; have x6 : ℝ → ℝ → Prop := fun w z => w ≤ 2 * z ∧ w ≤ 2 * (4661 / 1000 - z); ∀ (x y a b : Fin 17 → ℝ), (∀ i, have w := a i + |b i|; a i ^ 2 + b i ^ 2 = 1 ∧ |b i| ≤ a i ∧ x6 w (x i) ∧ x6 w (y i) ∧ x4 i (x i + 3 / 400) (y i + 3 / 400) ∧ ((i : ℕ) = 13 → b i ≤ 0 ∧ 4661 / 2000 ≤ y i) ∧ ((i : ℕ) = 15 → b i ≤ 0)) → (∀ i j, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm60 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun u v => u ≤ v ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * u + (38311375 : ℝ) * v; have x2 : ℝ → ℝ → Prop := fun u v => (143 : ℝ) ≤ (100 : ℝ) * u ∧ x1 u v ∧ x1 u ((1169 / 250 : ℝ) - v); have x3 : ℕ → ℕ := fun k => k - 13000 * (k / 13000); have x4 : Fin 17 → ℝ → ℝ → Prop := fun i u v => if (i : ℕ) < 13 then have t : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / 28561000000000000 ^ (i : ℕ); (x3 t : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (x3 (t / 13000) : ℝ) ∧ (x3 (t / 169000000) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (x3 (t / 2197000000000) : ℝ) else if (i : ℕ) = 13 then x2 u v else if (i : ℕ) = 14 then x2 v u else if (i : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a b c d => have m : ℝ := (1 + |a * c + b * d| + |a * d - b * c|) / 2; m ≤ |a * dx + b * dy| ∨ m ≤ |-b * dx + a * dy| ∨ m ≤ |c * dx + d * dy| ∨ m ≤ |-d * dx + c * dy|; have x6 : ℝ → ℝ → Prop := fun w z => w ≤ 2 * z ∧ w ≤ 2 * (4661 / 1000 - z); ∀ (x y a b : Fin 17 → ℝ), (∀ i, have w := a i + |b i|; a i ^ 2 + b i ^ 2 = 1 ∧ |b i| ≤ a i ∧ x6 w (x i) ∧ x6 w (y i) ∧ x4 i (x i + 3 / 400) (y i + 3 / 400) ∧ ((i : ℕ) = 13 → b i ≤ 0 ∧ 4661 / 2000 ≤ y i) ∧ ((i : ℕ) = 15 → 0 ≤ b i)) → (∀ i j, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm61 : Prop := by
  classical
  exact (
(have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); ∀ (x12 : ℕ), Even x12 → ∀ (D : Set ℝ), D ⊆ Set.Ioo (0 : ℝ) (1 : ℝ) → MeasurableSet D → (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x17 : ℝ | x17 + (1 / 2 : ℝ) ∈ D} ∪ {x17 : ℝ | x17 - (1 / 2 : ℝ) ∈ D}).indicator (fun (x13 : ℝ) => (∑ x14 ∈ Finset.range (x12 + (1 : ℕ)), (↑(x1 x14) : ℂ) * x2 ((↑x14 : ℝ) * x13)) ^ (2 : ℕ) * x2 (-(↑x12 : ℝ) * x13)) x17).re = (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), D.indicator (fun (x13 : ℝ) => (∑ x14 ∈ Finset.range (x12 + (1 : ℕ)), (↑((-1 : ℝ) ^ (x14 + (1 : ℕ)) * x1 x14) : ℂ) * x2 ((↑x14 : ℝ) * x13)) ^ (2 : ℕ) * x2 (-(↑x12 : ℝ) * x13)) x17).re)
)

noncomputable def recoveredTerm62 : Prop := by
  classical
  exact (
(have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑(x3 x4) : ℝ) / ((↑x6 : ℝ) * (↑x4 : ℝ))}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 x6 * x3 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x3 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑((256 : ℕ) * x5 x7 * x3 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => (x6 x8 \ x4 x8) \ (x7 x8 \ x4 x8); have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x5 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x3 x9) : ℝ) * (↑x9 : ℝ) ^ (1 / 6 : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; ∀ (x12 : ℕ), (2 : ℕ) ^ (72 : ℕ) ≤ x12 → x8 x12 \ x9 x12 ⊆ Set.Ioo (0 : ℝ) (1 : ℝ) ∧ MeasurableSet (x8 x12 \ x9 x12))
)

noncomputable def recoveredTerm63 : Prop := by
  classical
  exact (
(have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑(x3 x4) : ℝ) / ((↑x6 : ℝ) * (↑x4 : ℝ))}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 x6 * x3 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x3 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑((256 : ℕ) * x5 x7 * x3 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => (x6 x8 \ x4 x8) \ (x7 x8 \ x4 x8); have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x5 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x3 x9) : ℝ) * (↑x9 : ℝ) ^ (1 / 6 : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.range (x11 + (1 : ℕ)), x1 x12 * x1 (x11 - x12); ∀ (x12 : ℕ), Even x12 → ∀ (x14 : ℝ), (0 : ℝ) < x14 → (2 : ℕ) ^ ((60 : ℕ) + (12 : ℕ) * ⌈(1 : ℝ) / x14⌉₊) ≤ x12 → x11 x12 * (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x12 \ x9 x12).indicator (fun (x18 : ℝ) => x2 ((0 : ℝ) * x18)) x17).re - x14 / (3 : ℝ) * (↑x12 : ℝ) ≤ (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x12 \ x9 x12).indicator (fun (x13 : ℝ) => (∑ x14 ∈ Finset.range (x12 + (1 : ℕ)), (↑((-1 : ℝ) ^ (x14 + (1 : ℕ)) * x1 x14) : ℂ) * x2 ((↑x14 : ℝ) * x13)) ^ (2 : ℕ) * x2 (-(↑x12 : ℝ) * x13)) x17).re)
)

noncomputable def recoveredTerm64 : Prop := by
  classical
  exact (
∀ s : ℝ,
      (∃ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ),
        (∀ x5 : Fin (17 : ℕ), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * (s - x1 x5) ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * (s - x2 x5)) ∧
        ∀ x5 x6 : Fin (17 : ℕ), x5 ≠ x6 → ∀ x8 x9 : ℝ,
          |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧
          |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) →
          ¬ (|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧
             |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) →
      (∃ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ),
        (∀ x5 : Fin (17 : ℕ), x3 x5 ≥ |x4 x5|) ∧
        (∀ x5 : Fin (17 : ℕ), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * (s - x1 x5) ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * (s - x2 x5)) ∧
        ∀ x5 x6 : Fin (17 : ℕ), x5 ≠ x6 → ∀ x8 x9 : ℝ,
          |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧
          |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) →
          ¬ (|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧
             |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm65 : Prop := by
  classical
  exact (
¬ ((0 : ℝ) ≤ (467553 / 100000 : ℝ) ∧
      ∃ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ),
        (∀ x5 : Fin (17 : ℕ), x3 x5 ≥ |x4 x5|) ∧
        (∀ x5 : Fin (17 : ℕ), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧
        ∀ x5 x6 : Fin (17 : ℕ), x5 ≠ x6 → ∀ x8 x9 : ℝ,
          |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧
          |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) →
          ¬ (|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧
             |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm66 : Prop := by
  classical
  exact (
∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (↑M : ℝ) ^ (ε / 3) < (↑A.card : ℝ) →
      ((({z ∈ {z ∈ {z ∈ (Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A) |
          (∑ j : Fin 4, Polynomial.eval (↑(z.1 j) : ℤ) P) =
            (∑ j : Fin 4, Polynomial.eval (↑(z.2 j) : ℤ) P) ∧
          ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2} |
        ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
          z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
          z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2} |
          (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
          (∑ j : Fin 4, z.1 j) ≠ (∑ j : Fin 4, z.2 j)}).filter (fun z =>
            0 < ((Finset.Icc (1 : ℤ) (Int.ofNat M)).filter (fun m => Polynomial.eval m P = Polynomial.eval (↑(z.1 0) : ℤ) P + Polynomial.eval (↑(z.1 1) : ℤ) P +
            Polynomial.eval (↑(z.1 2) : ℤ) P)).card)).card : ℝ) ≤ C * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ 5
)

noncomputable def recoveredTerm67 : Prop := by
  classical
  exact (
∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (↑M : ℝ) ^ (ε / 3) < (↑A.card : ℝ) →
      ((({z ∈ {z ∈ {z ∈ (Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A) |
          (∑ j : Fin 4, Polynomial.eval (↑(z.1 j) : ℤ) P) =
            (∑ j : Fin 4, Polynomial.eval (↑(z.2 j) : ℤ) P) ∧
          ∀ (i : Fin 4 × Fin 4), z.1 i.1 ≠ z.2 i.2} |
        ∀ (i j : Fin 4 × Fin 4), i.1 ≠ i.2 → j.1 ≠ j.2 →
          z.1 i.1 + z.1 i.2 ≠ z.2 j.1 + z.2 j.2 ∧
          z.1 i.1 ^ 2 + z.1 i.2 ^ 2 ≠ z.2 j.1 ^ 2 + z.2 j.2 ^ 2} |
          (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
          (∑ j : Fin 4, z.1 j) ≠ (∑ j : Fin 4, z.2 j)}).filter (fun z =>
            ((Finset.Icc (1 : ℤ) (Int.ofNat M)).filter (fun m => Polynomial.eval m P = Polynomial.eval (↑(z.1 0) : ℤ) P + Polynomial.eval (↑(z.1 1) : ℤ) P +
            Polynomial.eval (↑(z.1 2) : ℤ) P)).card = 0)).card : ℝ) ≤ C * (↑M : ℝ) ^ ε * (↑A.card : ℝ) ^ 5
)

noncomputable def recoveredTerm68 : Prop := by
  classical
  exact (
∀ (x2 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → (10 : ℕ) ^ (8 : ℕ) < ⌈x2⌉₊ ∧ ⌈x2⌉₊ ≤ (10 : ℕ) ^ (12 : ℕ) ∧ Real.log (Real.log x2) - 2964e-9 / Real.log x2 ≤ Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) - 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ)
)

noncomputable def recoveredTerm69 : Prop := by
  classical
  exact (
(have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x3 : ℕ), (10 : ℕ) ^ (8 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → Real.log (Real.log (↑x3 : ℝ)) + x1 - 2964e-9 / Real.log (↑x3 : ℝ) ≤ ∑ x5 ∈ Finset.range x3 with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ))
)

noncomputable def recoveredTerm70 : Prop := by
  classical
  exact (
∀ (x1 : ℝ),
      (Real.exp (40 : ℝ) ≤ x1 → x1 ≤ Real.exp (45 : ℝ) → x1 - Chebyshev.psi x1 < 1.93378e-8 * x1) ∧
      (Real.exp (45 : ℝ) ≤ x1 → x1 ≤ Real.exp (50 : ℝ) → x1 - Chebyshev.psi x1 < 1.09073e-8 * x1)
)

noncomputable def recoveredTerm71 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (20 : ℕ) →
      Chebyshev.psi x1 - Chebyshev.theta x1 ≤ 1e-7 * x1
)

noncomputable def recoveredTerm72 : Prop := by
  classical
  exact (
∀ (s x y a b : ℝ), a ^ 2 + b ^ 2 = 1 ∧ |a| + |b| ≤ 2 * x ∧ |a| + |b| ≤ 2 * (s - x) ∧ |a| + |b| ≤ 2 * y ∧ |a| + |b| ≤ 2 * (s - y) →
      let A : Set (ℝ × ℝ) := {p | |a * (p.1 - x) + b * (p.2 - y)| < (1 / 2 : ℝ) ∧ |-b * (p.1 - x) + a * (p.2 - y)| < (1 / 2 : ℝ)};
      0 ≤ s ∧ MeasurableSet A ∧ MeasureTheory.volume A = 1 ∧ A ⊆ Set.Icc (0, 0) (s, s)
)

noncomputable def recoveredTerm73 : Prop := by
  classical
  exact (
∀ (s : ℝ), 0 ≤ s → ∀ (A : Fin 17 → Set (ℝ × ℝ)),
      (∀ i, MeasurableSet (A i)) →
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (∀ i, A i ⊆ Set.Icc (0, 0) (s, s)) →
      (∀ i, MeasureTheory.volume (A i) = 1) → (17 : ℝ) ≤ s ^ 2
)

noncomputable def recoveredTerm74 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun a b => a ≤ b ∧ (74475237 : ℝ) ≤ -1448175 * a + 38311375 * b; have x2 : ℝ → ℝ → Prop := fun a b => 143 ≤ 100 * a ∧ x1 a b ∧ x1 a (1169 / 250 - b); have m : ℕ := 13000; have x4 : Fin 17 → ℝ → ℝ → Prop := fun k u v => if (k : ℕ) < 13 then have w : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / (m ^ 4) ^ (k : ℕ); ((w % m : ℕ) : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (((w / m) % m : ℕ) : ℝ) ∧ (((w / m ^ 2) % m : ℕ) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (((w / m ^ 3) % m : ℕ) : ℝ) else if (k : ℕ) = 13 then x2 u v else if (k : ℕ) = 14 then x2 v u else if (k : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a1 b1 a2 b2 => have g : ℝ := (1 + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2; g ≤ |a1 * dx + b1 * dy| ∨ g ≤ |-b1 * dx + a1 * dy| ∨ g ≤ |a2 * dx + b2 * dy| ∨ g ≤ |-b2 * dx + a2 * dy|; ∀ (x y a b : Fin 17 → ℝ), (∀ k : Fin 17, a k ^ 2 + b k ^ 2 = 1 ∧ |b k| ≤ a k ∧ a k + |b k| ≤ 2 * x k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - x k) ∧ a k + |b k| ≤ 2 * y k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - y k) ∧ x4 k (x k + 3 / 400) (y k + 3 / 400)) → b 13 ≤ 0 ∧ y 13 ≤ 4661 / 2000 ∧ x 13 ≤ 46 / 25 ∧ 0 ≤ b 14 ∧ y 14 ≤ 46 / 25 → (∀ i j : Fin 17, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm75 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun a b => a ≤ b ∧ (74475237 : ℝ) ≤ -1448175 * a + 38311375 * b; have x2 : ℝ → ℝ → Prop := fun a b => 143 ≤ 100 * a ∧ x1 a b ∧ x1 a (1169 / 250 - b); have m : ℕ := 13000; have x4 : Fin 17 → ℝ → ℝ → Prop := fun k u v => if (k : ℕ) < 13 then have w : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / (m ^ 4) ^ (k : ℕ); ((w % m : ℕ) : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (((w / m) % m : ℕ) : ℝ) ∧ (((w / m ^ 2) % m : ℕ) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (((w / m ^ 3) % m : ℕ) : ℝ) else if (k : ℕ) = 13 then x2 u v else if (k : ℕ) = 14 then x2 v u else if (k : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a1 b1 a2 b2 => have g : ℝ := (1 + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2; g ≤ |a1 * dx + b1 * dy| ∨ g ≤ |-b1 * dx + a1 * dy| ∨ g ≤ |a2 * dx + b2 * dy| ∨ g ≤ |-b2 * dx + a2 * dy|; ∀ (x y a b : Fin 17 → ℝ), (∀ k : Fin 17, a k ^ 2 + b k ^ 2 = 1 ∧ |b k| ≤ a k ∧ a k + |b k| ≤ 2 * x k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - x k) ∧ a k + |b k| ≤ 2 * y k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - y k) ∧ x4 k (x k + 3 / 400) (y k + 3 / 400)) → b 13 ≤ 0 ∧ y 13 ≤ 4661 / 2000 ∧ x 13 ≤ 46 / 25 ∧ 0 ≤ b 14 ∧ 46 / 25 ≤ y 14 → (∀ i j : Fin 17, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm76 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun a b => a ≤ b ∧ (74475237 : ℝ) ≤ -1448175 * a + 38311375 * b; have x2 : ℝ → ℝ → Prop := fun a b => 143 ≤ 100 * a ∧ x1 a b ∧ x1 a (1169 / 250 - b); have m : ℕ := 13000; have x4 : Fin 17 → ℝ → ℝ → Prop := fun k u v => if (k : ℕ) < 13 then have w : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / (m ^ 4) ^ (k : ℕ); ((w % m : ℕ) : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (((w / m) % m : ℕ) : ℝ) ∧ (((w / m ^ 2) % m : ℕ) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (((w / m ^ 3) % m : ℕ) : ℝ) else if (k : ℕ) = 13 then x2 u v else if (k : ℕ) = 14 then x2 v u else if (k : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a1 b1 a2 b2 => have g : ℝ := (1 + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2; g ≤ |a1 * dx + b1 * dy| ∨ g ≤ |-b1 * dx + a1 * dy| ∨ g ≤ |a2 * dx + b2 * dy| ∨ g ≤ |-b2 * dx + a2 * dy|; ∀ (x y a b : Fin 17 → ℝ), (∀ k : Fin 17, a k ^ 2 + b k ^ 2 = 1 ∧ |b k| ≤ a k ∧ a k + |b k| ≤ 2 * x k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - x k) ∧ a k + |b k| ≤ 2 * y k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - y k) ∧ x4 k (x k + 3 / 400) (y k + 3 / 400)) → b 13 ≤ 0 ∧ y 13 ≤ 4661 / 2000 ∧ 46 / 25 ≤ x 13 ∧ 0 ≤ b 14 ∧ y 14 ≤ 46 / 25 → (∀ i j : Fin 17, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm77 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (1 / 3 : ℝ) < x1 → x1 ≤ (2 / 3 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (2 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1)
)

noncomputable def recoveredTerm78 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (1 / 3 : ℝ) < x1 → x1 ≤ (2 / 3 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), (2 : ℕ) * x7 < x9 → x9 ≤ (4 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1)
)

noncomputable def recoveredTerm79 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (1 / 3 : ℝ) < x1 → x1 ≤ (2 / 3 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), (4 : ℕ) * x7 < x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1)
)

noncomputable def recoveredTerm80 : Prop := by
  classical
  exact (
have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (19 : ℕ) → Real.log (Real.log (↑x2 : ℝ)) + x1 - 2964e-9 / Real.log (↑x2 : ℝ) ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)
)

noncomputable def recoveredTerm81 : Prop := by
  classical
  exact (
have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x2 → Real.log (Real.log (↑x2 : ℝ)) + x1 - 2964e-9 / Real.log (↑x2 : ℝ) ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)
)

noncomputable def recoveredTerm82 : Prop := by
  classical
  exact (
¬ (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm83 : Prop := by
  classical
  exact (
∀ (s t : ℝ), s ≤ t → (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))) → (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (t - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (t - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm84 : Prop := by
  classical
  exact (
(∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → x2 ≤ (10 : ℝ) ^ (7 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x12) * x5 ↑x12‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)
)

noncomputable def recoveredTerm85 : Prop := by
  classical
  exact (
(∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → (10 : ℝ) ^ (7 : ℕ) < x2 → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x12) * x5 ↑x12‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)
)

noncomputable def recoveredTerm86 : Prop := by
  classical
  exact (
∀ X : ℕ,
      (∑ n ∈ Finset.range (2*X+1),
        if X < n ∧ 50*n < 51*X ∧ Nat.Prime n ∧ Nat.Prime (n+2) then
          Real.log (n:ℝ) * Real.log ((n+2 : ℕ) : ℝ)
        else 0) ≤
      ∑ n ∈ (Finset.range (2*X+1)).filter (fun n => X < n ∧ 50*n < 51*X),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+2)
)

noncomputable def recoveredTerm87 : Prop := by
  classical
  exact (
∃ C : ℝ, 0 < C ∧ ∀ k N : ℕ, 1 ≤ k → (2:ℕ)^k ≤ N → N < (2:ℕ)^(k+1) →
      ∀ Z : Finset ℂ,
        (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ (N:ℝ) ∧ riemannZeta s = 0) →
        ‖((((∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (N - a), ArithmeticFunction.vonMangoldt i) -
                ((N - a : ℕ):ℝ))
            - ∑ a ∈ Finset.Icc 1 ((2:ℕ)^k), ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 ((2:ℕ)^k - a), ArithmeticFunction.vonMangoldt i) -
                (((2:ℕ)^k - a : ℕ):ℝ)))
          - (((N - (2:ℕ)^k : ℕ):ℝ) / 2) : ℝ) : ℂ)
        + ∑ s ∈ Z, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
          (((N:ℝ):ℂ) ^ (s + 1) - (((2:ℕ)^k : ℝ) : ℂ) ^ (s + 1)) / (s * (s + 1)))‖
        ≤ C * (N:ℝ) * (Real.log (N:ℝ))^2
)

noncomputable def recoveredTerm88 : Prop := by
  classical
  exact (
∃ C : ℝ, 0 < C ∧ ∀ k N : ℕ, 1 ≤ k → (2:ℕ)^k ≤ N → N < (2:ℕ)^(k+1) →
      ∀ Z : Finset ℂ,
        (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ (N:ℝ) < |s.im| ∧ |s.im| ≤ (N:ℝ)^2 ∧
          riemannZeta s = 0) →
        ‖∑ s ∈ Z, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
          (((N:ℝ):ℂ) ^ (s + 1) - (((2:ℕ)^k : ℝ) : ℂ) ^ (s + 1)) / (s * (s + 1))‖
        ≤ C * (N:ℝ) * (Real.log (N:ℝ))^2
)

noncomputable def recoveredTerm89 : Prop := by
  classical
  exact (
∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ X : ℕ, B < X ∧ c * (X:ℝ) ≤
      ((Finset.range (2*X+1)).filter (fun n => X < n ∧ 50*n < 51*X ∧ Nat.Prime n ∧ Nat.Prime (n+2))).card
)

noncomputable def recoveredTerm90 : Prop := by
  classical
  exact (
∀ X : ℕ,
      ((Finset.range (2*X+1)).filter (fun n => X < n ∧ 50*n < 51*X ∧ Nat.Prime n ∧ Nat.Prime (n+2))).card ≤
      ∑ n ∈ Finset.range (2*X+1),
        if X < n ∧ 50*n < 51*X ∧ Nat.Prime n ∧ Nat.Prime (n+2) then
          Real.log (n:ℝ) * Real.log ((n+2 : ℕ) : ℝ)
        else 0
)

noncomputable def recoveredTerm91 : Prop := by
  classical
  exact (
(let x2 (u v : ℝ) := let m := min v (1169/250-v); 143 ≤ 100*u ∧ u ≤ m ∧ 74475237 ≤ -1448175*u + 38311375*m; have x3 : ℕ := (13000 : ℕ); have x4 : ℕ → ℝ → ℝ → Prop := fun (x4 : ℕ) (x5 x6 : ℝ) =>   if x4 < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ x4;     (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)   else if x4 = (13 : ℕ) then x2 x5 x6 else if x4 = (14 : ℕ) then x2 x6 x5 else if x4 = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; have x6 : ℝ := (4661 / 1000 : ℝ); ∀ (x7 x8 x9 x10 : Fin (17 : ℕ) → ℝ),   (∀ (x11 : Fin (17 : ℕ)),       have x12 : ℝ := x9 x11 + |x10 x11|;       x9 x11 ^ (2 : ℕ) + x10 x11 ^ (2 : ℕ) = (1 : ℝ) ∧ |x10 x11| ≤ x9 x11 ∧ |(2 : ℝ) * x7 x11 - x6| ≤ x6 - x12 ∧ |(2 : ℝ) * x8 x11 - x6| ≤ x6 - x12 ∧ x4 x11.val (x7 x11 + (3 / 400 : ℝ)) (x8 x11 + (3 / 400 : ℝ)) ∧ ((↑x11 : ℕ) = (13 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ (4661 / 2000 : ℝ) ≤ x8 x11 ∧ x7 x11 ≤ (47 / 25 : ℝ) ∧ (11/10 : ℝ) < x12) ∧ ((↑x11 : ℕ) = (15 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ x8 x11 ≤ (139 / 50 : ℝ)) ∧ ((↑x11 : ℕ) = (14 : ℕ) → x10 x11 ≤ (0 : ℝ))) →     (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x7 x13 - x7 x12) (x8 x13 - x8 x12) (x9 x12) (x10 x12) (x9 x13) (x10 x13)) → False)
)

noncomputable def recoveredTerm92 : Prop := by
  classical
  exact (
(let x2 (u v : ℝ) := let m := min v (1169/250-v); 143 ≤ 100*u ∧ u ≤ m ∧ 74475237 ≤ -1448175*u + 38311375*m; have x3 : ℕ := (13000 : ℕ); have x4 : ℕ → ℝ → ℝ → Prop := fun (x4 : ℕ) (x5 x6 : ℝ) =>   if x4 < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ x4;     (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)   else if x4 = (13 : ℕ) then x2 x5 x6 else if x4 = (14 : ℕ) then x2 x6 x5 else if x4 = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; have x6 : ℝ := (4661 / 1000 : ℝ); ∀ (x7 x8 x9 x10 : Fin (17 : ℕ) → ℝ),   (∀ (x11 : Fin (17 : ℕ)),       have x12 : ℝ := x9 x11 + |x10 x11|;       x9 x11 ^ (2 : ℕ) + x10 x11 ^ (2 : ℕ) = (1 : ℝ) ∧ |x10 x11| ≤ x9 x11 ∧ |(2 : ℝ) * x7 x11 - x6| ≤ x6 - x12 ∧ |(2 : ℝ) * x8 x11 - x6| ≤ x6 - x12 ∧ x4 x11.val (x7 x11 + (3 / 400 : ℝ)) (x8 x11 + (3 / 400 : ℝ)) ∧ ((↑x11 : ℕ) = (13 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ (4661 / 2000 : ℝ) ≤ x8 x11 ∧ x7 x11 ≤ (47 / 25 : ℝ) ∧ x12 ≤ (11/10 : ℝ)) ∧ ((↑x11 : ℕ) = (15 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ x8 x11 ≤ (139 / 50 : ℝ) ∧ (11/10 : ℝ) < x12) ∧ ((↑x11 : ℕ) = (14 : ℕ) → x10 x11 ≤ (0 : ℝ))) →     (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x7 x13 - x7 x12) (x8 x13 - x8 x12) (x9 x12) (x10 x12) (x9 x13) (x10 x13)) → False)
)

noncomputable def recoveredTerm93 : Prop := by
  classical
  exact (
(let x2 (u v : ℝ) := let m := min v (1169/250-v); 143 ≤ 100*u ∧ u ≤ m ∧ 74475237 ≤ -1448175*u + 38311375*m; have x3 : ℕ := (13000 : ℕ); have x4 : ℕ → ℝ → ℝ → Prop := fun (x4 : ℕ) (x5 x6 : ℝ) =>   if x4 < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ x4;     (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)   else if x4 = (13 : ℕ) then x2 x5 x6 else if x4 = (14 : ℕ) then x2 x6 x5 else if x4 = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; have x6 : ℝ := (4661 / 1000 : ℝ); ∀ (x7 x8 x9 x10 : Fin (17 : ℕ) → ℝ),   (∀ (x11 : Fin (17 : ℕ)),       have x12 : ℝ := x9 x11 + |x10 x11|;       x9 x11 ^ (2 : ℕ) + x10 x11 ^ (2 : ℕ) = (1 : ℝ) ∧ |x10 x11| ≤ x9 x11 ∧ |(2 : ℝ) * x7 x11 - x6| ≤ x6 - x12 ∧ |(2 : ℝ) * x8 x11 - x6| ≤ x6 - x12 ∧ x4 x11.val (x7 x11 + (3 / 400 : ℝ)) (x8 x11 + (3 / 400 : ℝ)) ∧ ((↑x11 : ℕ) = (13 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ (4661 / 2000 : ℝ) ≤ x8 x11 ∧ x7 x11 ≤ (47 / 25 : ℝ) ∧ x12 ≤ (11/10 : ℝ)) ∧ ((↑x11 : ℕ) = (15 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ x8 x11 ≤ (139 / 50 : ℝ) ∧ x12 ≤ (11/10 : ℝ)) ∧ ((↑x11 : ℕ) = (14 : ℕ) → x10 x11 ≤ (0 : ℝ)) ∧ (x11.val = 16 → (11/10 : ℝ) < x12)) →     (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x7 x13 - x7 x12) (x8 x13 - x8 x12) (x9 x12) (x10 x12) (x9 x13) (x10 x13)) → False)
)

noncomputable def recoveredTerm94 : Prop := by
  classical
  exact (
by
    classical
    exact ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → D.card = 2 → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, ∀ S : Finset ℕ, (∀ n : ℕ, n ∈ S ↔ n < b^k ∧ (∀ i < k, (n / b^(i)) % b ∈ D) ∧ ∀ i, i + 1 < k → (n / b^(i)) % b ≠ (n / b^(i+1)) % b) → ∀ R : Finset ℕ, (∀ n ∈ R, n ∈ S) → (∀ n ∈ R, Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) → ((R.card : ℝ) ≤ C*(1+(S.card : ℝ))^(1-δ))
)

noncomputable def recoveredTerm95 : Prop := by
  classical
  exact (
by
    classical
    exact ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 3 ≤ D.card → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, ∀ S : Finset ℕ, (∀ n : ℕ, n ∈ S ↔ n < b^k ∧ (∀ i < k, (n / b^(i)) % b ∈ D) ∧ ∀ i, i + 1 < k → (n / b^(i)) % b ≠ (n / b^(i+1)) % b) → ∀ R : Finset ℕ, (∀ n ∈ R, n ∈ S) → (∀ n ∈ R, Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) → ((R.card : ℝ) ≤ C*(1+(S.card : ℝ))^(1-δ))
)

noncomputable def recoveredTerm96 : Prop := by
  classical
  exact (
let reps := fun (n : ℕ) (h k : ℤ) => (Finset.range (n + 1)).filter (fun p =>
        p.Prime ∧ (n - p).Prime ∧ 1 < (p : ℤ) + h ∧ 1 < ((n - p : ℕ) : ℤ) + k ∧
        ((p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 ∧
        (((n - p : ℕ) : ℤ) + k).toNat.primeFactorsList.length ≤ 2)
      ∀ H : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k →
          (h.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (k.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (3 : ℤ) ∣ h → (3 : ℤ) ∣ k →
          let bad : ℕ → Prop := fun n => Even n ∧ (reps n h k).card = 0
          (((Finset.Icc 4 X).filter bad).card : ℝ) ≤ (X : ℝ) ^ (1 - δ)
)

noncomputable def recoveredTerm97 : Prop := by
  classical
  exact (
let reps := fun (n : ℕ) (h k : ℤ) => (Finset.range (n + 1)).filter (fun p =>
        p.Prime ∧ (n - p).Prime ∧ 1 < (p : ℤ) + h ∧ 1 < ((n - p : ℕ) : ℤ) + k ∧
        ((p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 ∧
        (((n - p : ℕ) : ℤ) + k).toNat.primeFactorsList.length ≤ 2)
      ∀ H : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k →
          (h.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (k.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (3 : ℤ) ∣ h → ¬ (3 : ℤ) ∣ k →
          let bad : ℕ → Prop := fun n =>
            Even n ∧ ¬ (3 : ℤ) ∣ (n : ℤ) - k ∧ (reps n h k).card = 0
          (((Finset.Icc 4 X).filter bad).card : ℝ) ≤ (X : ℝ) ^ (1 - δ)
)

noncomputable def recoveredTerm98 : Prop := by
  classical
  exact (
let reps := fun (n : ℕ) (h k : ℤ) => (Finset.range (n + 1)).filter (fun p =>
        p.Prime ∧ (n - p).Prime ∧ 1 < (p : ℤ) + h ∧ 1 < ((n - p : ℕ) : ℤ) + k ∧
        ((p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 ∧
        (((n - p : ℕ) : ℤ) + k).toNat.primeFactorsList.length ≤ 2)
      ∀ H : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k →
          (h.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (k.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          ¬ (3 : ℤ) ∣ h → ¬ (3 : ℤ) ∣ k →
          let bad : ℕ → Prop := fun n =>
            Even n ∧ (3 : ℤ) ∣ (n : ℤ) - h - k ∧ (reps n h k).card = 0
          (((Finset.Icc 4 X).filter bad).card : ℝ) ≤ (X : ℝ) ^ (1 - δ)
)

noncomputable def recoveredTerm99 : Prop := by
  classical
  exact (
∀ (x1 : ℝ),   (1 : ℝ) < x1 →     (3 / 2 : ℝ) ≤ x1 →       x1 < (7 / 4 : ℝ) →         Irrational x1 →           (∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (0 : ℕ) < x8 → ∀ (x10 : ℤ), x6 / ↑x8 ^ x7 ≤ |x1 - ↑x10 / ↑x8|) →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => Int.fract (↑x7 / x1);             have x8 : ℕ → Finset ℝ := fun (x8 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x8 + (1 : ℕ))).biUnion fun (x9 : ℕ) => {x7 x9, Int.fract (x7 x9 + (1 : ℝ) / x1)});             have x9 : ℝ → ℕ → Prop := fun (x9 : ℝ) (x10 : ℕ) => Int.fract (x9 - x7 x10) < (1 : ℝ) / x1;             ∃ (x10 : ℝ), (0 : ℝ) < x10 ∧ ∃ (x11 : ℕ), ∀ x12 ≥ x11, ∃ (x14 : Finset ℕ), ↑x14.card ≤ x10 * √↑x12 ∧ ∀ x15 ∈ Finset.Icc (4 : ℕ) x12, Even x15 → x15 ∉ x14 → ∀ x19 ∈ x8 x15, ∃ (x21 : ℕ) (x22 : ℕ), Nat.Prime x21 ∧ Nat.Prime x22 ∧ x21 + x22 = x15 ∧ x9 x19 x21 ∧ x9 x19 x22
)

noncomputable def recoveredTerm100 : Prop := by
  classical
  exact (
∀ (x1 : ℝ),   (1 : ℝ) < x1 →     (3 / 2 : ℝ) ≤ x1 →       (7 / 4 : ℝ) ≤ x1 → x1 < (2 : ℝ) →         Irrational x1 →           (∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (0 : ℕ) < x8 → ∀ (x10 : ℤ), x6 / ↑x8 ^ x7 ≤ |x1 - ↑x10 / ↑x8|) →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => Int.fract (↑x7 / x1);             have x8 : ℕ → Finset ℝ := fun (x8 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x8 + (1 : ℕ))).biUnion fun (x9 : ℕ) => {x7 x9, Int.fract (x7 x9 + (1 : ℝ) / x1)});             have x9 : ℝ → ℕ → Prop := fun (x9 : ℝ) (x10 : ℕ) => Int.fract (x9 - x7 x10) < (1 : ℝ) / x1;             ∃ (x10 : ℝ), (0 : ℝ) < x10 ∧ ∃ (x11 : ℕ), ∀ x12 ≥ x11, ∃ (x14 : Finset ℕ), ↑x14.card ≤ x10 * √↑x12 ∧ ∀ x15 ∈ Finset.Icc (4 : ℕ) x12, Even x15 → x15 ∉ x14 → ∀ x19 ∈ x8 x15, ∃ (x21 : ℕ) (x22 : ℕ), Nat.Prime x21 ∧ Nat.Prime x22 ∧ x21 + x22 = x15 ∧ x9 x19 x21 ∧ x9 x19 x22
)

noncomputable def recoveredTerm101 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), x1 ≤ (467553 / 100000 : ℝ) → x1 ≤ (5 : ℝ) → (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1
)

noncomputable def recoveredTerm102 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (467553 / 100000 : ℝ) < x1 → x1 ≤ (5 : ℝ) → (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1
)

noncomputable def recoveredTerm103 : Prop := by
  classical
  exact (
∀ (x7 x8 x9 x10 : Fin (17:ℕ) → ℝ),
    (∀ (i : Fin (17:ℕ)), x9 i ^ (2:ℕ) + x10 i ^ (2:ℕ) = 1 ∧ |x10 i| ≤ x9 i ∧ x9 i + |x10 i| ≤ 2 * x7 i ∧ x9 i + |x10 i| ≤ 2 * ((4661/1000:ℝ) - x7 i) ∧ x9 i + |x10 i| ≤ 2 * x8 i ∧ x9 i + |x10 i| ≤ 2 * ((4661/1000:ℝ) - x8 i)) →
    (∀ (i j : Fin (17:ℕ)), i ≠ j → ((1 : ℝ) + |x9 i * x9 j + x10 i * x10 j| + |x9 i * x10 j - x10 i * x9 j|) / 2 ≤ |x9 i * (x7 j - x7 i) + x10 i * (x8 j - x8 i)| ∨ ((1 : ℝ) + |x9 i * x9 j + x10 i * x10 j| + |x9 i * x10 j - x10 i * x9 j|) / 2 ≤ |-x10 i * (x7 j - x7 i) + x9 i * (x8 j - x8 i)| ∨ ((1 : ℝ) + |x9 i * x9 j + x10 i * x10 j| + |x9 i * x10 j - x10 i * x9 j|) / 2 ≤ |x9 j * (x7 j - x7 i) + x10 j * (x8 j - x8 i)| ∨ ((1 : ℝ) + |x9 i * x9 j + x10 i * x10 j| + |x9 i * x10 j - x10 i * x9 j|) / 2 ≤ |-x10 j * (x7 j - x7 i) + x9 j * (x8 j - x8 i)|) →
    (0 ≤ (4661/1000:ℝ) ∧ ∃ x y a b : Fin (17:ℕ) → ℝ, (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * ((4661/1000:ℝ) - x i) ∧ |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * ((4661/1000:ℝ) - y i)) ∧ (∀ i j, i ≠ j → ∀ X Y : ℝ, (|a i * (X - x i) + b i * (Y - y i)| < 1/2 ∧ |(-b i) * (X - x i) + a i * (Y - y i)| < 1/2) → ¬ (|a j * (X - x j) + b j * (Y - y j)| < 1/2 ∧ |(-b j) * (X - x j) + a j * (Y - y j)| < 1/2)))
)

noncomputable def recoveredTerm104 : Prop := by
  classical
  exact (
(0 ≤ (4661/1000:ℝ) ∧ ∃ x y a b : Fin (17:ℕ) → ℝ, (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * ((4661/1000:ℝ) - x i) ∧ |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * ((4661/1000:ℝ) - y i)) ∧ (∀ i j, i ≠ j → ∀ X Y : ℝ, (|a i * (X - x i) + b i * (Y - y i)| < 1/2 ∧ |(-b i) * (X - x i) + a i * (Y - y i)| < 1/2) → ¬ (|a j * (X - x j) + b j * (Y - y j)| < 1/2 ∧ |(-b j) * (X - x j) + a j * (Y - y j)| < 1/2))) → False
)

noncomputable def recoveredTerm105 : Prop := by
  classical
  exact (
(have E : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      have S : ℕ → ℝ → ℂ := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.Icc (1 : ℕ) n, ↑(ArithmeticFunction.vonMangoldt k) * E (↑k * t);
      have arcs : ℕ → Set ℝ := fun (n : ℕ) => {t : ℝ | ∃ (q : ℕ) (a : ℕ) (z : ℤ), (1 : ℕ) ≤ q ∧ q ≤ (105 : ℕ) ∧ a < q ∧ a.Coprime q ∧ |t - (↑a / ↑q + ↑z)| ≤ (105 : ℝ) / (↑q * ↑n)};
      ∀ (n : ℕ), (4000000000000000000 : ℕ) < n → (30 : ℕ) ∣ n → (↑n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
        (∫ (t : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ arcs n, S n t ^ (2 : ℕ) * E (-↑n * t)).re ≤
          ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
            (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
              S n (↑a / ↑q + b) ^ (2 : ℕ) * E (-↑n * (↑a / ↑q + b))).re)
)

noncomputable def recoveredTerm106 : Prop := by
  classical
  exact (
(have E : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      have S : ℕ → ℝ → ℂ := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.Icc (1 : ℕ) n, ↑(ArithmeticFunction.vonMangoldt k) * E (↑k * t);
      ∀ (n : ℕ), (4000000000000000000 : ℕ) < n → (30 : ℕ) ∣ n → (↑n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
        ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
          (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
            ‖S n (↑a / ↑q + b) - (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * ∑ k ∈ Finset.Icc (1 : ℕ) n, E (↑k * b)‖ ^ (2 : ℕ))
          ≤ (↑n : ℝ) / (10 : ℝ))
)

noncomputable def recoveredTerm107 : Prop := by
  classical
  exact (
(have E : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      ∀ (n : ℕ), (4000000000000000000 : ℕ) < n → (30 : ℕ) ∣ n → (↑n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
        ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
          (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
            ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * ∑ k ∈ Finset.Icc (1 : ℕ) n, E (↑k * b)‖ ^ (2 : ℕ))
          ≤ (6 : ℝ) * (↑n : ℝ))
)

noncomputable def recoveredTerm108 : Prop := by
  classical
  exact (
(let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let J := fun (n : ℕ) (v : ℝ → ℝ) => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => (v u:ℂ)*S n (high n) u*S n (high n) u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume).re; let τ := fun n : ℕ => 1/(2304*(1+(Real.log (n:ℝ))^2)); let small := fun (n : ℕ) (t : ℝ) => max (-(τ n)) (min (τ n) (1-K n t)); ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/1152 ≤ J n (fun t => max 0 (1-K n t-τ n)))
)

noncomputable def recoveredTerm109 : Prop := by
  classical
  exact (
(let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let J := fun (n : ℕ) (v : ℝ → ℝ) => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => (v u:ℂ)*S n (high n) u*S n (high n) u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume).re; let τ := fun n : ℕ => 1/(2304*(1+(Real.log (n:ℝ))^2)); let small := fun (n : ℕ) (t : ℝ) => max (-(τ n)) (min (τ n) (1-K n t)); ∀ (n : ℕ) (t : ℝ), 1-K n t-small n t = max 0 (1-K n t-τ n))
)

noncomputable def recoveredTerm110 : Prop := by
  classical
  exact (
∀ (x y a b : Fin 17 → ℝ),
    (∀ i, a i ≥ |b i|) →
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      |a i| + |b i| ≤ 2 * x i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
      |a i| + |b i| ≤ 2 * y i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) →
    ∀ i, (1 / 2 : ℝ) ≤ a i ^ 2 ∧
      (1 / 2 : ℝ) ≤ x i ∧ x i ≤ (467553 / 100000 : ℝ) - (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ y i ∧ y i ≤ (467553 / 100000 : ℝ) - (1 / 2 : ℝ)
)

noncomputable def recoveredTerm111 : Prop := by
  classical
  exact (
¬∃ (x y a b : Fin 17 → ℝ),
    (∀ i, a i ≥ |b i|) ∧
    (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      |a i| + |b i| ≤ 2 * x i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
      |a i| + |b i| ≤ 2 * y i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
    (∀ i j, i ≠ j → ∀ X Y : ℝ,
      |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
      |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
        |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) ∧
    (∀ i j, i ≠ j → (1 : ℝ) ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2) ∧
    (∀ i, (1 / 2 : ℝ) ≤ a i ^ 2 ∧
      (1 / 2 : ℝ) ≤ x i ∧ x i ≤ (467553 / 100000 : ℝ) - (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ y i ∧ y i ≤ (467553 / 100000 : ℝ) - (1 / 2 : ℝ))
)

noncomputable def recoveredTerm112 : Prop := by
  classical
  exact (
∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.exp (10 : ℝ) < (↑⌈x2⌉₊ : ℝ) ∧ ⌈x2⌉₊ ≤ (10 : ℕ) ^ (12 : ℕ) ∧ Real.log (Real.log x2) - 2964e-9 / Real.log x2 ≤ Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) - 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ)
)

noncomputable def recoveredTerm113 : Prop := by
  classical
  exact (
(have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x3 : ℕ), Real.exp (10 : ℝ) < (↑x3 : ℝ) → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → Real.log (Real.log (↑x3 : ℝ)) + x1 - 2964e-9 / Real.log (↑x3 : ℝ) ≤ ∑ x5 ∈ Finset.range x3 with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ))
)

noncomputable def recoveredTerm114 : Prop := by
  classical
  exact (
let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -((e/2) * (n:ℝ)) ≤ J n (A n); floor (fun n => (remainder n ∩ inner n) ∩ lowWideArcs n)
)

noncomputable def recoveredTerm115 : Prop := by
  classical
  exact (
let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -((e/2) * (n:ℝ)) ≤ J n (A n); floor (fun n => (remainder n ∩ inner n) \ lowWideArcs n)
)

noncomputable def recoveredTerm116 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (2 / 3 : ℝ) < x1 → x1 < (1 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (4 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1)
)

noncomputable def recoveredTerm117 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (2 / 3 : ℝ) < x1 → x1 < (1 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), (4 : ℕ) * x7 < x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1)
)

noncomputable def recoveredTerm118 : Prop := by
  classical
  exact (
∀ (e : ℝ), 0 < e → let E := fun (X H : ℕ) => (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n); let R := fun n : ℕ => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card; let S := fun (X H : ℕ) => ∑ n ∈ E X H, (R n : ℝ); let M := fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ 2; ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + e) < (H : ℝ) → (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) → c * ((E X H).card : ℝ) * M X ≤ S X H
)

noncomputable def recoveredTerm119 : Prop := by
  classical
  exact (
∀ (e : ℝ), 0 < e → let E := fun (X H : ℕ) => (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n); let R := fun n : ℕ => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card; let S := fun (X H : ℕ) => ∑ n ∈ E X H, (R n : ℝ); let M := fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ 2; ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + e) < (H : ℝ) → (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) → ∑ n ∈ E X H, ((R n : ℝ) - S X H / ((E X H).card : ℝ)) ^ 2 ≤ ((E X H).card : ℝ) * (M X) ^ 2 * (H : ℝ) ^ (-d)
)

noncomputable def recoveredTerm120 : Prop := by
  classical
  exact (
let val := fun (N : ℕ) (z : Fin 4 → ℤ) (j : Fin 4) => (z j : ℝ)/(N:ℝ)
    let fits := fun (L : ℝ) (N : ℕ) (z : Fin 4 → ℤ) =>
      let x := val N z 0
      let y := val N z 1
      let a := val N z 2
      let b := val N z 3
      |a^2+b^2-1| ≤ 6/(N:ℝ) ∧
      |a|+|b| ≤ 2*x+4/(N:ℝ) ∧ |a|+|b| ≤ 2*(L-x)+4/(N:ℝ) ∧
      |a|+|b| ≤ 2*y+4/(N:ℝ) ∧ |a|+|b| ≤ 2*(L-y)+4/(N:ℝ)
    let hits := fun (N : ℕ) (z : Fin 4 → ℤ) (u v : ℝ) =>
      let x := val N z 0
      let y := val N z 1
      let a := val N z 2
      let b := val N z 3
      |a*(u-x)+b*(v-y)| < 1/2-16/(N:ℝ) ∧
      |(-b)*(u-x)+a*(v-y)| < 1/2-16/(N:ℝ)
    ∀ (L : ℝ), 0 ≤ L → L ≤ 5 → ∀ (N : ℕ), 64 ≤ N →
      ∀ x y a b : ℝ, a^2+b^2=1 →
      |a|+|b| ≤ 2*x → |a|+|b| ≤ 2*(L-x) → |a|+|b| ≤ 2*y → |a|+|b| ≤ 2*(L-y) →
      ∃ z : Fin 4 → ℤ, fits L N z ∧
        |val N z 0-x| ≤ 1/(N:ℝ) ∧ |val N z 1-y| ≤ 1/(N:ℝ) ∧
        |val N z 2-a| ≤ 1/(N:ℝ) ∧ |val N z 3-b| ≤ 1/(N:ℝ) ∧
        ∀ u v : ℝ, 0 ≤ u → u ≤ 5 → 0 ≤ v → v ≤ 5 → hits N z u v →
        |a*(u-x)+b*(v-y)| < 1/2 ∧ |(-b)*(u-x)+a*(v-y)| < 1/2
)

noncomputable def recoveredTerm121 : Prop := by
  classical
  exact (
let val := fun (N : ℕ) (z : Fin 4 → ℤ) (j : Fin 4) => (z j : ℝ)/(N:ℝ)
    let fits := fun (L : ℝ) (N : ℕ) (z : Fin 4 → ℤ) =>
      let x := val N z 0
      let y := val N z 1
      let a := val N z 2
      let b := val N z 3
      |a^2+b^2-1| ≤ 6/(N:ℝ) ∧
      |a|+|b| ≤ 2*x+4/(N:ℝ) ∧ |a|+|b| ≤ 2*(L-x)+4/(N:ℝ) ∧
      |a|+|b| ≤ 2*y+4/(N:ℝ) ∧ |a|+|b| ≤ 2*(L-y)+4/(N:ℝ)
    let hits := fun (N : ℕ) (z : Fin 4 → ℤ) (u v : ℝ) =>
      let x := val N z 0
      let y := val N z 1
      let a := val N z 2
      let b := val N z 3
      |a*(u-x)+b*(v-y)| < 1/2-16/(N:ℝ) ∧
      |(-b)*(u-x)+a*(v-y)| < 1/2-16/(N:ℝ)
    ∃ N : ℕ, 64 ≤ N ∧ ∀ Z : Fin 17 → Fin 4 → ℤ,
      (∀ i, fits (4661/1000) N (Z i)) → ∃ i j : Fin 17, i ≠ j ∧ ∃ U V : ℤ,
      let u : ℝ := (U:ℝ)/(N:ℝ)
      let v : ℝ := (V:ℝ)/(N:ℝ)
      0 ≤ u ∧ u ≤ 5 ∧ 0 ≤ v ∧ v ≤ 5 ∧ hits N (Z i) u v ∧ hits N (Z j) u v
)

noncomputable def recoveredTerm122 : Prop := by
  classical
  exact (
∀ (x y a b : Fin 17 → ℝ),
      (∀ i, a i ^ 2 + b i ^ 2 = 1) →
      (∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) →
      ∀ i j : Fin 17, i ≠ j →
        |x i - x j| ≤ (367553 / 400000 : ℝ) →
        |y i - y j| ≤ (367553 / 400000 : ℝ) →
        (394 / 1000 : ℝ) ≤ |x i - x j| ∧ (394 / 1000 : ℝ) ≤ |y i - y j|
)

noncomputable def recoveredTerm123 : Prop := by
  classical
  exact (
¬∃ (x y a b : Fin 17 → ℝ),
      (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
      (∀ i, a i ≥ |b i|) ∧
      (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
        |a i| + |b i| ≤ 2 * x i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
        |a i| + |b i| ≤ 2 * y i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
      (∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) ∧
      (∃ i j : Fin 17, i ≠ j ∧
        (394 / 1000 : ℝ) ≤ |x i - x j| ∧ |x i - x j| ≤ (367553 / 400000 : ℝ) ∧
        (394 / 1000 : ℝ) ≤ |y i - y j| ∧ |y i - y j| ≤ (367553 / 400000 : ℝ))
)

noncomputable def recoveredTerm124 : Prop := by
  classical
  exact (
(∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : ℕ → ℝ := fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ);       have x9 : ℝ → ℝ := fun (x9 : ℝ) => ‖∑ x10 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x8 x10 - if x10 ^ (3 : ℕ) ≤ x2 then x8 x10 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x10 * x9)) * Complex.I)‖ ^ (2 : ℕ);       have x10 : ℝ := (1 : ℝ) + Real.log ↑x2;       ∀ (x11 : ℕ),         x5 / (4 : ℕ) < x11 →           x11 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             (259 : ℕ) * x5 < (1000 : ℕ) * x11 →               have x15 : ℝ := (2 : ℝ) ^ x11 * (↑x2 * x10 ^ (4 : ℕ));               x15 < (4 : ℝ) * ↑x2 ^ (2 : ℕ) → x15 < ↑x2 ^ (7 / 4 : ℝ) → (((1000 : ℕ) * x11 ≤ (260 : ℕ) * x5 ∨ (↑x2 : ℝ) ^ (97 / 56 : ℝ) ≤ x15) → (x15 * ∫ (x18 : ℝ) in (0 : ℝ)..(1 : ℝ), {x19 : ℝ | x19 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x20 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x20 + (1 : ℕ)) * x19)) / ↑x5 ∧ x19 ∉ x7 (x6 ^ (2 : ℕ)) ∧ x15 < x9 x19 ∧ x9 x19 ≤ (2 : ℝ) * x15}.indicator (fun (x19 : ℝ) => (1 : ℝ)) x18 ≤ ↑x2 / ((100000 : ℝ) * x10 ^ (2 : ℕ)))) ∧ (¬ ((1000 : ℕ) * x11 ≤ (260 : ℕ) * x5 ∨ (↑x2 : ℝ) ^ (97 / 56 : ℝ) ≤ x15) → (x15 * ∫ (x18 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x19 : ℝ | x19 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x20 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x20 + (1 : ℕ)) * x19)) / ↑x5 ∧ x19 ∉ x7 (x6 ^ (2 : ℕ)) ∧ x15 < x9 x19 ∧ x9 x19 ≤ (2 : ℝ) * x15} ∩ x7 ⌊(↑x2 : ℝ) ^ (2 / 7 : ℝ)⌋₊).indicator (fun (x19 : ℝ) => (1 : ℝ)) x18 ≤ ↑x2 / ((200000 : ℝ) * x10 ^ (2 : ℕ)))))
)

noncomputable def recoveredTerm125 : Prop := by
  classical
  exact (
(∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : ℕ → ℝ := fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ);       have x9 : ℝ → ℝ := fun (x9 : ℝ) => ‖∑ x10 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x8 x10 - if x10 ^ (3 : ℕ) ≤ x2 then x8 x10 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x10 * x9)) * Complex.I)‖ ^ (2 : ℕ);       have x10 : ℝ := (1 : ℝ) + Real.log ↑x2;       ∀ (x11 : ℕ),         x5 / (4 : ℕ) < x11 →           x11 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             (259 : ℕ) * x5 < (1000 : ℕ) * x11 →               have x15 : ℝ := (2 : ℝ) ^ x11 * (↑x2 * x10 ^ (4 : ℕ));               x15 < (4 : ℝ) * ↑x2 ^ (2 : ℕ) → x15 < ↑x2 ^ (7 / 4 : ℝ) → (260 : ℕ) * x5 < (1000 : ℕ) * x11 → x15 < (↑x2 : ℝ) ^ (97 / 56 : ℝ) → x15 * ∫ (x18 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x19 : ℝ | x19 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x20 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x20 + (1 : ℕ)) * x19)) / ↑x5 ∧ x19 ∉ x7 (x6 ^ (2 : ℕ)) ∧ x15 < x9 x19 ∧ x9 x19 ≤ (2 : ℝ) * x15} \ x7 ⌊(↑x2 : ℝ) ^ (2 / 7 : ℝ)⌋₊).indicator (fun (x19 : ℝ) => (1 : ℝ)) x18 ≤ ↑x2 / ((200000 : ℝ) * x10 ^ (2 : ℕ)))
)

noncomputable def recoveredTerm126 : Prop := by
  classical
  exact (
∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((Finset.Icc (X/2 + 1) (5*X/8)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) ≤ (1/8)*(X : ℝ)^(1-δ)
)

noncomputable def recoveredTerm127 : Prop := by
  classical
  exact (
∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((Finset.Icc (5*X/8 + 1) (3*X/4)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) ≤ (1/8)*(X : ℝ)^(1-δ)
)

noncomputable def recoveredTerm128 : Prop := by
  classical
  exact (
let window (X : ℕ) : Finset ℕ := (Finset.range (2 * X + 1)).filter (fun n : ℕ => X < n ∧ 50 * n < 51 * X)
      ∀ (X : ℕ) (g : ℕ → ℝ), (∀ n : ℕ, n ∉ window X → g n = 0) →
        (∑ k : ZMod (2 * X + 5), ((ZMod.stdAddChar : ZMod (2 * X + 5) → ℂ) (2 * k)).re *
          ‖ZMod.dft (fun j : ZMod (2 * X + 5) => (g j.val : ℂ)) k‖ ^ 2) =
        ((2 * X + 5 : ℕ) : ℝ) *
          (∑ n ∈ (window X).filter (fun n : ℕ => n + 2 ∈ window X), g n * g (n + 2))
)

noncomputable def recoveredTerm129 : Prop := by
  classical
  exact (
∀ B : ℕ, Odd B → ∃ X p : ℕ,
      B < X ∧ X < p ∧ 50 * (p + 2) < 51 * X ∧ Nat.Prime p ∧ Nat.Prime (p + 2)
)

noncomputable def recoveredTerm130 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), ∃ (x2 : ℕ), x1 < x2 ∧ Nat.Prime x2
)

noncomputable def recoveredTerm131 : Prop := by
  classical
  exact (
∀ (x2 : ℕ), Nat.Prime x2 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x2 ∧ x4.2 < x2) ∧ (2 : ℝ) * (↑x2 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)
)

noncomputable def recoveredTerm132 : Prop := by
  classical
  exact (
let Edge := {e : Fin 17 × Fin 17 // e.1 < e.2}
    let Row := (Fin 17 × Fin 4) ⊕ Edge
    let V := Fin 17 → ℝ × ℝ
    ∃ (a b : Fin 17 → ℝ) (p q : Edge → ℝ),
      let width := fun (i : Fin 17) (p q : ℝ) =>
        |p * a i + q * b i| + |q * a i - p * b i|
      let A : Row → V → ℝ := fun row c => Sum.elim
        (fun ik : Fin 17 × Fin 4 =>
          if ik.2 = 0 then 2 * (c ik.1).1 else if ik.2 = 1 then -2 * (c ik.1).1
          else if ik.2 = 2 then 2 * (c ik.1).2 else -2 * (c ik.1).2)
        (fun e : Edge => 2 * (p e * ((c e.val.2).1 - (c e.val.1).1) +
          q e * ((c e.val.2).2 - (c e.val.1).2))) row
      let B : Row → ℝ := Sum.elim
        (fun ik : Fin 17 × Fin 4 => |a ik.1| + |b ik.1| -
          (if ik.2 = 0 ∨ ik.2 = 2 then 0 else 2 * (9351/2000)))
        (fun e : Edge => width e.val.1 (p e) (q e) + width e.val.2 (p e) (q e))
      (∀ i, a i ^ 2 + b i ^ 2 = 1) ∧
      (∀ e, 0 < width e.val.1 (p e) (q e) ∧ 0 < width e.val.2 (p e) (q e)) ∧
      ∀ m : ℕ, m ≤ 35 → ∀ r : Fin m → Row, ∀ w : Fin m → ℝ,
        (∀ i, 0 ≤ w i) → (∀ c : V, ∑ i, w i * A (r i) c = 0) →
        ∑ i, w i * B (r i) ≤ 0
)

noncomputable def recoveredTerm133 : Prop := by
  classical
  exact (
let V := Fin 17 → ℝ × ℝ
    ∀ m : ℕ, m ≤ 35 → ∀ (A : Fin m → V → ℝ) (B : Fin m → ℝ),
      (∀ i (x y : V) (s t : ℝ), A i (s • x + t • y) = s*A i x + t*A i y) →
      (∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → (∀ c : V, ∑ i, w i * A i c = 0) →
        ∑ i, w i * B i ≤ 0) → ∃ c : V, ∀ i, B i ≤ A i c
)

noncomputable def recoveredTerm134 : Prop := by
  classical
  exact (
∀ (s : ℝ), s ≤ (4661 / 1000 : ℝ) → s ^ (2 : ℕ) < (17 : ℝ) → ¬ (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm135 : Prop := by
  classical
  exact (
∀ (s : ℝ), s ≤ (4661 / 1000 : ℝ) → (17 : ℝ) ≤ s ^ (2 : ℕ) → ¬ (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm136 : Prop := by
  classical
  exact (
let inside := fun (x y a b X Y : ℝ) =>
        |a * (X - x) + b * (Y - y)| < 1 / 2 ∧ |(-b) * (X - x) + a * (Y - y)| < 1 / 2
      ∀ (x y a b : Fin 17 → ℝ),
        (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
          |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * (4661 / 1000 - x i) ∧
          |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * (4661 / 1000 - y i)) →
        (∀ i j, i ≠ j → ∀ X Y : ℝ,
          inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y) →
        (∀ i, |a i| + |b i| ≤ 109 / 100) → False
)

noncomputable def recoveredTerm137 : Prop := by
  classical
  exact (
let inside := fun (x y a b X Y : ℝ) =>
        |a * (X - x) + b * (Y - y)| < 1 / 2 ∧ |(-b) * (X - x) + a * (Y - y)| < 1 / 2
      ∀ (x y a b : Fin 17 → ℝ),
        (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
          |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * (4661 / 1000 - x i) ∧
          |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * (4661 / 1000 - y i)) →
        (∀ i j, i ≠ j → ∀ X Y : ℝ,
          inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y) →
        (∃ i, 109 / 100 < |a i| + |b i|) → False
)

noncomputable def recoveredTerm138 : Prop := by
  classical
  exact (
∀ (e : ℝ), 0 < e → let E := fun (X H : ℕ) => (Finset.Icc (X - H) X).filter (fun n => Even n); let R := fun n : ℕ => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card; let S := fun (X H : ℕ) => ∑ n ∈ E X H, (R n : ℝ); let M := fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ 2; ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + e) ≤ (H : ℝ) → (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) → c * ((E X H).card : ℝ) * M X ≤ S X H
)

noncomputable def recoveredTerm139 : Prop := by
  classical
  exact (
∀ (e : ℝ), 0 < e → let E := fun (X H : ℕ) => (Finset.Icc (X - H) X).filter (fun n => Even n); let R := fun n : ℕ => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card; let S := fun (X H : ℕ) => ∑ n ∈ E X H, (R n : ℝ); let M := fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ 2; ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + e) ≤ (H : ℝ) → (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) → ∑ n ∈ E X H, ((R n : ℝ) - S X H / ((E X H).card : ℝ)) ^ 2 ≤ ((E X H).card : ℝ) * (M X) ^ 2 * (H : ℝ) ^ (-d)
)

noncomputable def recoveredTerm140 : Prop := by
  classical
  exact (
let ins : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x y a b X Y : ℝ) =>
        |a * (X - x) + b * (Y - y)| < (1 / 2 : ℝ) ∧ |-b * (X - x) + a * (Y - y)| < (1 / 2 : ℝ);
      let fit : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i, a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
            |a i| + |b i| ≤ (2 : ℝ) * x i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
            |a i| + |b i| ≤ (2 : ℝ) * y i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i);
      let dis : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i j, i ≠ j → ∀ X Y : ℝ,
            ins (x i) (y i) (a i) (b i) X Y → ¬ ins (x j) (y j) (a j) (b j) X Y;
      ∀ (x y a b : Fin (17 : ℕ) → ℝ),
        fit x y a b → dis x y a b →
        (∃ i, (109 / 100 : ℝ) < |a i| + |b i| ∧
          (x i ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - x i ≤ (1 : ℝ) ∨
           y i ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - y i ≤ (1 : ℝ))) →
        ∃ (x' y' a' b' : Fin (17 : ℕ) → ℝ),
          fit x' y' a' b' ∧ dis x' y' a' b' ∧
          (∃ j, (109 / 100 : ℝ) < |a' j| + |b' j| ∧ x' j ≤ (1 : ℝ))
)

noncomputable def recoveredTerm141 : Prop := by
  classical
  exact (
let ins : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x y a b X Y : ℝ) =>
        |a * (X - x) + b * (Y - y)| < (1 / 2 : ℝ) ∧ |-b * (X - x) + a * (Y - y)| < (1 / 2 : ℝ);
      let fit : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i, a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
            |a i| + |b i| ≤ (2 : ℝ) * x i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
            |a i| + |b i| ≤ (2 : ℝ) * y i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i);
      let dis : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i j, i ≠ j → ∀ X Y : ℝ,
            ins (x i) (y i) (a i) (b i) X Y → ¬ ins (x j) (y j) (a j) (b j) X Y;
      ∀ (x y a b : Fin (17 : ℕ) → ℝ),
        fit x y a b → dis x y a b →
        (∃ j, (109 / 100 : ℝ) < |a j| + |b j| ∧ x j ≤ (1 : ℝ)) → False
)

noncomputable def recoveredTerm142 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1
)

noncomputable def recoveredTerm143 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1
)

noncomputable def recoveredTerm144 : Prop := by
  classical
  exact (
∀ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ),
      (∀ (x5 : Fin (17 : ℕ)), x4 x5 = 0) →
      (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) →
      (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) →
      (∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) →
      False
)

noncomputable def recoveredTerm145 : Prop := by
  classical
  exact (
∀ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ),
      (∃ (x5 : Fin (17 : ℕ)), x4 x5 ≠ 0) →
      (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) →
      (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) →
      (∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) →
      False
)

noncomputable def recoveredTerm146 : Prop := by
  classical
  exact (
∀ (x y : Fin 5 → ℝ), (∀ i, 1/2 ≤ x i ∧ x i ≤ 4161/1000) → (∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2) → ∃ i j, (2/5 : ℝ) < |y i - y j|
)

noncomputable def recoveredTerm147 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) =>   have x7 : ℝ := ((1 : ℝ) + |x3 * x5 + x4 * x6| + |x3 * x6 - x4 * x5|) / (2 : ℝ);   x7 ≤ |x3 * x1 + x4 * x2| ∨ x7 ≤ |-x4 * x1 + x3 * x2| ∨ x7 ≤ |x5 * x1 + x6 * x2| ∨ x7 ≤ |-x6 * x1 + x5 * x2|; ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),   (∀ (x6 : Fin (17 : ℕ)),       have x7 : ℝ := x4 x6 + |x5 x6|;       x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x4 x6 ∧ |x5 x6| ≤ x4 x6 ∧ x7 ≤ (2 : ℝ) * x2 x6 ∧ x7 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ x7 ≤ (2 : ℝ) * x3 x6 ∧ x7 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) →     (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → x1 (x2 x8 - x2 x7) (x3 x8 - x3 x7) (x4 x7) (x5 x7) (x4 x8) (x5 x8)) → (∀ e : Fin 5 ↪ Fin 17, (∃ i j, (2/5 : ℝ) < |x2 (e i) - x2 (e j)|) ∧ (∃ i j, (2/5 : ℝ) < |x3 (e i) - x3 (e j)|)) → ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → |x2 x9 - x2 x8| ≤ (3661 / 4000 : ℝ) → |x3 x9 - x3 x8| ≤ (3661 / 4000 : ℝ) → (109 / 100 : ℝ) < x4 x8 + |x5 x8| ∨ (109 / 100 : ℝ) < x4 x9 + |x5 x9| → False
)

noncomputable def recoveredTerm148 : Prop := by
  classical
  exact (
let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let S := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k:ℂ)*E ((k:ℝ)*t)
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}
      let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let H := fun n : ℕ => 256 * Q₁ n * Q n
      let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
      let J := fun (n : ℕ) (A : Set ℝ) =>
        (∫ t in (0:ℝ)..1, A.indicator (fun u => (S n u)^2*E (-(n:ℝ)*u)) t).re
      ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ∑ n ∈ (Finset.Ioc X (2*X)).filter Even, (max 0 (-J n (wideArcs n \ arcs n)))^2 ≤
          e*(X:ℝ)^2*Real.sqrt (X:ℝ)
)

noncomputable def recoveredTerm149 : Prop := by
  classical
  exact (
let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let S := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k:ℂ)*E ((k:ℝ)*t)
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
      let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let H := fun n : ℕ => 256 * Q₁ n * Q n
      let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
      let J := fun (n : ℕ) (A : Set ℝ) =>
        (∫ t in (0:ℝ)..1, A.indicator (fun u => (S n u)^2*E (-(n:ℝ)*u)) t).re
      ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ∑ n ∈ (Finset.Ioc X (2*X)).filter Even, (max 0 (-J n (wideArcs n)ᶜ))^2 ≤
          e*(X:ℝ)^2*Real.sqrt (X:ℝ)
)

noncomputable def recoveredTerm150 : Prop := by
  classical
  exact (
(have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → Set ℝ := fun (x3 x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑x4 : ℝ) / ((↑x6 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℝ → Prop := fun (x4 : ℕ) (x5 : ℝ) => (1 / 2 : ℝ) < (∑ x6 ∈ Finset.range (x1 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / (↑(x1 x4) : ℝ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | x7 ∉ x3 x6 (x2 x6) ∧ x4 x6 x7 ∧ x7 ∉ x3 x6 (x2 x6 ^ (2 : ℕ))} \ x3 x6 (x5 x6); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) =>   have x9 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x10 ∈ x8.divisors with x9 < x10 ∧ x9 < x8 / x10, (∑ x11 ∈ x10.divisors with x9 < x11, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x11) : ℝ)) * if Nat.Prime (x8 / x10) ∧ x7.sqrt < x8 / x10 then Real.log (↑(x8 / x10) : ℝ) else (0 : ℝ); have x8 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℕ → ℝ) (x10 : ℝ) => ∑ x11 ∈ Finset.range (x8 + (1 : ℕ)), (↑(x9 x11) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x11 : ℝ) * x10)) : ℂ) * Complex.I); ∃ (x9 : ℕ),   ∀ x10 ≥ x9,     Even x10 →       ∀ (x13 : ℕ),         (2601 : ℕ) * x1 x10 < (10000 : ℕ) * x13 →           have x15 : ℝ := (2 : ℝ) ^ x13 * ((↑x10 : ℝ) * ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (4 : ℕ));           x15 < (↑x10 : ℝ) ^ (1601 / 1000 : ℝ) → x15 * ∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), ((x6 x10 ∩ {x18 : ℝ | x15 / (2 : ℝ) < ‖x8 x10 (x7 x10) x18‖ ^ (2 : ℕ) ∧ ‖x8 x10 (x7 x10) x18‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x15}) ∩ x3 x10 ⌊(↑x10 : ℝ) ^ (2 / 5 : ℝ)⌋₊).indicator (fun (x18 : ℝ) => (1 : ℝ)) x17 ≤ (↑x10 : ℝ) / ((800000 : ℝ) * ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (2 : ℕ)))
)

noncomputable def recoveredTerm151 : Prop := by
  classical
  exact (
(have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → Set ℝ := fun (x3 x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑x4 : ℝ) / ((↑x6 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℝ → Prop := fun (x4 : ℕ) (x5 : ℝ) => (1 / 2 : ℝ) < (∑ x6 ∈ Finset.range (x1 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / (↑(x1 x4) : ℝ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (2 / 7 : ℝ)⌋₊; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | x7 ∉ x3 x6 (x2 x6) ∧ x4 x6 x7 ∧ x7 ∉ x3 x6 (x2 x6 ^ (2 : ℕ))} \ x3 x6 (x5 x6); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) =>   have x9 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x10 ∈ x8.divisors with x9 < x10 ∧ x9 < x8 / x10, (∑ x11 ∈ x10.divisors with x9 < x11, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x11) : ℝ)) * if Nat.Prime (x8 / x10) ∧ x7.sqrt < x8 / x10 then Real.log (↑(x8 / x10) : ℝ) else (0 : ℝ); have x8 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℕ → ℝ) (x10 : ℝ) => ∑ x11 ∈ Finset.range (x8 + (1 : ℕ)), (↑(x9 x11) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x11 : ℝ) * x10)) : ℂ) * Complex.I); ∃ (x9 : ℕ),   ∀ x10 ≥ x9,     Even x10 →       ∀ (x13 : ℕ),         (2601 : ℕ) * x1 x10 < (10000 : ℕ) * x13 →           have x15 : ℝ := (2 : ℝ) ^ x13 * ((↑x10 : ℝ) * ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (4 : ℕ));           x15 < (↑x10 : ℝ) ^ (1601 / 1000 : ℝ) → x15 * ∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), ((x6 x10 ∩ {x18 : ℝ | x15 / (2 : ℝ) < ‖x8 x10 (x7 x10) x18‖ ^ (2 : ℕ) ∧ ‖x8 x10 (x7 x10) x18‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x15}) \ x3 x10 ⌊(↑x10 : ℝ) ^ (2 / 5 : ℝ)⌋₊).indicator (fun (x18 : ℝ) => (1 : ℝ)) x17 ≤ (↑x10 : ℝ) / ((800000 : ℝ) * ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (2 : ℕ)))
)

noncomputable def recoveredTerm152 : Prop := by
  classical
  exact (
∃ a : ℝ, (0 : ℝ) < a ∧ ∀ x : ℝ, (2 : ℝ) ≤ x →
        have h : ℝ := Real.log x ^ (2 : ℕ);
        have P : Finset ℕ := {p ∈ Finset.Ioc ⌊x / (2 : ℝ)⌋₊ ⌊(x + (61 : ℝ) * h) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p};
        a * h ≤ ↑P.card ^ (2 : ℕ)
)

noncomputable def recoveredTerm153 : Prop := by
  classical
  exact (
∃ b : ℝ, (0 : ℝ) < b ∧ ∀ x : ℝ, (2 : ℝ) ≤ x →
        have h : ℝ := Real.log x ^ (2 : ℕ);
        have P : Finset ℕ := {p ∈ Finset.Ioc ⌊(x + (61 : ℝ) * h) / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * h) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p};
        b * h ≤ ↑P.card ^ (2 : ℕ)
)

noncomputable def recoveredTerm154 : Prop := by
  classical
  exact (
∀ x : ℝ, (2 : ℝ) ≤ x → (0 : ℝ) ≤ Real.log x ^ (2 : ℕ)
)

noncomputable def recoveredTerm155 : Prop := by
  classical
  exact (
∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc (X + X/2 + 1) (X + 5*X/8)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card:ℝ) ≤ (1/8)*(X:ℝ)^(1-δ)
)

noncomputable def recoveredTerm156 : Prop := by
  classical
  exact (
∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc (X + 5*X/8 + 1) (X + 3*X/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card:ℝ) ≤ (1/8)*(X:ℝ)^(1-δ)
)

noncomputable def recoveredTerm157 : Prop := by
  classical
  exact (
∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → (((Finset.Icc (X/2 + 1) (5*X/8)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ C*(X : ℝ)^(1-(1/10000 : ℝ))
)

noncomputable def recoveredTerm158 : Prop := by
  classical
  exact (
∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → (((Finset.Icc (5*X/8 + 1) (3*X/4)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ C*(X : ℝ)^(1-(1/10000 : ℝ))
)

noncomputable def recoveredTerm159 : Prop := by
  classical
  exact (
let ins : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x y a b X Y : ℝ) =>
        |a * (X - x) + b * (Y - y)| < (1 / 2 : ℝ) ∧ |-b * (X - x) + a * (Y - y)| < (1 / 2 : ℝ);
      let fit : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i, a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
            |a i| + |b i| ≤ (2 : ℝ) * x i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
            |a i| + |b i| ≤ (2 : ℝ) * y i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i);
      let dis : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i j, i ≠ j → ∀ X Y : ℝ,
            ins (x i) (y i) (a i) (b i) X Y → ¬ ins (x j) (y j) (a j) (b j) X Y;
      ∀ (x y a b : Fin (17 : ℕ) → ℝ),
        fit x y a b → dis x y a b →
        (∃ i, (109 / 100 : ℝ) < |a i| + |b i|) →
        (∀ j, (109 / 100 : ℝ) < |a j| + |b j| →
          (1 : ℝ) < x j ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x j ∧
          (1 : ℝ) < y j ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - y j) →
        ∃ (x' y' a' b' : Fin (17 : ℕ) → ℝ),
          fit x' y' a' b' ∧ dis x' y' a' b' ∧
          (∃ i, (109 / 100 : ℝ) < |a' i| + |b' i|) ∧
          (∀ j, (109 / 100 : ℝ) < |a' j| + |b' j| →
            (1 : ℝ) < x' j ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x' j ∧
            (1 : ℝ) < y' j ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - y' j) ∧
          ((∑ i, x' i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2) ∧
          ((∑ i, y' i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2)
)

noncomputable def recoveredTerm160 : Prop := by
  classical
  exact (
let ins : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x y a b X Y : ℝ) =>
        |a * (X - x) + b * (Y - y)| < (1 / 2 : ℝ) ∧ |-b * (X - x) + a * (Y - y)| < (1 / 2 : ℝ);
      let fit : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i, a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
            |a i| + |b i| ≤ (2 : ℝ) * x i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
            |a i| + |b i| ≤ (2 : ℝ) * y i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i);
      let dis : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i j, i ≠ j → ∀ X Y : ℝ,
            ins (x i) (y i) (a i) (b i) X Y → ¬ ins (x j) (y j) (a j) (b j) X Y;
      ∀ (x y a b : Fin (17 : ℕ) → ℝ),
        fit x y a b → dis x y a b →
        (∃ i, (109 / 100 : ℝ) < |a i| + |b i|) →
        (∀ j, (109 / 100 : ℝ) < |a j| + |b j| →
          (1 : ℝ) < x j ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x j ∧
          (1 : ℝ) < y j ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - y j) →
        ((∑ i, x i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2) →
        ((∑ i, y i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2) → False
)

noncomputable def recoveredTerm161 : Prop := by
  classical
  exact (
let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    X ≤ Y ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * X + (38311375 : ℝ) * Y;
  let inP5 : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    (143 : ℝ) ≤ (100 : ℝ) * X ∧ hP X Y ∧ hP X ((1169 / 250 : ℝ) - Y);
  let rem : ℕ → ℕ := fun (n : ℕ) => n - (13000 : ℕ) * (n / (13000 : ℕ));
  let inCell : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (i : Fin (17 : ℕ)) (X Y : ℝ) =>
    if Fin.val i < (13 : ℕ) then
      let c : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / ((28561000000000000 : ℕ) ^ Fin.val i);
      (Nat.cast (rem c) : ℝ) ≤ (3000 : ℝ) * X ∧
      (3000 : ℝ) * X ≤ (Nat.cast (rem (c / (13000 : ℕ))) : ℝ) ∧
      (Nat.cast (rem (c / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * Y ∧
      (3000 : ℝ) * Y ≤ (Nat.cast (rem (c / (2197000000000 : ℕ))) : ℝ)
    else if Fin.val i = (13 : ℕ) then inP5 X Y
    else if Fin.val i = (14 : ℕ) then inP5 Y X
    else if Fin.val i = (15 : ℕ) then inP5 ((1169 / 250 : ℝ) - Y) X
    else inP5 ((1169 / 250 : ℝ) - X) Y;
  let sep4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (dx dy a b c d : ℝ) =>
    let g : ℝ := ((1 : ℝ) + |a * c + b * d| + |a * d - b * c|) / (2 : ℝ);
    g ≤ |a * dx + b * dy| ∨ g ≤ |-b * dx + a * dy| ∨
    g ≤ |c * dx + d * dy| ∨ g ≤ |-d * dx + c * dy|;
  let fit1 : ℝ → ℝ → Prop := fun (w z : ℝ) =>
    w ≤ (2 : ℝ) * z ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - z);
  ∀ (x y u v : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)),
      let w : ℝ := u i + |v i|;
      u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧
      fit1 w (x i) ∧ fit1 w (y i)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)) →
    (∀ (i : Fin (17 : ℕ)), inCell i (x i + (3 / 400 : ℝ)) (y i + (3 / 400 : ℝ)) ∧
      (Fin.val i = (13 : ℕ) → v i ≤ (0 : ℝ) ∧ y i ≤ (4661 / 2000 : ℝ))) → False
)

noncomputable def recoveredTerm162 : Prop := by
  classical
  exact (
let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    X ≤ Y ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * X + (38311375 : ℝ) * Y;
  let inP5 : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    (143 : ℝ) ≤ (100 : ℝ) * X ∧ hP X Y ∧ hP X ((1169 / 250 : ℝ) - Y);
  let rem : ℕ → ℕ := fun (n : ℕ) => n - (13000 : ℕ) * (n / (13000 : ℕ));
  let inCell : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (i : Fin (17 : ℕ)) (X Y : ℝ) =>
    if Fin.val i < (13 : ℕ) then
      let c : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / ((28561000000000000 : ℕ) ^ Fin.val i);
      (Nat.cast (rem c) : ℝ) ≤ (3000 : ℝ) * X ∧
      (3000 : ℝ) * X ≤ (Nat.cast (rem (c / (13000 : ℕ))) : ℝ) ∧
      (Nat.cast (rem (c / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * Y ∧
      (3000 : ℝ) * Y ≤ (Nat.cast (rem (c / (2197000000000 : ℕ))) : ℝ)
    else if Fin.val i = (13 : ℕ) then inP5 X Y
    else if Fin.val i = (14 : ℕ) then inP5 Y X
    else if Fin.val i = (15 : ℕ) then inP5 ((1169 / 250 : ℝ) - Y) X
    else inP5 ((1169 / 250 : ℝ) - X) Y;
  let sep4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (dx dy a b c d : ℝ) =>
    let g : ℝ := ((1 : ℝ) + |a * c + b * d| + |a * d - b * c|) / (2 : ℝ);
    g ≤ |a * dx + b * dy| ∨ g ≤ |-b * dx + a * dy| ∨
    g ≤ |c * dx + d * dy| ∨ g ≤ |-d * dx + c * dy|;
  let fit1 : ℝ → ℝ → Prop := fun (w z : ℝ) =>
    w ≤ (2 : ℝ) * z ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - z);
  ∀ (x y u v : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)),
      let w : ℝ := u i + |v i|;
      u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧
      fit1 w (x i) ∧ fit1 w (y i)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)) →
    (∀ (i : Fin (17 : ℕ)), inCell i (x i + (3 / 400 : ℝ)) (y i + (3 / 400 : ℝ)) ∧
      (Fin.val i = (13 : ℕ) → v i ≤ (0 : ℝ) ∧ (4661 / 2000 : ℝ) ≤ y i)) → False
)

noncomputable def recoveredTerm163 : Prop := by
  classical
  exact (
let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    X ≤ Y ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * X + (38311375 : ℝ) * Y;
  let inP5 : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    (143 : ℝ) ≤ (100 : ℝ) * X ∧ hP X Y ∧ hP X ((1169 / 250 : ℝ) - Y);
  let rem : ℕ → ℕ := fun (n : ℕ) => n - (13000 : ℕ) * (n / (13000 : ℕ));
  let inCell : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (i : Fin (17 : ℕ)) (X Y : ℝ) =>
    if Fin.val i < (13 : ℕ) then
      let c : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / ((28561000000000000 : ℕ) ^ Fin.val i);
      (Nat.cast (rem c) : ℝ) ≤ (3000 : ℝ) * X ∧
      (3000 : ℝ) * X ≤ (Nat.cast (rem (c / (13000 : ℕ))) : ℝ) ∧
      (Nat.cast (rem (c / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * Y ∧
      (3000 : ℝ) * Y ≤ (Nat.cast (rem (c / (2197000000000 : ℕ))) : ℝ)
    else if Fin.val i = (13 : ℕ) then inP5 X Y
    else if Fin.val i = (14 : ℕ) then inP5 Y X
    else if Fin.val i = (15 : ℕ) then inP5 ((1169 / 250 : ℝ) - Y) X
    else inP5 ((1169 / 250 : ℝ) - X) Y;
  let sep4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (dx dy a b c d : ℝ) =>
    let g : ℝ := ((1 : ℝ) + |a * c + b * d| + |a * d - b * c|) / (2 : ℝ);
    g ≤ |a * dx + b * dy| ∨ g ≤ |-b * dx + a * dy| ∨
    g ≤ |c * dx + d * dy| ∨ g ≤ |-d * dx + c * dy|;
  let fit1 : ℝ → ℝ → Prop := fun (w z : ℝ) =>
    w ≤ (2 : ℝ) * z ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - z);
  ∀ (x y u v : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)),
      let w : ℝ := u i + |v i|;
      u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧
      fit1 w (x i) ∧ fit1 w (y i)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)) →
    (∀ (i : Fin (17 : ℕ)), inCell i (x i + (3 / 400 : ℝ)) (y i + (3 / 400 : ℝ)) ∧
      (Fin.val i = (13 : ℕ) → (0 : ℝ) ≤ v i ∧ y i ≤ (4661 / 2000 : ℝ))) → False
)

noncomputable def recoveredTerm164 : Prop := by
  classical
  exact (
let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    X ≤ Y ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * X + (38311375 : ℝ) * Y;
  let inP5 : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    (143 : ℝ) ≤ (100 : ℝ) * X ∧ hP X Y ∧ hP X ((1169 / 250 : ℝ) - Y);
  let rem : ℕ → ℕ := fun (n : ℕ) => n - (13000 : ℕ) * (n / (13000 : ℕ));
  let inCell : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (i : Fin (17 : ℕ)) (X Y : ℝ) =>
    if Fin.val i < (13 : ℕ) then
      let c : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / ((28561000000000000 : ℕ) ^ Fin.val i);
      (Nat.cast (rem c) : ℝ) ≤ (3000 : ℝ) * X ∧
      (3000 : ℝ) * X ≤ (Nat.cast (rem (c / (13000 : ℕ))) : ℝ) ∧
      (Nat.cast (rem (c / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * Y ∧
      (3000 : ℝ) * Y ≤ (Nat.cast (rem (c / (2197000000000 : ℕ))) : ℝ)
    else if Fin.val i = (13 : ℕ) then inP5 X Y
    else if Fin.val i = (14 : ℕ) then inP5 Y X
    else if Fin.val i = (15 : ℕ) then inP5 ((1169 / 250 : ℝ) - Y) X
    else inP5 ((1169 / 250 : ℝ) - X) Y;
  let sep4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (dx dy a b c d : ℝ) =>
    let g : ℝ := ((1 : ℝ) + |a * c + b * d| + |a * d - b * c|) / (2 : ℝ);
    g ≤ |a * dx + b * dy| ∨ g ≤ |-b * dx + a * dy| ∨
    g ≤ |c * dx + d * dy| ∨ g ≤ |-d * dx + c * dy|;
  let fit1 : ℝ → ℝ → Prop := fun (w z : ℝ) =>
    w ≤ (2 : ℝ) * z ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - z);
  ∀ (x y u v : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)),
      let w : ℝ := u i + |v i|;
      u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧
      fit1 w (x i) ∧ fit1 w (y i)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)) →
    (∀ (i : Fin (17 : ℕ)), inCell i (x i + (3 / 400 : ℝ)) (y i + (3 / 400 : ℝ)) ∧
      (Fin.val i = (13 : ℕ) → (0 : ℝ) ≤ v i ∧ (4661 / 2000 : ℝ) ≤ y i)) → False
)

noncomputable def recoveredTerm165 : Prop := by
  classical
  exact (
have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4) : ℂ) * x1 ((↑x4 : ℝ) * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; ∀ (x7 : ℝ), (0 : ℝ) < x7 → x7 ≤ (1 : ℝ) → ∃ (x9 : ℕ), ∀ x10 ≥ x9, ∀ x12 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x12 ∉ x6 x10 → ‖x2 x10 x12‖ ≤ (↑x10 : ℝ) ^ ((3 / 4 : ℝ) + x7)
)

noncomputable def recoveredTerm166 : Prop := by
  classical
  exact (
have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4) : ℂ) * x1 ((↑x4 : ℝ) * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; ∀ (x7 : ℝ), (0 : ℝ) < x7 → (1 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ x10 ≥ x9, ∀ x12 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x12 ∉ x6 x10 → ‖x2 x10 x12‖ ≤ (↑x10 : ℝ) ^ ((3 / 4 : ℝ) + x7)
)

noncomputable def recoveredTerm167 : Prop := by
  classical
  exact (
(let x1 : Type := Fin (17 : ℕ); let x2 : Type := ℝ × ℝ; let x3 : Type := { x3 : x1 × x1 // x3.1 < x3.2 }; have x4 : x2 → x2 → ℝ := fun (x4 x5 : x2) => x4.1 * x5.1 + x4.2 * x5.2; have x5 : x2 → x2 → Prop := fun (x5 x6 : x2) => x6 = x5 ∨ x6 = -x5 ∨ x6 = (-x5.2, x5.1) ∨ x6 = (x5.2, -x5.1); have x6 : x2 → x2 → ℝ := fun (x6 x7 : x2) => |x4 x6 x7| + |x4 (-x6.2, x6.1) x7|; have x7 : (x3 → ℝ) → (x3 → ℝ) → x1 → ℝ := fun (x7 x8 : x3 → ℝ) (x9 : x1) => (∑ x10 : x3, if (↑x10 : x1 × x1).1 = x9 then x7 x10 * x8 x10 else (0 : ℝ)) - ∑ x10 : x3, if (↑x10 : x1 × x1).2 = x9 then x7 x10 * x8 x10 else (0 : ℝ); have x8 : (x3 → x2) → Prop := fun (x8 : x3 → x2) => ∃ (x9 : x1 → x2), ∀ (x10 : x3), (0 : ℝ) < x4 (x8 x10) (x9 (↑x10 : x1 × x1).2 - x9 (↑x10 : x1 × x1).1); ∀ (x9 : x1 → x2) (x10 : x3 → x2), (∀ (x11 : x1), (x9 x11).1 ^ (2 : ℕ) + (x9 x11).2 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x12 : x3), x5 (x9 (↑x12 : x1 × x1).1) (x10 x12) ∨ x5 (x9 (↑x12 : x1 × x1).2) (x10 x12)) → x8 x10 → (∀ (x101 : x1), (x9 x101).2 = (0 : ℝ)) → ∃ (x14 : x1 → x2) (x15 : x1 → x2) (x16 : x3 → ℝ), (0 : x1 → x2) ≤ x14 ∧ (0 : x1 → x2) ≤ x15 ∧ (0 : x3 → ℝ) ≤ x16 ∧ (∀ (x17 : x1), x14 x17 - x15 x17 = (x7 x16 (fun (x18 : x3) => (x10 x18).1) x17, x7 x16 (fun (x18 : x3) => (x10 x18).2) x17)) ∧ ∑ x17 : x1, ((x15 x17).1 + (x15 x17).2) = (1 : ℝ) ∧ (2 : ℝ) * (467553 / 100000 : ℝ) ≤ ∑ x17 : x1, ((x14 x17).1 + (x15 x17).1 + (x14 x17).2 + (x15 x17).2) * (|(x9 x17).1| + |(x9 x17).2|) + ∑ x17 : x3, x16 x17 * (x6 (x9 (↑x17 : x1 × x1).1) (x10 x17) + x6 (x9 (↑x17 : x1 × x1).2) (x10 x17)))
)

noncomputable def recoveredTerm168 : Prop := by
  classical
  exact (
(let x1 : Type := Fin (17 : ℕ); let x2 : Type := ℝ × ℝ; let x3 : Type := { x3 : x1 × x1 // x3.1 < x3.2 }; have x4 : x2 → x2 → ℝ := fun (x4 x5 : x2) => x4.1 * x5.1 + x4.2 * x5.2; have x5 : x2 → x2 → Prop := fun (x5 x6 : x2) => x6 = x5 ∨ x6 = -x5 ∨ x6 = (-x5.2, x5.1) ∨ x6 = (x5.2, -x5.1); have x6 : x2 → x2 → ℝ := fun (x6 x7 : x2) => |x4 x6 x7| + |x4 (-x6.2, x6.1) x7|; have x7 : (x3 → ℝ) → (x3 → ℝ) → x1 → ℝ := fun (x7 x8 : x3 → ℝ) (x9 : x1) => (∑ x10 : x3, if (↑x10 : x1 × x1).1 = x9 then x7 x10 * x8 x10 else (0 : ℝ)) - ∑ x10 : x3, if (↑x10 : x1 × x1).2 = x9 then x7 x10 * x8 x10 else (0 : ℝ); have x8 : (x3 → x2) → Prop := fun (x8 : x3 → x2) => ∃ (x9 : x1 → x2), ∀ (x10 : x3), (0 : ℝ) < x4 (x8 x10) (x9 (↑x10 : x1 × x1).2 - x9 (↑x10 : x1 × x1).1); ∀ (x9 : x1 → x2) (x10 : x3 → x2), (∀ (x11 : x1), (x9 x11).1 ^ (2 : ℕ) + (x9 x11).2 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x12 : x3), x5 (x9 (↑x12 : x1 × x1).1) (x10 x12) ∨ x5 (x9 (↑x12 : x1 × x1).2) (x10 x12)) → x8 x10 → (∃ (x101 : x1), (x9 x101).2 ≠ (0 : ℝ)) → ∃ (x14 : x1 → x2) (x15 : x1 → x2) (x16 : x3 → ℝ), (0 : x1 → x2) ≤ x14 ∧ (0 : x1 → x2) ≤ x15 ∧ (0 : x3 → ℝ) ≤ x16 ∧ (∀ (x17 : x1), x14 x17 - x15 x17 = (x7 x16 (fun (x18 : x3) => (x10 x18).1) x17, x7 x16 (fun (x18 : x3) => (x10 x18).2) x17)) ∧ ∑ x17 : x1, ((x15 x17).1 + (x15 x17).2) = (1 : ℝ) ∧ (2 : ℝ) * (467553 / 100000 : ℝ) ≤ ∑ x17 : x1, ((x14 x17).1 + (x15 x17).1 + (x14 x17).2 + (x15 x17).2) * (|(x9 x17).1| + |(x9 x17).2|) + ∑ x17 : x3, x16 x17 * (x6 (x9 (↑x17 : x1 × x1).1) (x10 x17) + x6 (x9 (↑x17 : x1 × x1).2) (x10 x17)))
)

noncomputable def recoveredTerm169 : Prop := by
  classical
  exact (
∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (1000000 : ℕ) < x2 + x3 → Real.log (((↑(x2 + x3) : ℝ) / (↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) : ℝ) ^ (15 / 8 : ℝ)) ^ (2 : ℕ)) ≤ (2 : ℝ) * x1 ∧ (0 : ℝ) < x1
)

noncomputable def recoveredTerm170 : Prop := by
  classical
  exact (
∀ (S : ℝ), (0 : ℝ) < S → Real.log (S ^ (2 : ℕ)) = (2 : ℝ) * Real.log S
)

noncomputable def recoveredTerm171 : Prop := by
  classical
  exact (
∃ N : ℕ, ∀ n ≥ N, Even n →
      ({e ∈ Finset.Icc 1 n | 2 ≤ e ∧ (2^e)^2 ≤ n ∧
        0 < ((Finset.range (n - 2^e + 1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n - 2^e - p))).card}).card +
      ({e ∈ Finset.Icc 1 n | 2 ≤ e ∧ (2^e)^2 ≤ n ∧
        0 < ((Finset.range (n + 2 - 2^e + 1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n + 2 - 2^e - p))).card}).card >
      ({e ∈ Finset.Icc 1 n | 2 ≤ e ∧ (2^e)^2 ≤ n}).card
)

noncomputable def recoveredTerm172 : Prop := by
  classical
  exact (
∀ n : ℕ,
      ({e ∈ Finset.Icc 1 n | 2 ≤ e ∧ (2^e)^2 ≤ n ∧
        0 < ((Finset.range (n - 2^e + 1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n - 2^e - p))).card}).card +
      ({e ∈ Finset.Icc 1 n | 2 ≤ e ∧ (2^e)^2 ≤ n ∧
        0 < ((Finset.range (n + 2 - 2^e + 1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n + 2 - 2^e - p))).card}).card >
      ({e ∈ Finset.Icc 1 n | 2 ≤ e ∧ (2^e)^2 ≤ n}).card →
      ∃ e : ℕ, 2 ≤ e ∧ (2^e)^2 ≤ n ∧
        0 < ((Finset.range (n - 2^e + 1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n - 2^e - p))).card ∧
        0 < ((Finset.range (n + 2 - 2^e + 1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n + 2 - 2^e - p))).card
)

noncomputable def recoveredTerm173 : Prop := by
  classical
  exact (
let L (n : ℕ) := max 1 (Nat.log 2 n / 2)
    let Q (n : ℕ) := Nat.log 2 (n + 2) ^ 2
    let arcSet (n b : ℕ) (width : ℕ → ℕ) : Set ℝ :=
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ (width q : ℝ) / ((q : ℝ) * n)}
    let C (n b : ℕ) := arcSet n b (fun _ => b)
    let R (n : ℕ) :=
      {t : ℝ | t ∉ C n (Q n) ∧
        (1 / 2 : ℝ) < (∑ r ∈ Finset.range (L n),
          Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t)) / (L n : ℝ) ∧
        t ∉ C n (Q n ^ 2)} \ C n ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
    let w (n m : ℕ) :=
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)) *
          if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0
    let T (n : ℕ) (t : ℝ) :=
      ∑ k ∈ Finset.range (n + 1), (w n k : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601 * L n < 10000 * j →
      let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
      y < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      y * (∫ t in (0 : ℝ)..1,
        (((R n ∩ {s : ℝ | y / 2 < ‖T n s‖ ^ 2 ∧ ‖T n s‖ ^ 2 ≤ 4 * y}) \
          C n ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊) ∩
          arcSet n ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ (fun q =>
            ⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊
          )).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2)
)

noncomputable def recoveredTerm174 : Prop := by
  classical
  exact (
let L (n : ℕ) := max 1 (Nat.log 2 n / 2)
    let Q (n : ℕ) := Nat.log 2 (n + 2) ^ 2
    let arcSet (n b : ℕ) (width : ℕ → ℕ) : Set ℝ :=
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ (width q : ℝ) / ((q : ℝ) * n)}
    let C (n b : ℕ) := arcSet n b (fun _ => b)
    let R (n : ℕ) :=
      {t : ℝ | t ∉ C n (Q n) ∧
        (1 / 2 : ℝ) < (∑ r ∈ Finset.range (L n),
          Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t)) / (L n : ℝ) ∧
        t ∉ C n (Q n ^ 2)} \ C n ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
    let w (n m : ℕ) :=
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      ∑ a ∈ m.divisors.filter (fun a => U < a ∧ U < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d : ℝ)) *
          if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0
    let T (n : ℕ) (t : ℝ) :=
      ∑ k ∈ Finset.range (n + 1), (w n k : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601 * L n < 10000 * j →
      let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
      y < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      y * (∫ t in (0 : ℝ)..1,
        (((R n ∩ {s : ℝ | y / 2 < ‖T n s‖ ^ 2 ∧ ‖T n s‖ ^ 2 ≤ 4 * y}) \
          C n ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊) \
          arcSet n ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ (fun q =>
            ⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊
          )).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (1600000 * (1 + Real.log (n : ℝ)) ^ 2)
)

noncomputable def recoveredTerm175 : Prop := by
  classical
  exact (
RiemannHypothesis → ∀ x δ : ℝ, (10 : ℝ)^13 ≤ x → 0 < δ → δ ≤ 1/(10 : ℝ)^13 →
      IntervalIntegrable (fun y : ℝ => ((fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ((1+δ)*y) - (fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) y - δ*y)^2)
        MeasureTheory.volume (1 : ℝ) (x/2) ∧
      (intervalIntegral (fun y : ℝ => ((fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ((1+δ)*y) - (fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) y - δ*y)^2) (1 : ℝ) (x/2) MeasureTheory.volume)
        ≤ (1/2)*((25571/10000 : ℝ)*δ*Real.log ((20001/10000 : ℝ)/δ))*x^2
)

noncomputable def recoveredTerm176 : Prop := by
  classical
  exact (
RiemannHypothesis → ∀ x δ : ℝ, (10 : ℝ)^13 ≤ x → 0 < δ → δ ≤ 1/(10 : ℝ)^13 →
      IntervalIntegrable (fun y : ℝ => ((fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ((1+δ)*y) - (fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) y - δ*y)^2)
        MeasureTheory.volume (x/2) x ∧
      (intervalIntegral (fun y : ℝ => ((fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ((1+δ)*y) - (fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) y - δ*y)^2) (x/2) x MeasureTheory.volume)
        ≤ (1/2)*((25571/10000 : ℝ)*δ*Real.log ((20001/10000 : ℝ)/δ))*x^2
)

noncomputable def recoveredTerm177 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2
      have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3)
      have x3 : ℕ := (13000 : ℕ)
      have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>
        if (↑x4 : ℕ) < (13 : ℕ) then
          have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ)
          (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)
        else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6
      have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>
        have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ)
        x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|
      have s : ℝ := (4661 / 1000 : ℝ)
      ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),
        (∀ (i : Fin (17 : ℕ)),
          have w := x8 i + |x9 i|
          x8 i ^ (2 : ℕ) + x9 i ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 i| ≤ x8 i ∧
          |(2 : ℝ) * x6 i - s| ≤ s - w ∧ |(2 : ℝ) * x7 i - s| ≤ s - w ∧
          x4 i (x6 i + (3 / 400 : ℝ)) (x7 i + (3 / 400 : ℝ)) ∧
          ((↑i : ℕ) = 13 → (0 : ℝ) ≤ x9 i ∧ (4661 / 2000 : ℝ) ≤ x7 i ∧ (47 / 25 : ℝ) ≤ x6 i) ∧
          ((↑i : ℕ) = 15 → (0 : ℝ) ≤ x9 i ∧ (139 / 50 : ℝ) ≤ x7 i) ∧
          ((↑i : ℕ) = 14 → x9 i ≤ (0 : ℝ))) →
        (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x6 x13 - x6 x12) (x7 x13 - x7 x12) (x8 x12) (x9 x12) (x8 x13) (x9 x13)) →
        False
)

noncomputable def recoveredTerm178 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2
      have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3)
      have x3 : ℕ := (13000 : ℕ)
      have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>
        if (↑x4 : ℕ) < (13 : ℕ) then
          have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ)
          (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)
        else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6
      have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>
        have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ)
        x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|
      have s : ℝ := (4661 / 1000 : ℝ)
      ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),
        (∀ (i : Fin (17 : ℕ)),
          have w := x8 i + |x9 i|
          x8 i ^ (2 : ℕ) + x9 i ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 i| ≤ x8 i ∧
          |(2 : ℝ) * x6 i - s| ≤ s - w ∧ |(2 : ℝ) * x7 i - s| ≤ s - w ∧
          x4 i (x6 i + (3 / 400 : ℝ)) (x7 i + (3 / 400 : ℝ)) ∧
          ((↑i : ℕ) = 13 → (0 : ℝ) ≤ x9 i ∧ (4661 / 2000 : ℝ) ≤ x7 i ∧ (47 / 25 : ℝ) ≤ x6 i) ∧
          ((↑i : ℕ) = 15 → (0 : ℝ) ≤ x9 i ∧ (139 / 50 : ℝ) ≤ x7 i) ∧
          ((↑i : ℕ) = 14 → (0 : ℝ) ≤ x9 i)) →
        (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x6 x13 - x6 x12) (x7 x13 - x7 x12) (x8 x12) (x9 x12) (x8 x13) (x9 x13)) →
        False
)

noncomputable def recoveredTerm179 : Prop := by
  classical
  exact (
∃ T L₀ : ℕ, ∀ K L B : ℕ, T ≤ K → L₀ ≤ L →
      B + 3 * 2^L ≤ K / 1000000 →
      let weight := fun (j x : ℕ) => ∑ a : Fin j → Fin L,
        let p := x - ∑ i : Fin j, 2 ^ ((a i).val + 1)
        if B < p ∧ p.Prime then Real.log p else 0
      let f := fun i : Fin K =>
        let x := 2 * i.val + 1
        weight 3 x - (L : ℝ) / 4 * weight 2 x - (L : ℝ)^2 / 16 * weight 1 x
      let sites := fun r : Fin 3 =>
        Finset.univ.filter fun i : Fin K => Fin.ofNat 3 (2 * i.val + 1) = r
      let mean := fun r : Fin 3 => (∑ i ∈ sites r, f i) / ((sites r).card : ℝ)
      ∀ r : Fin 3, |mean r - (if r = 0 then (27:ℝ)/16 else 39/32) * (L:ℝ)^3|
        ≤ (L:ℝ)^3 / 10000
)

noncomputable def recoveredTerm180 : Prop := by
  classical
  exact (
∀ L₀ : ℕ, ∃ T : ℕ, ∀ K : ℕ, T ≤ K →
      ∃ L B : ℕ, L₀ ≤ L ∧ B + 3 * 2^L ≤ K / 1000000 ∧
      let weight := fun (j x : ℕ) => ∑ a : Fin j → Fin L,
        let p := x - ∑ i : Fin j, 2 ^ ((a i).val + 1)
        if B < p ∧ p.Prime then Real.log p else 0
      let f := fun i : Fin K =>
        let x := 2 * i.val + 1
        weight 3 x - (L : ℝ) / 4 * weight 2 x - (L : ℝ)^2 / 16 * weight 1 x
      let sites := fun r : Fin 3 =>
        Finset.univ.filter fun i : Fin K => Fin.ofNat 3 (2 * i.val + 1) = r
      let mean := fun r : Fin 3 => (∑ i ∈ sites r, f i) / ((sites r).card : ℝ)
      (∑ r : Fin 3, ∑ i ∈ sites r, (f i - mean r)^2)
        ≤ (1827/2000:ℝ) * (2*(K:ℝ)) * (L:ℝ)^6
)

noncomputable def recoveredTerm181 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (2 : ℝ) < x1 → (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (3500 : ℝ) → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1
)

noncomputable def recoveredTerm182 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (2 : ℝ) < x1 → (2 : ℝ) < x1 → (3500 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (4000 : ℝ) → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1
)

noncomputable def recoveredTerm183 : Prop := by
  classical
  exact (
(∃ (x y a b : Fin 17 → ℝ),
      (∀ i, a i ≥ |b i|) ∧
      (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
        |a i| + |b i| ≤ 2 * x i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
        |a i| + |b i| ≤ 2 * y i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
      ∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) →
      ∃ (x y a b : Fin 17 → ℝ),
      (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
      (∀ i, a i ≥ |b i|) ∧
      (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
        |a i| + |b i| ≤ 2 * x i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
        |a i| + |b i| ≤ 2 * y i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
      ∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))
)

noncomputable def recoveredTerm184 : Prop := by
  classical
  exact (
¬ ∃ (x y a b : Fin 17 → ℝ),
      (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
      (∀ i, a i ≥ |b i|) ∧
      (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
        |a i| + |b i| ≤ 2 * x i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
        |a i| + |b i| ≤ 2 * y i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
      ∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))
)

noncomputable def recoveredTerm185 : Prop := by
  classical
  exact (
∀ (x2 : ℕ), (16384 : ℕ) ≤ x2 →
      ⌊(1 / 2 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤
        {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (61 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ |
          (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
            Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card
)

noncomputable def recoveredTerm186 : Prop := by
  classical
  exact (
∀ (x2 : ℕ), (16384 : ℕ) ≤ x2 →
      (1 : ℕ) + ⌊(1 / 2 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤
        {x4 ∈ Finset.Ioc ⌊↑x2 + (61 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊
            ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ |
          (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
            Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card
)

noncomputable def recoveredTerm187 : Prop := by
  classical
  exact (
∀ (x2 : ℕ), (16384 : ℕ) ≤ x2 → 0 ≤ Real.log ↑x2 ^ (2 : ℕ)
)

noncomputable def recoveredTerm188 : Prop := by
  classical
  exact (
∀ (x y a b : Fin 17 → ℝ),
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      |a i| + |b i| ≤ 2 * x i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
      |a i| + |b i| ≤ 2 * y i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) →
    ∃ i j : Fin 17, i ≠ j ∧
      |x i - x j| ≤ (367553 / 400000 : ℝ) ∧
      |y i - y j| ≤ (367553 / 400000 : ℝ)
)

noncomputable def recoveredTerm189 : Prop := by
  classical
  exact (
¬∃ (x y a b : Fin 17 → ℝ),
    (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
    (∀ i, a i ≥ |b i|) ∧
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      |a i| + |b i| ≤ 2 * x i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
      |a i| + |b i| ≤ 2 * y i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
    (∀ i j, i ≠ j → ∀ X Y : ℝ,
      |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
      |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
        |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) ∧
    (∃ i j : Fin 17, i ≠ j ∧
      |x i - x j| ≤ (367553 / 400000 : ℝ) ∧
      |y i - y j| ≤ (367553 / 400000 : ℝ))
)

noncomputable def recoveredTerm190 : Prop := by
  classical
  exact (
∀ (x1 : ℝ),   (1 : ℝ) < x1 →     x1 < (3 / 2 : ℝ) →       Irrational x1 →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21
)

noncomputable def recoveredTerm191 : Prop := by
  classical
  exact (
∀ (x1 : ℝ),   (1 : ℝ) < x1 →     (3 / 2 : ℝ) ≤ x1 → x1 < (2 : ℝ) →       Irrational x1 →         (∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ (x9 : ℤ), x5 / ↑x7 ^ x6 ≤ |x1 - ↑x9 / ↑x7|) →           have x6 : ℕ → ℝ := fun (x6 : ℕ) => Int.fract (↑x6 / x1);           have x7 : ℕ → Finset ℝ := fun (x7 : ℕ) => Insert.insert (0 : ℝ) ((Finset.range (x7 + (1 : ℕ))).biUnion fun (x8 : ℕ) => {x6 x8, Int.fract (x6 x8 + (1 : ℝ) / x1)});           have x8 : ℝ → ℕ → Prop := fun (x8 : ℝ) (x9 : ℕ) => Int.fract (x8 - x6 x9) < (1 : ℝ) / x1;           ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∃ (x13 : Finset ℕ), ↑x13.card ≤ x9 * √↑x11 ∧ ∀ x14 ∈ Finset.Icc (4 : ℕ) x11, Even x14 → x14 ∉ x13 → ∀ x18 ∈ x7 x14, ∃ (x20 : ℕ) (x21 : ℕ), Nat.Prime x20 ∧ Nat.Prime x21 ∧ x20 + x21 = x14 ∧ x8 x18 x20 ∧ x8 x18 x21
)

noncomputable def recoveredTerm192 : Prop := by
  classical
  exact (
(∃ (x y a b : Fin 17 → ℝ),
      (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ a i ≥ |b i| ∧
        |a i| + |b i| ≤ 2 * x i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
        |a i| + |b i| ≤ 2 * y i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
      ∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) →
      ∃ (x y a b : Fin 17 → ℝ),
        (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧ (
          (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ a i ≥ |b i| ∧
            |a i| + |b i| ≤ 2 * x i ∧
            |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
            |a i| + |b i| ≤ 2 * y i ∧
            |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
          ∀ i j, i ≠ j → ∀ X Y : ℝ,
            |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
            |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
            ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
              |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm193 : Prop := by
  classical
  exact (
¬ ∃ (x y a b : Fin 17 → ℝ),
        (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧ (
          (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ a i ≥ |b i| ∧
            |a i| + |b i| ≤ 2 * x i ∧
            |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
            |a i| + |b i| ≤ 2 * y i ∧
            |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
          ∀ i j, i ≠ j → ∀ X Y : ℝ,
            |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
            |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
            ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
              |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm194 : Prop := by
  classical
  exact (
(∃ (x y a b : Fin 17 → ℝ),
      (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
        |a i| + |b i| ≤ 2 * x i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
        |a i| + |b i| ≤ 2 * y i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
      ∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) →
      ∃ (x y a b : Fin 17 → ℝ),
        (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
        ((∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
          |a i| + |b i| ≤ 2 * x i ∧
          |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
          |a i| + |b i| ≤ 2 * y i ∧
          |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
        ∀ i j, i ≠ j → ∀ X Y : ℝ,
          |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
          |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
          ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
            |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm195 : Prop := by
  classical
  exact (
¬ ∃ (x y a b : Fin 17 → ℝ),
      (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
      ((∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
        |a i| + |b i| ≤ 2 * x i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
        |a i| + |b i| ≤ 2 * y i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
      ∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm196 : Prop := by
  classical
  exact (
∀ (n : ℕ), 64 ≤ n → ∀ (K : Finset ℕ),
      (∀ k ∈ K, ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < 2 ^ k) →
      (∑ k ∈ K, ((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (fun (u : ℕ) =>
        u.Coprime n ∧ u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
        2 ^ k ≤ u.minFac ∧ u.minFac < 2 ^ (k + 1) ∧
        2 ^ k ≤ (n - u).minFac ∧ (n - u).minFac < 2 ^ (k + 1))).card) ≤
      ((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (fun (u : ℕ) =>
        u.Coprime n ∧ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac ∧
        u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
        u.minFac ≤ 2 * (n - u).minFac ∧ (n - u).minFac ≤ 2 * u.minFac)).card
)

noncomputable def recoveredTerm197 : Prop := by
  classical
  exact (
∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ ∃ T₀ : ℕ, ∀ (X : ℕ), T₀ ≤ X →
      ∀ k ∈ Finset.Icc (Nat.log 2 X / 3 + 2) (2 * Nat.log 2 X / 5),
        ((((Finset.Icc X (2 * X)).filter Even).filter (fun (n : ℕ) =>
          (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (fun (u : ℕ) =>
            u.Coprime n ∧ u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
            2 ^ k ≤ u.minFac ∧ u.minFac < 2 ^ (k + 1) ∧
            2 ^ k ≤ (n - u).minFac ∧ (n - u).minFac < 2 ^ (k + 1))).card : ℝ) <
            c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4)).card : ℝ) ≤ (X : ℝ) ^ (1 - δ₀)
)

noncomputable def recoveredTerm198 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 / 3 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (2 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1)
)

noncomputable def recoveredTerm199 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 / 3 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), (2 : ℕ) * x7 < x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1)
)

noncomputable def recoveredTerm200 : Prop := by
  classical
  exact (
∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      2 * (((Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)).card : ℝ) ≤
      5 * ((Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)).sum (fun p => (ArithmeticFunction.liouville (N-p) : ℝ))
      + 10 * ((((Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)).filter (fun p => Nat.Prime (N-p))).card : ℝ)
)

noncomputable def recoveredTerm201 : Prop := by
  classical
  exact (
∀ N : ℕ,
      2 * ((((Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)).filter (fun p => Nat.Prime (N-p))).card : ℝ) =
      (((Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)).card : ℝ)
      - ((Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)).sum (fun p => (ArithmeticFunction.liouville (N-p) : ℝ))
      - 2 * ((((Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 3)).card : ℝ)
)

noncomputable def recoveredTerm202 : Prop := by
  classical
  exact (
∀ (L : ℝ),
      (∃ x y a b : Fin 17 → ℝ,
        (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*(L-x i) ∧
          |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*(L-y i)) ∧
        (∀ i j, i ≠ j → ∀ X Y : ℝ,
          (|a i*(X-x i)+b i*(Y-y i)| < 1/2 ∧ |(-b i)*(X-x i)+a i*(Y-y i)| < 1/2) →
          ¬ (|a j*(X-x j)+b j*(Y-y j)| < 1/2 ∧ |(-b j)*(X-x j)+a j*(Y-y j)| < 1/2)))
      → (467553/100000 : ℝ) ≤ L
)

noncomputable def recoveredTerm203 : Prop := by
  classical
  exact (
(4661/1000 : ℝ) < 467553/100000
)

noncomputable def recoveredTerm204 : Prop := by
  classical
  exact (
∀ (s₁ s₂ : ℝ), s₁ ≤ s₂ → (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s₁ - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s₁ - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))) → (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s₂ - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s₂ - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm205 : Prop := by
  classical
  exact (
¬(∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm206 : Prop := by
  classical
  exact (
let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, (132 : ℝ) < Real.log x →
        Real.log (Real.log x) + M0 - 1 / (20 * Real.log x ^ 3) - 3 / (16 * Real.log x ^ 4) ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
)

noncomputable def recoveredTerm207 : Prop := by
  classical
  exact (
let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, (10 : ℝ) ^ 15 < x → Real.log x ≤ 132 →
        Real.log (Real.log x) + M0 - (2964e-9 : ℝ) / Real.log x ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
)

noncomputable def recoveredTerm208 : Prop := by
  classical
  exact (
∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree → Even x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 (2 : ℕ) + (1 : ℕ) ≤ x6 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                     have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (4 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)
)

noncomputable def recoveredTerm209 : Prop := by
  classical
  exact (
∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree → Odd x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 (2 : ℕ) + (1 : ℕ) ≤ x6 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                     have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (4 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)
)

noncomputable def recoveredTerm210 : Prop := by
  classical
  exact (
∀ s s' : ℝ, s ≤ s' →
      (0 ≤ s ∧ ∃ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),
        (∀ x6 : Fin (17 : ℕ), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (s - x2 x6) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (s - x3 x6)) ∧
        ∀ x6 x7 : Fin (17 : ℕ), x6 ≠ x7 → ∀ x9 x10 : ℝ,
          |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧
          |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) →
          ¬ (|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧
             |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ))) →
      (0 ≤ s' ∧ ∃ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),
        (∀ x6 : Fin (17 : ℕ), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (s' - x2 x6) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (s' - x3 x6)) ∧
        ∀ x6 x7 : Fin (17 : ℕ), x6 ≠ x7 → ∀ x9 x10 : ℝ,
          |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧
          |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) →
          ¬ (|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧
             |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm211 : Prop := by
  classical
  exact (
¬ (0 ≤ (467553 / 100000 : ℝ) ∧ ∃ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),
        (∀ x6 : Fin (17 : ℕ), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x6) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x3 x6)) ∧
        ∀ x6 x7 : Fin (17 : ℕ), x6 ≠ x7 → ∀ x9 x10 : ℝ,
          |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧
          |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) →
          ¬ (|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧
             |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm212 : Prop := by
  classical
  exact (
(have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (∫ (x10 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4, x2 x4 x10 ^ (2 : ℕ) * x1 (-↑x4 * x10)).re = (∑ y1 ∈ Finset.Icc (1 : ℕ) x4, ArithmeticFunction.vonMangoldt y1 * ArithmeticFunction.vonMangoldt (x4 - y1)) - (∫ (x10 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ x3 x4, x2 x4 x10 ^ (2 : ℕ) * x1 (-↑x4 * x10)).re)
)

noncomputable def recoveredTerm213 : Prop := by
  classical
  exact (
(have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x6 ∈ Finset.range x5 with x6.Coprime x5, have x7 : ℝ := (105 : ℝ) / (↑x5 * ↑x4); (∫ (x8 : ℝ) in -x7..x7, (↑(ArithmeticFunction.moebius x5) / ↑x5.totient * ∑ x9 ∈ Finset.Icc (1 : ℕ) x4, x1 (↑x9 * x8)) ^ (2 : ℕ) * x1 (-↑x4 * (↑x6 / ↑x5 + x8))).re; ∀ (x5 : ℕ), (4000000000000000000 : ℕ) < x5 → (30 : ℕ) ∣ x5 → ↑x5 < Real.exp (Real.exp (19 / 5 : ℝ)) → (∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ x3 x5, x2 x5 x9 ^ (2 : ℕ) * x1 (-↑x5 * x9)).re ≤ x4 x5 + (33 / 20 : ℝ) * ↑x5)
)

noncomputable def recoveredTerm214 : Prop := by
  classical
  exact (
(have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x4 : ℕ → ℝ := fun (x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x6 ∈ Finset.range x5 with x6.Coprime x5, have x7 : ℝ := (105 : ℝ) / (↑x5 * ↑x4); (∫ (x8 : ℝ) in -x7..x7, (↑(ArithmeticFunction.moebius x5) / ↑x5.totient * ∑ x9 ∈ Finset.Icc (1 : ℕ) x4, x1 (↑x9 * x8)) ^ (2 : ℕ) * x1 (-↑x4 * (↑x6 / ↑x5 + x8))).re; ∀ (x5 : ℕ), (4000000000000000000 : ℕ) < x5 → (30 : ℕ) ∣ x5 → ↑x5 < Real.exp (Real.exp (19 / 5 : ℝ)) → x5 ≤ (10 : ℕ) ^ (19 : ℕ) → (10 : ℕ) ^ (18 : ℕ) < x5 → x4 x5 - (3 / 20 : ℝ) * ↑x5 ≤ ∑ y1 ∈ Finset.Icc (1 : ℕ) x5, ArithmeticFunction.vonMangoldt y1 * ArithmeticFunction.vonMangoldt (x5 - y1))
)

noncomputable def recoveredTerm215 : Prop := by
  classical
  exact (
(∃ (x y a b : Fin 17 → ℝ),
  (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      |a i| + |b i| ≤ 2 * x i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
      |a i| + |b i| ≤ 2 * y i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
    ∀ i j, i ≠ j → ∀ X Y : ℝ,
      |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
      |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
        |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) →
      ∃ (x y a b : Fin 17 → ℝ),
      (∀ i, a i ≥ |b i|) ∧
      (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
        (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
          |a i| + |b i| ≤ 2 * x i ∧
          |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
          |a i| + |b i| ≤ 2 * y i ∧
          |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
        ∀ i j, i ≠ j → ∀ X Y : ℝ,
          |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
          |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
          ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
            |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))
)

noncomputable def recoveredTerm216 : Prop := by
  classical
  exact (
¬ ∃ (x y a b : Fin 17 → ℝ),
  (∀ i, a i ≥ |b i|) ∧
  (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      |a i| + |b i| ≤ 2 * x i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
      |a i| + |b i| ≤ 2 * y i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
    ∀ i j, i ≠ j → ∀ X Y : ℝ,
      |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
      |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
        |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))
)

noncomputable def recoveredTerm217 : Prop := by
  classical
  exact (
∀ (X n : ℕ), 1 ≤ X → X < n → 100 * n ≤ 101 * X →
      n ∈ Finset.range (2 * X + 1) ∧ X < n ∧ 50 * n < 51 * X
)

noncomputable def recoveredTerm218 : Prop := by
  classical
  exact (
∃ (c : ℝ), (0 : ℝ) < c ∧ ∀ (B : ℕ), ∃ (X : ℕ), B < X ∧ 100 ≤ X ∧
      c * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ) ≤
        ↑{x4 ∈ Finset.Ioc X (X + X / 100) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card
)

noncomputable def recoveredTerm219 : Prop := by
  classical
  exact (
let ins : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x y a b X Y : ℝ) =>
        |a * (X - x) + b * (Y - y)| < (1 / 2 : ℝ) ∧ |-b * (X - x) + a * (Y - y)| < (1 / 2 : ℝ);
      let fit : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i, a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
            |a i| + |b i| ≤ (2 : ℝ) * x i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
            |a i| + |b i| ≤ (2 : ℝ) * y i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i);
      let dis : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i j, i ≠ j → ∀ X Y : ℝ,
            ins (x i) (y i) (a i) (b i) X Y → ¬ ins (x j) (y j) (a j) (b j) X Y;
      ∀ (x y a b : Fin (17 : ℕ) → ℝ),
        fit x y a b → dis x y a b →
        (∃ i, (109 / 100 : ℝ) < |a i| + |b i|) →
        ∃ (x' y' a' b' : Fin (17 : ℕ) → ℝ),
          fit x' y' a' b' ∧ dis x' y' a' b' ∧
          (∃ i, (109 / 100 : ℝ) < |a' i| + |b' i|) ∧
          ((∑ i, x' i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2) ∧
          ((∑ i, y' i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2)
)

noncomputable def recoveredTerm220 : Prop := by
  classical
  exact (
let ins : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x y a b X Y : ℝ) =>
        |a * (X - x) + b * (Y - y)| < (1 / 2 : ℝ) ∧ |-b * (X - x) + a * (Y - y)| < (1 / 2 : ℝ);
      let fit : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i, a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
            |a i| + |b i| ≤ (2 : ℝ) * x i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
            |a i| + |b i| ≤ (2 : ℝ) * y i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i);
      let dis : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i j, i ≠ j → ∀ X Y : ℝ,
            ins (x i) (y i) (a i) (b i) X Y → ¬ ins (x j) (y j) (a j) (b j) X Y;
      ∀ (x y a b : Fin (17 : ℕ) → ℝ),
        fit x y a b → dis x y a b →
        (∃ i, (109 / 100 : ℝ) < |a i| + |b i|) →
        ((∑ i, x i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2) →
        ((∑ i, y i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2) → False
)

noncomputable def recoveredTerm221 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun u v => u ≤ v ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * u + (38311375 : ℝ) * v; have x2 : ℝ → ℝ → Prop := fun u v => (143 : ℝ) ≤ (100 : ℝ) * u ∧ x1 u v ∧ x1 u ((1169 / 250 : ℝ) - v); have x3 : ℕ → ℕ := fun k => k - 13000 * (k / 13000); have x4 : Fin 17 → ℝ → ℝ → Prop := fun i u v => if (i : ℕ) < 13 then have t : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / 28561000000000000 ^ (i : ℕ); (x3 t : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (x3 (t / 13000) : ℝ) ∧ (x3 (t / 169000000) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (x3 (t / 2197000000000) : ℝ) else if (i : ℕ) = 13 then x2 u v else if (i : ℕ) = 14 then x2 v u else if (i : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a b c d => have m : ℝ := (1 + |a * c + b * d| + |a * d - b * c|) / 2; m ≤ |a * dx + b * dy| ∨ m ≤ |-b * dx + a * dy| ∨ m ≤ |c * dx + d * dy| ∨ m ≤ |-d * dx + c * dy|; have x6 : ℝ → ℝ → Prop := fun w z => w ≤ 2 * z ∧ w ≤ 2 * (4661 / 1000 - z); ∀ (x y a b : Fin 17 → ℝ), (∀ i, have w := a i + |b i|; a i ^ 2 + b i ^ 2 = 1 ∧ |b i| ≤ a i ∧ x6 w (x i) ∧ x6 w (y i) ∧ x4 i (x i + 3 / 400) (y i + 3 / 400) ∧ ((i : ℕ) = 13 → 0 ≤ b i ∧ 4661 / 2000 ≤ y i) ∧ ((i : ℕ) = 15 → b i ≤ 0)) → (∀ i j, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm222 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun u v => u ≤ v ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * u + (38311375 : ℝ) * v; have x2 : ℝ → ℝ → Prop := fun u v => (143 : ℝ) ≤ (100 : ℝ) * u ∧ x1 u v ∧ x1 u ((1169 / 250 : ℝ) - v); have x3 : ℕ → ℕ := fun k => k - 13000 * (k / 13000); have x4 : Fin 17 → ℝ → ℝ → Prop := fun i u v => if (i : ℕ) < 13 then have t : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / 28561000000000000 ^ (i : ℕ); (x3 t : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (x3 (t / 13000) : ℝ) ∧ (x3 (t / 169000000) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (x3 (t / 2197000000000) : ℝ) else if (i : ℕ) = 13 then x2 u v else if (i : ℕ) = 14 then x2 v u else if (i : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a b c d => have m : ℝ := (1 + |a * c + b * d| + |a * d - b * c|) / 2; m ≤ |a * dx + b * dy| ∨ m ≤ |-b * dx + a * dy| ∨ m ≤ |c * dx + d * dy| ∨ m ≤ |-d * dx + c * dy|; have x6 : ℝ → ℝ → Prop := fun w z => w ≤ 2 * z ∧ w ≤ 2 * (4661 / 1000 - z); ∀ (x y a b : Fin 17 → ℝ), (∀ i, have w := a i + |b i|; a i ^ 2 + b i ^ 2 = 1 ∧ |b i| ≤ a i ∧ x6 w (x i) ∧ x6 w (y i) ∧ x4 i (x i + 3 / 400) (y i + 3 / 400) ∧ ((i : ℕ) = 13 → 0 ≤ b i ∧ 4661 / 2000 ≤ y i) ∧ ((i : ℕ) = 15 → 0 ≤ b i)) → (∀ i j, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm223 : Prop := by
  classical
  exact (
∀ (x : ℝ), (2 : ℝ) ≤ x → x ≤ (16384 : ℝ) →
      ∃ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊,
        ∃ p q : ℕ, Nat.Prime p ∧ Odd p ∧ Nat.Prime q ∧ Odd q ∧ p + q = n
)

noncomputable def recoveredTerm224 : Prop := by
  classical
  exact (
∃ c : ℝ, (0 : ℝ) < c ∧ ∀ (x : ℝ), (16384 : ℝ) ≤ x →
      c * x * Real.log x ^ (2 : ℕ) ≤
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even,
          ∑ p ∈ (Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p), Real.log (p : ℝ)
)

noncomputable def recoveredTerm225 : Prop := by
  classical
  exact (
∃ c : ℝ, (0 : ℝ) < c ∧ ∀ (x : ℝ), (16384 : ℝ) ≤ x →
      c * (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊).filter Even,
        ∑ p ∈ (Finset.range n).filter (fun p => Nat.Prime p ∧ Odd p), Real.log (p : ℝ)) ≤
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (123 : ℝ) * Real.log x ^ (2 : ℕ)⌋₊,
          ∑ p ∈ (Finset.range (n + (1 : ℕ))).filter
            (fun p => Nat.Prime p ∧ Odd p ∧ Nat.Prime (n - p) ∧ Odd (n - p)),
            Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ)
)

noncomputable def recoveredTerm226 : Prop := by
  classical
  exact (
∀ x : ℝ, (1427 : ℝ) ≤ x → x ≤ (10 : ℝ) ^ (19 : ℕ) →
      (0.05 : ℝ) * √x < x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ (1.95 : ℝ) * √x
)

noncomputable def recoveredTerm227 : Prop := by
  classical
  exact (
(∀ x : ℝ, Real.exp 40 ≤ x → x ≤ Real.exp 45 →
        |Chebyshev.psi x - x| < (1.93378e-8 : ℝ) * x) ∧
      (∀ x : ℝ, Real.exp 45 ≤ x → x ≤ Real.exp 50 →
        |Chebyshev.psi x - x| < (1.09073e-8 : ℝ) * x) ∧
      (∀ x : ℝ, Real.exp 50 ≤ x → x ≤ Real.exp 100 →
        |Chebyshev.psi x - x| < (1.11990e-9 : ℝ) * x) ∧
      (∀ x : ℝ, Real.exp 100 ≤ x → x ≤ Real.exp 200 →
        |Chebyshev.psi x - x| < (2.45299e-12 : ℝ) * x)
)

noncomputable def recoveredTerm228 : Prop := by
  classical
  exact (
(have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → ∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ))))
)

noncomputable def recoveredTerm229 : Prop := by
  classical
  exact (
let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → ℕ → ℕ → ℕ → Prop := fun (x2 x3 x4 x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x6 + (x3 + x4) / x2 ≤ x5 ∧ x1 (x2 * x6 + x3) ∧ x1 (x2 * (x5 - x6 - (x3 + x4) / x2) + x4)}.Nonempty; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => if x3 % (6 : ℕ) = (1 : ℕ) then ((10 : ℕ) - x4 % (6 : ℕ)) % (6 : ℕ) else (x4 % (6 : ℕ) + (2 : ℕ)) % (6 : ℕ); ∀ (x4 : ℕ), Even x4 →   ∃ (x5 : ℝ),     (0 : ℝ) < x5 ∧       x5 < (1 : ℝ) ∧         ∃ (x6 : ℕ),           ∀ x7 ≥ x6,             ∀ (x9 x10 x11 : ℕ),               (1 : ℕ) ≤ x9 →                 x9.Coprime (6 : ℕ) →                   (↑x9 : ℝ) ≤ Real.log (↑x7 : ℝ) ^ x4 →                     x10 < x9 →                       x11 < x9 →                         (x10 * (x10 + (2 : ℕ)) * x11 * (x11 + (2 : ℕ))).Coprime x9 →                           have x18 : ℕ := (x10 + x11) % x9;                           (↑{x19 ∈ Finset.Ico ((x7 - x18) ⌈/⌉ x9) (((2 : ℕ) * x7 + (1 : ℕ) - x18) ⌈/⌉ x9) | x19 % (6 : ℕ) = x3 x9 x18 ∧ ¬x2 x9 x10 x11 x19}.card : ℝ) ≤ ((↑x7 : ℝ) / (↑x9 : ℝ)) ^ ((1 : ℝ) - x5)
)

noncomputable def recoveredTerm230 : Prop := by
  classical
  exact (
let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → ℕ → ℕ → ℕ → Prop := fun (x2 x3 x4 x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x6 + (x3 + x4) / x2 ≤ x5 ∧ x1 (x2 * x6 + x3) ∧ x1 (x2 * (x5 - x6 - (x3 + x4) / x2) + x4)}.Nonempty; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => if x3 % (6 : ℕ) = (1 : ℕ) then ((10 : ℕ) - x4 % (6 : ℕ)) % (6 : ℕ) else (x4 % (6 : ℕ) + (2 : ℕ)) % (6 : ℕ); ∀ (x4 : ℕ), Odd x4 →   ∃ (x5 : ℝ),     (0 : ℝ) < x5 ∧       x5 < (1 : ℝ) ∧         ∃ (x6 : ℕ),           ∀ x7 ≥ x6,             ∀ (x9 x10 x11 : ℕ),               (1 : ℕ) ≤ x9 →                 x9.Coprime (6 : ℕ) →                   (↑x9 : ℝ) ≤ Real.log (↑x7 : ℝ) ^ x4 →                     x10 < x9 →                       x11 < x9 →                         (x10 * (x10 + (2 : ℕ)) * x11 * (x11 + (2 : ℕ))).Coprime x9 →                           have x18 : ℕ := (x10 + x11) % x9;                           (↑{x19 ∈ Finset.Ico ((x7 - x18) ⌈/⌉ x9) (((2 : ℕ) * x7 + (1 : ℕ) - x18) ⌈/⌉ x9) | x19 % (6 : ℕ) = x3 x9 x18 ∧ ¬x2 x9 x10 x11 x19}.card : ℝ) ≤ ((↑x7 : ℝ) / (↑x9 : ℝ)) ^ ((1 : ℝ) - x5)
)

noncomputable def recoveredTerm231 : Prop := by
  classical
  exact (
∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 →
      ⌊(1 / 2 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤
        {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (61 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ |
          (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
            Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card
)

noncomputable def recoveredTerm232 : Prop := by
  classical
  exact (
∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 →
      (1 : ℕ) + ⌊(1 / 2 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤
        {x4 ∈ Finset.Ioc ⌊↑x2 + (61 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊
            ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ |
          (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
            Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card
)

noncomputable def recoveredTerm233 : Prop := by
  classical
  exact (
∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 → 0 ≤ Real.log ↑x2 ^ (2 : ℕ)
)

noncomputable def recoveredTerm234 : Prop := by
  classical
  exact (
∀ x1 : ℝ, x1 ≤ (4661 / 1000 : ℝ) → (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1
)

noncomputable def recoveredTerm235 : Prop := by
  classical
  exact (
∀ x1 : ℝ, (4661 / 1000 : ℝ) < x1 → x1 ≤ (5 : ℝ) → (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1
)

noncomputable def recoveredTerm236 : Prop := by
  classical
  exact (
∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → (10 : ℕ) ^ (12 : ℕ) < ⌈x2⌉₊ ∧ ⌈x2⌉₊ ≤ (10 : ℕ) ^ (15 : ℕ) ∧ Real.log (Real.log x2) - 2964e-9 / Real.log x2 ≤ Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) - 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ)
)

noncomputable def recoveredTerm237 : Prop := by
  classical
  exact (
(have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x3 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (15 : ℕ) → Real.log (Real.log (↑x3 : ℝ)) + x1 - 2964e-9 / Real.log (↑x3 : ℝ) ≤ ∑ x5 ∈ Finset.range x3 with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ))
)

noncomputable def recoveredTerm238 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun a b => a ≤ b ∧ (74475237 : ℝ) ≤ -1448175 * a + 38311375 * b; have x2 : ℝ → ℝ → Prop := fun a b => 143 ≤ 100 * a ∧ x1 a b ∧ x1 a (1169 / 250 - b); have m : ℕ := 13000; have x4 : Fin 17 → ℝ → ℝ → Prop := fun k u v => if (k : ℕ) < 13 then have w : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / (m ^ 4) ^ (k : ℕ); ((w % m : ℕ) : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (((w / m) % m : ℕ) : ℝ) ∧ (((w / m ^ 2) % m : ℕ) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (((w / m ^ 3) % m : ℕ) : ℝ) else if (k : ℕ) = 13 then x2 u v else if (k : ℕ) = 14 then x2 v u else if (k : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a1 b1 a2 b2 => have g : ℝ := (1 + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2; g ≤ |a1 * dx + b1 * dy| ∨ g ≤ |-b1 * dx + a1 * dy| ∨ g ≤ |a2 * dx + b2 * dy| ∨ g ≤ |-b2 * dx + a2 * dy|; ∀ (x y a b : Fin 17 → ℝ), (∀ k : Fin 17, a k ^ 2 + b k ^ 2 = 1 ∧ |b k| ≤ a k ∧ a k + |b k| ≤ 2 * x k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - x k) ∧ a k + |b k| ≤ 2 * y k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - y k) ∧ x4 k (x k + 3 / 400) (y k + 3 / 400)) → 0 ≤ b 13 ∧ 4661 / 2000 ≤ y 13 ∧ x 13 ≤ 47 / 25 ∧ 0 ≤ b 15 ∧ y 15 ≤ 139 / 50 → (∀ i j : Fin 17, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm239 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun a b => a ≤ b ∧ (74475237 : ℝ) ≤ -1448175 * a + 38311375 * b; have x2 : ℝ → ℝ → Prop := fun a b => 143 ≤ 100 * a ∧ x1 a b ∧ x1 a (1169 / 250 - b); have m : ℕ := 13000; have x4 : Fin 17 → ℝ → ℝ → Prop := fun k u v => if (k : ℕ) < 13 then have w : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / (m ^ 4) ^ (k : ℕ); ((w % m : ℕ) : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (((w / m) % m : ℕ) : ℝ) ∧ (((w / m ^ 2) % m : ℕ) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (((w / m ^ 3) % m : ℕ) : ℝ) else if (k : ℕ) = 13 then x2 u v else if (k : ℕ) = 14 then x2 v u else if (k : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a1 b1 a2 b2 => have g : ℝ := (1 + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2; g ≤ |a1 * dx + b1 * dy| ∨ g ≤ |-b1 * dx + a1 * dy| ∨ g ≤ |a2 * dx + b2 * dy| ∨ g ≤ |-b2 * dx + a2 * dy|; ∀ (x y a b : Fin 17 → ℝ), (∀ k : Fin 17, a k ^ 2 + b k ^ 2 = 1 ∧ |b k| ≤ a k ∧ a k + |b k| ≤ 2 * x k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - x k) ∧ a k + |b k| ≤ 2 * y k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - y k) ∧ x4 k (x k + 3 / 400) (y k + 3 / 400)) → 0 ≤ b 13 ∧ 4661 / 2000 ≤ y 13 ∧ x 13 ≤ 47 / 25 ∧ 0 ≤ b 15 ∧ 139 / 50 ≤ y 15 → (∀ i j : Fin 17, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm240 : Prop := by
  classical
  exact (
have x1 : ℝ → ℝ → Prop := fun a b => a ≤ b ∧ (74475237 : ℝ) ≤ -1448175 * a + 38311375 * b; have x2 : ℝ → ℝ → Prop := fun a b => 143 ≤ 100 * a ∧ x1 a b ∧ x1 a (1169 / 250 - b); have m : ℕ := 13000; have x4 : Fin 17 → ℝ → ℝ → Prop := fun k u v => if (k : ℕ) < 13 then have w : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / (m ^ 4) ^ (k : ℕ); ((w % m : ℕ) : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (((w / m) % m : ℕ) : ℝ) ∧ (((w / m ^ 2) % m : ℕ) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (((w / m ^ 3) % m : ℕ) : ℝ) else if (k : ℕ) = 13 then x2 u v else if (k : ℕ) = 14 then x2 v u else if (k : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a1 b1 a2 b2 => have g : ℝ := (1 + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2; g ≤ |a1 * dx + b1 * dy| ∨ g ≤ |-b1 * dx + a1 * dy| ∨ g ≤ |a2 * dx + b2 * dy| ∨ g ≤ |-b2 * dx + a2 * dy|; ∀ (x y a b : Fin 17 → ℝ), (∀ k : Fin 17, a k ^ 2 + b k ^ 2 = 1 ∧ |b k| ≤ a k ∧ a k + |b k| ≤ 2 * x k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - x k) ∧ a k + |b k| ≤ 2 * y k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - y k) ∧ x4 k (x k + 3 / 400) (y k + 3 / 400)) → 0 ≤ b 13 ∧ 4661 / 2000 ≤ y 13 ∧ 47 / 25 ≤ x 13 ∧ 0 ≤ b 15 ∧ 139 / 50 ≤ y 15 → (∀ i j : Fin 17, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False
)

noncomputable def recoveredTerm241 : Prop := by
  classical
  exact (
∀ x : ℝ, 2657 ≤ x → x ≤ 4 * (10 : ℝ) ^ 18 →
      |(((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) -
        ((∫ t in (2 : ℝ)..x, 1 / Real.log t) +
          (Real.eulerMascheroniConstant + Real.log (Real.log 2) +
            ∑' k : ℕ, (Real.log 2) ^ (k + 1) /
              (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))))| ≤
        Real.sqrt x * Real.log x / (8 * Real.pi)
)

noncomputable def recoveredTerm242 : Prop := by
  classical
  exact (
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ x : ℝ, 4 * (10 : ℝ) ^ 18 ≤ x →
      |(((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) -
        ((∫ t in (2 : ℝ)..x, 1 / Real.log t) +
          (Real.eulerMascheroniConstant + Real.log (Real.log 2) +
            ∑' k : ℕ, (Real.log 2) ^ (k + 1) /
              (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))))| ≤
        Real.sqrt x * Real.log x / (8 * Real.pi)
)

noncomputable def recoveredTerm243 : Prop := by
  classical
  exact (
let normal := fun (a b c d p q : ℝ) =>
        (p, q) = (a, b) ∨ (p, q) = (-a, -b) ∨ (p, q) = (-b, a) ∨ (p, q) = (b, -a) ∨
      (p, q) = (c, d) ∨ (p, q) = (-c, -d) ∨ (p, q) = (-d, c) ∨ (p, q) = (d, -c)
      let width := fun (a b p q : ℝ) => |a*p + b*q| + |(-b)*p + a*q|
      ∀ a b c d u v : ℝ, a^2 + b^2 = 1 → c^2 + d^2 = 1 →
        (∀ X Y : ℝ, |a*X + b*Y| < 1/2 ∧ |(-b)*X + a*Y| < 1/2 →
          ¬ (|c*(X-u) + d*(Y-v)| < 1/2 ∧ |(-d)*(X-u) + c*(Y-v)| < 1/2)) →
        ∃ p q : ℝ, normal a b c d p q ∧
          width a b p q + width c d p q ≤ 2*(p*u + q*v)
)

noncomputable def recoveredTerm244 : Prop := by
  classical
  exact (
let normal := fun (a b c d p q : ℝ) =>
        (p, q) = (a, b) ∨ (p, q) = (-a, -b) ∨ (p, q) = (-b, a) ∨ (p, q) = (b, -a) ∨
      (p, q) = (c, d) ∨ (p, q) = (-c, -d) ∨ (p, q) = (-d, c) ∨ (p, q) = (d, -c)
      let width := fun (a b p q : ℝ) => |a*p + b*q| + |(-b)*p + a*q|
      ∀ (a b : Fin 17 → ℝ) (p q : Fin 17 → Fin 17 → ℝ),
        (∀ i, a i ^ 2 + b i ^ 2 = 1) →
        (∀ i j, i ≠ j → normal (a i) (b i) (a j) (b j) (p i j) (q i j)) →
        (∀ i, p i i = 0 ∧ q i i = 0) →
        ∃ (l r d u : Fin 17 → ℝ) (e : Fin 17 → Fin 17 → ℝ),
          (∀ i, 0 ≤ l i ∧ 0 ≤ r i ∧ 0 ≤ d i ∧ 0 ≤ u i) ∧
          (∀ i j, 0 ≤ e i j) ∧
          (∀ i, l i - r i = (∑ j, e i j * p i j) - ∑ j, e j i * p j i) ∧
          (∀ i, d i - u i = (∑ j, e i j * q i j) - ∑ j, e j i * q j i) ∧
          (∑ i, (r i + u i)) = 1 ∧
          2*(467553/100000 : ℝ) ≤
            (∑ i, (l i + r i + d i + u i) * (|a i| + |b i|)) +
            ∑ i, ∑ j, e i j * (width (a i) (b i) (p i j) (q i j) +
                                width (a j) (b j) (p i j) (q i j))
)

noncomputable def recoveredTerm245 : Prop := by
  classical
  exact (
have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; have x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → -((x16 / 2) * (↑x19 : ℝ)) ≤ x14 x19 (x15 x19); x15 fun (x16 : ℕ) => (x12 x16 \ x13 x16) ∩ x10 x16
)

noncomputable def recoveredTerm246 : Prop := by
  classical
  exact (
have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; have x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → -((x16 / 2) * (↑x19 : ℝ)) ≤ x14 x19 (x15 x19); x15 fun (x16 : ℕ) => (x12 x16 \ x13 x16) \ x10 x16
)

noncomputable def recoveredTerm247 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), x1 ≤ (5 : ℝ) → (∃ (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (x1 - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (x1 - x3 x6)) ∧ ∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ∀ (x9 x10 : ℝ), |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧ |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) → ¬(|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧ |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1
)

noncomputable def recoveredTerm248 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (5 : ℝ) < x1 → (∃ (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (x1 - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (x1 - x3 x6)) ∧ ∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ∀ (x9 x10 : ℝ), |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧ |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) → ¬(|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧ |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1
)

noncomputable def recoveredTerm249 : Prop := by
  classical
  exact (
(have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log (Real.log x2) + x1 - ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ))) ≤ ∑ x5 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ))
)

noncomputable def recoveredTerm250 : Prop := by
  classical
  exact (
∀ x : ℝ, Real.exp 100 ≤ x → x ≤ Real.exp 200 →
      |Chebyshev.psi x - x| < (2.45299e-12 : ℝ) * x
)

noncomputable def recoveredTerm251 : Prop := by
  classical
  exact (
∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (1000000 : ℕ) < x4 + x5 → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → (2 : ℝ) * Real.log (↑x4 + ↑x5) ≤ (2 : ℝ) * Real.log x2 + x1 * Real.log (((x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ (2 : ℕ) : ℕ) : ℝ)
)

noncomputable def recoveredTerm252 : Prop := by
  classical
  exact (
∀ (e : ℝ) (r : ℕ), (1 : ℕ) ≤ r → ((2 : ℝ) * e) * Real.log (r : ℝ) = e * Real.log ((r ^ (2 : ℕ) : ℕ) : ℝ)
)

noncomputable def recoveredTerm253 : Prop := by
  classical
  exact (
(∃ (δ : ℝ), (0 : ℝ) < δ ∧ δ < (1 : ℝ) ∧ ∃ (N₀ : ℕ), ∀ (X : ℕ), N₀ ≤ X →
      (↑{m ∈ Finset.Icc (4 : ℕ) (X / (2 : ℕ)) | m % (6 : ℕ) = (4 : ℕ) ∧ ¬(∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m)}.card : ℝ)
        ≤ (1 / 4 : ℝ) * (↑X : ℝ) ^ ((1 : ℝ) - δ))
)

noncomputable def recoveredTerm254 : Prop := by
  classical
  exact (
(∃ (δ : ℝ), (0 : ℝ) < δ ∧ δ < (1 : ℝ) ∧ ∃ (N₀ : ℕ), ∀ (X : ℕ), N₀ ≤ X →
      (↑{m ∈ Finset.Icc (4 : ℕ) (X / (2 : ℕ)) | m % (6 : ℕ) = (4 : ℕ) ∧ (∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m) ∧ ¬(∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (m - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m)}.card : ℝ)
        ≤ (1 / 4 : ℝ) * (↑X : ℝ) ^ ((1 : ℝ) - δ))
)

noncomputable def recoveredTerm255 : Prop := by
  classical
  exact (
∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X → (((Finset.Icc (X + H/2 + 1) (X + 5*H/8)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card:ℝ) ≤ (1/8)*(H:ℝ)^(1-δ)
)

noncomputable def recoveredTerm256 : Prop := by
  classical
  exact (
∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X → (((Finset.Icc (X + 5*H/8 + 1) (X + 3*H/4)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card:ℝ) ≤ (1/8)*(H:ℝ)^(1-δ)
)

noncomputable def recoveredTerm257 : Prop := by
  classical
  exact (
(have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => x3 - (13000 : ℕ) * (x3 / (13000 : ℕ)); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (28561000000000000 : ℕ) ^ (↑x4 : ℕ);     (↑(x3 x7) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x3 (x7 / (13000 : ℕ))) : ℝ) ∧ (↑(x3 (x7 / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x3 (x7 / (2197000000000 : ℕ))) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),   (∀ (x10 : Fin (17 : ℕ)),       have x11 : ℝ := x8 x10 + |x9 x10|;       x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x8 x10 ∧ |x9 x10| ≤ x8 x10 ∧ x11 ≤ (2 : ℝ) * x6 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x11 ≤ (2 : ℝ) * x7 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10)) →     (∀ (x11 x12 : Fin (17 : ℕ)), x11 ≠ x12 → x5 (x6 x12 - x6 x11) (x7 x12 - x7 x11) (x8 x11) (x9 x11) (x8 x12) (x9 x12)) → (∀ (x12 : Fin (17 : ℕ)), x4 x12 (x6 x12 + (3 / 400 : ℝ)) (x7 x12 + (3 / 400 : ℝ))) → (∀ (x13 : Fin (17 : ℕ)), x9 x13 = (0 : ℝ)) → False)
)

noncomputable def recoveredTerm258 : Prop := by
  classical
  exact (
(have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => x3 - (13000 : ℕ) * (x3 / (13000 : ℕ)); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (28561000000000000 : ℕ) ^ (↑x4 : ℕ);     (↑(x3 x7) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x3 (x7 / (13000 : ℕ))) : ℝ) ∧ (↑(x3 (x7 / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x3 (x7 / (2197000000000 : ℕ))) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),   (∀ (x10 : Fin (17 : ℕ)),       have x11 : ℝ := x8 x10 + |x9 x10|;       x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x8 x10 ∧ |x9 x10| ≤ x8 x10 ∧ x11 ≤ (2 : ℝ) * x6 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x11 ≤ (2 : ℝ) * x7 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10)) →     (∀ (x11 x12 : Fin (17 : ℕ)), x11 ≠ x12 → x5 (x6 x12 - x6 x11) (x7 x12 - x7 x11) (x8 x11) (x9 x11) (x8 x12) (x9 x12)) → (∀ (x12 : Fin (17 : ℕ)), x4 x12 (x6 x12 + (3 / 400 : ℝ)) (x7 x12 + (3 / 400 : ℝ))) → (∃ (x13 : Fin (17 : ℕ)), x9 x13 ≠ (0 : ℝ)) → False)
)

noncomputable def recoveredTerm259 : Prop := by
  classical
  exact (
let V := Fin 17
      let D := ℝ × ℝ
      let E := {ij : V × V // ij.1 < ij.2}
      let dot (u v : D) := u.1 * v.1 + u.2 * v.2
      let div (w v : E → ℝ) (i : V) :=
        (∑ e : E, if e.val.1 = i then w e * v e else 0) -
          ∑ e : E, if e.val.2 = i then w e * v e else 0
      let realizable (v : E → D) := ∃ c : V → D, ∀ e : E, 0 < dot (v e) (c e.val.2 - c e.val.1)
      ∀ v : E → D, ¬realizable v → ∃ w : E → ℝ, 0 ≤ w ∧ (∑ e, w e) = 1 ∧
        ∀ i, div w (fun e => (v e).1) i = 0 ∧ div w (fun e => (v e).2) i = 0
)

noncomputable def recoveredTerm260 : Prop := by
  classical
  exact (
let V := Fin 17
      let D := ℝ × ℝ
      let E := {ij : V × V // ij.1 < ij.2}
      let dot (u v : D) := u.1 * v.1 + u.2 * v.2
      let legal (u n : D) := n = u ∨ n = -u ∨ n = (-u.2,u.1) ∨ n = (u.2,-u.1)
      let h (u n : D) := |dot u n| + |dot (-u.2,u.1) n|
      let div (w v : E → ℝ) (i : V) :=
        (∑ e : E, if e.val.1 = i then w e * v e else 0) -
          ∑ e : E, if e.val.2 = i then w e * v e else 0
      let realizable (v : E → D) := ∃ c : V → D, ∀ e : E, 0 < dot (v e) (c e.val.2 - c e.val.1)
      ∀ (u : V → D) (v : E → D),
        (∀ i, (u i).1 ^ 2 + (u i).2 ^ 2 = 1) → (∀ e : E, legal (u e.val.1) (v e) ∨ legal (u e.val.2) (v e)) → realizable v →
        ∃ l r : V → D, ∃ w : E → ℝ,
          0 ≤ l ∧ 0 ≤ r ∧ 0 ≤ w ∧
          (∀ i, l i - r i = (div w (fun e => (v e).1) i, div w (fun e => (v e).2) i)) ∧
          (∑ i, ((r i).1 + (r i).2)) = 1 ∧
          2 * (467553 / 100000 : ℝ) ≤ (∑ i, ((l i).1 + (r i).1 + (l i).2 + (r i).2) * (|(u i).1| + |(u i).2|)) +
            ∑ e : E, w e * (h (u e.val.1) (v e) + h (u e.val.2) (v e))
)

noncomputable def recoveredTerm261 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)
)

noncomputable def recoveredTerm262 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)
)

noncomputable def recoveredTerm263 : Prop := by
  classical
  exact (
have B : ℝ := Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ));
      ∀ x : ℝ, (88 : ℝ) < Real.log x →
        ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log x) + B + 1 / (20 * Real.log x ^ 3) + 3 / (16 * Real.log x ^ 4)
)

noncomputable def recoveredTerm264 : Prop := by
  classical
  exact (
have B : ℝ := Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ));
      ∀ x : ℝ, (10 : ℝ) ^ (19 : ℕ) < x → Real.log x ≤ 88 →
        ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log x) + B + 6836e-9 / Real.log x
)

noncomputable def recoveredTerm265 : Prop := by
  classical
  exact (
∀ (P n : ℕ),
      (27 / 2 : ℝ) * (∏ ℓ ∈ Finset.Ico (5 : ℕ) P with Nat.Prime ℓ,
        ((1 : ℝ) - (↑[(0 : ℕ), ℓ - (2 : ℕ), n % ℓ, (n + (2 : ℕ)) % ℓ].toFinset.card : ℝ) / (↑ℓ : ℝ)) /
          ((1 : ℝ) - (1 : ℝ) / (↑ℓ : ℝ)) ^ (4 : ℕ)) ≤
        (27 / 2 : ℝ) * ((↑P : ℝ) + (1 : ℝ)) ^ (2 : ℕ)
)

noncomputable def recoveredTerm266 : Prop := by
  classical
  exact (
∀ (X : ℕ), (1 : ℕ) ≤ X →
      have band : Finset ℕ := {p ∈ Finset.Icc (1 : ℕ) X | (2 : ℕ) * X ≤ p ^ (2 : ℕ) ∧ p ^ (3 : ℕ) ≤ X ^ (2 : ℕ)}
      have scale : ℝ := ((1 : ℝ) + (↑band.card : ℝ)) / ((↑X : ℝ) + (1 : ℝ)) ^ (1 / 32 : ℝ)
      (0 : ℝ) < scale ∧ scale ≤ (2 : ℝ) * (↑X : ℝ) ^ (61 / 96 : ℝ)
)

noncomputable def recoveredTerm267 : Prop := by
  classical
  exact (
let ch : ℕ → Prop := fun (p : ℕ) => Nat.Prime p ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)
      have band : ℕ → Finset ℕ := fun (X : ℕ) => {p ∈ Finset.Icc (1 : ℕ) X | (2 : ℕ) * X ≤ p ^ (2 : ℕ) ∧ p ^ (3 : ℕ) ≤ X ^ (2 : ℕ)}
      have count : ℕ → ℕ → ℕ := fun (X n : ℕ) => {p ∈ band X | p ≤ n ∧ ch p ∧ ch (n - p)}.card
      have targets : ℕ → Finset ℕ := fun (X : ℕ) => {n ∈ Finset.Icc X ((2 : ℕ) * X) | n % (6 : ℕ) = (4 : ℕ)}
      ∃ (δ C : ℝ), (0 : ℝ) < δ ∧ δ < (1 : ℝ) ∧ (0 : ℝ) < C ∧ ∃ (T : ℕ), ∀ (X : ℕ), T ≤ X →
        (↑{n ∈ targets X | (↑(count X n) : ℝ) < (↑X : ℝ) ^ (31 / 48 : ℝ)}.card : ℝ) ≤
          C * (↑X : ℝ) ^ ((1 : ℝ) - δ)
)

noncomputable def recoveredTerm268 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), Nat.Prime x1 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) ∧ (2 : ℝ) * (↑x1 : ℝ) ≤ (↑x3.card : ℝ)
)

noncomputable def recoveredTerm269 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), Nat.Prime x1 → ∀ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) → (2 : ℝ) * (↑x1 : ℝ) ≤ (↑x3.card : ℝ) → (2 : ℝ) * (↑x1 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)
)

noncomputable def recoveredTerm270 : Prop := by
  classical
  exact (
∀ (s₁ s₂ : ℝ), s₁ ≤ s₂ →
      (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ),
        (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧
          |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s₁ - x3 x7) ∧
          |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧
          |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s₁ - x4 x7)) ∧
        ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ),
          |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧
          |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) →
          ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧
            |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) →
      (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ),
        (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧
          |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s₂ - x3 x7) ∧
          |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧
          |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s₂ - x4 x7)) ∧
        ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ),
          |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧
          |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) →
          ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧
            |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm271 : Prop := by
  classical
  exact (
∀ (s : ℝ),
      (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ),
        (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧
          |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x3 x7) ∧
          |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧
          |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x4 x7)) ∧
        ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ),
          |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧
          |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) →
          ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧
            |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) →
      (∃ (y3 : Fin (17 : ℕ) → ℝ) (y4 : Fin (17 : ℕ) → ℝ) (y5 : Fin (17 : ℕ) → ℝ) (y6 : Fin (17 : ℕ) → ℝ),
        (∀ (y7 : Fin (17 : ℕ)), y5 y7 ^ (2 : ℕ) + y6 y7 ^ (2 : ℕ) = (1 : ℝ) ∧
          y5 y7 ≥ |y6 y7| ∧
          |y5 y7| + |y6 y7| ≤ (2 : ℝ) * y3 y7 ∧
          |y5 y7| + |y6 y7| ≤ (2 : ℝ) * (s - y3 y7) ∧
          |y5 y7| + |y6 y7| ≤ (2 : ℝ) * y4 y7 ∧
          |y5 y7| + |y6 y7| ≤ (2 : ℝ) * (s - y4 y7)) ∧
        ∀ (y7 y8 : Fin (17 : ℕ)), y7 ≠ y8 → ∀ (y10 y11 : ℝ),
          |y5 y7 * (y10 - y3 y7) + y6 y7 * (y11 - y4 y7)| < (1 / 2 : ℝ) ∧
          |-y6 y7 * (y10 - y3 y7) + y5 y7 * (y11 - y4 y7)| < (1 / 2 : ℝ) →
          ¬(|y5 y8 * (y10 - y3 y8) + y6 y8 * (y11 - y4 y8)| < (1 / 2 : ℝ) ∧
            |-y6 y8 * (y10 - y3 y8) + y5 y8 * (y11 - y4 y8)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm272 : Prop := by
  classical
  exact (
¬ (∃ (z3 : Fin (17 : ℕ) → ℝ) (z4 : Fin (17 : ℕ) → ℝ) (z5 : Fin (17 : ℕ) → ℝ) (z6 : Fin (17 : ℕ) → ℝ),
        (∀ (z7 : Fin (17 : ℕ)), z5 z7 ^ (2 : ℕ) + z6 z7 ^ (2 : ℕ) = (1 : ℝ) ∧
          z5 z7 ≥ |z6 z7| ∧
          |z5 z7| + |z6 z7| ≤ (2 : ℝ) * z3 z7 ∧
          |z5 z7| + |z6 z7| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - z3 z7) ∧
          |z5 z7| + |z6 z7| ≤ (2 : ℝ) * z4 z7 ∧
          |z5 z7| + |z6 z7| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - z4 z7)) ∧
        ∀ (z7 z8 : Fin (17 : ℕ)), z7 ≠ z8 → ∀ (z10 z11 : ℝ),
          |z5 z7 * (z10 - z3 z7) + z6 z7 * (z11 - z4 z7)| < (1 / 2 : ℝ) ∧
          |-z6 z7 * (z10 - z3 z7) + z5 z7 * (z11 - z4 z7)| < (1 / 2 : ℝ) →
          ¬(|z5 z8 * (z10 - z3 z8) + z6 z8 * (z11 - z4 z8)| < (1 / 2 : ℝ) ∧
            |-z6 z8 * (z10 - z3 z8) + z5 z8 * (z11 - z4 z8)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm273 : Prop := by
  classical
  exact (
(have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) → (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 → ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) → (∃ (x8 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x8| + |x5 x8|) → (∀ (x9 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x9| + |x5 x9| → (1 : ℝ) < x2 x9 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x2 x9 ∧ (1 : ℝ) < x3 x9 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x3 x9) → (∃ (x9 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x9| + |x5 x9| ∧ x2 x9 ≤ (4661 / 2000 : ℝ)) → False)
)

noncomputable def recoveredTerm274 : Prop := by
  classical
  exact (
(have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) → (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 → ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) → (∃ (x8 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x8| + |x5 x8|) → (∀ (x9 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x9| + |x5 x9| → (1 : ℝ) < x2 x9 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x2 x9 ∧ (1 : ℝ) < x3 x9 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x3 x9) → ∃ (y2 y3 y4 y5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), y4 x6 ^ (2 : ℕ) + y5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |y4 x6| + |y5 x6| ≤ (2 : ℝ) * y2 x6 ∧ |y4 x6| + |y5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y2 x6) ∧ |y4 x6| + |y5 x6| ≤ (2 : ℝ) * y3 x6 ∧ |y4 x6| + |y5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y3 x6)) ∧ (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (y2 x7) (y3 x7) (y4 x7) (y5 x7) x10 x11 → ¬x1 (y2 x8) (y3 x8) (y4 x8) (y5 x8) x10 x11) ∧ (∃ (x8 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |y4 x8| + |y5 x8|) ∧ (∀ (x9 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |y4 x9| + |y5 x9| → (1 : ℝ) < y2 x9 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - y2 x9 ∧ (1 : ℝ) < y3 x9 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - y3 x9) ∧ (∃ (x9 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |y4 x9| + |y5 x9| ∧ y2 x9 ≤ (4661 / 2000 : ℝ)))
)

noncomputable def recoveredTerm275 : Prop := by
  classical
  exact (
let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (q a M : ℕ) (t : ℝ) =>
        ∑ k ∈ Finset.range (M + 1),
          ((if Nat.Prime (q * k + a) then Real.log ((q * k + a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
            E ((k : ℝ) * t)
      let maj := fun (Q M : ℕ) =>
        {t : ℝ | ∃ d c : ℕ, 1 ≤ d ∧ d ≤ Q ∧ c ≤ d ∧ Nat.Coprime c d ∧
          |t - (c : ℝ) / (d : ℝ)| ≤ (Q : ℝ) / (M : ℝ)}
      ∀ B : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ A : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
        ∀ N R : ℕ, N₀ ≤ N → 3 ≤ R → (R : ℝ) * (Real.log (N : ℝ)) ^ A ≤ Real.sqrt (N : ℝ) →
        ∃ T : Finset ℕ, T ⊆ Finset.Icc 3 R ∧ (T.card : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (R : ℝ) ∧
        ∀ q ∈ Finset.Icc 3 R, q ∉ T →
          ∀ a b : ℕ, a < q → b < q → Nat.Coprime a q → Nat.Coprime b q →
            let M := N / q
            let Q := (Nat.log 2 (N + 2)) ^ C
            ∃ U : Finset ℕ, U ⊆ Finset.range (M + 1) ∧ (U.card : ℝ) ≤ δ * (M : ℝ) ∧
              ∀ m ∈ Finset.range (M + 1), m ∉ U → Even (q * m + a + b) → δ * (M : ℝ) ≤ (m : ℝ) →
                (1 / 4 : ℝ) * (m : ℝ) ≤
                  (intervalIntegral (fun t => (maj Q M).indicator
                    (fun u => S q a M u * S q b M u * E (-(m : ℝ) * u)) t)
                    (0 : ℝ) 1 MeasureTheory.volume).re
)

noncomputable def recoveredTerm276 : Prop := by
  classical
  exact (
let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (q a M : ℕ) (t : ℝ) =>
        ∑ k ∈ Finset.range (M + 1),
          ((if Nat.Prime (q * k + a) then Real.log ((q * k + a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
            E ((k : ℝ) * t)
      let maj := fun (Q M : ℕ) =>
        {t : ℝ | ∃ d c : ℕ, 1 ≤ d ∧ d ≤ Q ∧ c ≤ d ∧ Nat.Coprime c d ∧
          |t - (c : ℝ) / (d : ℝ)| ≤ (Q : ℝ) / (M : ℝ)}
      ∀ B : ℕ, ∃ C A : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
        ∀ N R : ℕ, N₀ ≤ N → 3 ≤ R → (R : ℝ) * (Real.log (N : ℝ)) ^ A ≤ Real.sqrt (N : ℝ) →
        ∃ T : Finset ℕ, T ⊆ Finset.Icc 3 R ∧ (T.card : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (R : ℝ) ∧
        ∀ q ∈ Finset.Icc 3 R, q ∉ T → ∀ a : ℕ, a < q → Nat.Coprime a q →
          let M := N / q
          let Q := (Nat.log 2 (N + 2)) ^ C
          intervalIntegral (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q a M u‖ ^ 4) t)
            (0 : ℝ) 1 MeasureTheory.volume ≤ δ * (M : ℝ) ^ 3
)

noncomputable def recoveredTerm277 : Prop := by
  classical
  exact (
∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (19 : ℕ) → (10 : ℕ) ^ (15 : ℕ) < ⌈x2⌉₊ ∧ ⌈x2⌉₊ ≤ (10 : ℕ) ^ (19 : ℕ) ∧ Real.log (Real.log x2) - 2964e-9 / Real.log x2 ≤ Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) - 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ)
)

noncomputable def recoveredTerm278 : Prop := by
  classical
  exact (
(have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x3 : ℕ), (10 : ℕ) ^ (15 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (19 : ℕ) → Real.log (Real.log (↑x3 : ℝ)) + x1 - 2964e-9 / Real.log (↑x3 : ℝ) ≤ ∑ x5 ∈ Finset.range x3 with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ))
)

noncomputable def recoveredTerm279 : Prop := by
  classical
  exact (
let L (n : ℕ) := max 1 (Nat.log 2 n / 2)
    let A (b : ℕ) (radius : ℕ → ℝ) : Set ℝ :=
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ radius q}
    let T (n : ℕ) (t : ℝ) :=
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      ∑ m ∈ Finset.range (n + 1),
        ((∑ a ∈ m.divisors with U < a ∧ U < m / a,
          (∑ d ∈ a.divisors with U < d, (ArithmeticFunction.moebius d : ℝ)) *
            if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601 * L n < 10000 * j →
      let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
      y < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      let b := max ((Nat.log 2 (n + 2)) ^ 4) ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      y * (∫ t in (0 : ℝ)..1,
        ((({s : ℝ | (1 / 2 : ℝ) <
            (∑ r ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * s)) / (L n : ℝ) ∧
            y / 2 < ‖T n s‖ ^ 2 ∧ ‖T n s‖ ^ 2 ≤ 4 * y} \
          A b (fun q => (b : ℝ) / ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ (fun q =>
            (⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊ : ℝ) /
              ((q : ℝ) * n))) ∩
          A ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊ (fun q =>
            1 / (30 * max ((n : ℝ) ^ (7 / 20 : ℝ))
              ((n : ℝ) ^ (1 / 5 : ℝ) * (q : ℝ) ^ 2)))).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2)
)

noncomputable def recoveredTerm280 : Prop := by
  classical
  exact (
let L (n : ℕ) := max 1 (Nat.log 2 n / 2)
    let A (b : ℕ) (radius : ℕ → ℝ) : Set ℝ :=
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ radius q}
    let T (n : ℕ) (t : ℝ) :=
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      ∑ m ∈ Finset.range (n + 1),
        ((∑ a ∈ m.divisors with U < a ∧ U < m / a,
          (∑ d ∈ a.divisors with U < d, (ArithmeticFunction.moebius d : ℝ)) *
            if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601 * L n < 10000 * j →
      let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
      y < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      y < (n : ℝ) ^ (3201 / 2000 : ℝ) →
      let b := max ((Nat.log 2 (n + 2)) ^ 4) ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      y * (∫ t in (0 : ℝ)..1,
        ((({s : ℝ | (1 / 2 : ℝ) <
            (∑ r ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * s)) / (L n : ℝ) ∧
            y / 2 < ‖T n s‖ ^ 2 ∧ ‖T n s‖ ^ 2 ≤ 4 * y} \
          A b (fun q => (b : ℝ) / ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ (fun q =>
            (⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊ : ℝ) /
              ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊ (fun q =>
            1 / (30 * max ((n : ℝ) ^ (7 / 20 : ℝ))
              ((n : ℝ) ^ (1 / 5 : ℝ) * (q : ℝ) ^ 2)))).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2)
)

noncomputable def recoveredTerm281 : Prop := by
  classical
  exact (
let L (n : ℕ) := max 1 (Nat.log 2 n / 2)
    let A (b : ℕ) (radius : ℕ → ℝ) : Set ℝ :=
      {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ b ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ radius q}
    let T (n : ℕ) (t : ℝ) :=
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      ∑ m ∈ Finset.range (n + 1),
        ((∑ a ∈ m.divisors with U < a ∧ U < m / a,
          (∑ d ∈ a.divisors with U < d, (ArithmeticFunction.moebius d : ℝ)) *
            if (m / a).Prime ∧ n.sqrt < m / a then Real.log ((m / a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, 2601 * L n < 10000 * j →
      let y := (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
      y < (n : ℝ) ^ (1601 / 1000 : ℝ) →
      (n : ℝ) ^ (3201 / 2000 : ℝ) ≤ y →
      let b := max ((Nat.log 2 (n + 2)) ^ 4) ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
      y * (∫ t in (0 : ℝ)..1,
        ((({s : ℝ | (1 / 2 : ℝ) <
            (∑ r ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * s)) / (L n : ℝ) ∧
            y / 2 < ‖T n s‖ ^ 2 ∧ ‖T n s‖ ^ 2 ≤ 4 * y} \
          A b (fun q => (b : ℝ) / ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (829 / 2000 : ℝ)⌋₊ (fun q =>
            (⌊min ((n : ℝ) ^ (499 / 1000 : ℝ)) ((n : ℝ) ^ (829 / 1000 : ℝ) / (q : ℝ))⌋₊ : ℝ) /
              ((q : ℝ) * n))) \
          A ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊ (fun q =>
            1 / (30 * max ((n : ℝ) ^ (7 / 20 : ℝ))
              ((n : ℝ) ^ (1 / 5 : ℝ) * (q : ℝ) ^ 2)))).indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2)
)

noncomputable def recoveredTerm282 : Prop := by
  classical
  exact (
∀ (x y a b : Fin 17 → ℝ),
      (∀ i, a i ^ 2 + b i ^ 2 = 1) →
      (∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) →
      ∀ i j, i ≠ j → (1 : ℝ) ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2
)

noncomputable def recoveredTerm283 : Prop := by
  classical
  exact (
¬∃ (x y a b : Fin 17 → ℝ),
      (∀ i, a i ≥ |b i|) ∧
      (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
      (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
        |a i| + |b i| ≤ 2 * x i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
        |a i| + |b i| ≤ 2 * y i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
      (∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) ∧
      (∀ i j, i ≠ j → (1 : ℝ) ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2)
)

noncomputable def recoveredTerm284 : Prop := by
  classical
  exact (
∀ (e : ℝ), 0 < e → let E := fun (X H : ℕ) => (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n); let R := fun n : ℕ => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card; let S := fun (X H : ℕ) => ∑ n ∈ E X H, (R n : ℝ); let M := fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ 2; ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + e) < (H : ℝ) → (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) → c * ((E X H).card : ℝ) * M X ≤ S X H
)

noncomputable def recoveredTerm285 : Prop := by
  classical
  exact (
∀ (e : ℝ), 0 < e → let E := fun (X H : ℕ) => (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n); let R := fun n : ℕ => ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card; let S := fun (X H : ℕ) => ∑ n ∈ E X H, (R n : ℝ); let M := fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ 2; ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + e) < (H : ℝ) → (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) → ∑ n ∈ E X H, ((R n : ℝ) - S X H / ((E X H).card : ℝ)) ^ 2 ≤ ((E X H).card : ℝ) * (M X) ^ 2 * (H : ℝ) ^ (-d)
)

noncomputable def recoveredTerm286 : Prop := by
  classical
  exact (
let inside : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x y a b X Y : ℝ) =>
    |a * (X - x) + b * (Y - y)| < (1 / 2 : ℝ) ∧ |-b * (X - x) + a * (Y - y)| < (1 / 2 : ℝ);
  let sep4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (dx dy a b c d : ℝ) =>
    let g : ℝ := ((1 : ℝ) + |a * c + b * d| + |a * d - b * c|) / (2 : ℝ);
    g ≤ |a * dx + b * dy| ∨ g ≤ |-b * dx + a * dy| ∨
    g ≤ |c * dx + d * dy| ∨ g ≤ |-d * dx + c * dy|;
  ∀ (x y a b : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)), a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → ∀ (X Y : ℝ),
      inside (x i) (y i) (a i) (b i) X Y → ¬inside (x j) (y j) (a j) (b j) X Y) →
    ∃ (u v : Fin (17 : ℕ) → ℝ),
      (∀ (i : Fin (17 : ℕ)), u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧
        (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧ u i + |v i| = |a i| + |b i|) ∧
      (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j))
)

noncomputable def recoveredTerm287 : Prop := by
  classical
  exact (
let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    X ≤ Y ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * X + (38311375 : ℝ) * Y;
  let inP5 : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    (143 : ℝ) ≤ (100 : ℝ) * X ∧ hP X Y ∧ hP X ((1169 / 250 : ℝ) - Y);
  let rem : ℕ → ℕ := fun (n : ℕ) => n - (13000 : ℕ) * (n / (13000 : ℕ));
  let inCell : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (i : Fin (17 : ℕ)) (X Y : ℝ) =>
    if Fin.val i < (13 : ℕ) then
      let c : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / ((28561000000000000 : ℕ) ^ Fin.val i);
      (Nat.cast (rem c) : ℝ) ≤ (3000 : ℝ) * X ∧
      (3000 : ℝ) * X ≤ (Nat.cast (rem (c / (13000 : ℕ))) : ℝ) ∧
      (Nat.cast (rem (c / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * Y ∧
      (3000 : ℝ) * Y ≤ (Nat.cast (rem (c / (2197000000000 : ℕ))) : ℝ)
    else if Fin.val i = (13 : ℕ) then inP5 X Y
    else if Fin.val i = (14 : ℕ) then inP5 Y X
    else if Fin.val i = (15 : ℕ) then inP5 ((1169 / 250 : ℝ) - Y) X
    else inP5 ((1169 / 250 : ℝ) - X) Y;
  let sep4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (dx dy a b c d : ℝ) =>
    let g : ℝ := ((1 : ℝ) + |a * c + b * d| + |a * d - b * c|) / (2 : ℝ);
    g ≤ |a * dx + b * dy| ∨ g ≤ |-b * dx + a * dy| ∨
    g ≤ |c * dx + d * dy| ∨ g ≤ |-d * dx + c * dy|;
  ∀ (x y u v : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)),
      let w : ℝ := u i + |v i|;
      u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧
      w ≤ (2 : ℝ) * x i ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
      w ≤ (2 : ℝ) * y i ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)) →
    (∀ (i : Fin (17 : ℕ)), inCell i (x i + (3 / 400 : ℝ)) (y i + (3 / 400 : ℝ))) → False
)

noncomputable def recoveredTerm288 : Prop := by
  classical
  exact (
let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    X ≤ Y ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * X + (38311375 : ℝ) * Y;
  let inP5 : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    (143 : ℝ) ≤ (100 : ℝ) * X ∧ hP X Y ∧ hP X ((1169 / 250 : ℝ) - Y);
  let rem : ℕ → ℕ := fun (n : ℕ) => n - (13000 : ℕ) * (n / (13000 : ℕ));
  let inCell : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (i : Fin (17 : ℕ)) (X Y : ℝ) =>
    if Fin.val i < (13 : ℕ) then
      let c : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / ((28561000000000000 : ℕ) ^ Fin.val i);
      (Nat.cast (rem c) : ℝ) ≤ (3000 : ℝ) * X ∧
      (3000 : ℝ) * X ≤ (Nat.cast (rem (c / (13000 : ℕ))) : ℝ) ∧
      (Nat.cast (rem (c / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * Y ∧
      (3000 : ℝ) * Y ≤ (Nat.cast (rem (c / (2197000000000 : ℕ))) : ℝ)
    else if Fin.val i = (13 : ℕ) then inP5 X Y
    else if Fin.val i = (14 : ℕ) then inP5 Y X
    else if Fin.val i = (15 : ℕ) then inP5 ((1169 / 250 : ℝ) - Y) X
    else inP5 ((1169 / 250 : ℝ) - X) Y;
  let sep4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (dx dy a b c d : ℝ) =>
    let g : ℝ := ((1 : ℝ) + |a * c + b * d| + |a * d - b * c|) / (2 : ℝ);
    g ≤ |a * dx + b * dy| ∨ g ≤ |-b * dx + a * dy| ∨
    g ≤ |c * dx + d * dy| ∨ g ≤ |-d * dx + c * dy|;
  ∀ (x y u v : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)),
      let w : ℝ := u i + |v i|;
      u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧
      w ≤ (2 : ℝ) * x i ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
      w ≤ (2 : ℝ) * y i ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)) →
    (∃ (i : Fin (17 : ℕ)), (109 / 100 : ℝ) < u i + |v i|) →
    ¬(∀ (i : Fin (17 : ℕ)), inCell i (x i + (3 / 400 : ℝ)) (y i + (3 / 400 : ℝ))) → False
)

noncomputable def recoveredTerm289 : Prop := by
  classical
  exact (
∀ (s : ℝ), s ≤ (467553 / 100000 : ℝ) →
      (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ),
        (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s - x4 x8) ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s - x5 x8)) ∧
        ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ),
          |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧
          |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) →
          ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧
            |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))) →
      (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ),
        (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x4 x8) ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x5 x8)) ∧
        ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ),
          |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧
          |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) →
          ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧
            |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm290 : Prop := by
  classical
  exact (
¬ (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ),
        (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x4 x8) ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x5 x8)) ∧
        ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ),
          |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧
          |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) →
          ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧
            |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ)))
)

run_cmd Lean.Elab.Command.liftTermElabM do
  for i in [:291] do
    let name := Name.mkSimple s!"recoveredTerm{i}"
    if let some info := (← getEnv).find? name then
      if let some e := info.value? then
        for typed in [false, true] do
          let z ← withOptions (fun _ => childPpOptions.setBool `pp.coercions.types typed) do
            Meta.ppExpr (canonBinders e)
          let st := (z.pretty 1000000).replace "\n" " "
          IO.println s!"REC|{i}|{typed}|{st}"
