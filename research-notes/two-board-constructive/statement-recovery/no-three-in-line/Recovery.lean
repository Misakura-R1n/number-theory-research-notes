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
∀ (T F : Finset (ℕ × ℕ)) (r j : ℕ), F ⊆ T → j ≤ r →
      ((T.powersetCard r).filter (fun U => (U ∩ F).card = j)).card =
        F.card.choose j * (T.card - F.card).choose (r-j)
)

noncomputable def recoveredTerm1 : Prop := by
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

noncomputable def recoveredTerm2 : Prop := by
  classical
  exact (
∃ e : ℝ, 0 < e ∧ ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → Nat.Prime q →
      ∃ S : Finset (ℕ × ℕ), (∀ z ∈ S, z.1 < 2*q ∧ z.2 < 2*q) ∧
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((↑b.1 : ℤ)-↑a.1)*((↑c.2 : ℤ)-↑a.2) ≠
          ((↑b.2 : ℤ)-↑a.2)*((↑c.1 : ℤ)-↑a.1)) ∧
        (3/2+e) * ((2*q : ℕ) : ℝ) ≤ (S.card : ℝ)
)

noncomputable def recoveredTerm3 : Prop := by
  classical
  exact (
∀ (n m : ℕ) (S : Finset (ℕ × ℕ)), n ≤ m →
      (∀ z ∈ S, z.1 < m ∧ z.2 < m) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
        ((↑b.1 : ℤ)-↑a.1)*((↑c.2 : ℤ)-↑a.2) ≠
        ((↑b.2 : ℤ)-↑a.2)*((↑c.1 : ℤ)-↑a.1)) →
      ∃ T : Finset (ℕ × ℕ), T ⊆ S ∧ (∀ z ∈ T, z.1 < n ∧ z.2 < n) ∧
        S.card ≤ T.card + 4*(m-n)
)

noncomputable def recoveredTerm4 : Prop := by
  classical
  exact (
∀ p K : ℕ, Nat.Prime p → 3 < p → 1 ≤ K →
      (∀ t : ℤ, t ≠ 0 → |t| ≤ 6 * (K : ℤ) → ∃ z : ZMod p, (t : ZMod p) = z ^ 2) →
      ∀ d : ZMod p, (¬ ∃ z : ZMod p, d = z ^ 2) →
      let x : Fin p × Fin 4 → ℤ := fun u => ↑↑u.1
      let y : Fin p × Fin 4 → ℤ := fun u => ↑((u.1.val : ZMod p)^2 + (u.2.val : ZMod p)*d).val
      ∀ P Q R : Fin p × Fin 4, P ≠ Q → P ≠ R → Q ≠ R →
      ∀ (a : ℕ) (s : ℤ), 1 ≤ a → a < p → |s| < (p : ℤ) → a.Coprime s.natAbs →
        (a : ℤ) * (y Q - y P) = s * (x Q - x P) →
        (a : ℤ) * (y R - y P) = s * (x R - x P) → (K+2)*a < p
)

noncomputable def recoveredTerm5 : Prop := by
  classical
  exact (
∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ, 1 ≤ K ∧ ∀ B : ℕ,
      ∃ p : ℕ, B < p ∧ Nat.Prime p ∧ 3 < p ∧
        (∀ t : ℤ, t ≠ 0 → |t| ≤ 6 * (K : ℤ) → ∃ z : ZMod p, (t : ZMod p) = z ^ 2) ∧
        ∃ d : ZMod p, (¬ ∃ z : ZMod p, d = z ^ 2) ∧
          let x : Fin p × Fin 4 → ℤ := fun u => ↑↑u.1
          let y : Fin p × Fin 4 → ℤ := fun u => ↑((u.1.val : ZMod p)^2 + (u.2.val : ZMod p)*d).val
          ∃ (T E : Finset (Fin p × Fin 4)) (r : Fin p × Fin 4 → ℕ),
            Function.Injective r ∧ T.card = 2*p ∧
            (∀ c : Fin p, {u ∈ T | u.1 = c}.card ≤ 2) ∧
            (E.card : ℝ) ≤ ((1/2 : ℝ) - δ)*(p : ℝ) ∧
            ∀ P ∈ T \ E, ∀ (a : ℕ) (s : ℤ), 1 ≤ a → a < p → |s| < (p : ℤ) →
            a.Coprime s.natAbs → (K+2)*a < p →
            {Q ∈ T | r P < r Q ∧ (a : ℤ)*(y Q - y P) = s*(x Q - x P)}.card ≤ 1
)

noncomputable def recoveredTerm6 : Prop := by
  classical
  exact (
∀ (T : Finset (ℕ × ℕ)),
      ∃ (S : Finset (ℕ × ℕ)),
        S ⊆ T ∧
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
          a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)) ∧
        T.card ≤ S.card + ((T ×ˢ (T ×ˢ T)).filter (fun t =>
          (t.1.1 < t.2.1.1 ∨ t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2) ∧
          (t.2.1.1 < t.2.2.1 ∨ t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2) ∧
          ((t.2.1.1 : ℤ) - t.1.1) * ((t.2.2.2 : ℤ) - t.1.2) =
            ((t.2.1.2 : ℤ) - t.1.2) * ((t.2.2.1 : ℤ) - t.1.1))).card
)

noncomputable def recoveredTerm7 : Prop := by
  classical
  exact (
∀ (k : ℕ), 4 ≤ k →
      let n := k * (k + 1)
      ∃ (T : Finset (ℕ × ℕ)),
        (∀ p ∈ T, p.1 < n ∧ p.2 < n) ∧
        24 * n + 15 * (k + 1) + 16 * ((T ×ˢ (T ×ˢ T)).filter (fun t =>
          (t.1.1 < t.2.1.1 ∨ t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2) ∧
          (t.2.1.1 < t.2.2.1 ∨ t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2) ∧
          ((t.2.1.1 : ℤ) - t.1.1) * ((t.2.2.2 : ℤ) - t.1.2) =
            ((t.2.1.2 : ℤ) - t.1.2) * ((t.2.2.1 : ℤ) - t.1.1))).card < 16 * T.card
)

noncomputable def recoveredTerm8 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), ∃ (x2 : ℕ), x1 < x2 ∧ Nat.Prime x2 ∧ x2 % (4 : ℕ) = (1 : ℕ)
)

noncomputable def recoveredTerm9 : Prop := by
  classical
  exact (
∀ (x2 : ℕ), Nat.Prime x2 → x2 % (4 : ℕ) = (1 : ℕ) → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x2 ∧ x4.2 < x2) ∧ ((3 / 2 : ℝ) + (1 / 4 : ℝ)) * (↑x2 : ℝ) + (↑(∑ x4 ∈ Finset.range x2, ({x5 ∈ x3 | x5.1 = x4}.card - (2 : ℕ))) : ℝ) + (↑(∑ x4 ∈ Finset.range x2, ({x5 ∈ x3 | x5.2 = x4}.card - (2 : ℕ))) : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | x4.1.1.1 < x4.1.2.1 ∧ x4.1.2.1 < x4.2.1 ∧ x4.1.1.2 ≠ x4.1.2.2 ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)
)

noncomputable def recoveredTerm10 : Prop := by
  classical
  exact (
have x1 : ℕ → ℕ → ℕ → ℕ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (x4 - (2 : ℕ)) * (x3.choose x4 * (x1 - x3).choose (x2 - x4)); have x2 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x2 : Finset (ℕ × ℕ)) => {x3 ∈ (x2 ×ˢ x2) ×ˢ x2 | x3.1.1.1 < x3.1.2.1 ∧ x3.1.2.1 < x3.2.1 ∧ x3.1.1.2 ≠ x3.1.2.2 ∧ ((↑x3.1.2.1 : ℤ) - (↑x3.1.1.1 : ℤ)) * ((↑x3.2.2 : ℤ) - (↑x3.1.1.2 : ℤ)) = ((↑x3.1.2.2 : ℤ) - (↑x3.1.1.2 : ℤ)) * ((↑x3.2.1 : ℤ) - (↑x3.1.1.1 : ℤ))}; ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∀ (x4 : ℕ), x4 ≤ (1000 : ℕ) → ∃ (x5 : ℕ), x4 < x5 ∧ ∃ (x6 : Finset (ℕ × ℕ)) (x7 : ℕ), (∀ x8 ∈ x6, x8.1 < x5 ∧ x8.2 < x5) ∧ (3 : ℕ) ≤ x7 ∧ x7 < x6.card ∧ ((3 / 2 : ℝ) + x3) * (↑x5 : ℝ) * (↑(x6.card.choose x7) : ℝ) + (↑(∑ x8 ∈ Finset.range x5, x1 x6.card x7 {x9 ∈ x6 | x9.1 = x8}.card + ∑ x8 ∈ Finset.range x5, x1 x6.card x7 {x9 ∈ x6 | x9.2 = x8}.card + (x2 x6).card * (x6.card - (3 : ℕ)).choose (x7 - (3 : ℕ))) : ℝ) ≤ (↑x7 : ℝ) * (↑(x6.card.choose x7) : ℝ)
)

noncomputable def recoveredTerm11 : Prop := by
  classical
  exact (
have x1 : ℕ → ℕ → ℕ → ℕ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (x4 - (2 : ℕ)) * (x3.choose x4 * (x1 - x3).choose (x2 - x4)); have x2 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x2 : Finset (ℕ × ℕ)) => {x3 ∈ (x2 ×ˢ x2) ×ˢ x2 | x3.1.1.1 < x3.1.2.1 ∧ x3.1.2.1 < x3.2.1 ∧ x3.1.1.2 ≠ x3.1.2.2 ∧ ((↑x3.1.2.1 : ℤ) - (↑x3.1.1.1 : ℤ)) * ((↑x3.2.2 : ℤ) - (↑x3.1.1.2 : ℤ)) = ((↑x3.1.2.2 : ℤ) - (↑x3.1.1.2 : ℤ)) * ((↑x3.2.1 : ℤ) - (↑x3.1.1.1 : ℤ))}; ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∀ (x4 : ℕ), (1000 : ℕ) < x4 → ∃ (x5 : ℕ), x4 < x5 ∧ ∃ (x6 : Finset (ℕ × ℕ)) (x7 : ℕ), (∀ x8 ∈ x6, x8.1 < x5 ∧ x8.2 < x5) ∧ (3 : ℕ) ≤ x7 ∧ x7 < x6.card ∧ ((3 / 2 : ℝ) + x3) * (↑x5 : ℝ) * (↑(x6.card.choose x7) : ℝ) + (↑(∑ x8 ∈ Finset.range x5, x1 x6.card x7 {x9 ∈ x6 | x9.1 = x8}.card + ∑ x8 ∈ Finset.range x5, x1 x6.card x7 {x9 ∈ x6 | x9.2 = x8}.card + (x2 x6).card * (x6.card - (3 : ℕ)).choose (x7 - (3 : ℕ))) : ℝ) ≤ (↑x7 : ℝ) * (↑(x6.card.choose x7) : ℝ)
)

noncomputable def recoveredTerm12 : Prop := by
  classical
  exact (
∀ (d e : ℝ) (q : ℕ) (c y : ℝ), d ≤ e →
      ((3 : ℝ) / 2 + e) * (q : ℝ) + c ≤ y →
      ((3 : ℝ) / 2 + d) * (q : ℝ) + c ≤ y
)

noncomputable def recoveredTerm13 : Prop := by
  classical
  exact (
∃ d' : ℝ, 0 < d' ∧ d' ≤ (1 : ℝ) ∧ ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      Nat.Prime q → (∃ k : ℕ, q = (4 : ℕ) * k + 1) →
      ∃ T : Finset (ℕ × ℕ), (∀ p ∈ T, p.1 < q ∧ p.2 < q) ∧
      ((3 : ℝ) / 2 + d' / 2) * (q : ℝ) +
        (↑{x8 ∈ T ×ˢ T ×ˢ T | (x8.1.1 < x8.2.1.1 ∨ x8.1.1 = x8.2.1.1 ∧ x8.1.2 < x8.2.1.2) ∧ (x8.2.1.1 < x8.2.2.1 ∨ x8.2.1.1 = x8.2.2.1 ∧ x8.2.1.2 < x8.2.2.2) ∧ ((↑x8.2.1.1 : ℤ) - (↑x8.1.1 : ℤ)) * ((↑x8.2.2.2 : ℤ) - (↑x8.1.2 : ℤ)) = ((↑x8.2.1.2 : ℤ) - (↑x8.1.2 : ℤ)) * ((↑x8.2.2.1 : ℤ) - (↑x8.1.1 : ℤ))}.card : ℝ) ≤ (T.card : ℝ)
)

noncomputable def recoveredTerm14 : Prop := by
  classical
  exact (
by
      classical
      let det (a b c : ℕ × ℕ) : ℤ :=
        ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) - ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
      let sh (n k : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (Nat.mod (a.1+k) n, a.2)
      let freq (n : ℕ) (a b c : ℕ × ℕ) := ((Finset.range n).filter
        (fun k => det (sh n k a) (sh n k b) (sh n k c) = 0)).card
      let w (n : ℕ) (a b c : ℕ × ℕ) :=
        (if det a b c = 0 then n - (c.1-a.1) else 0) +
        (if det a b c = -(n : ℤ) * ((b.2 : ℤ) - a.2) then c.1-b.1 else 0) +
        (if det a b c = (n : ℤ) * ((c.2 : ℤ) - b.2) then b.1-a.1 else 0)
      exact ∀ (n : ℕ) (a b c : ℕ × ℕ), a.1 ≤ b.1 → b.1 ≤ c.1 → c.1 < n →
        freq n a b c ≤ w n a b c
)

noncomputable def recoveredTerm15 : Prop := by
  classical
  exact (
by
      classical
      let det (a b c : ℕ × ℕ) : ℤ :=
        ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) - ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
      let sh (n k : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (Nat.mod (a.1+k) n, a.2)
      let freq (n : ℕ) (a b c : ℕ × ℕ) := ((Finset.range n).filter
        (fun k => det (sh n k a) (sh n k b) (sh n k c) = 0)).card
      let ltP (a b : ℕ × ℕ) := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2
      let ord (S : Finset (ℕ × ℕ)) := ((S ×ˢ S) ×ˢ S).filter
        (fun t => ltP t.1.1 t.1.2 ∧ ltP t.1.2 t.2)
      let col (S : Finset (ℕ × ℕ)) := ((ord S).filter
        (fun t => det t.1.1 t.1.2 t.2 = 0)).card
      exact ∀ n : ℕ, 0 < n → ∀ S : Finset (ℕ × ℕ), (∀ a ∈ S, a.1 < n ∧ a.2 < n) →
        ∃ k ∈ Finset.range n, let T := S.image (sh n k)
        (∀ a ∈ T, a.1 < n ∧ a.2 < n) ∧ T.card = S.card ∧
          n * col T ≤ ∑ t ∈ ord S, freq n t.1.1 t.1.2 t.2
)

noncomputable def recoveredTerm16 : Prop := by
  classical
  exact (
by
      classical
      let det (a b c : ℕ × ℕ) : ℤ :=
        ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) - ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
      let w (n : ℕ) (a b c : ℕ × ℕ) :=
        (if det a b c = 0 then n - (c.1-a.1) else 0) +
        (if det a b c = -(n : ℤ) * ((b.2 : ℤ) - a.2) then c.1-b.1 else 0) +
        (if det a b c = (n : ℤ) * ((c.2 : ℤ) - b.2) then b.1-a.1 else 0)
      let ltP (a b : ℕ × ℕ) := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2
      let ord (S : Finset (ℕ × ℕ)) := ((S ×ˢ S) ×ˢ S).filter
        (fun t => ltP t.1.1 t.1.2 ∧ ltP t.1.2 t.2)
      exact ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ),
        (∀ a ∈ S, a.1 < n ∧ a.2 < n) ∧
        ((3/2 : ℝ) + d) * (n : ℝ) * n + ((∑ t ∈ ord S, w n t.1.1 t.1.2 t.2 : ℕ) : ℝ)
          ≤ (S.card : ℝ) * n
)

noncomputable def recoveredTerm17 : Prop := by
  classical
  exact (
∀ k : ℕ, 4 ≤ k → let m := k*k; ∃ S : Finset (ℕ × ℕ), (∀ z ∈ S, z.1 < m ∧ z.2 < m) ∧
       (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
         ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)) ∧
       24*m+15*k < 16*S.card
)

noncomputable def recoveredTerm18 : Prop := by
  classical
  exact (
∀ k : ℕ, 4 ≤ k → let m := k*(k+1); ∃ S : Finset (ℕ × ℕ), (∀ z ∈ S, z.1 < m ∧ z.2 < m) ∧
       (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
         ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)) ∧
       24*m+15*(k+1) < 16*S.card
)

noncomputable def recoveredTerm19 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), Nat.Prime x1 → x1 = 2 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) ∧ (2 : ℝ) * (↑x1 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)
)

noncomputable def recoveredTerm20 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), Nat.Prime x1 → x1 % 4 = 1 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) ∧ (2 : ℝ) * (↑x1 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)
)

noncomputable def recoveredTerm21 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), Nat.Prime x1 → x1 % 4 = 3 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) ∧ (2 : ℝ) * (↑x1 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)
)

noncomputable def recoveredTerm22 : Prop := by
  classical
  exact (
(let valid := fun (n : ℕ) (S : Finset (ℕ × ℕ)) => (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠ ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)));
      ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∀ p : ℕ, B < p → Nat.Prime p → ∃ S : Finset (ℕ × ℕ), valid p S ∧ (3/2+d)*(p:ℝ) ≤ (S.card:ℝ))
)

noncomputable def recoveredTerm23 : Prop := by
  classical
  exact (
∀ B : ℕ, ∃ p : ℕ, B < p ∧ Nat.Prime p
)

noncomputable def recoveredTerm24 : Prop := by
  classical
  exact (
(∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → x3 % 8 = 1 → ∃ (x7 : Finset (ℕ × ℕ)), (∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑{x8 ∈ x7 ×ˢ x7 ×ˢ x7 | (x8.1.1 < x8.2.1.1 ∨ x8.1.1 = x8.2.1.1 ∧ x8.1.2 < x8.2.1.2) ∧ (x8.2.1.1 < x8.2.2.1 ∨ x8.2.1.1 = x8.2.2.1 ∧ x8.2.1.2 < x8.2.2.2) ∧ ((↑x8.2.1.1 : ℤ) - (↑x8.1.1 : ℤ)) * ((↑x8.2.2.2 : ℤ) - (↑x8.1.2 : ℤ)) = ((↑x8.2.1.2 : ℤ) - (↑x8.1.2 : ℤ)) * ((↑x8.2.2.1 : ℤ) - (↑x8.1.1 : ℤ))}.card : ℝ) ≤ (↑x7.card : ℝ))
)

noncomputable def recoveredTerm25 : Prop := by
  classical
  exact (
(∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → x3 % 8 = 5 → ∃ (x7 : Finset (ℕ × ℕ)), (∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑{x8 ∈ x7 ×ˢ x7 ×ˢ x7 | (x8.1.1 < x8.2.1.1 ∨ x8.1.1 = x8.2.1.1 ∧ x8.1.2 < x8.2.1.2) ∧ (x8.2.1.1 < x8.2.2.1 ∨ x8.2.1.1 = x8.2.2.1 ∧ x8.2.1.2 < x8.2.2.2) ∧ ((↑x8.2.1.1 : ℤ) - (↑x8.1.1 : ℤ)) * ((↑x8.2.2.2 : ℤ) - (↑x8.1.2 : ℤ)) = ((↑x8.2.1.2 : ℤ) - (↑x8.1.2 : ℤ)) * ((↑x8.2.2.1 : ℤ) - (↑x8.1.1 : ℤ))}.card : ℝ) ≤ (↑x7.card : ℝ))
)

noncomputable def recoveredTerm26 : Prop := by
  classical
  exact (
∀ (a b : ℝ) (p : ℕ) (c y : ℝ), a ≤ b →
      b * (p : ℝ) + c ≤ y → a * (p : ℝ) + c ≤ y
)

noncomputable def recoveredTerm27 : Prop := by
  classical
  exact (
∃ e : ℝ, 0 < e ∧ ∀ p : ℕ, Nat.Prime p →
      ∃ T : Finset (ℕ × ℕ), (∀ q ∈ T, q.1 < p ∧ q.2 < p) ∧
      ((2 : ℝ) + e) * (p : ℝ) +
        (↑{q ∈ (T ×ˢ T) ×ˢ T | (q.1.1.1 < q.1.2.1 ∨ q.1.1.1 = q.1.2.1 ∧ q.1.1.2 < q.1.2.2) ∧ (q.1.2.1 < q.2.1 ∨ q.1.2.1 = q.2.1 ∧ q.1.2.2 < q.2.2) ∧ ((↑q.1.2.1 : ℤ) - (↑q.1.1.1 : ℤ)) * ((↑q.2.2 : ℤ) - (↑q.1.1.2 : ℤ)) = ((↑q.1.2.2 : ℤ) - (↑q.1.1.2 : ℤ)) * ((↑q.2.1 : ℤ) - (↑q.1.1.1 : ℤ))}.card : ℝ) ≤ (T.card : ℝ)
)

noncomputable def recoveredTerm28 : Prop := by
  classical
  exact (
∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ Nat.Prime p ∧
    ∃ a b : ZMod p, a ≠ 0 ∧ ∃ c : Fin 4 → ZMod p, Function.Injective c ∧
      let X : Fin p × Fin 4 → ZMod p := fun u => (u.1.val : ZMod p)
      let Y : Fin p × Fin 4 → ZMod p := fun u => a * X u ^ 2 + b * X u + c u.2
      let point : Fin p × Fin 4 → ℕ × ℕ := fun u => (u.1.val, (Y u).val)
      let col : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → Prop := fun u v w =>
        ((v.1 : ℤ) - (u.1 : ℤ)) * ((w.2 : ℤ) - (u.2 : ℤ)) =
          ((v.2 : ℤ) - (u.2 : ℤ)) * ((w.1 : ℤ) - (u.1 : ℤ))
      let E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4) × (Fin p × Fin 4)) :=
        Finset.univ.filter (fun t =>
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
            col (point t.1) (point t.2.1) (point t.2.2))
      ∃ k r : ℕ, (3 / 2 + δ : ℝ) * (p : ℝ) ≤ (k : ℝ) ∧
        2 * (2 * r + 1) ≤ E.card ∧ 0 < (∑ F ∈ E.powerset.filter (fun F => F.card ≤ 2 * r + 1),
          (-1 : ℤ) ^ F.card *
            (let u := (F.biUnion (fun t => {t.1, t.2.1, t.2.2})).card
             if u ≤ k then (Nat.choose (4 * p - u) (k - u) : ℤ) else 0))
)

noncomputable def recoveredTerm29 : Prop := by
  classical
  exact (
∀ (p k r : ℕ)
    (E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4) × (Fin p × Fin 4))),
    (∑ F ∈ E.powerset.filter (fun F => F.card ≤ 2 * r + 1),
          (-1 : ℤ) ^ F.card *
            (let u := (F.biUnion (fun t => {t.1, t.2.1, t.2.2})).card
             if u ≤ k then (Nat.choose (4 * p - u) (k - u) : ℤ) else 0)) ≤ (Nat.card { S : Finset (Fin p × Fin 4) //
        S.card = k ∧ ∀ t ∈ E, ¬ (t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S) } : ℤ)
)

noncomputable def recoveredTerm30 : Prop := by
  classical
  exact (
∀ (p : ℕ) (T : Finset (ℕ × ℕ)), (∀ a ∈ T, a.1 < p ∧ a.2 < p) →
      ∃ S : Finset (ℕ × ℕ), S ⊆ T ∧
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
            ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) ∧
        T.card ≤ S.card + (((T ×ˢ T) ×ˢ T).filter (fun t =>
          (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧
          (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
            ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ)))).card
)

noncomputable def recoveredTerm31 : Prop := by
  classical
  exact (
∀ (p : ℕ), 3 < p → Nat.Prime p →
      ∃ T : Finset (ℕ × ℕ), (∀ a ∈ T, a.1 < p ∧ a.2 < p) ∧
        3 * p + 2 * (((T ×ˢ T) ×ˢ T).filter (fun t =>
          (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧
          (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
            ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ)))).card < 2 * T.card
)

noncomputable def recoveredTerm32 : Prop := by
  classical
  exact (
∀ (q : ℕ) (T : Finset (ℕ × ℕ)),
        (∀ p ∈ T, p.1 < q ∧ p.2 < q) →
        ∃ S : Finset (ℕ × ℕ), S ⊆ T ∧
          (∀ p ∈ S, ∀ r ∈ S, ∀ s ∈ S, p ≠ r → p ≠ s → r ≠ s →
            ((r.1 : ℤ) - (p.1 : ℤ)) * ((s.2 : ℤ) - (p.2 : ℤ)) ≠
              ((r.2 : ℤ) - (p.2 : ℤ)) * ((s.1 : ℤ) - (p.1 : ℤ))) ∧
          T.card ≤ S.card + ((T ×ˢ (T ×ˢ T)).filter (fun t =>
            (t.1.1 < t.2.1.1 ∨ (t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2)) ∧
            (t.2.1.1 < t.2.2.1 ∨ (t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2)) ∧
            ((t.2.1.1 : ℤ) - (t.1.1 : ℤ)) * ((t.2.2.2 : ℤ) - (t.1.2 : ℤ)) =
              ((t.2.1.2 : ℤ) - (t.1.2 : ℤ)) * ((t.2.2.1 : ℤ) - (t.1.1 : ℤ)))).card
)

noncomputable def recoveredTerm33 : Prop := by
  classical
  exact (
∃ d : ℝ, (0 : ℝ) < d ∧ ∃ N : ℕ, ∀ q : ℕ,
        N ≤ q → Nat.Prime q → (∃ k : ℕ, q = 4 * k + 1) →
        ∃ T : Finset (ℕ × ℕ),
          (∀ p ∈ T, p.1 < q ∧ p.2 < q) ∧
          ((3 / 2 : ℝ) + d) * (q : ℝ) +
            (((T ×ˢ (T ×ˢ T)).filter (fun t =>
              (t.1.1 < t.2.1.1 ∨ (t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2)) ∧
              (t.2.1.1 < t.2.2.1 ∨ (t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2)) ∧
              ((t.2.1.1 : ℤ) - (t.1.1 : ℤ)) * ((t.2.2.2 : ℤ) - (t.1.2 : ℤ)) =
                ((t.2.1.2 : ℤ) - (t.1.2 : ℤ)) * ((t.2.2.1 : ℤ) - (t.1.1 : ℤ)))).card : ℝ) ≤ (T.card : ℝ)
)

noncomputable def recoveredTerm34 : Prop := by
  classical
  exact (
∃ (d : ℝ), (0 : ℝ) < d ∧ ∀ (p : ℕ), Nat.Prime p → p ≤ (3 : ℕ) →
      ∃ (S : Finset (ℕ × ℕ)),
        ((∀ z ∈ S, z.1 < p ∧ z.2 < p) ∧
          ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
            ((↑b.1 : ℤ) - (↑a.1 : ℤ)) * ((↑c.2 : ℤ) - (↑a.2 : ℤ)) ≠ ((↑b.2 : ℤ) - (↑a.2 : ℤ)) * ((↑c.1 : ℤ) - (↑a.1 : ℤ))) ∧
        ((3 / 2 : ℝ) + d) * (↑p : ℝ) ≤ (↑S.card : ℝ)
)

noncomputable def recoveredTerm35 : Prop := by
  classical
  exact (
∃ (d : ℝ), (0 : ℝ) < d ∧ ∀ (B p : ℕ), B < p → (3 : ℕ) < p → Nat.Prime p →
      ∃ (S : Finset (ℕ × ℕ)),
        ((∀ z ∈ S, z.1 < p ∧ z.2 < p) ∧
          ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
            ((↑b.1 : ℤ) - (↑a.1 : ℤ)) * ((↑c.2 : ℤ) - (↑a.2 : ℤ)) ≠ ((↑b.2 : ℤ) - (↑a.2 : ℤ)) * ((↑c.1 : ℤ) - (↑a.1 : ℤ))) ∧
        ((3 / 2 : ℝ) + d) * (↑p : ℝ) ≤ (↑S.card : ℝ)
)

noncomputable def recoveredTerm36 : Prop := by
  classical
  exact (
∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ T : Finset (ℕ × ℕ),
        (∀ z ∈ T, z.1 < n ∧ z.2 < n) ∧
        (3 / 2 + d) * (n : ℝ) +
          ((((T ×ˢ T) ×ˢ T).filter fun p =>
            (p.1.1.1 < p.1.2.1 ∨ (p.1.1.1 = p.1.2.1 ∧ p.1.1.2 < p.1.2.2)) ∧
            (p.1.2.1 < p.2.1 ∨ (p.1.2.1 = p.2.1 ∧ p.1.2.2 < p.2.2)) ∧
            ((p.1.2.1 : ℤ) - (p.1.1.1 : ℤ)) * ((p.2.2 : ℤ) - (p.1.1.2 : ℤ)) =
              ((p.1.2.2 : ℤ) - (p.1.1.2 : ℤ)) * ((p.2.1 : ℤ) - (p.1.1.1 : ℤ))).card : ℝ)
          ≤ (T.card : ℝ)
)

noncomputable def recoveredTerm37 : Prop := by
  classical
  exact (
∀ T : Finset (ℕ × ℕ), ∃ S : Finset (ℕ × ℕ), S ⊆ T ∧
        (((S ×ˢ S) ×ˢ S).filter fun p =>
          (p.1.1.1 < p.1.2.1 ∨ (p.1.1.1 = p.1.2.1 ∧ p.1.1.2 < p.1.2.2)) ∧
          (p.1.2.1 < p.2.1 ∨ (p.1.2.1 = p.2.1 ∧ p.1.2.2 < p.2.2)) ∧
          ((p.1.2.1 : ℤ) - (p.1.1.1 : ℤ)) * ((p.2.2 : ℤ) - (p.1.1.2 : ℤ)) =
            ((p.1.2.2 : ℤ) - (p.1.1.2 : ℤ)) * ((p.2.1 : ℤ) - (p.1.1.1 : ℤ))) = ∅ ∧
        T.card ≤ S.card +
          (((T ×ˢ T) ×ˢ T).filter fun p =>
            (p.1.1.1 < p.1.2.1 ∨ (p.1.1.1 = p.1.2.1 ∧ p.1.1.2 < p.1.2.2)) ∧
            (p.1.2.1 < p.2.1 ∨ (p.1.2.1 = p.2.1 ∧ p.1.2.2 < p.2.2)) ∧
            ((p.1.2.1 : ℤ) - (p.1.1.1 : ℤ)) * ((p.2.2 : ℤ) - (p.1.1.2 : ℤ)) =
              ((p.1.2.2 : ℤ) - (p.1.1.2 : ℤ)) * ((p.2.1 : ℤ) - (p.1.1.1 : ℤ))).card
)

noncomputable def recoveredTerm38 : Prop := by
  classical
  exact (
∀ (q : ℕ) (T : Finset (ℕ × ℕ)),
        (∀ p ∈ T, p.1 < q ∧ p.2 < q) →
        {t ∈ (T ×ˢ T) ×ˢ T |
          (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧
          (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
          ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card =
        (∑ x ∈ Finset.range q, Nat.choose {p ∈ T | p.1 = x}.card 3) +
        (∑ y ∈ Finset.range q, Nat.choose {p ∈ T | p.2 = y}.card 3) +
        {t ∈ (T ×ˢ T) ×ˢ T |
          t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧ t.1.1.2 ≠ t.1.2.2 ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
          ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card
)

noncomputable def recoveredTerm39 : Prop := by
  classical
  exact (
∀ (T : Finset (ℕ × ℕ)),
        {t ∈ (T ×ˢ T) ×ˢ T |
          t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧ t.1.1.2 ≠ t.1.2.2 ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
          ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card =
        {t ∈ (T ×ˢ T) ×ˢ T |
          t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
          t.1.1.2 < t.1.2.2 ∧ t.1.2.2 < t.2.2 ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
          ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card +
        {t ∈ (T ×ˢ T) ×ˢ T |
          t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
          t.2.2 < t.1.2.2 ∧ t.1.2.2 < t.1.1.2 ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
          ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card
)

noncomputable def recoveredTerm40 : Prop := by
  classical
  exact (
∃ d : ℝ, 0 < d ∧ ∃ M : ℕ, ∀ q : ℕ, M ≤ q → Nat.Prime q →
        (∃ k : ℕ, q = 4 * k + 1) →
        ∃ T : Finset (ℕ × ℕ),
          (∀ p ∈ T, p.1 < q ∧ p.2 < q) ∧
          (3 : ℝ) * (((3 / 2 : ℝ) + d) * (q : ℝ)) ≤ (2 : ℝ) * (T.card : ℝ) ∧
          (27 : ℝ) *
            (((∑ x ∈ Finset.range q, Nat.choose {p ∈ T | p.1 = x}.card 3) +
              (∑ y ∈ Finset.range q, Nat.choose {p ∈ T | p.2 = y}.card 3) +
              {t ∈ (T ×ˢ T) ×ˢ T |
                t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
                t.1.1.2 < t.1.2.2 ∧ t.1.2.2 < t.2.2 ∧
                ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
                ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card +
              {t ∈ (T ×ˢ T) ×ˢ T |
                t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
                t.2.2 < t.1.2.2 ∧ t.1.2.2 < t.1.1.2 ∧
                ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
                ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card : ℕ) : ℝ) *
            (((3 / 2 : ℝ) + d) * (q : ℝ)) ^ (2 : ℕ) ≤
          (4 : ℝ) * (T.card : ℝ) ^ (3 : ℕ)
)

noncomputable def recoveredTerm41 : Prop := by
  classical
  exact (
let triples := fun S : Finset (ℕ × ℕ) =>
        ((S ×ˢ S) ×ˢ S).filter (fun t => t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
          t.1.1.2 ≠ t.1.2.2 ∧
          ((t.1.2.1 : ℤ) - t.1.1.1) * ((t.2.2 : ℤ) - t.1.1.2) =
          ((t.1.2.2 : ℤ) - t.1.1.2) * ((t.2.1 : ℤ) - t.1.1.1));
      ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧
        ∃ (U : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → Fin 3),
          (∀ p ∈ U, p.1 < n ∧ p.2 < n) ∧
          (∀ i : Fin 3, let V := U.filter (fun p => c p ≠ i);
            V.card = 2*n ∧ (∀ x : ℕ, (V.filter (fun p => p.1 = x)).card ≤ 2) ∧
              (∀ y : ℕ, (V.filter (fun p => p.2 = y)).card ≤ 2)) ∧
          (let T := triples U;
           let mono := T.filter (fun t => c t.1.1 = c t.1.2 ∧ c t.1.2 = c t.2);
           let rainbow := T.filter (fun t =>
             c t.1.1 ≠ c t.1.2 ∧ c t.1.1 ≠ c t.2 ∧ c t.1.2 ≠ c t.2);
           (T.card : ℝ) + mono.card + 3*δ*n ≤ (rainbow.card : ℝ) + (3/2:ℝ)*n)
)

noncomputable def recoveredTerm42 : Prop := by
  classical
  exact (
let triples := fun S : Finset (ℕ × ℕ) =>
        ((S ×ˢ S) ×ˢ S).filter (fun t => t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
          t.1.1.2 ≠ t.1.2.2 ∧
          ((t.1.2.1 : ℤ) - t.1.1.1) * ((t.2.2 : ℤ) - t.1.1.2) =
          ((t.1.2.2 : ℤ) - t.1.1.2) * ((t.2.1 : ℤ) - t.1.1.1));
      ∀ (U : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → Fin 3),
      let T := triples U;
      let mono := T.filter (fun t => c t.1.1 = c t.1.2 ∧ c t.1.2 = c t.2);
      let rainbow := T.filter (fun t =>
        c t.1.1 ≠ c t.1.2 ∧ c t.1.1 ≠ c t.2 ∧ c t.1.2 ≠ c t.2);
      ∃ i : Fin 3, 3 * (triples (U.filter (fun p => c p ≠ i))).card + rainbow.card ≤
        T.card + mono.card
)

noncomputable def recoveredTerm43 : Prop := by
  classical
  exact (
∀ (L s : ℕ) (D E : ℤ), 0 < L → (L:ℤ)*E = (s:ℤ)*D →
      L / Nat.gcd L D.natAbs ∣ s ∧ E = (s:ℤ)*D/(L:ℤ)
)

noncomputable def recoveredTerm44 : Prop := by
  classical
  exact (
∀ p : ℕ, p.Prime → ∃ a b : ℕ → ℕ,
      (∀ i < p, a i < b i ∧ b i < p) ∧
      ∀ i j k : ℕ, i < j → j < k → k < p →
        ∀ u w : ℕ, (u = a i ∨ u = b i) → (w = a k ∨ w = b k) →
        let L := k-i
        let s := j-i
        let D := (w:ℤ)-u
        L / Nat.gcd L D.natAbs ∣ s →
          let y := (u:ℤ)+(s:ℤ)*D/(L:ℤ)
          y ≠ (a j:ℤ) ∧ y ≠ (b j:ℤ)
)

noncomputable def recoveredTerm45 : Prop := by
  classical
  exact (
∀ (d : ℕ) (e : ℤ), 0 < d →
      let g := d.gcd e.natAbs
      let a := d / g
      let b := e / (g : ℤ)
      0 < a ∧ a.Coprime b.natAbs ∧ d = g * a ∧ e = (g : ℤ) * b ∧
      ∀ (s : ℕ) (v : ℤ), 0 < s → s < d →
        ((d : ℤ) * v = (s : ℤ) * e ↔
          ∃ m : ℕ, 1 ≤ m ∧ m < g ∧ s = m * a ∧ v = (m : ℤ) * b)
)

noncomputable def recoveredTerm46 : Prop := by
  classical
  exact (
∀ p : ℕ, Nat.Prime p → ∃ S : Finset (ℕ × ℕ),
      (∀ w ∈ S, w.1 < p ∧ w.2 < p) ∧
      (∀ i < p, (S.filter (fun w => w.1 = i)).card = 2) ∧
      ∀ (a : ℕ) (b c : ℤ), 0 < a → a.Coprime b.natAbs →
        (S.filter (fun w => (a : ℤ) * (w.2 : ℤ) - b * (w.1 : ℤ) = c)).card ≤ 2
)

noncomputable def recoveredTerm47 : Prop := by
  classical
  exact (
∀ (x1 : ℕ),   Nat.Prime x1
)

noncomputable def recoveredTerm48 : Prop := by
  classical
  exact (
∃ (x3 : ℕ → ℕ) (x4 : ℕ → ℕ),       (∀ x5 < x1, x3 x5 < x4 x5 ∧ x4 x5 < x1) ∧         ∀ (x5 x6 x7 : ℕ),           x5 < x6
)

noncomputable def recoveredTerm49 : Prop := by
  classical
  exact (
x6 < x7
)

noncomputable def recoveredTerm50 : Prop := by
  classical
  exact (
x7 < x1
)

noncomputable def recoveredTerm51 : Prop := by
  classical
  exact (
∀ (x11 x12 : ℕ),                   x11 = x3 x5 ∨ x11 = x4 x5
)

noncomputable def recoveredTerm52 : Prop := by
  classical
  exact (
x12 = x3 x7 ∨ x12 = x4 x7
)

noncomputable def recoveredTerm53 : Prop := by
  classical
  exact (
have x15 : ℕ := x7 - x5;                       have x16 : ℕ := x6 - x5;                       have x17 : ℤ := ↑x12 - ↑x11;                       x15 / x15.gcd x17.natAbs ∣ x16
)

noncomputable def recoveredTerm54 : Prop := by
  classical
  exact (
let hits := fun (U D : Finset (ℕ × ℕ)) =>
        ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
            ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) →
              a ∈ D ∨ b ∈ D ∨ c ∈ D;
      ∀ B p : ℕ, B < p → Nat.Prime p →
        ∃ U D : Finset (ℕ × ℕ),
          (∀ z ∈ U, z.1 < p ∧ z.2 < p) ∧
            D ⊆ U ∧ hits U D ∧
              (7 / 4 : ℝ) * (p : ℝ) ≤ (U.card : ℝ) ∧
                (D.card : ℝ) ≤ (1 / 8 : ℝ) * (p : ℝ)
)

noncomputable def recoveredTerm55 : Prop := by
  classical
  exact (
let valid := fun (n : ℕ) (S : Finset (ℕ × ℕ)) =>
        (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧
          ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
            ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
              ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ));
      let hits := fun (U D : Finset (ℕ × ℕ)) =>
        ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
            ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) →
              a ∈ D ∨ b ∈ D ∨ c ∈ D;
      ∀ n : ℕ, ∀ U D : Finset (ℕ × ℕ),
        (∀ z ∈ U, z.1 < n ∧ z.2 < n) →
          D ⊆ U → hits U D → valid n (U \ D)
)

noncomputable def recoveredTerm56 : Prop := by
  classical
  exact (
∀ (p k : ℕ) (E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4))),
      (∀ M ⊆ E, (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f) → M.card ≤ k) →
      ∃ L R : Finset (Fin p × Fin 4), L.card + R.card ≤ k ∧
        ∀ e ∈ E, e.1 ∈ L ∨ e.2 ∈ R
)

noncomputable def recoveredTerm57 : Prop := by
  classical
  exact (
∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ Nat.Prime p ∧
      ∃ a b : ZMod p, a ≠ 0 ∧ ∃ c : Fin 4 → ZMod p, Function.Injective c ∧
      ∃ (D : Finset (Fin p × Fin 4)) (E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4))) (k : ℕ),
        (∀ x : Fin p, ∃ i j : Fin 4, i ≠ j ∧ ∀ t : Fin 4, (x,t) ∈ D ↔ t = i ∨ t = j) ∧
        D.card ≤ 2*p ∧ (k : ℝ) ≤ (1/2 - d) * (p : ℝ) ∧
        (∀ M ⊆ E, (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f) → M.card ≤ k) ∧
        have x8 : Fin p × Fin (4 : ℕ) → ZMod p := fun (x8 : Fin p × Fin (4 : ℕ)) => (↑(↑x8.1 : ℕ) : ZMod p);
        have x9 : Fin p × Fin (4 : ℕ) → ZMod p := fun (x9 : Fin p × Fin (4 : ℕ)) => a * x8 x9 ^ (2 : ℕ) + b * x8 x9 + c x9.2;
        have x10 : Fin p × Fin (4 : ℕ) → ℕ × ℕ := fun (x10 : Fin p × Fin (4 : ℕ)) => ((↑x10.1 : ℕ), (x9 x10).val);
        have x11 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Prop := fun (x11 x12 x13 : ℕ × ℕ) => ((↑x12.1 : ℤ) - (↑x11.1 : ℤ)) * ((↑x13.2 : ℤ) - (↑x11.2 : ℤ)) = ((↑x12.2 : ℤ) - (↑x11.2 : ℤ)) * ((↑x13.1 : ℤ) - (↑x11.1 : ℤ));
        ∀ (x13 x14 x15 : Fin p × Fin (4 : ℕ)), x13 ≠ x14 → x13 ≠ x15 → x14 ≠ x15 → x11 (x10 x13) (x10 x14) (x10 x15) → x13 ∈ D ∨ x14 ∈ D ∨ x15 ∈ D ∨ ∃ e ∈ E, e.1 ≠ e.2 ∧ (e.1 = x13 ∨ e.1 = x14 ∨ e.1 = x15) ∧ (e.2 = x13 ∨ e.2 = x14 ∨ e.2 = x15)
)

noncomputable def recoveredTerm58 : Prop := by
  classical
  exact (
∀ (p m k : ℕ)
      (E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4) × Fin p × Fin 4)),
      m ≤ 4 * p →
      (∑ F ∈ E.powerset with F.card ≤ 2 * k + 1,
        (-1 : ℤ) ^ F.card *
          (let u : ℕ := (F.biUnion fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin p × Fin 4))).card;
           if u ≤ m then (((4 * p - u).choose (m - u)) : ℤ) else (0 : ℤ))) =
      ∑ S ∈ (Finset.univ : Finset (Fin p × Fin 4)).powersetCard m,
        let b : ℕ := (E.filter fun t => t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S).card;
        if b = 0 then (1 : ℤ)
        else if b ≤ 2 * k + 1 then (0 : ℤ)
        else -(((b - 1).choose (2 * k + 1)) : ℤ)
)

noncomputable def recoveredTerm59 : Prop := by
  classical
  exact (
∃ (d : ℝ), (0 : ℝ) < d ∧
      ∀ (B : ℕ), ∃ (p : ℕ), B < p ∧ Nat.Prime p ∧
        ∃ (a b : ZMod p), a ≠ 0 ∧
          ∃ (c : Fin 4 → ZMod p), Function.Injective c ∧
            let pt : Fin p × Fin 4 → ℕ × ℕ := fun q =>
              (q.1.val, (a * (q.1.val : ZMod p) ^ 2 + b * (q.1.val : ZMod p) + c q.2).val);
            let E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4) × Fin p × Fin 4) :=
              Finset.univ.filter fun t =>
                t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
                (((pt t.2.1).1 : ℤ) - (pt t.1).1) * (((pt t.2.2).2 : ℤ) - (pt t.1).2) =
                (((pt t.2.1).2 : ℤ) - (pt t.1).2) * (((pt t.2.2).1 : ℤ) - (pt t.1).1);
            let U : Finset (Fin p × Fin 4) := Finset.univ;
            let cnt : Finset (Fin p × Fin 4) → ℕ := fun S =>
              (E.filter fun t => t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S).card;
            ∃ (m k : ℕ),
              ((3 / 2 : ℝ) + d) * (p : ℝ) ≤ (m : ℝ) ∧ m ≤ 4 * p ∧
              2 * (2 * k + 1) ≤ E.card ∧
              (0 : ℤ) <
                (((U.powersetCard m).filter fun S => cnt S = 0).card : ℤ) -
                ∑ S ∈ U.powersetCard m with 2 * k + 1 < cnt S,
                  (((cnt S - 1).choose (2 * k + 1)) : ℤ)
)

noncomputable def recoveredTerm60 : Prop := by
  classical
  exact (
let before (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
      let aligned (p q r : ℕ × ℕ) : Prop :=
        ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) =
          ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))
      let triples (S : Finset (ℕ × ℕ)) := ((S ×ˢ S) ×ˢ S).filter (fun z =>
        before z.1.1 z.1.2 ∧ before z.1.2 z.2 ∧ aligned z.1.1 z.1.2 z.2)
      ∀ S : Finset (ℕ × ℕ),
        let D := (triples S).image (fun z => z.2)
        D.card ≤ (triples S).card ∧
          ∀ p ∈ S \ D, ∀ q ∈ S \ D, ∀ r ∈ S \ D,
            p ≠ q → p ≠ r → q ≠ r → ¬ aligned p q r
)

noncomputable def recoveredTerm61 : Prop := by
  classical
  exact (
let before (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
      let aligned (p q r : ℕ × ℕ) : Prop :=
        ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) =
          ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))
      let triples (S : Finset (ℕ × ℕ)) := ((S ×ˢ S) ×ˢ S).filter (fun z =>
        before z.1.1 z.1.2 ∧ before z.1.2 z.2 ∧ aligned z.1.1 z.1.2 z.2)
      ∀ k : ℕ, 4 ≤ k → ∃ S : Finset (ℕ × ℕ),
        (∀ p ∈ S, p.1 < k * k ∧ p.2 < k * k) ∧
        24 * (k * k) + 15 * k + 16 * (triples S).card < 16 * S.card
)

noncomputable def recoveredTerm62 : Prop := by
  classical
  exact (
∀ (p : ℕ) (a b : ZMod p) (c : Fin 4 → ZMod p) (T : Finset (Fin p × Fin 4)),
      let phi : Fin p × Fin 4 → ℕ × ℕ := fun u =>
        (u.1.val, (a * (u.1.val : ZMod p) ^ 2 + b * (u.1.val : ZMod p) + c u.2).val)
      let triples := (T ×ˢ (T ×ˢ T)).filter (fun t =>
        (t.1.1 < t.2.1.1 ∨ t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2) ∧
        (t.2.1.1 < t.2.2.1 ∨ t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2) ∧
        ((phi t.2.1).1 - (phi t.1).1 : ℤ) * ((phi t.2.2).2 - (phi t.1).2 : ℤ) =
          ((phi t.2.1).2 - (phi t.1).2 : ℤ) * ((phi t.2.2).1 - (phi t.1).1 : ℤ))
      ∃ (S : Finset (Fin p × Fin 4)),
        S ⊆ T ∧
        (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
          u ≠ v → u ≠ w → v ≠ w →
          ((phi v).1 - (phi u).1 : ℤ) * ((phi w).2 - (phi u).2 : ℤ) ≠
            ((phi v).2 - (phi u).2 : ℤ) * ((phi w).1 - (phi u).1 : ℤ)) ∧
        T.card ≤ S.card + triples.card
)

noncomputable def recoveredTerm63 : Prop := by
  classical
  exact (
∃ (d : ℝ), 0 < d ∧ ∀ (B : ℕ), ∃ (p : ℕ),
      B < p ∧ Nat.Prime p ∧
      ∃ (a b : ZMod p), a ≠ 0 ∧ ∃ (c : Fin 4 → ZMod p), Function.Injective c ∧
        let phi : Fin p × Fin 4 → ℕ × ℕ := fun u =>
          (u.1.val, (a * (u.1.val : ZMod p) ^ 2 + b * (u.1.val : ZMod p) + c u.2).val)
        ∃ (T : Finset (Fin p × Fin 4)),
          (∀ col : Fin p, {u ∈ T | u.1 = col}.card ≤ 2) ∧
          let triples := (T ×ˢ (T ×ˢ T)).filter (fun t =>
            (t.1.1 < t.2.1.1 ∨ t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2) ∧
            (t.2.1.1 < t.2.2.1 ∨ t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2) ∧
            ((phi t.2.1).1 - (phi t.1).1 : ℤ) * ((phi t.2.2).2 - (phi t.1).2 : ℤ) =
              ((phi t.2.1).2 - (phi t.1).2 : ℤ) * ((phi t.2.2).1 - (phi t.1).1 : ℤ))
          ((3 / 2 : ℝ) + d) * (p : ℝ) + (triples.card : ℝ) ≤ (T.card : ℝ)
)

noncomputable def recoveredTerm64 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), ∃ (x2 : ℕ), x1 < x2 ∧ Nat.Prime x2
)

noncomputable def recoveredTerm65 : Prop := by
  classical
  exact (
∀ (x2 : ℕ), Nat.Prime x2 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x2 ∧ x4.2 < x2) ∧ (2 : ℝ) * (↑x2 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)
)

noncomputable def recoveredTerm66 : Prop := by
  classical
  exact (
∀ (q : ℕ) (T : Finset (ℕ × ℕ)) (p : ℝ),
        (∀ z ∈ T, z.1 < q ∧ z.2 < q) →
        (0 : ℝ) ≤ p → p ≤ (1 : ℝ) →
        ∃ S : Finset (ℕ × ℕ), S ⊆ T ∧
          (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
            ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
              ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) ∧
          p * (T.card : ℝ) - p ^ (3 : ℕ) *
            ((((T ×ˢ T) ×ˢ T).filter (fun t =>
              (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧
              (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧
              ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
                ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ)))).card : ℝ) ≤
            (S.card : ℝ)
)

noncomputable def recoveredTerm67 : Prop := by
  classical
  exact (
∃ d : ℝ, (0 : ℝ) < d ∧ ∃ M : ℕ, ∀ q : ℕ, M ≤ q → Nat.Prime q →
        (∃ k : ℕ, q = (4 : ℕ) * k + (1 : ℕ)) →
        ∃ T : Finset (ℕ × ℕ), (∀ z ∈ T, z.1 < q ∧ z.2 < q) ∧
          (3 : ℝ) * (((3 / 2 : ℝ) + d) * (q : ℝ)) ≤ (2 : ℝ) * (T.card : ℝ) ∧
          (27 : ℝ) *
            ((((T ×ˢ T) ×ˢ T).filter (fun t =>
              (t.1.1.1 < t.1.2.1 ∨ t.1.1.1 = t.1.2.1 ∧ t.1.1.2 < t.1.2.2) ∧
              (t.1.2.1 < t.2.1 ∨ t.1.2.1 = t.2.1 ∧ t.1.2.2 < t.2.2) ∧
              ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
                ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ)))).card : ℝ) *
            (((3 / 2 : ℝ) + d) * (q : ℝ)) ^ (2 : ℕ) ≤
            (4 : ℝ) * (T.card : ℝ) ^ (3 : ℕ)
)

noncomputable def recoveredTerm68 : Prop := by
  classical
  exact (
∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      ∃ A b : ZMod p, A ≠ 0 ∧ ∃ L : Fin 4 → ZMod p, Function.Injective L ∧
      let x := fun (u : Fin p × Fin 4) => (u.1.val : ℤ)
      let y := fun (u : Fin p × Fin 4) =>
        ((A * (u.1.val : ZMod p)^2 + b * u.1.val + L u.2).val : ℤ)
      ∃ T E : Finset (Fin p × Fin 4), ∃ r : Fin p × Fin 4 → ℕ,
        Function.Injective r ∧ T.card = 2*p ∧
        (∀ c, {u ∈ T | u.1 = c}.card ≤ 2) ∧
        (E.card : ℝ) ≤ (1/2-d)*(p : ℝ) ∧
        ∀ u ∈ T \ E, ∀ a b : ℤ, a ≠ 0 →
          {v ∈ T | r u < r v ∧ a*(y v - y u) = b*(x v - x u)}.card ≤ 1
)

noncomputable def recoveredTerm69 : Prop := by
  classical
  exact (
∀ (p : ℕ) (S : Finset (Fin p × Fin 4)) (r : Fin p × Fin 4 → ℕ),
      Function.Injective r → (∀ u ∈ S, {v ∈ S | r u < r v}.card ≤ 1) → S.card ≤ 2
)

noncomputable def recoveredTerm70 : Prop := by
  classical
  exact (
∀ (p : ℕ), Nat.Prime p →
      ∀ (A b : ZMod p), A ≠ (0 : ZMod p) →
        ∀ (L : Fin (4 : ℕ) → ZMod p), Function.Injective L →
          let x : Fin p × Fin (4 : ℕ) → ℤ := fun u => ↑↑u.1
          let y : Fin p × Fin (4 : ℕ) → ℤ := fun u => ↑(A * ↑↑u.1 ^ (2 : ℕ) + b * ↑↑u.1 + L u.2).val
          ∀ (u : Fin p × Fin (4 : ℕ)) (a s : ℤ), a ≠ (0 : ℤ) →
            (∃ (v : Fin p × Fin (4 : ℕ)), v ≠ u ∧ a * (y v - y u) = s * (x v - x u)) →
            ∃ (a' : ℕ) (s' : ℤ),
              (1 : ℕ) ≤ a' ∧ a' < p ∧ |s'| < (p : ℤ) ∧ Nat.Coprime a' s'.natAbs ∧
              ∀ (w : Fin p × Fin (4 : ℕ)), a * (y w - y u) = s * (x w - x u) ↔ (a' : ℤ) * (y w - y u) = s' * (x w - x u)
)

noncomputable def recoveredTerm71 : Prop := by
  classical
  exact (
∃ (δ : ℝ), (0 : ℝ) < δ ∧
      ∀ (B : ℕ), ∃ (p : ℕ), B < p ∧ Nat.Prime p ∧
        ∃ (A b : ZMod p), A ≠ (0 : ZMod p) ∧
          ∃ (L : Fin (4 : ℕ) → ZMod p), Function.Injective L ∧
            let x : Fin p × Fin (4 : ℕ) → ℤ := fun u => ↑↑u.1
            let y : Fin p × Fin (4 : ℕ) → ℤ := fun u => ↑(A * ↑↑u.1 ^ (2 : ℕ) + b * ↑↑u.1 + L u.2).val
            ∃ (T E : Finset (Fin p × Fin (4 : ℕ))) (r : Fin p × Fin (4 : ℕ) → ℕ),
              Function.Injective r ∧
              T.card = (2 : ℕ) * p ∧
              (∀ (c : Fin p), {u ∈ T | u.1 = c}.card ≤ (2 : ℕ)) ∧
              (E.card : ℝ) ≤ ((1 / 2 : ℝ) - δ) * (p : ℝ) ∧
              ∀ u ∈ T \ E, ∀ (a' : ℕ) (s' : ℤ),
                (1 : ℕ) ≤ a' → a' < p → |s'| < (p : ℤ) → Nat.Coprime a' s'.natAbs →
                {v ∈ T | r u < r v ∧ (a' : ℤ) * (y v - y u) = s' * (x v - x u)}.card ≤ (1 : ℕ)
)

noncomputable def recoveredTerm72 : Prop := by
  classical
  exact (
let T (V : Finset (ℕ × ℕ)) := ((V ×ˢ V) ×ˢ V).filter (fun z =>
        z.1.1.1 < z.1.2.1 ∧ z.1.2.1 < z.2.1 ∧ z.1.1.2 ≠ z.1.2.2 ∧
          ((z.1.2.1 : ℤ) - (z.1.1.1 : ℤ)) * ((z.2.2 : ℤ) - (z.1.1.2 : ℤ)) =
          ((z.1.2.2 : ℤ) - (z.1.1.2 : ℤ)) * ((z.2.1 : ℤ) - (z.1.1.1 : ℤ)))
      ∀ (S : Finset (ℕ × ℕ)) (χ : ℕ × ℕ → Fin 3),
        let allT := T S
        let oneT := allT.filter (fun z => χ z.1.1 = χ z.1.2 ∧ χ z.1.2 = χ z.2)
        let threeT := allT.filter (fun z =>
          χ z.1.1 ≠ χ z.1.2 ∧ χ z.1.1 ≠ χ z.2 ∧ χ z.1.2 ≠ χ z.2)
        (∑ c : Fin 3, (T (S.filter (fun p => χ p ≠ c))).card) + threeT.card = allT.card + oneT.card
)

noncomputable def recoveredTerm73 : Prop := by
  classical
  exact (
let T (V : Finset (ℕ × ℕ)) := ((V ×ˢ V) ×ˢ V).filter (fun z =>
        z.1.1.1 < z.1.2.1 ∧ z.1.2.1 < z.2.1 ∧ z.1.1.2 ≠ z.1.2.2 ∧
          ((z.1.2.1 : ℤ) - (z.1.1.1 : ℤ)) * ((z.2.2 : ℤ) - (z.1.1.2 : ℤ)) =
          ((z.1.2.2 : ℤ) - (z.1.1.2 : ℤ)) * ((z.2.1 : ℤ) - (z.1.1.1 : ℤ)))
      let pair (n : ℕ) (σ : Fin 3 → Equiv.Perm (Fin n)) (c : Fin 3) : Finset (ℕ × ℕ) :=
        (((Finset.univ : Finset (Fin 3)).erase c) ×ˢ (Finset.univ : Finset (Fin n))).image (fun a : Fin 3 × Fin n => (a.2.val, (σ a.1 a.2).val))
      ∃ d : ℝ, 0 < d ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ σ : Fin 3 → Equiv.Perm (Fin n),
        (∀ i : Fin n, Function.Injective (fun c : Fin 3 => σ c i)) ∧
        ((∑ c : Fin 3, (T (pair n σ c)).card : ℕ) : ℝ) ≤ (3 / 2 - 3 * d) * (n : ℝ)
)

noncomputable def recoveredTerm74 : Prop := by
  classical
  exact (
∀ (p : ℕ) (S : Finset (Fin p × Fin 4)),
      (∀ c : Fin p, {u ∈ S | u.1 = c}.card ≤ 2) →
      ∃ (T D : Finset (Fin p × Fin 4)), S ⊆ T ∧ T.card = 2*p ∧
        (∀ z, z ∈ D ↔ z ∉ T) ∧ D.card ≤ 2*p ∧
        ∀ c : Fin p, ∃ i j : Fin 4, i ≠ j ∧ ∀ t : Fin 4, (c,t) ∈ D ↔ t = i ∨ t = j
)

noncomputable def recoveredTerm75 : Prop := by
  classical
  exact (
∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ Nat.Prime p ∧
      ∃ A b : ZMod p, A ≠ 0 ∧ ∃ c : Fin 4 → ZMod p, Function.Injective c ∧
      let f : Fin p × Fin 4 → ℕ × ℕ := fun z =>
        (z.1.val, (A*(z.1.val : ZMod p)^2 + b*(z.1.val : ZMod p) + c z.2).val)
      ∃ S : Finset (Fin p × Fin 4),
        (∀ x : Fin p, {u ∈ S | u.1 = x}.card ≤ 2) ∧
        (3/2 + d) * (p : ℝ) ≤ (S.card : ℝ) ∧
        ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, P ≠ Q → P ≠ R → Q ≠ R →
          (((f Q).1 : ℤ) - (f P).1) * (((f R).2 : ℤ) - (f P).2) ≠
          (((f Q).2 : ℤ) - (f P).2) * (((f R).1 : ℤ) - (f P).1)
)

noncomputable def recoveredTerm76 : Prop := by
  classical
  exact (
∃ d : ℝ, (0 : ℝ) < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ T : Finset (ℕ × ℕ),
      (∀ p ∈ T, p.1 < n ∧ p.2 < n) ∧
      (∀ x : ℕ, {p ∈ T | p.1 = x}.card ≤ 2) ∧
      (∀ y : ℕ, {p ∈ T | p.2 = y}.card ≤ 2) ∧
      ((3 / 2 : ℝ) + d) * (n : ℝ) +
        ({t ∈ (T ×ˢ T) ×ˢ T |
          t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧ t.1.1.2 ≠ t.1.2.2 ∧
          ((t.1.2.1 : ℤ) - (t.1.1.1 : ℤ)) * ((t.2.2 : ℤ) - (t.1.1.2 : ℤ)) =
          ((t.1.2.2 : ℤ) - (t.1.1.2 : ℤ)) * ((t.2.1 : ℤ) - (t.1.1.1 : ℤ))}.card : ℝ)
        ≤ (T.card : ℝ)
)

noncomputable def recoveredTerm77 : Prop := by
  classical
  exact (
∀ (T : Finset (ℕ × ℕ)),
      (∀ x : ℕ, {p ∈ T | p.1 = x}.card ≤ 2) →
      (∀ y : ℕ, {p ∈ T | p.2 = y}.card ≤ 2) →
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
        (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2) →
        (b.1 < c.1 ∨ b.1 = c.1 ∧ b.2 < c.2) →
        ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
          ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) →
        a.1 < b.1 ∧ b.1 < c.1 ∧ a.2 ≠ b.2
)

noncomputable def recoveredTerm78 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), (4 : ℕ) ≤ x1 → Even x1 →
      have x3 : ℕ := x1 * x1
      ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧
        (∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 →
          ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠
            ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧
        (24 : ℕ) * x3 + (15 : ℕ) * x1 < (16 : ℕ) * x4.card
)

noncomputable def recoveredTerm79 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), (4 : ℕ) ≤ x1 → Odd x1 →
      have x3 : ℕ := x1 * x1
      ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧
        (∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 →
          ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠
            ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧
        (24 : ℕ) * x3 + (15 : ℕ) * x1 < (16 : ℕ) * x4.card
)

noncomputable def recoveredTerm80 : Prop := by
  classical
  exact (
∀ (T : Finset (ℕ × ℕ)),
      ∃ (S : Finset (ℕ × ℕ)),
        S ⊆ T ∧
        (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
          ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) ≠
          ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))) ∧
        T.card ≤ S.card +
        ((T ×ˢ (T ×ˢ T)).filter (fun t =>
          (t.1.1 < t.2.1.1 ∨ (t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2)) ∧
          (t.2.1.1 < t.2.2.1 ∨ (t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2)) ∧
          ((t.2.1.1 : ℤ) - (t.1.1 : ℤ)) * ((t.2.2.2 : ℤ) - (t.1.2 : ℤ)) =
          ((t.2.1.2 : ℤ) - (t.1.2 : ℤ)) * ((t.2.2.1 : ℤ) - (t.1.1 : ℤ)))).card
)

noncomputable def recoveredTerm81 : Prop := by
  classical
  exact (
∃ (d : ℝ), (0 : ℝ) < d ∧ ∃ (Q₀ : ℕ), ∀ (q : ℕ), Q₀ ≤ q → Nat.Prime q →
      ∃ (T : Finset (ℕ × ℕ)),
        (∀ p ∈ T, p.1 < 2 * q ∧ p.2 < 2 * q) ∧
        ((3 / 2 : ℝ) + d) * ((2 * q : ℕ) : ℝ) +
        (((T ×ˢ (T ×ˢ T)).filter (fun t =>
          (t.1.1 < t.2.1.1 ∨ (t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2)) ∧
          (t.2.1.1 < t.2.2.1 ∨ (t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2)) ∧
          ((t.2.1.1 : ℤ) - (t.1.1 : ℤ)) * ((t.2.2.2 : ℤ) - (t.1.2 : ℤ)) =
          ((t.2.1.2 : ℤ) - (t.1.2 : ℤ)) * ((t.2.2.1 : ℤ) - (t.1.1 : ℤ)))).card : ℝ) ≤
        (T.card : ℝ)
)

noncomputable def recoveredTerm82 : Prop := by
  classical
  exact (
∀ (n : ℕ) (U : Finset (ℕ × ℕ)),
      (∀ a ∈ U, a.1 < n) → (∀ j < n, (U.filter (fun a => a.1 = j)).card = 3) →
      ∀ (E : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))),
      (∀ t ∈ E, t.1.1 ∈ U ∧ t.1.2 ∈ U ∧ t.2 ∈ U ∧
        t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2) →
      ∀ w : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → ℕ,
      ∃ S ⊆ U, S.card = 2*n ∧ (∀ j < n, (S.filter (fun a => a.1 = j)).card = 2) ∧
        27*(∑ t ∈ E.filter (fun t => t.1.1 ∈ S ∧ t.1.2 ∈ S ∧ t.2 ∈ S), w t) ≤
        8*(∑ t ∈ E.filter (fun t => ¬(t.1.1.1 = t.1.2.1 ∧ t.1.2.1 = t.2.1)), w t)
)

noncomputable def recoveredTerm83 : Prop := by
  classical
  exact (
have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ U : Finset (ℕ × ℕ),
      (∀ a ∈ U, a.1 < n ∧ a.2 < n) ∧
      (∀ j < n, (U.filter (fun a => a.1 = j)).card = 3) ∧
      (↑(∑ t ∈ (x4 U).filter (fun t => ¬(t.1.1.1 = t.1.2.1 ∧ t.1.2.1 = t.2.1)),
        x2 n t.1.1 t.1.2 t.2) : ℝ) ≤ (27/16-ε)*(n:ℝ)*(n:ℝ)
)

noncomputable def recoveredTerm84 : Prop := by
  classical
  exact (
∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), ∃ (x7 : ℕ), x6 < x7 ∧ ∃ (x8 : Finset (ℕ × ℕ)), (∀ x9 ∈ x8, x9.1 < x7 ∧ x9.2 < x7) ∧ (∀ x9 < x7, {x11 ∈ x8 | x11.1 = x9}.card = (3 : ℕ))
)

noncomputable def recoveredTerm85 : Prop := by
  classical
  exact (
∀ (x5 : ℝ), (0 : ℝ) < x5 → ∀ (x7 : ℕ) (x8 : Finset (ℕ × ℕ)), (∀ x9 ∈ x8, x9.1 < x7 ∧ x9.2 < x7) → (∀ x9 < x7, {x11 ∈ x8 | x11.1 = x9}.card = (3 : ℕ)) → (have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ↑(∑ x9 ∈ x4 x8 with ¬(x9.1.1.1 = x9.1.2.1 ∧ x9.1.2.1 = x9.2.1), x2 x7 x9.1.1 x9.1.2 x9.2) ≤ ((27 / 16 : ℝ) - x5) * ↑x7 * ↑x7)
)

noncomputable def recoveredTerm86 : Prop := by
  classical
  exact (
∀ (n : ℕ) (U : Finset (ℕ × ℕ)) (L : Finset (Finset (ℕ × ℕ))),
      (∀ z ∈ U, z.1 < n ∧ z.2 < n) →
      (∀ ℓ ∈ L, ℓ ⊆ U ∧ ℓ.card = 3) →
      (∀ p ∈ U, {ℓ ∈ L | p ∈ ℓ}.card ≤ 2) →
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
        ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
          ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) →
        ∃ ℓ ∈ L, a ∈ ℓ ∧ b ∈ ℓ ∧ c ∈ ℓ) →
      ∃ V : Finset (ℕ × ℕ),
        V ⊆ U ∧
        (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
            ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) ∧
        4 * U.card ≤ 4 * V.card + 3 * L.card +
          {ℓ ∈ L | ∀ ℓ' ∈ L, ℓ' ≠ ℓ → ℓ ∩ ℓ' = ∅}.card
)

noncomputable def recoveredTerm87 : Prop := by
  classical
  exact (
∃ d : ℝ, (0 : ℝ) < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧
      ∃ U : Finset (ℕ × ℕ), ∃ L : Finset (Finset (ℕ × ℕ)),
        (∀ z ∈ U, z.1 < n ∧ z.2 < n) ∧
        (∀ ℓ ∈ L, ℓ ⊆ U ∧ ℓ.card = 3) ∧
        (∀ p ∈ U, {ℓ ∈ L | p ∈ ℓ}.card ≤ 2) ∧
        (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
            ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)) →
          ∃ ℓ ∈ L, a ∈ ℓ ∧ b ∈ ℓ ∧ c ∈ ℓ) ∧
        (4 : ℝ) * (((3 / 2 : ℝ) + d) * (n : ℝ)) + 3 * (L.card : ℝ) +
          ({ℓ ∈ L | ∀ ℓ' ∈ L, ℓ' ≠ ℓ → ℓ ∩ ℓ' = ∅}.card : ℝ) ≤
          4 * (U.card : ℝ)
)

noncomputable def recoveredTerm88 : Prop := by
  classical
  exact (
have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∀ (x6 : ℕ), x6 ≤ (1000 : ℕ) → ∃ (x7 : ℕ), x6 < x7 ∧ ∃ (x8 : Finset (ℕ × ℕ)), (∀ x9 ∈ x8, x9.1 < x7 ∧ x9.2 < x7) ∧ (∀ x9 < x7, {x11 ∈ x8 | x11.1 = x9}.card = (3 : ℕ)) ∧ ↑(∑ x9 ∈ x4 x8 with ¬(x9.1.1.1 = x9.1.2.1 ∧ x9.1.2.1 = x9.2.1), x2 x7 x9.1.1 x9.1.2 x9.2) ≤ ((27 / 16 : ℝ) - x5) * ↑x7 * ↑x7
)

noncomputable def recoveredTerm89 : Prop := by
  classical
  exact (
have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∀ (x6 : ℕ), (1000 : ℕ) < x6 → ∃ (x7 : ℕ), x6 < x7 ∧ ∃ (x8 : Finset (ℕ × ℕ)), (∀ x9 ∈ x8, x9.1 < x7 ∧ x9.2 < x7) ∧ (∀ x9 < x7, {x11 ∈ x8 | x11.1 = x9}.card = (3 : ℕ)) ∧ ↑(∑ x9 ∈ x4 x8 with ¬(x9.1.1.1 = x9.1.2.1 ∧ x9.1.2.1 = x9.2.1), x2 x7 x9.1.1 x9.1.2 x9.2) ≤ ((27 / 16 : ℝ) - x5) * ↑x7 * ↑x7
)

noncomputable def recoveredTerm90 : Prop := by
  classical
  exact (
∀ (n : ℕ) (S : Finset (ℕ × ℕ)) (ρ h : ℝ),
      let b : ℕ := (((S ×ˢ S) ×ˢ S).filter (fun z =>
        z.1.1.1 < z.1.2.1 ∧ z.1.2.1 < z.2.1 ∧ z.1.1.2 ≠ z.1.2.2 ∧
          ((z.1.2.1 : ℤ) - z.1.1.1) * ((z.2.2 : ℤ) - z.1.1.2) =
          ((z.1.2.2 : ℤ) - z.1.1.2) * ((z.2.1 : ℤ) - z.1.1.1))).card
      let deg (π : ℕ × ℕ → ℕ) (i : ℕ) : ℕ := (S.filter (fun p => π p = i)).card
      let u (t : ℕ) : ℝ := (t : ℝ) * ρ - 2 + 2 * (1 - ρ) ^ t + (t : ℝ) * ρ * (1 - ρ) ^ (t - 1)
      let W (k t : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1),
        (j - 2) * (t.choose j * (S.card - t).choose (k - j))
      (∀ p ∈ S, p.1 < n ∧ p.2 < n) → 4 ≤ S.card → 0 < ρ → ρ < 1 → 2 ≤ h →
      h + ρ / (1 - ρ) <
        ρ * (S.card : ℝ) - (∑ i ∈ Finset.range n, u (deg Prod.fst i)) -
          (∑ i ∈ Finset.range n, u (deg Prod.snd i)) - ρ ^ 3 * (b : ℝ) →
      ∃ k : ℕ, 3 ≤ k ∧ k < S.card ∧
        h * (S.card.choose k : ℝ) +
          ((((∑ i ∈ Finset.range n, W k (deg Prod.fst i)) +
             (∑ i ∈ Finset.range n, W k (deg Prod.snd i)) +
             b * (S.card - 3).choose (k - 3)) : ℕ) : ℝ) ≤ (k : ℝ) * (S.card.choose k : ℝ)
)

noncomputable def recoveredTerm91 : Prop := by
  classical
  exact (
let gain (ρ : ℝ) (n : ℕ) (S : Finset (ℕ × ℕ)) : ℝ :=
        let b : ℕ := (((S ×ˢ S) ×ˢ S).filter (fun z =>
          z.1.1.1 < z.1.2.1 ∧ z.1.2.1 < z.2.1 ∧ z.1.1.2 ≠ z.1.2.2 ∧
            ((z.1.2.1 : ℤ) - z.1.1.1) * ((z.2.2 : ℤ) - z.1.1.2) =
            ((z.1.2.2 : ℤ) - z.1.1.2) * ((z.2.1 : ℤ) - z.1.1.1))).card
        let deg (π : ℕ × ℕ → ℕ) (i : ℕ) : ℕ := (S.filter (fun p => π p = i)).card
        let u (t : ℕ) : ℝ := (t : ℝ) * ρ - 2 + 2 * (1 - ρ) ^ t + (t : ℝ) * ρ * (1 - ρ) ^ (t - 1)
        ρ * (S.card : ℝ) - (∑ i ∈ Finset.range n, u (deg Prod.fst i)) -
          (∑ i ∈ Finset.range n, u (deg Prod.snd i)) - ρ ^ 3 * (b : ℝ)
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧
        ∃ S : Finset (ℕ × ℕ), (∀ p ∈ S, p.1 < n ∧ p.2 < n) ∧ 4 ≤ S.card ∧
          ((3 / 2 : ℝ) + 2 * η) * (n : ℝ) ≤ gain ρ n S
)

noncomputable def recoveredTerm92 : Prop := by
  classical
  exact (
∀ p : ℕ, 3 < p → Nat.Prime p → ∃ S : Finset (ℕ × ℕ),
      ((∀ z ∈ S, z.1 < p ∧ z.2 < p) ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((↑b.1 : ℤ) - ↑a.1) * ((↑c.2 : ℤ) - ↑a.2) ≠
          ((↑b.2 : ℤ) - ↑a.2) * ((↑c.1 : ℤ) - ↑a.1)) ∧ 3 * p < 2 * S.card
)

noncomputable def recoveredTerm93 : Prop := by
  classical
  exact (
∃ d : ℝ, 0 < d ∧ ∃ M : ℕ, ∀ q : ℕ, M ≤ q → Nat.Prime q →
      (∃ k : ℕ, q = 4 * k + 1) →
      ∃ S : Finset (ℕ × ℕ), ((∀ z ∈ S, z.1 < q ∧ z.2 < q) ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((↑b.1 : ℤ) - ↑a.1) * ((↑c.2 : ℤ) - ↑a.2) ≠
          ((↑b.2 : ℤ) - ↑a.2) * ((↑c.1 : ℤ) - ↑a.1)) ∧ (3 / 2 + d) * (q : ℝ) ≤ S.card
)

noncomputable def recoveredTerm94 : Prop := by
  classical
  exact (
∀ η : ℝ, 0 < η → η < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ q : ℕ, Nat.Prime q ∧ (∃ k : ℕ, q = 4 * k + 1) ∧ q ≤ n ∧ (1 - η) * (n : ℝ) ≤ q
)

noncomputable def recoveredTerm95 : Prop := by
  classical
  exact (
(∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → x3 % 8 = 1 → ∃ (x7 : Finset (ℕ × ℕ)), (∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ (3 : ℝ) * (((3 / 2 : ℝ) + x1) * (↑x3 : ℝ)) ≤ (2 : ℝ) * (↑x7.card : ℝ) ∧ (27 : ℝ) * (↑{x8 ∈ (x7 ×ˢ x7) ×ˢ x7 | (x8.1.1.1 < x8.1.2.1 ∨ x8.1.1.1 = x8.1.2.1 ∧ x8.1.1.2 < x8.1.2.2) ∧ (x8.1.2.1 < x8.2.1 ∨ x8.1.2.1 = x8.2.1 ∧ x8.1.2.2 < x8.2.2) ∧ ((↑x8.1.2.1 : ℤ) - (↑x8.1.1.1 : ℤ)) * ((↑x8.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) = ((↑x8.1.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) * ((↑x8.2.1 : ℤ) - (↑x8.1.1.1 : ℤ))}.card : ℝ) * (((3 / 2 : ℝ) + x1) * (↑x3 : ℝ)) ^ (2 : ℕ) ≤ (4 : ℝ) * (↑x7.card : ℝ) ^ (3 : ℕ))
)

noncomputable def recoveredTerm96 : Prop := by
  classical
  exact (
(∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → x3 % 8 = 5 → ∃ (x7 : Finset (ℕ × ℕ)), (∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ (3 : ℝ) * (((3 / 2 : ℝ) + x1) * (↑x3 : ℝ)) ≤ (2 : ℝ) * (↑x7.card : ℝ) ∧ (27 : ℝ) * (↑{x8 ∈ (x7 ×ˢ x7) ×ˢ x7 | (x8.1.1.1 < x8.1.2.1 ∨ x8.1.1.1 = x8.1.2.1 ∧ x8.1.1.2 < x8.1.2.2) ∧ (x8.1.2.1 < x8.2.1 ∨ x8.1.2.1 = x8.2.1 ∧ x8.1.2.2 < x8.2.2) ∧ ((↑x8.1.2.1 : ℤ) - (↑x8.1.1.1 : ℤ)) * ((↑x8.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) = ((↑x8.1.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) * ((↑x8.2.1 : ℤ) - (↑x8.1.1.1 : ℤ))}.card : ℝ) * (((3 / 2 : ℝ) + x1) * (↑x3 : ℝ)) ^ (2 : ℕ) ≤ (4 : ℝ) * (↑x7.card : ℝ) ^ (3 : ℕ))
)

noncomputable def recoveredTerm97 : Prop := by
  classical
  exact (
∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ (2 : ℝ) * (↑x3 : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | (x5.1.1.1 < x5.1.2.1 ∨ x5.1.1.1 = x5.1.2.1 ∧ x5.1.1.2 < x5.1.2.2) ∧ (x5.1.2.1 < x5.2.1 ∨ x5.1.2.1 = x5.2.1 ∧ x5.1.2.2 < x5.2.2) ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ)
)

noncomputable def recoveredTerm98 : Prop := by
  classical
  exact (
∀ (x3 : ℕ), ((7 / 4 : ℝ)) * (↑x3 : ℝ) ≤ (2 : ℝ) * (↑x3 : ℝ)
)

noncomputable def recoveredTerm99 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), Nat.Prime x1 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) ∧ (2 : ℝ) * (↑x1 : ℝ) ≤ (↑x3.card : ℝ)
)

noncomputable def recoveredTerm100 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), Nat.Prime x1 → ∀ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) → (2 : ℝ) * (↑x1 : ℝ) ≤ (↑x3.card : ℝ) → (2 : ℝ) * (↑x1 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)
)

noncomputable def recoveredTerm101 : Prop := by
  classical
  exact (
let turn (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (N - 1 - p.1, N - 1 - p.2)
      let off (p q r : ℕ × ℕ) : Prop :=
        ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) ≠
          ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))
      let arc (V : Finset (ℕ × ℕ)) : Prop := ∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V,
        p ≠ q → p ≠ r → q ≠ r → off p q r
      ∀ (N : ℕ) (B : Finset (ℕ × ℕ)), 0 < N → Even N →
        (∀ p ∈ B, p.1 < N / 2 ∧ p.2 < N) → arc B →
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∀ r ∈ B, off p q (turn N r)) →
        let U := B ∪ B.image (turn N)
        (∀ p ∈ U, p.1 < N ∧ p.2 < N) ∧ arc U ∧ U.card = 2 * B.card
)

noncomputable def recoveredTerm102 : Prop := by
  classical
  exact (
let turn (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (N - 1 - p.1, N - 1 - p.2)
      let off (p q r : ℕ × ℕ) : Prop :=
        ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) ≠
          ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))
      let arc (V : Finset (ℕ × ℕ)) : Prop := ∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V,
        p ≠ q → p ≠ r → q ≠ r → off p q r
      ∀ k : ℕ, 4 ≤ k → Even k →
        let N := k * k
        ∃ B : Finset (ℕ × ℕ), (∀ p ∈ B, p.1 < N / 2 ∧ p.2 < N) ∧ arc B ∧
          (∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∀ r ∈ B, off p q (turn N r)) ∧
          24 * N + 15 * k < 32 * B.card
)

noncomputable def recoveredTerm103 : Prop := by
  classical
  exact (
∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ ((3 / 2 : ℝ) + (1 / 4 : ℝ)) * (↑x3 : ℝ) + (↑(∑ x5 ∈ Finset.range x3, ({x6 ∈ x4 | x6.1 = x5}.card - (2 : ℕ))) : ℝ) + (↑(∑ x5 ∈ Finset.range x3, ({x6 ∈ x4 | x6.2 = x5}.card - (2 : ℕ))) : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ)
)

noncomputable def recoveredTerm104 : Prop := by
  classical
  exact (
(0 : ℝ) < (1 / 4 : ℝ)
)

noncomputable def recoveredTerm105 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), (3 : ℕ) < x1 → Nat.Prime x1 → x1 % 4 = 3 → ∃ (x4 : Finset (ℕ × ℕ)), ((∀ x5 ∈ x4, x5.1 < x1 ∧ x5.2 < x1) ∧ ∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 → ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠ ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧ (3 : ℕ) * x1 < (2 : ℕ) * x4.card
)

noncomputable def recoveredTerm106 : Prop := by
  classical
  exact (
∀ (x1 : ℕ), (3 : ℕ) < x1 → Nat.Prime x1 → x1 % 4 = 1 → ∃ (x4 : Finset (ℕ × ℕ)), ((∀ x5 ∈ x4, x5.1 < x1 ∧ x5.2 < x1) ∧ ∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 → ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠ ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧ (3 : ℕ) * x1 < (2 : ℕ) * x4.card
)

noncomputable def recoveredTerm107 : Prop := by
  classical
  exact (
∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ (∀ (x5 : ℕ), {x6 ∈ x4 | x6.1 = x5}.card ≤ (2 : ℕ)) ∧ (∀ (x5 : ℕ), {x6 ∈ x4 | x6.2 = x5}.card ≤ (2 : ℕ)) ∧ (2 : ℝ) * (↑x3 : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ)
)

noncomputable def recoveredTerm108 : Prop := by
  classical
  exact (
∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
        (∀ p ∈ S, p.1 < n ∧ p.2 < n) →
          ∃ T : Finset (ℕ × ℕ),
            T ⊆ S ∧
            (∀ x : ℕ, {p ∈ T | p.1 = x}.card ≤ 2) ∧
            (∀ y : ℕ, {p ∈ T | p.2 = y}.card ≤ 2) ∧
            S.card ≤ T.card +
              (∑ x ∈ Finset.range n, ({p ∈ S | p.1 = x}.card - 2)) +
              (∑ y ∈ Finset.range n, ({p ∈ S | p.2 = y}.card - 2))
)

noncomputable def recoveredTerm109 : Prop := by
  classical
  exact (
∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ),
        (∀ p ∈ S, p.1 < n ∧ p.2 < n) ∧
        ((3 / 2 : ℝ) + d) * (↑n : ℝ) +
          (↑(∑ x ∈ Finset.range n, ({p ∈ S | p.1 = x}.card - 2)) : ℝ) +
          (↑(∑ y ∈ Finset.range n, ({p ∈ S | p.2 = y}.card - 2)) : ℝ) +
          (↑{t ∈ (S ×ˢ S) ×ˢ S |
            t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧ t.1.1.2 ≠ t.1.2.2 ∧
            ((↑t.1.2.1 : ℤ) - (↑t.1.1.1 : ℤ)) * ((↑t.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) =
            ((↑t.1.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) * ((↑t.2.1 : ℤ) - (↑t.1.1.1 : ℤ))}.card : ℝ) ≤
          (↑S.card : ℝ)
)

run_cmd Lean.Elab.Command.liftTermElabM do
  for i in [:110] do
    let name := Name.mkSimple s!"recoveredTerm{i}"
    if let some info := (← getEnv).find? name then
      if let some e := info.value? then
        for typed in [false, true] do
          let z ← withOptions (fun _ => childPpOptions.setBool `pp.coercions.types typed) do
            Meta.ppExpr (canonBinders e)
          let st := (z.pretty 1000000).replace "\n" " "
          IO.println s!"REC|{i}|{typed}|{st}"
