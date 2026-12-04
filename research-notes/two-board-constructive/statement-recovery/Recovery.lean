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
(have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => (x5, x6) = (x1, x2) ∨ (x5, x6) = (-x1, -x2) ∨ (x5, x6) = (-x2, x1) ∨ (x5, x6) = (x2, -x1) ∨ (x5, x6) = (x3, x4) ∨ (x5, x6) = (-x3, -x4) ∨ (x5, x6) = (-x4, x3) ∨ (x5, x6) = (x4, -x3); have x2 : ℝ → ℝ → ℝ → ℝ → ℝ := fun (x2 x3 x4 x5 : ℝ) => |x2 * x4 + x3 * x5| + |-x3 * x4 + x2 * x5|; ∀ (x3 x4 : Fin (17 : ℕ) → ℝ) (x5 x6 : Fin (17 : ℕ) → Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x3 x7 ^ (2 : ℕ) + x4 x7 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → x1 (x3 x8) (x4 x8) (x3 x9) (x4 x9) (x5 x8 x9) (x6 x8 x9)) → (∀ (x9 : Fin (17 : ℕ)), x5 x9 x9 = (0 : ℝ) ∧ x6 x9 x9 = (0 : ℝ)) → (∀ (x100 : Fin (17 : ℕ)), x4 x100 = (0 : ℝ)) → ∃ (x10 : Fin (17 : ℕ) → ℝ) (x11 : Fin (17 : ℕ) → ℝ) (x12 : Fin (17 : ℕ) → ℝ) (x13 : Fin (17 : ℕ) → ℝ) (x14 : Fin (17 : ℕ) → Fin (17 : ℕ) → ℝ), (∀ (x15 : Fin (17 : ℕ)), (0 : ℝ) ≤ x10 x15 ∧ (0 : ℝ) ≤ x11 x15 ∧ (0 : ℝ) ≤ x12 x15 ∧ (0 : ℝ) ≤ x13 x15) ∧ (∀ (x15 x16 : Fin (17 : ℕ)), (0 : ℝ) ≤ x14 x15 x16) ∧ (∀ (x15 : Fin (17 : ℕ)), x10 x15 - x11 x15 = ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * x5 x15 x16 - ∑ x16 : Fin (17 : ℕ), x14 x16 x15 * x5 x16 x15) ∧ (∀ (x15 : Fin (17 : ℕ)), x12 x15 - x13 x15 = ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * x6 x15 x16 - ∑ x16 : Fin (17 : ℕ), x14 x16 x15 * x6 x16 x15) ∧ ∑ x15 : Fin (17 : ℕ), (x11 x15 + x13 x15) = (1 : ℝ) ∧ (2 : ℝ) * (467553 / 100000 : ℝ) ≤ ∑ x15 : Fin (17 : ℕ), (x10 x15 + x11 x15 + x12 x15 + x13 x15) * (|x3 x15| + |x4 x15|) + ∑ x15 : Fin (17 : ℕ), ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * (x2 (x3 x15) (x4 x15) (x5 x15 x16) (x6 x15 x16) + x2 (x3 x16) (x4 x16) (x5 x15 x16) (x6 x15 x16)))
)

noncomputable def recoveredTerm1 : Prop := by
  classical
  exact (
(have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => (x5, x6) = (x1, x2) ∨ (x5, x6) = (-x1, -x2) ∨ (x5, x6) = (-x2, x1) ∨ (x5, x6) = (x2, -x1) ∨ (x5, x6) = (x3, x4) ∨ (x5, x6) = (-x3, -x4) ∨ (x5, x6) = (-x4, x3) ∨ (x5, x6) = (x4, -x3); have x2 : ℝ → ℝ → ℝ → ℝ → ℝ := fun (x2 x3 x4 x5 : ℝ) => |x2 * x4 + x3 * x5| + |-x3 * x4 + x2 * x5|; ∀ (x3 x4 : Fin (17 : ℕ) → ℝ) (x5 x6 : Fin (17 : ℕ) → Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x3 x7 ^ (2 : ℕ) + x4 x7 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → x1 (x3 x8) (x4 x8) (x3 x9) (x4 x9) (x5 x8 x9) (x6 x8 x9)) → (∀ (x9 : Fin (17 : ℕ)), x5 x9 x9 = (0 : ℝ) ∧ x6 x9 x9 = (0 : ℝ)) → (∃ (x100 : Fin (17 : ℕ)), x4 x100 ≠ (0 : ℝ)) → ∃ (x10 : Fin (17 : ℕ) → ℝ) (x11 : Fin (17 : ℕ) → ℝ) (x12 : Fin (17 : ℕ) → ℝ) (x13 : Fin (17 : ℕ) → ℝ) (x14 : Fin (17 : ℕ) → Fin (17 : ℕ) → ℝ), (∀ (x15 : Fin (17 : ℕ)), (0 : ℝ) ≤ x10 x15 ∧ (0 : ℝ) ≤ x11 x15 ∧ (0 : ℝ) ≤ x12 x15 ∧ (0 : ℝ) ≤ x13 x15) ∧ (∀ (x15 x16 : Fin (17 : ℕ)), (0 : ℝ) ≤ x14 x15 x16) ∧ (∀ (x15 : Fin (17 : ℕ)), x10 x15 - x11 x15 = ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * x5 x15 x16 - ∑ x16 : Fin (17 : ℕ), x14 x16 x15 * x5 x16 x15) ∧ (∀ (x15 : Fin (17 : ℕ)), x12 x15 - x13 x15 = ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * x6 x15 x16 - ∑ x16 : Fin (17 : ℕ), x14 x16 x15 * x6 x16 x15) ∧ ∑ x15 : Fin (17 : ℕ), (x11 x15 + x13 x15) = (1 : ℝ) ∧ (2 : ℝ) * (467553 / 100000 : ℝ) ≤ ∑ x15 : Fin (17 : ℕ), (x10 x15 + x11 x15 + x12 x15 + x13 x15) * (|x3 x15| + |x4 x15|) + ∑ x15 : Fin (17 : ℕ), ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * (x2 (x3 x15) (x4 x15) (x5 x15 x16) (x6 x15 x16) + x2 (x3 x16) (x4 x16) (x5 x15 x16) (x6 x15 x16)))
)

noncomputable def recoveredTerm2 : Prop := by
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

noncomputable def recoveredTerm3 : Prop := by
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

noncomputable def recoveredTerm4 : Prop := by
  classical
  exact (
¬ (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm5 : Prop := by
  classical
  exact (
∀ (s t : ℝ), s ≤ t → (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))) → (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (t - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (t - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm6 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), x1 ≤ (467553 / 100000 : ℝ) → x1 ≤ (5 : ℝ) → (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1
)

noncomputable def recoveredTerm7 : Prop := by
  classical
  exact (
∀ (x1 : ℝ), (467553 / 100000 : ℝ) < x1 → x1 ≤ (5 : ℝ) → (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1
)

noncomputable def recoveredTerm8 : Prop := by
  classical
  exact (
∀ (s : ℝ), s ≤ (4661 / 1000 : ℝ) → s ^ (2 : ℕ) < (17 : ℝ) → ¬ (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm9 : Prop := by
  classical
  exact (
∀ (s : ℝ), s ≤ (4661 / 1000 : ℝ) → (17 : ℝ) ≤ s ^ (2 : ℕ) → ¬ (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (s - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ)))
)

noncomputable def recoveredTerm10 : Prop := by
  classical
  exact (
(let x1 : Type := Fin (17 : ℕ); let x2 : Type := ℝ × ℝ; let x3 : Type := { x3 : x1 × x1 // x3.1 < x3.2 }; have x4 : x2 → x2 → ℝ := fun (x4 x5 : x2) => x4.1 * x5.1 + x4.2 * x5.2; have x5 : x2 → x2 → Prop := fun (x5 x6 : x2) => x6 = x5 ∨ x6 = -x5 ∨ x6 = (-x5.2, x5.1) ∨ x6 = (x5.2, -x5.1); have x6 : x2 → x2 → ℝ := fun (x6 x7 : x2) => |x4 x6 x7| + |x4 (-x6.2, x6.1) x7|; have x7 : (x3 → ℝ) → (x3 → ℝ) → x1 → ℝ := fun (x7 x8 : x3 → ℝ) (x9 : x1) => (∑ x10 : x3, if (↑x10 : x1 × x1).1 = x9 then x7 x10 * x8 x10 else (0 : ℝ)) - ∑ x10 : x3, if (↑x10 : x1 × x1).2 = x9 then x7 x10 * x8 x10 else (0 : ℝ); have x8 : (x3 → x2) → Prop := fun (x8 : x3 → x2) => ∃ (x9 : x1 → x2), ∀ (x10 : x3), (0 : ℝ) < x4 (x8 x10) (x9 (↑x10 : x1 × x1).2 - x9 (↑x10 : x1 × x1).1); ∀ (x9 : x1 → x2) (x10 : x3 → x2), (∀ (x11 : x1), (x9 x11).1 ^ (2 : ℕ) + (x9 x11).2 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x12 : x3), x5 (x9 (↑x12 : x1 × x1).1) (x10 x12) ∨ x5 (x9 (↑x12 : x1 × x1).2) (x10 x12)) → x8 x10 → (∀ (x101 : x1), (x9 x101).2 = (0 : ℝ)) → ∃ (x14 : x1 → x2) (x15 : x1 → x2) (x16 : x3 → ℝ), (0 : x1 → x2) ≤ x14 ∧ (0 : x1 → x2) ≤ x15 ∧ (0 : x3 → ℝ) ≤ x16 ∧ (∀ (x17 : x1), x14 x17 - x15 x17 = (x7 x16 (fun (x18 : x3) => (x10 x18).1) x17, x7 x16 (fun (x18 : x3) => (x10 x18).2) x17)) ∧ ∑ x17 : x1, ((x15 x17).1 + (x15 x17).2) = (1 : ℝ) ∧ (2 : ℝ) * (467553 / 100000 : ℝ) ≤ ∑ x17 : x1, ((x14 x17).1 + (x15 x17).1 + (x14 x17).2 + (x15 x17).2) * (|(x9 x17).1| + |(x9 x17).2|) + ∑ x17 : x3, x16 x17 * (x6 (x9 (↑x17 : x1 × x1).1) (x10 x17) + x6 (x9 (↑x17 : x1 × x1).2) (x10 x17)))
)

noncomputable def recoveredTerm11 : Prop := by
  classical
  exact (
(let x1 : Type := Fin (17 : ℕ); let x2 : Type := ℝ × ℝ; let x3 : Type := { x3 : x1 × x1 // x3.1 < x3.2 }; have x4 : x2 → x2 → ℝ := fun (x4 x5 : x2) => x4.1 * x5.1 + x4.2 * x5.2; have x5 : x2 → x2 → Prop := fun (x5 x6 : x2) => x6 = x5 ∨ x6 = -x5 ∨ x6 = (-x5.2, x5.1) ∨ x6 = (x5.2, -x5.1); have x6 : x2 → x2 → ℝ := fun (x6 x7 : x2) => |x4 x6 x7| + |x4 (-x6.2, x6.1) x7|; have x7 : (x3 → ℝ) → (x3 → ℝ) → x1 → ℝ := fun (x7 x8 : x3 → ℝ) (x9 : x1) => (∑ x10 : x3, if (↑x10 : x1 × x1).1 = x9 then x7 x10 * x8 x10 else (0 : ℝ)) - ∑ x10 : x3, if (↑x10 : x1 × x1).2 = x9 then x7 x10 * x8 x10 else (0 : ℝ); have x8 : (x3 → x2) → Prop := fun (x8 : x3 → x2) => ∃ (x9 : x1 → x2), ∀ (x10 : x3), (0 : ℝ) < x4 (x8 x10) (x9 (↑x10 : x1 × x1).2 - x9 (↑x10 : x1 × x1).1); ∀ (x9 : x1 → x2) (x10 : x3 → x2), (∀ (x11 : x1), (x9 x11).1 ^ (2 : ℕ) + (x9 x11).2 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x12 : x3), x5 (x9 (↑x12 : x1 × x1).1) (x10 x12) ∨ x5 (x9 (↑x12 : x1 × x1).2) (x10 x12)) → x8 x10 → (∃ (x101 : x1), (x9 x101).2 ≠ (0 : ℝ)) → ∃ (x14 : x1 → x2) (x15 : x1 → x2) (x16 : x3 → ℝ), (0 : x1 → x2) ≤ x14 ∧ (0 : x1 → x2) ≤ x15 ∧ (0 : x3 → ℝ) ≤ x16 ∧ (∀ (x17 : x1), x14 x17 - x15 x17 = (x7 x16 (fun (x18 : x3) => (x10 x18).1) x17, x7 x16 (fun (x18 : x3) => (x10 x18).2) x17)) ∧ ∑ x17 : x1, ((x15 x17).1 + (x15 x17).2) = (1 : ℝ) ∧ (2 : ℝ) * (467553 / 100000 : ℝ) ≤ ∑ x17 : x1, ((x14 x17).1 + (x15 x17).1 + (x14 x17).2 + (x15 x17).2) * (|(x9 x17).1| + |(x9 x17).2|) + ∑ x17 : x3, x16 x17 * (x6 (x9 (↑x17 : x1 × x1).1) (x10 x17) + x6 (x9 (↑x17 : x1 × x1).2) (x10 x17)))
)

noncomputable def recoveredTerm12 : Prop := by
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

noncomputable def recoveredTerm13 : Prop := by
  classical
  exact (
(4661/1000 : ℝ) < 467553/100000
)

noncomputable def recoveredTerm14 : Prop := by
  classical
  exact (
(have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => x3 - (13000 : ℕ) * (x3 / (13000 : ℕ)); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (28561000000000000 : ℕ) ^ (↑x4 : ℕ);     (↑(x3 x7) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x3 (x7 / (13000 : ℕ))) : ℝ) ∧ (↑(x3 (x7 / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x3 (x7 / (2197000000000 : ℕ))) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),   (∀ (x10 : Fin (17 : ℕ)),       have x11 : ℝ := x8 x10 + |x9 x10|;       x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x8 x10 ∧ |x9 x10| ≤ x8 x10 ∧ x11 ≤ (2 : ℝ) * x6 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x11 ≤ (2 : ℝ) * x7 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10)) →     (∀ (x11 x12 : Fin (17 : ℕ)), x11 ≠ x12 → x5 (x6 x12 - x6 x11) (x7 x12 - x7 x11) (x8 x11) (x9 x11) (x8 x12) (x9 x12)) → (∀ (x12 : Fin (17 : ℕ)), x4 x12 (x6 x12 + (3 / 400 : ℝ)) (x7 x12 + (3 / 400 : ℝ))) → (∀ (x13 : Fin (17 : ℕ)), x9 x13 = (0 : ℝ)) → False)
)

noncomputable def recoveredTerm15 : Prop := by
  classical
  exact (
(have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => x3 - (13000 : ℕ) * (x3 / (13000 : ℕ)); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (28561000000000000 : ℕ) ^ (↑x4 : ℕ);     (↑(x3 x7) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x3 (x7 / (13000 : ℕ))) : ℝ) ∧ (↑(x3 (x7 / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x3 (x7 / (2197000000000 : ℕ))) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),   (∀ (x10 : Fin (17 : ℕ)),       have x11 : ℝ := x8 x10 + |x9 x10|;       x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x8 x10 ∧ |x9 x10| ≤ x8 x10 ∧ x11 ≤ (2 : ℝ) * x6 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x11 ≤ (2 : ℝ) * x7 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10)) →     (∀ (x11 x12 : Fin (17 : ℕ)), x11 ≠ x12 → x5 (x6 x12 - x6 x11) (x7 x12 - x7 x11) (x8 x11) (x9 x11) (x8 x12) (x9 x12)) → (∀ (x12 : Fin (17 : ℕ)), x4 x12 (x6 x12 + (3 / 400 : ℝ)) (x7 x12 + (3 / 400 : ℝ))) → (∃ (x13 : Fin (17 : ℕ)), x9 x13 ≠ (0 : ℝ)) → False)
)

run_cmd Lean.Elab.Command.liftTermElabM do
  for i in [:16] do
    let name := Name.mkSimple s!"recoveredTerm{i}"
    if let some info := (← getEnv).find? name then
      if let some e := info.value? then
        for typed in [false, true] do
          let z ← withOptions (fun _ => childPpOptions.setBool `pp.coercions.types typed) do
            Meta.ppExpr (canonBinders e)
          let st := (z.pretty 1000000).replace "\n" " "
          IO.println s!"REC|{i}|{typed}|{st}"
