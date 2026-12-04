import Mathlib

open Finset

namespace MixedCount

variable {D : Type*} [Fintype D]
abbrev Q (D : Type*) := D × D

def diff (w : D → ℤ) (q : Q D) := w q.1 - w q.2

def overlap (w l : D → ℤ) : ℕ :=
  (univ.filter fun e : Q D × Q D =>
    w e.1.1 + w e.1.2 = w e.2.1 + w e.2.2 ∧ l e.1.1 = l e.2.1).card

def single (w : D → ℤ) : ℕ :=
  (univ.filter fun q : Q D => w q.1 = w q.2).card

def fiber (w l : D → ℤ) (d : ℤ) : ℕ :=
  (univ.filter fun q : Q D => l q.1 = l q.2 ∧ diff w q = d).card

private def regroup : Q D × Q D ≃ Q D × Q D where
  toFun e := ((e.2.2,e.1.2),(e.1.1,e.2.1))
  invFun e := ((e.2.1,e.1.2),(e.2.2,e.1.1))
  left_inv := by rintro ⟨⟨a,b⟩,c,d⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,c,d⟩; rfl

private theorem split (w l : D → ℤ) :
    overlap w l = ∑ q : Q D, fiber w l (diff w q) := by
  classical
  simp only [overlap, fiber, card_filter, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv regroup
  rintro ⟨⟨a,b⟩,c,d⟩
  dsimp [regroup, diff]
  congr 1
  apply propext
  omega

theorem overlap_bound (w l : D → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ d : ℤ, d ≠ 0 → (fiber w l d : ℝ) ≤ B) :
    (overlap w l : ℝ) ≤ (single w : ℝ)^2 + (Fintype.card D : ℝ)^2 * B := by
  classical
  let Z := univ.filter fun q : Q D => w q.1 = w q.2
  let U := univ.filter fun q : Q D => w q.1 ≠ w q.2
  have hcard : (U.card : ℝ) ≤ (Fintype.card D : ℝ)^2 := by
    have h := Finset.card_le_card (Finset.filter_subset (fun q : Q D => w q.1 ≠ w q.2) univ)
    simpa [U, Fintype.card_prod, pow_two] using (Nat.cast_le (α := ℝ)).mpr h
  have h0 : fiber w l 0 ≤ single w := by
    apply Finset.card_le_card
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact sub_eq_zero.mp hx.2
  have hz (q) (hq : q ∈ Z) : (fiber w l (diff w q) : ℝ) ≤ single w := by
    have he := (Finset.mem_filter.mp hq).2
    rw [show diff w q = 0 by simp [diff, he]]
    exact_mod_cast h0
  have hu (q) (hq : q ∈ U) : (fiber w l (diff w q) : ℝ) ≤ B :=
    hf _ (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2)
  rw [split, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not univ (fun q : Q D => w q.1 = w q.2)]
  change (∑ q ∈ Z, _) + (∑ q ∈ U, _) ≤ _
  calc
    _ ≤ (∑ _q ∈ Z, (single w : ℝ)) + ∑ _q ∈ U, B :=
      add_le_add (sum_le_sum hz) (sum_le_sum hu)
    _ = (single w : ℝ)^2 + U.card * B := by simp [Z, single, nsmul_eq_mul, pow_two]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hB)

end MixedCount
