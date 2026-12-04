import Mathlib

open scoped Classical in
theorem erdosTwentyFrozenOfSunflower
    (upstream : ∀ r : ℕ, 3 ≤ r → ∃ C : ℕ, 1 ≤ C ∧
      ∀ (n : ℕ) (V : Type) (F : Finset (Finset V)),
        (∀ S ∈ F, S.card = n) → C ^ n < F.card →
        ∃ B ⊆ F, B.card = r ∧ ∃ core : Finset V,
          ∀ S ∈ B, ∀ T ∈ B, S ≠ T → S ∩ T = core) :
    (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let f (n k : ℕ) := sInf {m : ℕ | ∀ (V : Type) (F : Finset (Finset V)),
  (∀ S ∈ F, S.card = n) → m ≤ F.card → ∃ B ⊆ F, B.card = k ∧
    ∃ core : Finset V, ∀ S ∈ B, ∀ T ∈ B, S ≠ T → S ∩ T = core};
∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n → f n k < c ^ n
) := by
  classical
  dsimp only
  intro k _
  obtain ⟨C, _, hC⟩ := upstream (max 3 k) (le_max_left _ _)
  refine ⟨C + 2, by omega, ?_⟩
  intro n hn
  have hstep := Nat.pow_lt_pow_left (Nat.lt_succ_self C) hn.ne'
  have hstep' := Nat.pow_lt_pow_left (Nat.lt_succ_self (C + 1)) hn.ne'
  change C ^ n < (C + 1) ^ n at hstep
  change (C + 1) ^ n < (C + 2) ^ n at hstep'
  refine lt_of_le_of_lt (Nat.sInf_le (m := C ^ n + 1) ?_) (by omega)
  intro V F hF hsize
  obtain ⟨B, hBF, hBcard, K, hK⟩ := hC n V F hF (by omega)
  have hk : k ≤ B.card := hBcard ▸ le_max_right _ _
  obtain ⟨A, hAB, hAcard⟩ := Finset.exists_subset_card_eq hk
  exact ⟨A, hAB.trans hBF, hAcard, K,
    fun S hS T hT hne => hK S (hAB hS) T (hAB hT) hne⟩