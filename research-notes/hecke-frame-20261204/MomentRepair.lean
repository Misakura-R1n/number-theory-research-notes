import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators InnerProductSpace

namespace MomentRepair

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Add a prescribed vector of missing moments using bounded changes to the remaining weights. -/
theorem repair (s : Finset ι) (u : ι → E) (w : ι → ℝ) (b : E)
    (L M : ℝ) (hL : 0 < L) (hM : 0 ≤ M)
    (hframe : ∀ v : E, L * ‖v‖ ^ 2 ≤ ∑ i ∈ s, w i * ⟪u i, v⟫_ℝ ^ 2)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ M) (hbudget : M * ‖b‖ ≤ L) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 2) ∧ (∀ i ∉ s, h i = 0) ∧
      ∑ i ∈ s, (h i * w i) • u i = (∑ i ∈ s, w i • u i) + b := by
  classical
  let T : E →ₗ[ℝ] E := ∑ i ∈ s,
    w i • ((innerSL ℝ (u i)).toLinearMap.smulRight (u i))
  have apply_T (v : E) :
      T v = ∑ i ∈ s, (w i * ⟪u i, v⟫_ℝ) • u i := by
    simp [T, LinearMap.sum_apply, LinearMap.smulRight_apply, smul_smul]
  have coercive (v : E) : L * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ := by
    rw [apply_T, sum_inner]
    simpa only [real_inner_smul_left, pow_two, mul_assoc] using hframe v
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro v hv
    by_contra hn
    have positive : 0 < L * ‖v‖ ^ 2 := mul_pos hL (sq_pos_of_pos (norm_pos_iff.mpr hn))
    have bound := coercive v
    simp [hv] at bound
    exact (not_lt_of_ge bound) positive
  obtain ⟨z, hz⟩ := T.surjective_of_injective hinj b
  have hzbound : L * ‖z‖ ≤ ‖b‖ := by
    by_cases hzero : z = 0
    · simp [hzero]
    · have hc := coercive z
      rw [hz] at hc
      have hb := real_inner_le_norm b z
      have hn := norm_pos_iff.mpr hzero
      exact (le_of_mul_le_mul_right (a := ‖z‖) (by nlinarith) hn)
  have correction (i : ι) (hi : i ∈ s) : |⟪u i, z⟫_ℝ| ≤ 1 := by
    have hprod := mul_le_mul_of_nonneg_left hzbound hM
    have hsmall : M * ‖z‖ ≤ 1 := by nlinarith only [hL, hbudget, hprod]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hu i hi) (norm_nonneg z)).trans hsmall)
  refine ⟨fun i => if i ∈ s then 1 + ⟪u i, z⟫_ℝ else 0, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ s
    · simp only [hi, ite_true]
      have hb := abs_le.mp (correction i hi)
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · norm_num [hi]
  · intro i hi
    simp [hi]
  · rw [← hz, apply_T, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [hi, ite_true, add_mul, one_mul, add_smul, mul_comm (w i)]

/-- A full frame of lower bound L tolerates erased mass W whenever 2 M² W ≤ L. -/
theorem repair_after_erasing (s t : Finset ι) (u : ι → E) (w : ι → ℝ)
    (L M : ℝ) (hL : 0 < L) (hM : 0 ≤ M)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hus : ∀ i ∈ s, ‖u i‖ ≤ M)
    (hut : ∀ i ∈ t, ‖u i‖ ≤ M)
    (hframe : ∀ v : E, L * ‖v‖ ^ 2 ≤
      (∑ i ∈ s, w i * ⟪u i, v⟫_ℝ ^ 2) + ∑ i ∈ t, w i * ⟪u i, v⟫_ℝ ^ 2)
    (hbudget : 2 * M ^ 2 * (∑ i ∈ t, w i) ≤ L) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 2) ∧ (∀ i ∉ s, h i = 0) ∧
      ∑ i ∈ s, (h i * w i) • u i = (∑ i ∈ s, w i • u i) + ∑ i ∈ t, w i • u i := by
  classical
  refine repair s u w _ (L / 2) M (by linarith) hM ?_ hus ?_
  · intro v
    have ht : (∑ i ∈ t, w i * ⟪u i, v⟫_ℝ ^ 2) ≤
        (∑ i ∈ t, w i) * (M * ‖v‖) ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have h := (abs_real_inner_le_norm (u i) v).trans
        (mul_le_mul_of_nonneg_right (hut i hi) (norm_nonneg v))
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      have hh := mul_self_le_mul_self (abs_nonneg _) h
      nlinarith only [hh, sq_abs ⟪u i, v⟫_ℝ]
    have hb := mul_le_mul_of_nonneg_right hbudget (sq_nonneg ‖v‖)
    nlinarith only [ht, hb, hframe v]
  · have ht : ‖∑ i ∈ t, w i • u i‖ ≤ (∑ i ∈ t, w i) * M := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (hut i hi) (hw i hi)
    have hb := mul_le_mul_of_nonneg_left ht hM
    nlinarith only [hb, hbudget]

end MomentRepair
