import Mathlib

open scoped BigOperators
open Polynomial.Chebyshev

namespace ChebyshevFeatures

noncomputable def value (j : ℕ) (z : ℝ) : ℝ := (U ℝ (j : ℤ)).eval z

noncomputable def feature (m : ℕ) (z : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (fun i : Fin (m + 1) => value i.val z)

theorem feature_apply (m : ℕ) (z : ℝ) (i : Fin (m + 1)) :
    feature m z i = value i.val z := rfl

private theorem recurrence (j : ℕ) (z : ℝ) :
    value (j+2) z = 2*z*value (j+1) z - value j z := by
  simp [value, Nat.cast_add]

private theorem mixed_represented (m k : ℕ) :
    ∀ j : ℕ, j+k ≤ m → ∃ f : EuclideanSpace ℝ (Fin (m+1)) →ₗ[ℝ] ℝ,
      ∀ z : ℝ, f (feature m z) = value j z * z^k := by
  induction k with
  | zero =>
    intro j hj
    let i : Fin (m+1) := ⟨j, by omega⟩
    refine ⟨PiLp.projₗ 2 (fun _ : Fin (m+1) => ℝ) i, ?_⟩
    intro z
    change value j z = value j z * z^0
    simp
  | succ k ih =>
    intro j hj
    cases j with
    | zero =>
      obtain ⟨f, hf⟩ := ih 1 (by omega)
      refine ⟨(1/2 : ℝ) • f, ?_⟩
      intro z
      simp [hf, value, pow_succ]
      ring
    | succ j =>
      obtain ⟨f, hf⟩ := ih (j+2) (by omega)
      obtain ⟨g, hg⟩ := ih j (by omega)
      refine ⟨(1/2 : ℝ) • (f+g), ?_⟩
      intro z
      simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, hf, hg, pow_succ,
        recurrence]
      ring

theorem powers_represented (m k : ℕ) (hk : k ≤ m) :
    ∃ f : EuclideanSpace ℝ (Fin (m+1)) →ₗ[ℝ] ℝ, ∀ z : ℝ, f (feature m z) = z^k := by
  obtain ⟨f, hf⟩ := mixed_represented m k 0 (by omega)
  exact ⟨f, fun z => by simpa [value] using hf z⟩

theorem abs_value_le (j : ℕ) (z : ℝ) (hz : |z| ≤ 1) : |value j z| ≤ (j : ℝ) + 1 := by
  have hc (i : ℕ) : |(T ℝ (i : ℤ)).eval z| ≤ 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hz
    rw [← Real.cos_arccos hl hu, T_real_cos]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  induction j using Nat.twoStepInduction with
  | zero => simp [value]
  | one =>
    simp [value, abs_mul]
    linarith
  | more j hj _ =>
    have he : value (j+2) z = 2 * (T ℝ ((j+2 : ℕ) : ℤ)).eval z + value j z := by
      simpa [value, Nat.cast_add] using
        congrArg (fun p : Polynomial ℝ => p.eval z) (U_eq_two_mul_T_add_U ℝ j)
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    have h := hc (j+2)
    push_cast at h
    linarith

theorem norm_sq_le (m : ℕ) (z : ℝ) (hz : |z| ≤ 1) :
    ‖feature m z‖ ^ 2 ≤ ((m : ℝ)+1)^3 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin (m+1), ((m : ℝ)+1)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [feature_apply, ← sq_abs]
      have hi : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_value_le i.val z hz).trans (by linarith)) _
    _ = _ := by simp; ring

end ChebyshevFeatures
