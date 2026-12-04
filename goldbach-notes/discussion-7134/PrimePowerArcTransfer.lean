import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory

namespace PrimePowerArcTransfer

noncomputable def gap (k : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt k - (if k.Prime then Real.log k else 0)

theorem gap_nonneg (k : ℕ) : 0 ≤ gap k := by
  by_cases hp : k.Prime
  · simp [gap, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [gap, hp]

/-- A unit-modulus twist of the higher prime powers, plus the kernel's constant term. -/
theorem correction_le (n : ℕ) (hn : 1 ≤ n) (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ = 1)
    (m : ℂ) (hm : ‖m‖ ≤ 1) :
    ‖(∑ k ∈ Finset.range (n+1), (gap k : ℂ) * z k) + m‖ ≤
      2 * √(n : ℝ) * Real.log n + 1 := by
  have hmass : ∑ k ∈ Finset.range (n+1), gap k =
      Chebyshev.psi n - Chebyshev.theta n := by
    simp only [gap, Finset.sum_sub_distrib, Chebyshev.psi_eq_sum_Icc,
      Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter,
      Nat.range_succ_eq_Icc_zero]
  apply (norm_add_le _ _).trans
  apply add_le_add _ hm
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ‖(gap k : ℂ) * z k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n+1), gap k := by
      simp only [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (gap_nonneg _)]
    _ ≤ _ := hmass ▸ Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

/-- Arc energy of a bounded continuous correction, already summed over all numerators. -/
theorem arc_transfer {ι : Type*} [Fintype ι] (r B : ℝ) (hr : 0 ≤ r)
    (F D : ι → ℝ → ℂ) (hF : ∀ i, Continuous (F i)) (hD : ∀ i, Continuous (D i))
    (hB : ∀ i x, ‖D i x‖ ≤ B) :
    (∑ i, ∫ x in -r..r, ‖F i x + D i x‖ ^ 2) ≤
      2 * (∑ i, ∫ x in -r..r, ‖F i x‖ ^ 2) + 4 * r * Fintype.card ι * B ^ 2 := by
  have each (i : ι) : (∫ x in -r..r, ‖F i x + D i x‖ ^ 2) ≤
      2 * (∫ x in -r..r, ‖F i x‖ ^ 2) + 4 * r * B ^ 2 := by
    have h1 : Continuous (fun x => ‖F i x + D i x‖ ^ 2) :=
      ((hF i).add (hD i)).norm.pow 2
    have h2 : Continuous (fun x => 2 * ‖F i x‖ ^ 2) :=
      continuous_const.mul ((hF i).norm.pow 2)
    calc
      _ ≤ ∫ x in -r..r, (2 * ‖F i x‖ ^ 2 + 2 * B ^ 2) := by
        apply intervalIntegral.integral_mono_on (show -r ≤ r by linarith)
          (h1.intervalIntegrable _ _) ((h2.add continuous_const).intervalIntegrable _ _)
        intro x _
        change ‖F i x + D i x‖ ^ 2 ≤ 2 * ‖F i x‖ ^ 2 + 2 * B ^ 2
        have ht := (norm_add_le (F i x) (D i x)).trans (add_le_add le_rfl (hB i x))
        have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
        nlinarith only [hs, sq_nonneg (‖F i x‖ - B)]
      _ = _ := by
        rw [intervalIntegral.integral_add (h2.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
  refine (Finset.sum_le_sum fun i _ => each i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

#print axioms correction_le
#print axioms arc_transfer

end PrimePowerArcTransfer
