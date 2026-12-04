import Mathlib

namespace MertensEndpoint

private theorem exp_lower (n : ℕ) : (2.718 : ℝ) ^ n ≤ Real.exp n := by
  calc
    (2.718 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n
    _ = Real.exp n := by rw [← Real.exp_nat_mul]; simp

theorem at_exp_100 :
    (10 : ℝ) ^ (17 : ℕ) ≤ Real.exp 100 ∧
    (3 * Real.log (Real.exp 100) + 6) / (20 * Real.sqrt (Real.exp 100)) <
      (3 : ℝ) / 10 ^ (21 : ℕ) := by
  constructor
  · exact le_trans (by norm_num : (10 : ℝ)^17 ≤ (2.718 : ℝ)^100)
      (by simpa using exp_lower 100)
  · rw [Real.log_exp, ← Real.exp_half]
    have h : (2.718 : ℝ)^50 ≤ Real.exp (100 / 2) := by
      convert exp_lower 50 using 1
      norm_num
    apply (div_lt_iff₀ (by positivity)).2
    calc
      3 * (100 : ℝ) + 6 < (3 / 10 ^ (21 : ℕ)) * (20 * 2.718^50) := by norm_num
      _ ≤ _ := by gcongr

end MertensEndpoint


