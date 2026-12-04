import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open Real

theorem ibp_band_budget {x : ℝ}
    (hx_lo : 85000000000000 ≤ x) (hx_hi : x ≤ 100000000000000) :
    ((log x) ^ 2 / (8 * π)) / (sqrt x * log x) +
        (39 / 2 : ℝ) * (1 / log x + 1 / (log x) ^ 2) / sqrt x
      < 6836e-9 / log x := by
  have hx_pos : 0 < x := by linarith
  have h_log_lo : (31 : ℝ) ≤ log x := by
    have h_power : (2 : ℝ) ^ (45 : ℕ) ≤ x :=
      (by norm_num : (2 : ℝ) ^ (45 : ℕ) ≤ 85000000000000).trans hx_lo
    have h_log := Real.log_le_log (by positivity) h_power
    rw [Real.log_pow] at h_log
    norm_num at h_log
    linarith [Real.log_two_gt_d9]
  have h_log_hi : log x ≤ 32.25 := by
    have h_log := Real.log_le_log hx_pos hx_hi
    rw [show (100000000000000 : ℝ) = 10 ^ (14 : ℕ) by norm_num, Real.log_pow,
      show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h_log
    norm_num at h_log
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h_log_pos : 0 < log x := by linarith
  have h_sqrt_lo : (9200000 : ℝ) ≤ sqrt x := by
    exact Real.le_sqrt_of_sq_le (by linarith : (9200000 : ℝ) ^ 2 ≤ x)
  have h_sqrt_pos : 0 < sqrt x := Real.sqrt_pos.mpr hx_pos
  have h_lsq : (log x) ^ 2 ≤ (32.25 : ℝ) ^ 2 :=
    pow_le_pow_left₀ h_log_pos.le h_log_hi 2
  have h_ratio : (log x) ^ 2 / (8 * π) ≤ (32.25 : ℝ) ^ 2 / (8 * 3.1415) := by
    calc
      _ ≤ (32.25 : ℝ) ^ 2 / (8 * π) :=
        div_le_div_of_nonneg_right h_lsq (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by linarith [Real.pi_gt_d4])
  have h_invlog : 1 / log x ≤ (1 : ℝ) / 31 :=
    one_div_le_one_div_of_le (by norm_num) h_log_lo
  have h_num : (log x) ^ 2 / (8 * π) + (39 / 2 : ℝ) * (1 + 1 / log x)
      < 6836e-9 * sqrt x := by
    linarith only [h_ratio, h_invlog, h_sqrt_lo]
  have h_eq : ((log x) ^ 2 / (8 * π)) / (sqrt x * log x) +
        (39 / 2 : ℝ) * (1 / log x + 1 / (log x) ^ 2) / sqrt x =
      (((log x) ^ 2 / (8 * π) + (39 / 2 : ℝ) * (1 + 1 / log x)) / sqrt x) / log x := by
    field_simp [h_log_pos.ne', h_sqrt_pos.ne', Real.pi_ne_zero]
  rw [h_eq]
  exact div_lt_div_of_pos_right ((div_lt_iff₀ h_sqrt_pos).2 h_num) h_log_pos
