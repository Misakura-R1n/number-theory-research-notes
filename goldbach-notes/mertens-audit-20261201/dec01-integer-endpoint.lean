import Mathlib

open Filter Topology Set
open scoped BigOperators

namespace MertensEndpoint

theorem integer_upper_of_strict_upper (s : ℕ → ℝ) (f : ℝ → ℝ)
    (a : ℝ) (h : ∀ y : ℝ, a < y → s ⌈y⌉₊ ≤ f y)
    (n : ℕ) (hn : a ≤ n) (hf : ContinuousAt f (n : ℝ)) :
    s (n + 1) ≤ f n := by
  apply ge_of_tendsto (hf.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto f (𝓝[>] (n : ℝ)) (𝓝 (f n)))
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one (n : ℝ))] with y hy
  have hc : ⌈y⌉₊ = n + 1 := by
    apply (Nat.ceil_eq_iff (Nat.succ_ne_zero n)).mpr
    simpa using And.intro hy.1 hy.2.le
  simpa only [hc] using h y (lt_of_le_of_lt hn hy.1)

theorem prime_sum_at_integer (C : ℝ) (n : ℕ) (hn : (10 : ℕ)^15 < n)
    (hr : ∀ x : ℝ, (10 : ℝ)^15 < x →
      (∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / p) ≤
        Real.log (Real.log x) + C + 6836e-9 / Real.log x) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, (1 : ℝ) / p) ≤
      Real.log (Real.log n) + C + 6836e-9 / Real.log n := by
  have hx : (10 : ℝ)^15 < n := by exact_mod_cast hn
  have hpos : 1 < (n : ℝ) := lt_trans (by norm_num) hx
  have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hpos).ne'
  apply integer_upper_of_strict_upper
    (fun k => ∑ p ∈ (Finset.range k).filter Nat.Prime, (1 : ℝ) / p)
    (fun x => Real.log (Real.log x) + C + 6836e-9 / Real.log x) _ hr n hx.le
  have hl := Real.continuousAt_log (lt_trans zero_lt_one hpos).ne'
  exact (((Real.continuousAt_log hlog).comp hl).add_const C).add (continuousAt_const.div hl hlog)

end MertensEndpoint
