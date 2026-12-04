import TwistInput

open Filter Finset
open scoped BigOperators

namespace ThornerRange

/-- An unweighted prime number theorem for growing symmetric powers and the eight
Dirichlet characters modulo thirty. -/
def ThornerEstimate : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, ∀ j : ℕ, 0 < j → (j:ℝ)^8 ≤ 16^8 * Real.log t →
    ∀ χ : DirichletCharacter ℂ 30, ‖∑ p ∈ range t, TwistInput.coeff χ j p‖ ≤
      (t:ℝ)/(Real.log t)^2

theorem prefix_of_estimate (H : ThornerEstimate) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n → TwistInput.PrefixThrough n (4*FrozenHecke.order n) := by
  obtain ⟨T, hT⟩ := H
  let z (n : ℕ) := (Real.log (n:ℝ))^(1/8:ℝ)
  have hzInf : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/8:ℝ))).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hzInf.eventually_ge_atTop 16)
  refine ⟨max 9 (max (3*T) N), ?_⟩
  intro n hn _ j hj hjm χ t ht
  obtain ⟨htlo,hthi⟩ := mem_Icc.mp ht
  have ht3 : 3 ≤ t := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : (t:ℝ) ≤ n := by exact_mod_cast (show t ≤ n by omega)
  have hnt : (n:ℝ) ≤ 3*t := by exact_mod_cast (show n ≤ 3*t by omega)
  have ht3' : 3 ≤ (t:ℝ) := by exact_mod_cast ht3
  have hlt : 0 < Real.log (t:ℝ) := Real.log_pos (by linarith)
  have hln : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hnlog : Real.log (n:ℝ) ≤ 2*Real.log (t:ℝ) := by
    have hsq : (n:ℝ) ≤ (t:ℝ)^2 := by
      nlinarith only [hnt, mul_le_mul_of_nonneg_right ht3' (show 0 ≤ (t:ℝ) by positivity)]
    simpa [Real.log_pow] using Real.log_le_log hn0 hsq
  have hz16 : 16 ≤ z n := hN n (by omega)
  have hz0 : 0 ≤ z n := by linarith
  have hz8 : z n ^ 8 = Real.log (n:ℝ) := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hln.le]
    norm_num
  have hdegree : (FrozenHecke.degree n:ℝ) ≤ z n := Nat.floor_le hz0
  have hjz : (j:ℝ) ≤ 8 * z n := by
    change j ≤ 4*(2*FrozenHecke.degree n) at hjm
    have hj' : (j:ℝ) ≤ 4*(2*(FrozenHecke.degree n:ℝ)) := by exact_mod_cast hjm
    linarith
  have hj8 : (j:ℝ)^8 ≤ 16^8 * Real.log (t:ℝ) := by
    have hb := pow_le_pow_left₀ (show 0 ≤ (j:ℝ) by positivity) hjz 8
    rw [mul_pow, hz8] at hb
    nlinarith only [hb, hnlog, hlt]
  have base := hT t (by omega) j hj hj8 χ
  have horder : (FrozenHecke.order n:ℝ)+1 ≤ 3*z n := by
    simp only [FrozenHecke.order, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hratio : 512*((FrozenHecke.order n:ℝ)+1)^2 ≤ Real.log (n:ℝ) := by
    have hsquare := pow_le_pow_left₀ (show 0 ≤ (FrozenHecke.order n:ℝ)+1 by positivity) horder 2
    have hz6 : 4608 ≤ z n ^ 6 :=
      (by norm_num : (4608:ℝ) ≤ 16^6).trans (pow_le_pow_left₀ (by norm_num) hz16 6)
    rw [← hz8]
    nlinarith only [hsquare, mul_le_mul_of_nonneg_right hz6 (sq_nonneg (z n))]
  have hden : (64*((FrozenHecke.order n:ℝ)+1)^2)*(2*Real.log (n:ℝ)) ≤
      (Real.log (t:ℝ))^2 := by
    have hsquare := pow_le_pow_left₀ hln.le hnlog 2
    nlinarith only [hsquare, mul_le_mul_of_nonneg_right hratio hln.le]
  refine base.trans ?_
  rw [FrozenHecke.errorBudget, div_div]
  exact (div_le_div_of_nonneg_right hs (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left hn0.le (by positivity) hden)

end ThornerRange
