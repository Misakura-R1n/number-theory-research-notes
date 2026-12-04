import Mathlib

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace CubicFourier

abbrev Quad (T : Type*) := (T × T) × (T × T)

def fourSum {T : Type*} (L : T → ℤ) (q : Quad T) : ℤ :=
  (L q.1.1 + L q.1.2) + (L q.2.1 + L q.2.2)

private noncomputable def character (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ))

private lemma character_add (k l : ℤ) (t : ℝ) :
    character (k + l) t = character k t * character l t := by
  unfold character
  rw [← Complex.exp_add, Int.cast_add]
  congr 1
  ring

private lemma character_conj (k : ℤ) (t : ℝ) :
    conj (character k t) = character (-k) t := by
  unfold character
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

private lemma character_integral (k : ℤ) :
    (∫ t in (0:ℝ)..1, character k t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [character]
  · have hc : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero) (by exact_mod_cast hk)
    simp only [character, ite_eq_right hk]
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [mul_comm (2 * (Real.pi : ℂ) * Complex.I) _, Complex.exp_int_mul_two_pi_mul_I]
    simp

private lemma product_sum {U V : Type*} [Fintype U] [Fintype V]
    (f : U → ℤ) (g : V → ℤ) (t : ℝ) :
    (∑ u, character (f u) t) * (∑ v, character (g v) t) =
      ∑ q : U × V, character (f q.1 + g q.2) t := by
  rw [Fintype.sum_prod_type]
  simp only [character_add, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma fourth {T : Type*} [Fintype T] (L : T → ℤ) (t : ℝ) :
    (∑ i, character (L i) t) ^ 4 = ∑ q : Quad T, character (fourSum L q) t := by
  let P : T × T → ℤ := fun q => L q.1 + L q.2
  have h : (∑ i, character (L i) t) ^ 2 = ∑ q, character (P q) t := by
    simpa [pow_two, P] using product_sum L L t
  calc
    _ = (∑ i, character (L i) t) ^ 2 * (∑ i, character (L i) t) ^ 2 := by ring
    _ = _ := by rw [h]; exact product_sum P P t

private lemma eighth {T : Type*} [Fintype T] (L : T → ℤ) (t : ℝ) :
    ((‖∑ i, character (L i) t‖ ^ 8 : ℝ) : ℂ) =
      ∑ q : Quad T × Quad T, character (fourSum L q.1 - fourSum L q.2) t := by
  let z := ∑ i, character (L i) t
  change ((‖z‖ ^ 8 : ℝ) : ℂ) = _
  calc
    _ = ((‖z‖ : ℂ) ^ 2) ^ 4 := by push_cast; ring
    _ = (z * conj z) ^ 4 := by rw [Complex.mul_conj']
    _ = z ^ 4 * conj (z ^ 4) := by rw [mul_pow, map_pow]
    _ = _ := by
      change (∑ i, character (L i) t) ^ 4 * conj ((∑ i, character (L i) t) ^ 4) = _
      rw [fourth, map_sum]
      simp only [character_conj]
      simpa only [sub_eq_add_neg] using product_sum (fourSum L) (fun q => -fourSum L q) t

theorem eighthMoment_eq_energy {T : Type*} [Fintype T] (L : T → ℤ) :
    (∫ t in (0:ℝ)..1, ‖∑ i, Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (L i : ℂ) * (t : ℂ))‖ ^ 8) =
      ((Finset.univ.filter fun q : Quad T × Quad T =>
        fourSum L q.1 = fourSum L q.2).card : ℝ) := by
  classical
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  change (∫ t in (0:ℝ)..1, ((‖∑ i, character (L i) t‖ ^ 8 : ℝ) : ℂ)) = _
  simp_rw [eighth]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [character_integral, sub_eq_zero]
    simp [Finset.sum_boole]
  · intro q _
    apply Continuous.intervalIntegrable
    unfold character
    fun_prop

end CubicFourier
