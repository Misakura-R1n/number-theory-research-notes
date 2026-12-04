import FourierEnergy
import MixedCount
import PairCollision
import PairFiber
import SumsetEnergy

open Finset MeasureTheory
open scoped Pointwise

namespace CubicSumset

private theorem joint_eq (P : Polynomial ℤ) (A : Finset ℕ) :
    CubicSumsetEnergy.jointEnergy A (fun n => P.eval (n : ℤ)) =
    MixedCount.overlap (PairFiber.wt P (A := A)) PairFiber.lin := by
  unfold CubicSumsetEnergy.jointEnergy MixedCount.overlap
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro q _
  apply and_congr_right
  intro _
  simp only [CubicSumsetEnergy.firstSum, PairFiber.lin, ← Nat.cast_add (R := ℤ), Nat.cast_inj]

theorem energy_bound (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Icc 1 M →
      (CubicSumsetEnergy.energy A (fun n => P.eval (n : ℤ)) : ℝ) ≤
        C * (M : ℝ)^ε * ((A+A).card : ℝ) * (A.card : ℝ)^4 := by
  obtain ⟨C₀,hC₀,h₀⟩ := PairCollision.bound P hP (ε/2) (half_pos hε)
  obtain ⟨C₁,hC₁,h₁⟩ := PairFiber.uniform P hP ε hε
  refine ⟨C₀^2 + C₁, by positivity, ?_⟩
  intro M hM A hA
  let Z : ℝ := (A.card : ℝ)
  have hMpos : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hb := MixedCount.overlap_bound (D := (↥A) × (↥A)) (PairFiber.wt P) PairFiber.lin
    (C₁ * (M:ℝ)^ε) (by positivity) (h₁ M hM A hA)
  have hs : (MixedCount.single (PairFiber.wt P (A := A)) : ℝ)^2 ≤
      (C₀ * (M:ℝ)^(ε/2) * Z^2)^2 :=
    pow_le_pow_left₀ (by positivity) (h₀ M hM A hA) 2
  have hpow : ((M:ℝ)^(ε/2))^2 = (M:ℝ)^ε := by
    rw [pow_two, ← Real.rpow_add hMpos]; congr 1; ring
  have hmain : (CubicSumsetEnergy.jointEnergy A (fun n => P.eval (n:ℤ)) : ℝ) ≤
      (C₀^2 + C₁) * (M:ℝ)^ε * Z^4 := by
    rw [joint_eq]
    apply hb.trans
    apply le_trans (add_le_add hs le_rfl)
    simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
    rw [mul_pow, mul_pow, hpow]
    dsimp only [Z]
    exact le_of_eq (by ring)
  calc
    _ ≤ ((A+A).card : ℝ) * CubicSumsetEnergy.jointEnergy A (fun n => P.eval (n:ℤ)) := by
      exact_mod_cast CubicSumsetEnergy.energy_le_sumset_mul_jointEnergy A (fun n => P.eval (n:ℤ))
    _ ≤ ((A+A).card : ℝ) * ((C₀^2 + C₁) * (M:ℝ)^ε * Z^4) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

noncomputable def moment (P : Polynomial ℤ) (A : Finset ℕ) : ℝ :=
  ∫ t in (0:ℝ)..1, ‖∑ n ∈ A, Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))‖^8

theorem moment_eq (P : Polynomial ℤ) (A : Finset ℕ) :
    moment P A = CubicSumsetEnergy.energy A (fun n => P.eval (n:ℤ)) := by
  classical
  let f (t : ℝ) (n : ℕ) := Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))
  have he (t : ℝ) : (∑ i : ↥A, f t i.val) = ∑ n ∈ A, f t n :=
    Finset.sum_coe_sort A (f t)
  change (∫ t in (0:ℝ)..1, ‖∑ n ∈ A, f t n‖^8) = _
  simp_rw [← he]
  exact CubicFourier.eighthMoment_eq_energy (T := ↥A) (fun n => P.eval (n.val : ℤ))

theorem moment_bound (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Icc 1 M →
      moment P A ≤ C * (M : ℝ)^ε * ((A+A).card : ℝ) * (A.card : ℝ)^4 := by
  simpa only [moment_eq] using energy_bound P hP ε hε

theorem frozen_bound_for_small_sumset (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Icc 1 M →
      ((A+A).card : ℝ) ≤ K * ((M:ℝ)^(7/8:ℝ) + A.card) →
      moment P A ≤ C * (M:ℝ)^ε * ((M:ℝ)^(7/8:ℝ) * (A.card:ℝ)^4 + (A.card:ℝ)^5) := by
  obtain ⟨C,hC,h⟩ := moment_bound P hP ε hε
  refine ⟨C*K, mul_pos hC hK, ?_⟩
  intro M hM A hA hS
  apply (h M hM A hA).trans
  calc
    _ ≤ C * (M:ℝ)^ε * (K * ((M:ℝ)^(7/8:ℝ) + A.card)) * (A.card:ℝ)^4 := by
      gcongr
    _ = _ := by ring

end CubicSumset
