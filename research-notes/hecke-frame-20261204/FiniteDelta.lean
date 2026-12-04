import FrozenHecke
import DeltaLimits

open scoped BigOperators Polynomial
open Polynomial Filter

namespace HeckeFinite

noncomputable def deltaPolynomial (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  X * ∏ j ∈ Finset.Icc 1 N, (1-X^j)^24

private theorem coeff_step {R : Type*} [CommRing R] (n N : ℕ) (h : n ≤ N) :
    (deltaPolynomial R (N+1)).coeff n = (deltaPolynomial R N).coeff n := by
  have mulstep : deltaPolynomial R (N+1) =
      deltaPolynomial R N * (1-X^(N+1))^24 := by
    rw [deltaPolynomial, Finset.prod_Icc_succ_top (by omega), deltaPolynomial, mul_assoc]
  have hdiv : (X : R[X])^(N+1) ∣ (1-X^(N+1))^24 - 1 := by
    simpa using (Commute.all (1-(X:R[X])^(N+1)) 1).sub_dvd_pow_sub_pow 24
  have ht : (X : R[X])^(N+1) ∣ deltaPolynomial R (N+1) - deltaPolynomial R N := by
    rw [mulstep, ← mul_sub_one]
    exact dvd_mul_of_dvd_right hdiv _
  have hz := X_pow_dvd_iff.mp ht n (by omega)
  simpa [sub_eq_zero, coeff_sub] using hz

theorem coeff_stable {R : Type*} [CommRing R] {n N : ℕ} (h : n ≤ N) :
    (deltaPolynomial R N).coeff n = (deltaPolynomial R n).coeff n := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hn ih => exact (coeff_step _ _ hn).trans ih

theorem coeff_eq_tau {n N : ℕ} (h : n ≤ N) :
    (deltaPolynomial ℂ N).coeff n = (FrozenHecke.tau n : ℂ) := by
  rw [coeff_stable h]
  have hm : (deltaPolynomial ℤ n).map (Int.castRingHom ℂ) = deltaPolynomial ℂ n := by
    simp [deltaPolynomial, Polynomial.map_prod]
  rw [← hm, Polynomial.coeff_map]
  rfl

theorem qExpansion_eq_frozen_tau (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n = (FrozenHecke.tau n : ℂ) := by
  apply tendsto_nhds_unique (HeckeDelta.tendsto_Q_coeff n)
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop n] with N hN
  exact (coeff_eq_tau hN).symm

end HeckeFinite
