import Mathlib

open Finset Matrix
open scoped BigOperators

namespace HeckeMomentShadow

variable {I J : Type*} [Fintype J] [DecidableEq J]

noncomputable def gram (S : Finset I) (w : I → ℝ) (v : I → J → ℝ) :
    Matrix J J ℝ :=
  fun i j => ∑ p ∈ S, w p * v p i * v p j

theorem repaired_moment (S D : Finset I) (w : I → ℝ) (v : I → J → ℝ)
    (hG : IsUnit (gram S w v).det) (i : J) :
    let b := fun j => ∑ p ∈ D, w p * v p j
    let c := (gram S w v)⁻¹ *ᵥ b
    (∑ p ∈ S, (1 + ∑ j, v p j * c j) * w p * v p i) =
      (∑ p ∈ S, w p * v p i) + ∑ p ∈ D, w p * v p i := by
  let b := fun j => ∑ p ∈ D, w p * v p j
  let c := (gram S w v)⁻¹ *ᵥ b
  change (∑ p ∈ S, (1 + ∑ j, v p j * c j) * w p * v p i) =
    (∑ p ∈ S, w p * v p i) + b i
  have hc : gram S w v *ᵥ c = b := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  have hi := congrFun hc i
  change (∑ j, (∑ p ∈ S, w p * v p i * v p j) * c j) = b i at hi
  simp_rw [Finset.sum_mul] at hi
  rw [Finset.sum_comm] at hi
  calc
    _ = ∑ p ∈ S, (w p * v p i + ∑ j, w p * v p i * v p j * c j) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp_rw [mul_assoc (w p * v p i), ← Finset.mul_sum]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, hi]

end HeckeMomentShadow