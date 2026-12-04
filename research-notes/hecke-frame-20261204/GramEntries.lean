import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators InnerProductSpace

namespace MomentRepair

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An entrywise approximation to a scalar Gram matrix gives an explicit lower frame bound. -/
theorem frame_of_entries (s : Finset ι) (u : ι → EuclideanSpace ℝ κ)
    (w : ι → ℝ) (W ε : ℝ) (hε : 0 ≤ ε)
    (entries : ∀ i j : κ, |(∑ p ∈ s, w p * u p i * u p j) -
      (if i = j then W else 0)| ≤ ε) (v : EuclideanSpace ℝ κ) :
    (W - Fintype.card κ * ε) * ‖v‖ ^ 2 ≤ ∑ p ∈ s, w p * ⟪u p, v⟫_ℝ ^ 2 := by
  classical
  let G (i j : κ) := ∑ p ∈ s, w p * u p i * u p j
  let D (i j : κ) := if i = j then W else 0
  have per (i j : κ) :
      v i * v j * D i j ≤ v i * v j * G i j + ε * (v i ^ 2 + v j ^ 2) / 2 := by
    have hdiff : |D i j - G i j| ≤ ε := by simpa [D, G, abs_sub_comm] using entries i j
    have h := (le_abs_self (v i * v j * (D i j - G i j))).trans_eq (abs_mul _ _)
    have hle := mul_le_mul_of_nonneg_left hdiff (abs_nonneg (v i * v j))
    rw [abs_mul] at hle
    rw [abs_mul (v i) (v j)] at h
    have hh : 2 * |v i| * |v j| ≤ v i ^ 2 + v j ^ 2 := by
      nlinarith only [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    have hcross := mul_le_mul_of_nonneg_left hh hε
    nlinarith only [h, hle, hcross]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => per i j))
  have diag : (∑ i : κ, ∑ j : κ, v i * v j * D i j) = W * ∑ i, v i ^ 2 := by
    simp [D, Finset.mul_sum, pow_two, mul_comm]
  have err : (∑ i : κ, ∑ j : κ, ε * (v i ^ 2 + v j ^ 2) / 2) =
      (Fintype.card κ : ℝ) * ε * ∑ i, v i ^ 2 := by
    simp only [mul_add, add_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have expand : (∑ p ∈ s, w p * ⟪u p, v⟫_ℝ ^ 2) =
      ∑ i : κ, ∑ j : κ, v i * v j * G i j := by
    calc
      _ = ∑ p ∈ s, ∑ i : κ, ∑ j : κ, v i * v j * (w p * u p i * u p j) := by
        apply Finset.sum_congr rfl
        intro p _
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two,
          Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i : κ, ∑ p ∈ s, ∑ j : κ, v i * v j * (w p * u p i * u p j) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp [G, Finset.mul_sum]
  simp only [Finset.sum_add_distrib] at bound
  rw [diag, err] at bound
  rw [expand, EuclideanSpace.real_norm_sq_eq]
  linarith only [bound]

end MomentRepair
