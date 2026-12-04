import ProductMoments
import ChebyshevFeatures

open scoped BigOperators
open Finset ChebyshevFeatures

namespace HeckeFourth

private theorem recurrence (j : ℕ) (z : ℝ) :
    value (j+2) z = 2*z*value (j+1) z - value j z := by
  simp [value, Nat.cast_add]

private theorem product_difference (i j : ℕ) (z : ℝ) :
    value (i+1) z * value (j+1) z - value i z * value j z = value (i+j+2) z := by
  induction i generalizing j with
  | zero =>
    simp only [Nat.zero_add, recurrence]
    simp [value]
  | succ i ih =>
    calc
      _ = value (i+1) z * value (j+2) z - value i z * value (j+1) z := by
        rw [show i+1+1 = i+2 by omega, recurrence i z, recurrence j z]
        ring
      _ = _ := by
        have h := ih (j+1)
        convert h using 1
        congr 1
        omega

private theorem square_sum (i : ℕ) (z : ℝ) :
    value i z ^ 2 = ∑ r ∈ range (i+1), value (2*r) z := by
  induction i with
  | zero => simp [value]
  | succ i ih =>
    rw [sum_range_succ, ← ih]
    have h := product_difference i i z
    rw [show i+i+2 = 2*(i+1) by omega] at h
    nlinarith only [h]

/-- A bound for fourth moments without any pointwise bound on the real arguments. -/
theorem feature_fourth_bound {ι : Type*} (P : Finset ι) (w x : ι → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (m : ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (hm : ∀ k : ℕ, 0 < k → k ≤ 4*m →
      |∑ p ∈ P, w p * (Polynomial.Chebyshev.U ℝ k).eval (x p)| ≤ ε) :
    (∑ p ∈ P, w p * ‖feature m (x p)‖^4) ≤
      ((m:ℝ)+1)^3*(∑ p ∈ P, w p) + 2*((m:ℝ)+1)^5*ε := by
  classical
  let W := ∑ p ∈ P, w p
  let M : ℝ := (m:ℝ)+1
  have hw0 : 0 ≤ W := Finset.sum_nonneg hw
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have one (i : Fin (m+1)) :
      (∑ p ∈ P, w p * value i.val (x p)^4) ≤ M*W + 2*M^3*ε := by
    let R := Fin (i.val+1)
    let G (r s : R) := ∑ p ∈ P, w p * value (2*r.val) (x p) * value (2*s.val) (x p)
    have hsum (z : ℝ) : value i.val z ^ 2 = ∑ r : R, value (2*r.val) z := by
      exact (square_sum i.val z).trans
        (Fin.sum_univ_eq_sum_range (fun r => value (2*r) z) (i.val+1)).symm
    have hentry (r s : R) : G r s ≤ (if r=s then W else 0) + 2*M*ε := by
      have b := ProductMoments.gram_entry_bound P w x (2*m) ε he
        (fun k hk hk' => hm k hk (by omega)) (2*r.val) (2*s.val)
        (by have hr := r.isLt; have hi := i.isLt; omega)
        (by have hs := s.isLt; have hi := i.isLt; omega)
      have eq : 2*r.val = 2*s.val ↔ r = s := by
        rw [Fin.ext_iff]; omega
      change |G r s - (if 2*r.val = 2*s.val then W else 0)| ≤ ((2*m:ℕ)+1:ℝ)*ε at b
      simp only [eq] at b
      have ub := (abs_le.mp b).2
      push_cast at ub
      dsimp [M]
      nlinarith only [he, ub]
    have hexp : (∑ p ∈ P, w p * value i.val (x p)^4) = ∑ r : R, ∑ s : R, G r s := by
      calc
        _ = ∑ p ∈ P, ∑ r : R, ∑ s : R, w p * value (2*r.val) (x p) * value (2*s.val) (x p) := by
          apply sum_congr rfl
          intro p _
          rw [show value i.val (x p)^4 = (value i.val (x p)^2)^2 by ring, hsum, pow_two]
          simp only [sum_mul, mul_sum, mul_assoc]
          simp_rw [mul_comm (value _ (x p)) (value _ (x p))]
        _ = ∑ r : R, ∑ p ∈ P, ∑ s : R, w p * value (2*r.val) (x p) * value (2*s.val) (x p) :=
          Finset.sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro r _
          exact Finset.sum_comm
    rw [hexp]
    have hiM : (i.val:ℝ) + 1 ≤ M := by
      dsimp [M]; exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)
    calc
      _ ≤ ∑ r : R, ∑ s : R, ((if r=s then W else 0) + 2*M*ε) :=
        Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun s _ => hentry r s))
      _ = ((i.val:ℝ)+1)*W + ((i.val:ℝ)+1)^2*(2*M*ε) := by
        simp [sum_add_distrib, R]
        ring
      _ ≤ M*W + 2*M^3*ε := by
        have hs := pow_le_pow_left₀ (show 0 ≤ (i.val:ℝ)+1 by positivity) hiM 2
        have hq := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*M*ε by positivity)
        nlinarith only [hq, mul_le_mul_of_nonneg_right hiM hw0]
  calc
    _ ≤ ∑ p ∈ P, ∑ i : Fin (m+1), M*(w p * value i.val (x p)^4) := by
      apply sum_le_sum
      intro p hp
      have hc := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (m+1))))
          (f := fun i => value i.val (x p)^2)
      simp only [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
        ← pow_mul] at hc
      have hn : ‖feature m (x p)‖^2 = ∑ i : Fin (m+1), value i.val (x p)^2 := by
        simp [EuclideanSpace.real_norm_sq_eq, feature_apply]
      rw [show ‖feature m (x p)‖^4 = (‖feature m (x p)‖^2)^2 by ring, hn]
      calc
        _ ≤ w p * (M * ∑ i : Fin (m+1), value i.val (x p)^4) :=
          mul_le_mul_of_nonneg_left hc (hw p hp)
        _ = _ := by simp only [mul_sum]; apply sum_congr rfl; intro; intros; ring
    _ = ∑ i : Fin (m+1), M * ∑ p ∈ P, w p * value i.val (x p)^4 := by
      rw [Finset.sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ _i : Fin (m+1), M * (M*W + 2*M^3*ε) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (one i) hM)
    _ = _ := by simp [M, W]; ring

end HeckeFourth
