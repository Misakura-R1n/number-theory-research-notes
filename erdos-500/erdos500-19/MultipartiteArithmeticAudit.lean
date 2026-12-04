import Mathlib

namespace MultipartiteArithmetic

def triplePoly (z : ℤ) : ℤ := z * (z - 1) * (z - 2)

def partCost (h w : ℤ) : ℤ := triplePoly w - 3 * h * w * (w - 1)

theorem expansion (h z : ℤ) :
    partCost h (h + z) - partCost h h + 3*z*h*(h+1) = triplePoly z := by
  unfold partCost triplePoly
  ring

private theorem triple_nonneg {x : ℤ} (hx : 0 ≤ x) : 0 ≤ triplePoly x := by
  by_cases h : x ≤ 1
  · interval_cases x <;> decide
  · unfold triplePoly
    exact mul_nonneg (mul_nonneg hx (by omega)) (by omega)

private theorem triple_mono {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    triplePoly a ≤ triplePoly b := by
  by_cases small : a ≤ 1
  · have h := triple_nonneg (x := b) (by omega)
    interval_cases a <;> simpa [triplePoly] using h
  · unfold triplePoly
    exact mul_le_mul (mul_le_mul hab (by omega) (by omega) (by omega))
      (by omega) (by omega) (mul_nonneg (by omega) (by omega))

theorem two_large_parts {x z y r : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : -y ≤ z) (hr : 0 ≤ r) (hcount : x + z - y = r)
    (ordinary : ¬ (x = 2 ∧ z = -1 ∧ y = 1)) :
    0 ≤ triplePoly x + triplePoly z + triplePoly (y + 1) := by
  by_cases positive : 0 ≤ z
  · linarith [triple_nonneg hx, triple_nonneg positive,
        triple_nonneg (x := y+1) (by omega)]
  by_cases one : z = -1
  · subst z
    have pos : 3 ≤ x ∨ 3 ≤ y+1 := by omega
    have tn := triple_nonneg hx
    have un := triple_nonneg (x := y+1) (by omega)
    rcases pos with p | p
    · have h := triple_mono (a := 3) (by decide) p
      norm_num [triplePoly] at h ⊢
      linarith [show 0 ≤ (y+1)*((y+1)-1)*((y+1)-2) from un]
    · have h := triple_mono (a := 3) (by decide) p
      norm_num [triplePoly] at h ⊢
      linarith [show 0 ≤ x*(x-1)*(x-2) from tn]
  · let u := -z
    have hu : 2 ≤ u := by dsimp [u]; omega
    have hx' := triple_mono (a := 2*u) (b := x) (by omega) (by dsimp [u]; omega)
    have hy' := triple_mono (a := u+1) (b := y+1) (by omega) (by dsimp [u]; omega)
    have cert : 0 ≤ triplePoly (2*u) + triplePoly (-u) + triplePoly (u+1) := by
      let v := u-2
      have hv : 0 ≤ v := by dsimp [v]; omega
      have he : triplePoly (2*u) + triplePoly (-u) + triplePoly (u+1) =
          8*v^3 + 33*v^2 + 37*v + 6 := by dsimp [v,triplePoly]; ring
      rw [he]
      positivity
    have hzu : z = -u := by dsimp [u]; ring
    rw [hzu]
    linarith

theorem split_loss (u r e : ℤ) (hu : 0 ≤ u) (hr : 0 ≤ r)
    (he : e = 0 ∨ e = 1) (hx : 1 ≤ 2*u+r-e) :
    -24 ≤ triplePoly (2*u+r-e) - triplePoly (u+2) - triplePoly (u-e+2) := by
  rcases he with he | he <;> subst e
  · have h := triple_mono (a := 2*u) (b := 2*u+r-0) (by omega) (by omega)
    have v : -24 ≤ triplePoly (2*u) - triplePoly (u+2) - triplePoly (u-0+2) := by
      by_cases small : u ≤ 2
      · interval_cases u <;> decide
      · have nonneg : 0 ≤ u^2*(u-3) := mul_nonneg (sq_nonneg _) (by omega)
        unfold triplePoly
        nlinarith
    linarith
  · by_cases zero : u = 0
    · subst u
      have h := triple_nonneg (x := 2*0+r-1) (by omega)
      norm_num [triplePoly] at h ⊢
      linarith
    have h := triple_mono (a := 2*u-1) (b := 2*u+r-1) (by omega) (by omega)
    have v : -24 ≤ triplePoly (2*u-1) - triplePoly (u+2) - triplePoly (u-1+2) := by
      by_cases small : u ≤ 3
      · interval_cases u <;> decide
      · let j := u-4
        have hj : 0 ≤ j := by dsimp [j]; omega
        have iden : triplePoly (2*u-1)-triplePoly (u+2)-triplePoly (u-1+2)
            = 6*j^3+45*j^2+93*j+30 := by dsimp [j,triplePoly]; ring
        rw [iden]
        have hpos : 0 ≤ 6*j^3+45*j^2+93*j+30 := by positivity
        omega
    linarith

end MultipartiteArithmetic

#print axioms MultipartiteArithmetic.expansion
#print axioms MultipartiteArithmetic.two_large_parts
#print axioms MultipartiteArithmetic.split_loss