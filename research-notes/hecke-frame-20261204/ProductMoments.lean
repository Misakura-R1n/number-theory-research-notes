import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic

open Finset Polynomial
open scoped BigOperators

namespace ProductMoments

private noncomputable def u (x : ℝ) (n : ℕ) : ℝ := (Chebyshev.U ℝ n).eval x

private theorem u_zero (x : ℝ) : u x 0 = 1 := by simp [u]

private theorem u_one (x : ℝ) : u x 1 = 2*x := by simp [u]

private theorem recur (x : ℝ) (n : ℕ) : u x (n+2) = 2*x*u x (n+1) - u x n := by
  simp [u]

private theorem product_step (x : ℝ) (i j : ℕ) :
    u x (i+1) * u x (j+1) - u x i * u x j = u x (i+j+2) := by
  induction i generalizing j with
  | zero => simp only [Nat.zero_add, u_one, u_zero, one_mul, recur]
  | succ i ih =>
    calc
      _ = u x (i+1) * u x (j+2) - u x i * u x (j+1) := by
        rw [show i+1+1 = i+2 by omega, recur x i, recur x j]
        ring
      _ = _ := by
        have h := ih (j+1)
        convert h using 1
        congr 1
        omega

/-- A uniform bound for the nonconstant Chebyshev moments controls every entry
of the weighted Gram matrix. The diagonal main term is the total weight. -/
theorem gram_entry_bound {ι : Type*} (P : Finset ι) (w x : ι → ℝ)
    (m : ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (hm : ∀ k : ℕ, 0 < k → k ≤ 2*m →
      |∑ p ∈ P, w p * (Chebyshev.U ℝ k).eval (x p)| ≤ ε)
    (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
    |(∑ p ∈ P, w p * (Chebyshev.U ℝ i).eval (x p) * (Chebyshev.U ℝ j).eval (x p))
      - (if i = j then ∑ p ∈ P, w p else 0)| ≤ ((m:ℝ)+1)*ε := by
  let A : ℕ → ℝ := fun k => ∑ p ∈ P, w p * u (x p) k
  let G : ℕ → ℕ → ℝ := fun a b => ∑ p ∈ P, w p * u (x p) a * u (x p) b
  let W := ∑ p ∈ P, w p
  have A0 : A 0 = W := by simp [A, u_zero, W]
  have G0 (b : ℕ) : G 0 b = A b := by simp [G, A, u_zero]
  have G0' (a : ℕ) : G a 0 = A a := by simp [G, A, u_zero]
  have recursion (a b : ℕ) : G (a+1) (b+1) = G a b + A (a+b+2) := by
    dsimp [G, A]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    linear_combination w p * (product_step (x p) a b)
  have result (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
      |G a b - (if a = b then W else 0)| ≤ ((a:ℝ)+1)*ε := by
    induction a generalizing b with
    | zero =>
      rw [G0]
      rcases b with _ | b
      · simp [A0, he]
      · have hbnd := hm (b+1) (by omega) (by omega)
        change |A (b+1)| ≤ ε at hbnd
        simpa using hbnd
    | succ a ih =>
      rcases b with _ | b
      · simp only [G0', Nat.succ_ne_zero, ite_false, sub_zero]
        have h := hm (a+1) (by omega) (by omega)
        change |A (a+1)| ≤ ε at h
        refine h.trans ?_
        nlinarith [show 0 ≤ (a:ℝ) by positivity]
      · rw [recursion]
        simp only [Nat.succ.injEq]
        have h1 := ih b (by omega) (by omega)
        have h2 := hm (a+b+2) (by omega) (by omega)
        change |A (a+b+2)| ≤ ε at h2
        calc
          _ = |(G a b - (if a = b then W else 0)) + A (a+b+2)| := by ring_nf
          _ ≤ |G a b - (if a = b then W else 0)| + |A (a+b+2)| := abs_add_le _ _
          _ ≤ ((a:ℝ)+1)*ε + ε := add_le_add h1 h2
          _ = _ := by push_cast; ring
  have hcast : (i:ℝ) ≤ (m:ℝ) := by exact_mod_cast hi
  exact (result i j hi hj).trans <|
    mul_le_mul_of_nonneg_right (by linarith only [hcast]) he

end ProductMoments