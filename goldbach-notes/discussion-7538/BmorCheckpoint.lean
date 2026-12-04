import Mathlib

namespace BmorCheckpoint

noncomputable def psi (q a n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = a % q),
    ArithmeticFunction.vonMangoldt k

theorem psi_mono (q a : ℕ) : Monotone (psi q a) := by
  intro m n hmn
  unfold psi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  · intro k _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

/-- The two endpoint inequalities suffice everywhere in the block. -/
theorem between_checkpoints {q a u n v : ℕ}
    (hq : 3 ≤ q) (hQ : q ≤ 105) (hu : 8000000000 ≤ u)
    (hun : u ≤ n) (hnv : n ≤ v) (hstep : v - u ≤ 20000 * q.totient)
    (hlo : (u : ℝ) / q.totient - 1.745 * √(u : ℝ) ≤ psi q a u)
    (hhi : psi q a v ≤ (v : ℝ) / q.totient + 1.745 * √(v : ℝ)) :
    |psi q a n - (n : ℝ) / q.totient| ≤ 2 * √(n : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hφle : (q.totient : ℝ) ≤ 105 := by
    exact_mod_cast (Nat.totient_le q).trans hQ
  have hs : (v : ℝ) - u ≤ 20000 * (q.totient : ℝ) := by
    apply (sub_le_iff_le_add).2
    exact_mod_cast (show v ≤ 20000 * q.totient + u by omega)
  have hun' : (u : ℝ) ≤ n := by exact_mod_cast hun
  have hnv' : (n : ℝ) ≤ v := by exact_mod_cast hnv
  have hleft : (n : ℝ) / q.totient - (u : ℝ) / q.totient ≤ 20000 := by
    rw [← sub_div, div_le_iff₀ hφ]; linarith
  have hright : (v : ℝ) / q.totient - (n : ℝ) / q.totient ≤ 20000 := by
    rw [← sub_div, div_le_iff₀ hφ]; linarith
  have hu' : (8000000000 : ℝ) ≤ u := by exact_mod_cast hu
  have hroot : (80000 : ℝ) ≤ √(u : ℝ) := by
    apply Real.le_sqrt_of_sq_le; linarith
  have hrootn := Real.sqrt_le_sqrt hun'
  have hrootv : √(v : ℝ) ≤ √(u : ℝ) + 20 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith only [hs, hφle, hroot, Real.sq_sqrt (Nat.cast_nonneg u)]
  have hlow := (hlo.trans (psi_mono q a hun))
  have hhigh := (psi_mono q a hnv).trans hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms between_checkpoints

end BmorCheckpoint
