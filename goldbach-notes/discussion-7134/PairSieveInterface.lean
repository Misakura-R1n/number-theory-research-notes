import Mathlib

namespace Discussion7134Pair

noncomputable def postedFactor (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem postedFactor_zero {h : ℕ} (hh : 0 < h) (he : Even h) :
    postedFactor h = 0 := by
  unfold postedFactor
  apply Finset.prod_eq_zero (i := 2)
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, hh.ne'⟩
  · norm_num

-- Even with both primes clipped at N, the proposed upper bound fails for every N ≥ 5.
theorem pair_contradiction (C : ℝ) {N : ℕ} (hN : 5 ≤ N) :
    ¬ ((((Finset.Icc 1 N).filter (fun p : ℕ =>
      p.Prime ∧ (p+2).Prime ∧ p+2 ≤ N)).card : ℝ) ≤
        C * postedFactor 2 * N / (Real.log N)^2) := by
  have hm : 3 ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
      p.Prime ∧ (p+2).Prime ∧ p+2 ≤ N) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩,
      by decide, by decide, hN⟩
  have hp := Finset.card_pos.mpr ⟨3, hm⟩
  rw [postedFactor_zero (by decide) (by decide), mul_zero, zero_mul, zero_div]
  exact not_le.mpr (by exact_mod_cast hp)

end Discussion7134Pair

#print axioms Discussion7134Pair.pair_contradiction
