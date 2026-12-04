import TwistedPrimeSumGRH.MajorArcSingular

open Finset ArithmeticFunction

namespace MajorArcGRH

private theorem sqrt_mass_on_initial_segment (m : ℤ) (Q : ℕ) (hm : Even m) :
    ∑ q ∈ Icc 1 Q, gSq m q ≤ 21 * 3 ^ omegaQ Q m := by
  classical
  let D := (∏ p ∈ primesTo Q, p).divisors
  let S := Icc 1 Q
  have hpos (q : ℕ) : 0 ≤ gSq m q := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hsupp {q : ℕ} (hq : q ∈ S) (h : gS m q ≠ 0) : q ∈ D := by
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hns
      apply h
      rw [gS_apply, moebius_eq_zero_of_not_squarefree hns]
      simp
    apply Nat.mem_divisors.mpr
    refine ⟨?_, prod_primesTo_ne_zero Q⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    have hle := Nat.le_of_dvd (by omega : 0 < q) (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ = ∑ q ∈ S.filter (· ∈ D), gSq m q := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq hout
      have hz : gS m q = 0 := by
        by_contra hn
        exact hout (mem_filter.mpr ⟨hq, hsupp hq hn⟩)
      change |gS m q| * Real.sqrt q = 0
      simp [hz]
    _ ≤ ∑ q ∈ D, gSq m q := sum_le_sum_of_subset_of_nonneg
      (fun _ h => (mem_filter.mp h).2) (fun q _ _ => hpos q)
    _ = ∏ p ∈ primesTo Q, (1 + |gS m p| * Real.sqrt p) :=
      euler_sum m Q (gSq m) (isMultiplicative_gSq m)
    _ ≤ _ := rankin_prod_le m hm Q

/-- The singular-integral truncation error in PR 94, uniform in both segments. -/
theorem singular_integral_tail_rankin {Q : ℕ} (hQ : 0 < Q) (N : ℕ) (m : ℤ) (hm : Even m) :
    ∑ q ∈ Icc 1 Q, ‖mq q ^ 2 * cq q m‖ * ((q : ℝ) * N / (2 * Q)) ≤
      21 * 3 ^ omegaQ Q m * ((N : ℝ) / (2 * Real.sqrt Q)) := by
  have hs : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, gSq m q * ((N : ℝ) / (2 * Real.sqrt Q)) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
      rw [mq_sq_cq (by omega : 0 < q) m, Complex.norm_real, Real.norm_eq_abs]
      change _ ≤ (|gS m q| * Real.sqrt q) * _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hqq : (q : ℝ) ≤ Real.sqrt q * Real.sqrt Q := by
        calc
          _ = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hqQ))
            (Real.sqrt_nonneg _)
      have hscale : (q : ℝ) * N / (2 * Q) =
          ((q : ℝ) / Real.sqrt Q) * ((N : ℝ) / (2 * Real.sqrt Q)) := by
        rw [div_mul_div_comm]
        congr 1
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg Q)]
      rw [hscale]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr hqq) (by positivity)
    _ = (∑ q ∈ Icc 1 Q, gSq m q) * ((N : ℝ) / (2 * Real.sqrt Q)) :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_mass_on_initial_segment m Q hm) (by positivity)

end MajorArcGRH

#print axioms MajorArcGRH.singular_integral_tail_rankin
