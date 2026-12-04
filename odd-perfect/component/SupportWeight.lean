import Construction

open scoped BigOperators
namespace PrimitiveComponent

def componentWeight (n q : ℕ) : ℚ :=
  2 * (radical n : ℚ) / (q : ℚ) ^ (floorExponent n q + 1)

theorem counter_weight_test {n p : ℕ} (hc : counterOn n) (hp : p ∈ n.primeFactors) :
    2 * ((radical n : ℚ) - 2 * denomin n) <
      (∑ q ∈ n.primeFactors, componentWeight n q) + ((p : ℚ) - 1) * componentWeight n p := by
  have hpb : p ∈ (baseline n).primeFactors := by rwa [baseline_support]
  have hd := Nat.dvd_of_mem_primeFactors hpb
  have hpos := Nat.div_pos (Nat.le_of_dvd (baseline_pos n) hd) (Nat.prime_of_mem_primeFactors hp).pos
  have hs : (baseline n / p).primeFactors ⊆ n.primeFactors := by
    rw [← baseline_support n]
    exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (baseline_pos n).ne'
  have he := (deficient_iff_index _ hpos).mpr ((support_necessity hc).2 p hp)
  have hh := deficiency_gap_on hpos hs he
  have hw (q : ℕ) (hq : q ∈ n.primeFactors) :
      2 * (radical n : ℚ) * (1 / (q : ℚ) ^ ((baseline n / p).factorization q + 1)) =
      componentWeight n q + (if q = p then ((p : ℚ) - 1) * componentWeight n p else 0) := by
    simp only [reciprocal_after_div hpb, baseline_factors, hq, ite_true]
    by_cases hqp : q = p
    · subst q
      simp [componentWeight, div_eq_mul_inv]
      ring
    · simp [hqp, componentWeight, div_eq_mul_inv]
  have heq := Finset.sum_congr rfl hw
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at heq
  simp only [Finset.sum_ite_eq', hp, ite_true] at heq
  linarith only [hh,heq]

theorem no_counter_of_weight_enclosure {n p : ℕ} (hp : p ∈ n.primeFactors) (U : ℕ → ℚ)
    (hU : ∀ q ∈ n.primeFactors, componentWeight n q ≤ U q)
    (hbudget : (∑ q ∈ n.primeFactors, U q) + ((p : ℚ) - 1) * U p ≤
      2 * ((radical n : ℚ) - 2 * denomin n)) : ¬counterOn n := by
  intro hc
  have hsum := Finset.sum_le_sum hU
  have hp1 : 1 ≤ (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  have hterm := mul_le_mul_of_nonneg_left (hU p hp) (sub_nonneg.mpr hp1)
  exact (not_lt_of_ge (le_trans (add_le_add hsum hterm) hbudget)) (counter_weight_test hc hp)

end PrimitiveComponent


