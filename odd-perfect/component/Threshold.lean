import FactorBounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.FactorisationProperties

open Finset

namespace PrimitiveComponent

def floorExponent (n p : ℕ) : ℕ := Nat.log p (2 * radical n - 1)

def baseline (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p ^ floorExponent n p

theorem rad_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem floor_pos {p n : ℕ} (hp : p ∈ n.primeFactors) : 0 < floorExponent n p := by
  have hd : p ∣ radical n := Finset.dvd_prod_of_mem (fun i : ℕ => i) hp
  have hs := Nat.le_of_dvd (rad_pos n) hd
  exact Nat.log_pos (Nat.prime_of_mem_primeFactors hp).one_lt (by have := rad_pos n; omega)

theorem floor_lower (n p : ℕ) : p ^ floorExponent n p < 2 * radical n := by
  have h := rad_pos n
  have := Nat.pow_log_le_self p (by omega : 2 * radical n - 1 ≠ 0)
  unfold floorExponent
  omega

theorem floor_iff {n p a : ℕ} (hp : p.Prime) :
    floorExponent n p ≤ a ↔ 2 * radical n ≤ p ^ (a + 1) := by
  have h := rad_pos n
  have hzero : 2 * radical n - 1 ≠ 0 := by omega
  change Nat.log p (2 * radical n - 1) ≤ a ↔ _
  rw [← Nat.lt_succ_iff, Nat.log_lt_iff_lt_pow hp.one_lt hzero]
  change 2 * radical n - 1 < p ^ (a + 1) ↔ 2 * radical n ≤ p ^ (a + 1)
  omega

theorem baseline_pos (n : ℕ) : 0 < baseline n :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem baseline_factors (n p : ℕ) :
    (baseline n).factorization p = if p ∈ n.primeFactors then floorExponent n p else 0 := by
  classical
  unfold baseline
  rw [Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  calc
    _ = ∑ q ∈ n.primeFactors, if p = q then floorExponent n p else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow]
      by_cases h : p = q
      · subst q
        simp
      · simp [h]
    _ = _ := by simp

theorem baseline_support (n : ℕ) : (baseline n).primeFactors = n.primeFactors := by
  ext p
  rw [← Nat.support_factorization (baseline n), Finsupp.mem_support_iff, baseline_factors]
  by_cases h : p ∈ n.primeFactors <;> simp [h, (fun hp => (floor_pos hp).ne')]

theorem baseline_dvd_iff {m n : ℕ} (hm : m ≠ 0) :
    baseline n ∣ m ↔ ∀ p ∈ n.primeFactors, 2 * radical n ≤ p ^ (m.factorization p + 1) := by
  rw [← Nat.factorization_le_iff_dvd (baseline_pos n).ne' hm, Finsupp.le_def]
  constructor
  · intro h p hp
    apply (floor_iff (Nat.prime_of_mem_primeFactors hp)).mp
    simpa [baseline_factors, hp] using h p
  · intro h p
    rw [baseline_factors]
    split_ifs with hp
    · exact (floor_iff (Nat.prime_of_mem_primeFactors hp)).mpr (h p hp)
    · exact Nat.zero_le _

theorem baseline_deletions_necessary {n : ℕ} (hn : 0 < n)
    (hprim : ∀ d : ℕ, d ∣ n → d < n → d.divisors.sum id < 2 * d)
    (hlarge : ∀ p ∈ n.primeFactors, 2 * radical n ≤ p ^ (n.factorization p + 1)) :
    ∀ p ∈ n.primeFactors, ((baseline n) / p).divisors.sum id < 2 * ((baseline n) / p) := by
  intro p hp
  have hd : baseline n ∣ n := (baseline_dvd_iff hn.ne').mpr hlarge
  have hbp : p ∈ (baseline n).primeFactors := by rwa [baseline_support]
  have hpdiv := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hbp)
  exact hprim _ (dvd_trans hpdiv hd) (lt_of_lt_of_le
    (Nat.div_lt_self (baseline_pos n) (Nat.prime_of_mem_primeFactors hp).one_lt)
    (Nat.le_of_dvd hn hd))

end PrimitiveComponent
