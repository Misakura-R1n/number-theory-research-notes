import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith

open Finset

namespace PrimitiveComponent

private theorem two_power_sigma (k : ℕ) :
    (2 ^ k).divisors.sum id + 1 = 2 ^ (k + 1) := by
  change (∑ d ∈ (2 ^ k : ℕ).divisors, d) + 1 = _
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ, pow_succ (2 : ℕ) (k + 1)]
    omega

theorem even_component (n : ℕ) (hn : 0 < n) (he : 2 ∣ n)
    (hnd : 2 * n ≤ n.divisors.sum id)
    (hprim : ∀ d : ℕ, d ∣ n → d < n → d.divisors.sum id < 2 * d) :
    2 ∈ n.primeFactors ∧ 2 ^ (n.factorization 2 + 1) < ∏ q ∈ n.primeFactors, q := by
  classical
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, hn.ne'⟩
  refine ⟨htwo, ?_⟩
  obtain ⟨p, hp, hp2⟩ : ∃ p ∈ n.primeFactors, p ≠ 2 := by
    by_contra! heq
    have hs : n.primeFactors = {2} := by
      ext q
      simp only [Finset.mem_singleton]
      exact ⟨fun h => heq q h, fun h => h ▸ htwo⟩
    have hn' := Nat.prod_primeFactors_pow_factorization hn.ne'
    rw [hs] at hn'
    simp only [prod_singleton] at hn'
    have hsigma := two_power_sigma (n.factorization 2)
    rw [← hn', pow_succ] at hsigma
    omega
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hc := (Nat.coprime_primes Nat.prime_two hprime).mpr (Ne.symm hp2)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.prime_two.factorization_pos_of_dvd hn.ne' he).ne'
  have hdk : 2 ^ (k+1) ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
  have hdp := (hc.pow_left (k+1)).mul_dvd_of_dvd_of_dvd hdk hpd
  have hpos : 0 < 2 ^ k * p := Nat.mul_pos (Nat.pow_pos (by decide)) hprime.pos
  have hdbl : 2 * (2 ^ k * p) ∣ n := by simpa [pow_succ', Nat.mul_assoc] using hdp
  have hdl : 2 * (2 ^ k * p) ≤ n := Nat.le_of_dvd hn hdbl
  have hd : 2 ^ k * p ∣ n := dvd_trans (dvd_mul_left _ _) hdbl
  have hdef := hprim _ hd (by omega)
  have hsigma := (hc.pow_left k).sum_divisors_mul
  have hsp : p.divisors.sum id = p + 1 := by
    simp [Nat.Prime.divisors hprime, hprime.ne_one.symm, Nat.add_comm]
  change (2 ^ k * p).divisors.sum id = (2 ^ k).divisors.sum id * p.divisors.sum id at hsigma
  rw [hsigma,hsp] at hdef
  have ht := two_power_sigma k
  have hlarge : 2 ^ (k+1) ≤ p := by
    rw [pow_succ] at ht ⊢
    nlinarith only [ht,hdef,congrArg (fun a : ℕ => a * p) ht]
  have hstrict : 2 ^ (k+1) < p := by
    refine lt_of_le_of_ne hlarge ?_
    intro hh
    have : 2 ∣ p := hh ▸ dvd_pow_self 2 (by omega : k+1 ≠ 0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp this).symm
  have hsub : ({2,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact htwo
    · exact hp
  have hrad : 2 * p ≤ ∏ q ∈ n.primeFactors, q := by
    have hmono := Finset.prod_le_prod_of_subset_of_one_le (f := fun q : ℕ => q) hsub
      (fun q hq _ => Nat.succ_le_of_lt (Nat.prime_of_mem_primeFactors hq).pos)
    simpa [Ne.symm hp2] using hmono
  rw [hk,pow_succ']
  omega

theorem even_witness (n : ℕ) (hn : 0 < n) (he : 2 ∣ n)
    (hnd : 2 * n ≤ n.divisors.sum id)
    (hprim : ∀ d : ℕ, d ∣ n → d < n → d.divisors.sum id < 2 * d) :
    ∃ p ∈ n.primeFactors, p ^ (n.factorization p + 1) < 2 * (∏ q ∈ n.primeFactors, q) := by
  obtain ⟨ht,hr⟩ := even_component n hn he hnd hprim
  exact ⟨2,ht,by omega⟩

end PrimitiveComponent
