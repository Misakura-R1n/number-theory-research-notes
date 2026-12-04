import Mathlib.NumberTheory.FactorisationProperties

namespace PrimitiveComponent

theorem deficient_iff_index (n : ℕ) (hn : 0 < n) :
    n.divisors.sum id < 2 * n ↔ n.abundancyIndex < 2 := by
  rw [Nat.abundancyIndex, div_lt_iff₀ (show (0 : ℚ) < n by exact_mod_cast hn)]
  exact_mod_cast Iff.rfl

theorem primitive_iff_prime_deletions (n : ℕ) (hn : 0 < n) :
    (∀ d : ℕ, d ∣ n → d < n → d.divisors.sum id < 2 * d) ↔
    ∀ p ∈ n.primeFactors, (n / p).abundancyIndex < 2 := by
  constructor
  · intro h p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos := Nat.div_pos (Nat.le_of_dvd hn hd) hprime.pos
    exact (deficient_iff_index _ hpos).mp
      (h _ (Nat.div_dvd_of_dvd hd) (Nat.div_lt_self hn hprime.one_lt))
  · intro h d hd hlt
    obtain ⟨p, hprime, hpn, hdp⟩ := Nat.exists_prime_and_dvd_and_dvd_div hd hlt.ne
    have hp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hpn, hn.ne'⟩
    have hpos := Nat.div_pos (Nat.le_of_dvd hn hpn) hprime.pos
    exact (deficient_iff_index d (Nat.pos_of_dvd_of_pos hd hn)).mpr
      ((Nat.abundancyIndex_le_of_dvd hpos.ne' hdp).trans_lt (h p hp))

end PrimitiveComponent
