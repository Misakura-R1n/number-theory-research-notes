import Gain

namespace PrimitiveComponent

theorem pivot_limit_value {w p : ℕ} (hp : p.Prime) (hc : w.Coprime p) (b : ℕ) :
    (w*p^b).abundancyIndex * tailMultiplier p b = w.abundancyIndex * p / (p-1 : ℚ) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he := index_pow_exact hp b
  have hscaled : (p^b).abundancyIndex * ((p : ℚ)-1) * (p : ℚ)^b = (p : ℚ)^(b+1)-1 := by
    rw [he, sub_mul, pow_succ']
    field_simp
  have hy : (p : ℚ)^(b+1)-1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hp1 (by omega)).ne'
  have hi : (p^b).abundancyIndex * tailMultiplier p b = p / (p-1 : ℚ) := by
    unfold tailMultiplier
    rw [← mul_div_assoc]
    apply (div_eq_div_iff hy (sub_ne_zero.mpr hp1.ne')).mpr
    rw [← hscaled, pow_succ]
    ring
  rw [index_mul_coprime (hc.pow_right _), mul_assoc, hi, mul_div_assoc]

theorem pivot_limit_from_deletion {n w p q b X : ℕ}
    (hn : n = w*p^b*q) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) (hc : w.Coprime p) (hb : 0 < b)
    (hsmall : p^b ≤ X) (hlarge : X ≤ q^(n.factorization q))
    (hab : 2 ≤ (n/p).abundancyIndex) :
    2 * ((p : ℚ)-1) < w.abundancyIndex*p := by
  obtain ⟨hpp,hpd,hn0⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  have hw0 : w ≠ 0 := by intro h; simp [hn,h] at hn0
  have hpw := Nat.factorization_eq_zero_of_not_dvd (hpp.coprime_iff_not_dvd.mp hc.symm)
  have hpq := Nat.factorization_eq_zero_of_not_dvd (show ¬ p ∣ q from
    fun h => hne ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp h))
  have hf : n.factorization p = b := by
    rw [hn,Nat.factorization_mul (mul_ne_zero hw0 (pow_ne_zero _ hpp.ne_zero)) hqp.ne_zero,
      Nat.factorization_mul hw0 (pow_ne_zero _ hpp.ne_zero)]
    simp [hpw,hpq,hpp.factorization_self]
  have hX := (pow_pos hpp.pos b).trans_le hsmall
  have hqv := hqp.factorization_pos_of_dvd hn0 hqd
  have hcomp := (gain_le_threshold hqp hqv hX hlarge).trans_lt
    (threshold_lt_gain_mul_tail hpp hb hsmall)
  have hmu : 0 < deletionGain p b := by
    unfold deletionGain
    have h1 : 1 < (p : ℚ) := by exact_mod_cast hpp.one_lt
    have h2 : 0 < (p : ℚ)^b-1 := sub_pos.mpr (one_lt_pow₀ h1 hb.ne')
    positivity
  have hcp : 0 < (n/q).abundancyIndex := by
    have hqpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqd) hqp.pos
    have hx := Nat.abundancyIndex_le_of_dvd hqpos.ne' (one_dvd (n/q))
    simpa [Nat.abundancyIndex] using (lt_of_lt_of_le (show 0 < Nat.abundancyIndex 1 by simp [Nat.abundancyIndex]) hx)
  have hd1 := index_eq_deleted_mul_gain hp
  rw [hf] at hd1
  have h2 : 2 * deletionGain p b ≤ n.abundancyIndex := by
    rw [hd1]
    exact mul_le_mul_of_nonneg_right hab hmu.le
  have hlt : n.abundancyIndex < ((n/q).abundancyIndex * tailMultiplier p b) * deletionGain p b := by
    rw [index_eq_deleted_mul_gain hq, mul_assoc, mul_comm (tailMultiplier p b)]
    exact mul_lt_mul_of_pos_left hcomp hcp
  have hlim := (mul_lt_mul_iff_left₀ hmu).mp (h2.trans_lt hlt)
  have hquot : n/q = w*p^b := by rw [hn,Nat.mul_div_cancel _ hqp.pos]
  rw [hquot,pivot_limit_value hpp hc] at hlim
  exact (lt_div_iff₀ (sub_pos.mpr (by exact_mod_cast hpp.one_lt : (1 : ℚ) < p))).mp hlim

end PrimitiveComponent
