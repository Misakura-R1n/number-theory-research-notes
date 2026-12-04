import Gain

namespace PrimitiveComponent

theorem gain_antitone_exponent {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hab : a ≤ b) :
    deletionGain p b ≤ deletionGain p a := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℚ) < p := lt_trans (by decide) hp1
  have hx := one_lt_pow₀ hp1 ha.ne'
  have hxy : (p : ℚ)^a ≤ p^b := pow_le_pow_right₀ hp1.le hab
  unfold deletionGain
  exact add_le_add (le_refl 1) (div_le_div_of_nonneg_left (sub_nonneg.mpr hp1.le)
    (mul_pos hp0 (sub_pos.mpr hx)) (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy 1) hp0.le))

private theorem index_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < n.abundancyIndex := by
  have h := Nat.abundancyIndex_le_of_dvd hn.ne' (one_dvd n)
  exact lt_of_lt_of_le (by norm_num [Nat.abundancyIndex]) h

theorem gain_le_of_larger_deletion {N p l : ℕ} (hp : p ∈ N.primeFactors)
    (hl : l ∈ N.primeFactors) (hm : (N/l).abundancyIndex ≤ (N/p).abundancyIndex) :
    deletionGain p (N.factorization p) ≤ deletionGain l (N.factorization l) := by
  obtain ⟨hpp, hpd, hn⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hlp, hld, _⟩ := Nat.mem_primeFactors.mp hl
  have hlpos := index_pos_of_pos (Nat.div_pos (Nat.le_of_dvd hn.bot_lt hld) hlp.pos)
  have hppos := index_pos_of_pos (Nat.div_pos (Nat.le_of_dvd hn.bot_lt hpd) hpp.pos)
  have ratio {q : ℕ} (hq : q ∈ N.primeFactors) (hz : 0 < (N/q).abundancyIndex) :
      deletionGain q (N.factorization q) = N.abundancyIndex / (N/q).abundancyIndex := by
    apply (eq_div_iff hz.ne').mpr
    simpa [mul_comm] using (index_eq_deleted_mul_gain hq).symm
  rw [ratio hp hppos, ratio hl hlpos]
  exact div_le_div_of_nonneg_left (index_pos_of_pos hn.bot_lt).le hlpos hm

theorem max_deletion_static_bound {N w p b : ℕ} (hw : 0 < w) (hwN : w ∣ N)
    (hp : p ∈ N.primeFactors) (hpb : N.factorization p ≤ b+1)
    (hmax : ∀ l ∈ N.primeFactors, (N/l).abundancyIndex ≤ (N/p).abundancyIndex) :
    ∀ l ∈ w.primeFactors, (w/l).abundancyIndex * (p^(b+1)).abundancyIndex ≤
        w.abundancyIndex * (p^b).abundancyIndex := by
  intro l hl
  obtain ⟨hpp, hpd, hn⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hlp, hld, _⟩ := Nat.mem_primeFactors.mp hl
  have hlN := Nat.primeFactors_mono hwN hn hl
  have hval := ((Nat.factorization_le_iff_dvd hw.ne' hn).mpr hwN) l
  have hgain := (gain_antitone_exponent hpp (hpp.factorization_pos_of_dvd hn hpd) hpb).trans
    ((gain_le_of_larger_deletion hp hlN (hmax l hlN)).trans
     (gain_antitone_exponent hlp (hlp.factorization_pos_of_dvd hw.ne' hld) hval))
  have hd := index_pos_of_pos (Nat.div_pos (Nat.le_of_dvd hw hld) hlp.pos)
  have hpow := index_pos_of_pos (pow_pos hpp.pos b)
  rw [gain_at_prime_power hpp b, index_eq_deleted_mul_gain hl]
  calc
    _ = ((w/l).abundancyIndex * (p^b).abundancyIndex) * deletionGain p (b+1) := by ring
    _ ≤ ((w/l).abundancyIndex * (p^b).abundancyIndex) *
        deletionGain l (w.factorization l) := mul_le_mul_of_nonneg_left hgain (mul_nonneg hd.le hpow.le)
    _ = _ := by ring

end PrimitiveComponent
