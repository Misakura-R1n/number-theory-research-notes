import Pivot

open Finset

namespace PrimitiveComponent

def deletionGain (p a : ℕ) : ℚ :=
  1 + ((p : ℚ) - 1) / (p * ((p : ℚ)^a - 1))

def tailMultiplier (p a : ℕ) : ℚ :=
  (p : ℚ)^(a+1) / ((p : ℚ)^(a+1)-1)

theorem gain_eq_geometric {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    deletionGain p a = 1 + 1 / (∑ i ∈ range a, (p : ℚ)^(i+1)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hpow : (1 : ℚ) < (p : ℚ)^a := one_lt_pow₀ hp1 ha.ne'
  have hS : (∑ i ∈ range a, (p : ℚ)^(i+1)) * ((p : ℚ)-1) =
      (p : ℚ)*((p : ℚ)^a-1) := by
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, mul_assoc, geom_sum_mul]
  have hs0 : (∑ i ∈ range a, (p : ℚ)^(i+1)) ≠ 0 := by
    intro hh
    rw [hh,zero_mul] at hS
    have := mul_pos (lt_trans (by decide) hp1) (sub_pos.mpr hpow)
    linarith
  unfold deletionGain
  congr 1
  apply (div_eq_div_iff ?_ hs0).mpr
  · simpa [mul_comm] using hS
  · exact mul_ne_zero (ne_of_gt (lt_trans (by decide) hp1)) (sub_ne_zero.mpr hpow.ne')

theorem gain_at_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p^(k+1)).abundancyIndex = (p^k).abundancyIndex * deletionGain p (k+1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 := (lt_trans (by decide : (0 : ℚ) < 1) hp1).ne'
  have hpow : (1 : ℚ) < (p : ℚ)^(k+1) := one_lt_pow₀ hp1 (by omega)
  have he := index_pow_exact hp k
  have hscaled : (p^k).abundancyIndex * ((p : ℚ)-1) * (p : ℚ)^k = (p : ℚ)^(k+1)-1 := by
    rw [he,sub_mul, pow_succ']
    field_simp
  have heq : 1/(p : ℚ)^(k+1) =
      (p^k).abundancyIndex * (((p : ℚ)-1) / (p*((p : ℚ)^(k+1)-1))) := by
    rw [← mul_div_assoc]
    apply (div_eq_div_iff (pow_ne_zero _ hp0)
      (mul_ne_zero hp0 (sub_ne_zero.mpr hpow.ne'))).mpr
    rw [one_mul, ← hscaled, pow_succ (p : ℚ) k]
    ring
  rw [index_prime_pow_step hp, deletionGain, mul_add, mul_one, heq]

theorem index_eq_deleted_mul_gain {n p : ℕ} (h : p ∈ n.primeFactors) :
    n.abundancyIndex = (n/p).abundancyIndex * deletionGain p (n.factorization p) := by
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp h
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (hp.factorization_pos_of_dvd hn hd).ne'
  change n.factorization p = k+1 at hk
  let w := n / p^(n.factorization p)
  have hw : w.Coprime p := (Nat.coprime_ordCompl hp hn).symm
  have hrep : n = w*p^(k+1) := by
    rw [← hk, Nat.mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hdel : n/p = w*p^k := by
    nth_rw 1 [hrep]
    simp [pow_succ, ← Nat.mul_assoc, hp.pos]
  rw [hk, hdel, index_mul_coprime (hw.pow_right _), hrep, index_mul_coprime (hw.pow_right _),
    gain_at_prime_power hp, mul_assoc]

theorem gain_le_threshold {p a X : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hX : 0 < X) (h : X ≤ p^a) : deletionGain p a ≤ 1 + 1/(X : ℚ) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hpow := one_lt_pow₀ hp1 ha.ne'
  have hpa : (p : ℚ) ≤ (p : ℚ)^a := by
    simpa using pow_le_pow_right₀ hp1.le (show 1 ≤ a by omega)
  have hxq : (X : ℚ) ≤ (p : ℚ)^a := by exact_mod_cast h
  have hpos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hstep : ((p : ℚ)-1) / (p*((p : ℚ)^a-1)) ≤ 1/(p : ℚ)^a := by
    apply (div_le_div_iff₀ (mul_pos hpos (sub_pos.mpr hpow)) (pow_pos hpos _)).mpr
    linarith only [hpa]
  exact add_le_add (le_refl 1) (hstep.trans (one_div_le_one_div_of_le (by exact_mod_cast hX) hxq))

theorem gain_mul_tail {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    deletionGain p a * tailMultiplier p a = (p : ℚ)^a / ((p : ℚ)^a - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hx := sub_ne_zero.mpr (one_lt_pow₀ hp1 ha.ne').ne'
  have hy := sub_ne_zero.mpr (one_lt_pow₀ hp1 (by omega : a+1 ≠ 0)).ne'
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold deletionGain tailMultiplier
  field_simp
  rw [pow_succ]
  ring

theorem threshold_lt_gain_mul_tail {p a X : ℕ} (hp : p.Prime) (ha : 0 < a)
    (h : p^a ≤ X) : 1 + 1/(X : ℚ) < deletionGain p a * tailMultiplier p a := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hx := one_lt_pow₀ hp1 ha.ne'
  have hX : (p : ℚ)^a ≤ X := by exact_mod_cast h
  have hXpos : (0 : ℚ) < X := lt_of_lt_of_le (lt_trans (by decide) hx) hX
  rw [gain_mul_tail hp ha]
  calc
    1 + 1/(X : ℚ) < 1 + 1/((p : ℚ)^a - 1) := by
      exact add_lt_add_of_le_of_lt (le_refl 1) (one_div_lt_one_div_of_lt (sub_pos.mpr hx) (show (p : ℚ)^a - 1 < X by linarith))
    _ = _ := by field_simp; ring

end PrimitiveComponent
