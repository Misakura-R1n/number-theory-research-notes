import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import PrimeDeletions

open Finset

namespace PrimitiveComponent

theorem index_mul_coprime {a b : ℕ} (h : a.Coprime b) :
    (a * b).abundancyIndex = a.abundancyIndex * b.abundancyIndex := by
  simp only [Nat.abundancyIndex, h.sum_divisors_mul, Nat.cast_mul]
  ring

theorem index_prime_pow_step {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ (k+1)).abundancyIndex = (p ^ k).abundancyIndex + 1 / (p : ℚ)^(k+1) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs : (∑ i ∈ range (k+1+1), p ^ i) =
      (∑ i ∈ range (k+1), p ^ i) * p + 1 := by
    rw [Finset.sum_range_succ', Finset.sum_mul]
    simp only [pow_succ, pow_zero]
  simp only [Nat.abundancyIndex, Nat.sum_divisors_prime_pow hp, Nat.cast_pow]
  rw [hs, Nat.cast_add, Nat.cast_mul, Nat.cast_one, pow_succ]
  field_simp

theorem pivot_deletion_bound {w p q b a : ℕ} (hp : p.Prime) (hw : 0 < w)
    (hq : q ∈ w.primeFactors) (hba : b ≤ a)
    (hbase : (w/q).abundancyIndex * (p^(b+1)).abundancyIndex ≤
        w.abundancyIndex * (p^b).abundancyIndex) :
    (w/q).abundancyIndex * (p^(a+1)).abundancyIndex ≤
        w.abundancyIndex * (p^a).abundancyIndex := by
  have hle := Nat.abundancyIndex_le_of_dvd hw.ne'
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq))
  have hmono := Nat.abundancyIndex_le_of_dvd (pow_pos hp.pos a).ne' (Nat.pow_dvd_pow p hba)
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_le
  have hpow : (p : ℚ) ^ (b+1) ≤ (p : ℚ) ^ (a+1) :=
    pow_le_pow_right₀ hp1 (by omega)
  have hpos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hinv := one_div_le_one_div_of_le (pow_pos hpos (b+1)) hpow
  have hnonneg : 0 ≤ (w/q).abundancyIndex := by unfold Nat.abundancyIndex; positivity
  have hinc := mul_le_mul_of_nonneg_left hinv hnonneg
  have hdiff := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hle)
  rw [index_prime_pow_step hp] at hbase ⊢
  nlinarith only [hbase, hinc, hdiff]

theorem pivot_crossing {w p b : ℕ} (hp : p.Prime) (hw : 0 < w) (hc : w.Coprime p)
    (hbelow : (w*p^b).abundancyIndex < 2)
    (hreach : ∃ t : ℕ, 2 ≤ (w*p^(b+t)).abundancyIndex)
    (hbase : ∀ q ∈ w.primeFactors, (w/q).abundancyIndex * (p^(b+1)).abundancyIndex ≤
        w.abundancyIndex * (p^b).abundancyIndex) :
    ∃ e : ℕ, b < e ∧ 2 ≤ (w*p^e).abundancyIndex ∧
        ∀ d : ℕ, d ∣ w*p^e → d < w*p^e → d.divisors.sum id < 2*d := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, Nat.find hreach = a + 1 := by
    have hnonzero : Nat.find hreach ≠ 0 := by
      intro heq
      have hs := Nat.find_spec hreach
      rw [heq, Nat.add_zero] at hs
      exact (not_lt_of_ge hs) hbelow
    exact Nat.exists_eq_succ_of_ne_zero hnonzero
  have hprev : (w*p^(b+a)).abundancyIndex < 2 :=
    lt_of_not_ge (Nat.find_min hreach (by omega : a < Nat.find hreach))
  have hlast := Nat.find_spec hreach
  rw [ha] at hlast
  refine ⟨b+a+1, by omega, hlast, ?_⟩
  have hpos : 0 < w*p^(b+a+1) := Nat.mul_pos hw (pow_pos hp.pos _)
  apply (primitive_iff_prime_deletions _ hpos).mpr
  intro q hq
  by_cases heq : q = p
  · subst q
    simpa [pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ hp.pos] using hprev
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqw : q ∣ w := by
    obtain h | h := hqp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq)
    · exact h
    · exact (heq ((Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow h))).elim
  have hqmem := Nat.mem_primeFactors.mpr ⟨hqp,hqw,hw.ne'⟩
  have hqb := pivot_deletion_bound hp hw hqmem (Nat.le_add_right b a) (hbase q hqmem)
  have hcq := hc.coprime_dvd_left (Nat.div_dvd_of_dvd hqw)
  rw [Nat.mul_comm w, Nat.mul_div_assoc _ hqw, Nat.mul_comm, index_mul_coprime (hcq.pow_right _)]
  rw [index_mul_coprime (hc.pow_right _)] at hprev
  exact hqb.trans_lt hprev

theorem index_pow_exact {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p^k).abundancyIndex * (p-1 : ℚ) = p - 1/(p : ℚ)^k := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  induction k with
  | zero => simp [Nat.abundancyIndex]
  | succ k ih =>
    rw [index_prime_pow_step hp, add_mul, ih, pow_succ]
    field_simp
    ring

theorem pivot_reachable {w p b : ℕ} (hp : p.Prime) (hc : w.Coprime p)
    (hlimit : 2 * ((p : ℚ) - 1) < w.abundancyIndex * p) :
    ∃ t : ℕ, 2 ≤ (w*p^(b+t)).abundancyIndex := by
  let D : ℚ := w.abundancyIndex * p - 2 * (p - 1)
  have hD : 0 < D := sub_pos.mpr hlimit
  have hp1 : 1 < (p : ℚ) := by exact_mod_cast hp.one_lt
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (w.abundancyIndex / D) hp1
  have hle : (p : ℚ)^t ≤ p^(b+t) := pow_le_pow_right₀ hp1.le (by omega)
  have hpow : (0 : ℚ) < (p : ℚ)^(b+t) := pow_pos (lt_trans (by decide) hp1) _
  have hx := (div_lt_iff₀ hD).mp (ht.trans_le hle)
  have hrem : w.abundancyIndex / (p : ℚ)^(b+t) < D :=
    (div_lt_iff₀ hpow).mpr (by simpa [mul_comm] using hx)
  have hformula := index_pow_exact hp (b+t)
  have hprod := congrArg (w.abundancyIndex * ·) hformula
  change w.abundancyIndex * ((p ^ (b + t)).abundancyIndex * (p - 1 : ℚ)) = w.abundancyIndex * (p - 1 / (p : ℚ) ^ (b + t)) at hprod
  refine ⟨t, ?_⟩
  rw [index_mul_coprime (hc.pow_right _)]
  apply le_of_lt
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr hp1)).mp
  dsimp [D] at hrem
  rw [mul_sub w.abundancyIndex (p : ℚ), mul_one_div] at hprod
  linarith only [hrem, hprod]

end PrimitiveComponent
