import Threshold
import Minimum
import Pivot
import Bridge
import LimitBridge

open Finset
open scoped Nat

namespace PrimitiveComponent

def isPrimitive (m : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ m → d < m → d.divisors.sum id < 2*d

def counterOn (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m.primeFactors = n.primeFactors ∧ 2*m ≤ m.divisors.sum id ∧
    isPrimitive m ∧ ∀ p ∈ m.primeFactors, 2 * radical m ≤ p ^ (m.factorization p + 1)

theorem support_invariants {m n : ℕ} (h : m.primeFactors = n.primeFactors) :
    radical m = radical n ∧ denomin m = denomin n := by simp [radical, denomin, h]

theorem nondef_index_iff {m : ℕ} (hm : 0 < m) :
    2*m ≤ m.divisors.sum id ↔ 2 ≤ m.abundancyIndex := by
  simpa only [not_lt] using not_congr (deficient_iff_index m hm)

theorem baseline_nondef_multiple {n : ℕ} (he : 2 * denomin n < radical n) :
    (supportedNondeficientMultiples (baseline n)).Nonempty := by
  obtain ⟨hr,hd⟩ := support_invariants (baseline_support n)
  obtain ⟨t, ht, hnd⟩ := power_nondeficient (baseline_pos n) (by rwa [hr,hd])
  have hp := pow_pos (baseline_pos n) t
  exact ⟨(baseline n)^t, hp, dvd_pow_self _ ht.ne', Nat.primeFactors_pow _ ht.ne',
    (nondef_index_iff hp).mp hnd⟩

theorem counter_from_multiple {m n : ℕ} (h : m ∈ supportedNondeficientMultiples (baseline n))
    (hprim : isPrimitive m) : counterOn n := by
  obtain ⟨hm, hd, hS, hnd⟩ := h
  rw [baseline_support] at hS
  have hc := (baseline_dvd_iff hm.ne').mp hd
  exact ⟨m,hm,hS,(nondef_index_iff hm).mpr hnd,hprim,fun p hp => by
    rw [(support_invariants hS).1]
    exact hc p (hS ▸ hp)⟩

theorem support_necessity {n : ℕ} (h : counterOn n) :
    2 * denomin n < radical n ∧
    ∀ p ∈ n.primeFactors, (baseline n / p).abundancyIndex < 2 := by
  obtain ⟨m, hm, hS, hnd, hprim, hlarge⟩ := h
  have hm1 : m ≠ 1 := by rintro rfl; norm_num at hnd
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  have hmem := hp.mem_primeFactors hpm hm.ne'
  obtain ⟨hr, hf⟩ := support_invariants hS
  have hg := positive_gap hmem hnd
  have hb : baseline m = baseline n := by simp [baseline, floorExponent, hS, hr]
  refine ⟨by rwa [hr,hf] at hg, ?_⟩
  intro q hq
  have hqn : q ∈ (baseline n).primeFactors := by rwa [baseline_support]
  have hqd := Nat.dvd_of_mem_primeFactors hqn
  have hpos := Nat.div_pos (Nat.le_of_dvd (baseline_pos n) hqd) (Nat.prime_of_mem_primeFactors hq).pos
  apply (deficient_iff_index _ hpos).mp
  rw [← hb]
  exact baseline_deletions_necessary hm hprim hlarge q (hS.symm ▸ hq)

theorem increased_pivot_multiple {N n p q w b e : ℕ}
    (hdat : N ∈ supportedNondeficientMultiples (baseline n))
    (hp : p.Prime) (hb : 0 < b) (he : b ≤ e) (hc : N / q = w*p^b)
    (hq : q ∈ N.primeFactors) (hqinc : (baseline n).factorization q < N.factorization q)
    (hnd : 2 ≤ (w*p^e).abundancyIndex) :
    w*p^e ∈ supportedNondeficientMultiples (baseline n) := by
  obtain ⟨hN,hd,hS,_⟩ := hdat
  have hd' := (baseline_dvd_deletion_iff hN hd hq).mpr hqinc
  have hC := Nat.div_pos (Nat.le_of_dvd hN (Nat.dvd_of_mem_primeFactors hq))
    (Nat.prime_of_mem_primeFactors hq).pos
  rw [hc] at hC hd'
  have hw : 0 < w := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hC
  have hnew := Nat.mul_pos hw (pow_pos hp.pos e)
  have hd1 : w*p^b ∣ w*p^e := Nat.mul_dvd_mul_left _ (pow_dvd_pow p he)
  have hSn : (w*p^b).primeFactors = (baseline n).primeFactors := by
    apply Finset.Subset.antisymm _ (Nat.primeFactors_mono hd' hC.ne')
    rw [← hS, ← hc]
    exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)) hN.ne'
  have hsupport : (w*p^e).primeFactors = (w*p^b).primeFactors := by
    rw [Nat.primeFactors_mul hw.ne' (pow_ne_zero e hp.ne_zero),
      Nat.primeFactors_mul hw.ne' (pow_ne_zero b hp.ne_zero),
      Nat.primeFactors_pow p hb.ne', Nat.primeFactors_pow p (Nat.ne_of_gt (hb.trans_le he))]
  exact ⟨hnew, dvd_trans hd' hd1, hsupport.trans hSn, hnd⟩

theorem support_sufficiency {n : ℕ} (he : 2 * denomin n < radical n)
    (hbase : ∀ p ∈ n.primeFactors, (baseline n / p).abundancyIndex < 2) :
    counterOn n := by
  classical
  obtain ⟨N,hmin⟩ := exists_least_supported_multiple (baseline_nondef_multiple he)
  by_cases hprim : isPrimitive N
  · exact counter_from_multiple hmin.1 hprim
  obtain ⟨hN, _, hS, _⟩ := hmin.1
  have hfail : ¬ ∀ p ∈ N.primeFactors, (N/p).abundancyIndex < 2 :=
    fun h => hprim ((primitive_iff_prime_deletions N hN).mpr h)
  push Not at hfail
  obtain ⟨r,hr,hrbad⟩ := hfail
  obtain ⟨p,hp,hmax⟩ := N.primeFactors.exists_max_image
    (fun l => (N/l).abundancyIndex) ⟨r,hr⟩
  have hbad := hrbad.trans (hmax r hr)
  have hSn := hS.trans (baseline_support n)
  have hpn : p ∈ n.primeFactors := hSn ▸ hp
  have hne : baseline n ≠ N := by
    intro hh
    have hsmall := hbase p hpn
    rw [hh] at hsmall
    exact (not_lt_of_ge hbad) hsmall
  obtain ⟨q,hq,hqp,hinc,hbelow⟩ := exists_other_increased_deletion hmin hne hp hbad
  have hqn : q ∈ n.primeFactors := hSn ▸ hq
  let b := floorExponent n p
  have hb : 0 < b := floor_pos hpn
  have hbp : N.factorization p = b := by
    rw [least_nondeficient_deletion_at_baseline hmin hp hbad, baseline_factors, ite_eq_left hpn]
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  let c := N / q
  have hcpos : 0 < c := Nat.div_pos (Nat.le_of_dvd hN hqd) hqprime.pos
  have hbc : c.factorization p = b := by
    simp [c, Nat.factorization_div hqd, Finsupp.tsub_apply, hqprime.factorization,
      hqp.symm, hbp]
  let w := ordCompl[p] c
  have hw : 0 < w := Nat.ordCompl_pos p hcpos.ne'
  have hcop : w.Coprime p := (Nat.coprime_ordCompl hprime hcpos.ne').symm
  have hc : c = w * p^b := by
    rw [mul_comm, ← hbc]
    exact (Nat.ordProj_mul_ordCompl_eq_self c p).symm
  have hform : N = w*p^b*q := hc ▸ (Nat.div_mul_cancel hqd).symm
  have hX : 2*radical n ≤ q^(N.factorization q) := by
    simp only [baseline_factors, ite_eq_left hqn] at hinc
    have hg := (floor_iff (n := n) (a := floorExponent n q) hqprime).mp le_rfl
    exact hg.trans (Nat.pow_le_pow_right hqprime.pos hinc)
  have hlim := pivot_limit_from_deletion hform hp hq hqp.symm hcop hb
    (floor_lower n p).le hX hbad
  have hwN : w ∣ N := (Nat.ordCompl_dvd c p).trans (Nat.div_dvd_of_dvd hqd)
  have hstatic := max_deletion_static_bound hw hwN hp (b := b) (by omega) hmax
  have hbidx : (w*p^b).abundancyIndex < 2 := hc ▸ hbelow
  obtain ⟨e,hbe,hnd,hpr⟩ := pivot_crossing hprime hw hcop hbidx
    (pivot_reachable hprime hcop hlim) hstatic
  exact counter_from_multiple
    (increased_pivot_multiple hmin.1 hprime hb hbe.le hc hq hinc hnd) hpr

theorem counter_on_iff (n : ℕ) :
    counterOn n ↔ 2 * (radical n).totient < radical n ∧
      ∀ p ∈ n.primeFactors, (baseline n / p).abundancyIndex < 2 := by
  rw [totient_radical]
  exact ⟨support_necessity, fun h => support_sufficiency h.1 h.2⟩

end PrimitiveComponent
