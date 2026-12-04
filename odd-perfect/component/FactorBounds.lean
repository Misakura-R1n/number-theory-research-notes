import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

namespace PrimitiveComponent

def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

def denomin (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p - 1)

theorem totient_radical (n : ℕ) : (radical n).totient = denomin n := by
  have hr : 0 < radical n := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).pos
  unfold radical at hr
  rw [Nat.totient_eq_div_primeFactors_mul, radical, Nat.primeFactors_prod_primeFactors,
    Nat.div_self hr, one_mul, denomin]

theorem sigma_product {n : ℕ} (hn : n ≠ 0) :
    n.divisors.sum id * denomin n =
      ∏ p ∈ n.primeFactors, (p ^ (n.factorization p + 1) - 1) := by
  change (∑ d ∈ n.divisors, d) * _ = _
  rw [Nat.sum_divisors hn, denomin, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp =>
    geom_sum_mul_of_one_le (Nat.prime_of_mem_primeFactors hp).one_le _

theorem power_product {n : ℕ} (hn : n ≠ 0) :
    n * radical n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1) := by
  simp only [pow_succ, Finset.prod_mul_distrib, radical]
  rw [← Nat.prod_primeFactors_pow_factorization hn]

theorem complementary_product {ι : Type*} (S : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 - x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 :=
      fun i hi => hx i (Finset.mem_insert_of_mem hi)
    obtain ⟨h0, h1⟩ := hx a (Finset.mem_insert_self ..)
    have hm := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr h1)
    have ht := mul_nonneg h0 (Finset.sum_nonneg (fun i hi => (hs i hi).1))
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    linarith

theorem euler_identity {n : ℕ} (hn : n ≠ 0) :
    ((n.divisors.sum id : ℕ) : ℚ) * denomin n / ((n : ℚ) * radical n) =
    ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ) ^ (n.factorization p + 1)) := by
  have hs := sigma_product hn
  have ht := power_product hn
  rw [← Nat.cast_mul, ← Nat.cast_mul, hs, ht, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpos : 0 < p ^ (n.factorization p + 1) :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  simp only [Nat.cast_sub (show 1 ≤ p ^ (n.factorization p + 1) by omega),
    Nat.cast_pow, Nat.cast_one]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp

theorem euler_on_support {S : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hsub : m.primeFactors ⊆ S) (hprime : ∀ p ∈ S, p.Prime) :
    ((m.divisors.sum id : ℕ) : ℚ) * (∏ p ∈ S, ((p : ℚ) - 1)) /
        ((m : ℚ) * ∏ p ∈ S, (p : ℚ)) =
      ∏ p ∈ S, (1 - 1 / (p : ℚ) ^ (m.factorization p + 1)) := by
  have hz (p : ℕ) (h : p ∉ m.primeFactors) : m.factorization p = 0 := by
    simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using h
  have hsg : m.divisors.sum id =
      ∏ p ∈ S, ∑ j ∈ range (m.factorization p + 1), p ^ j := by
    change (∑ d ∈ m.divisors, d) = _
    rw [Nat.sum_divisors hm.ne']
    exact Finset.prod_subset hsub fun p _ h => by simp [hz p h]
  have hnp : m = ∏ p ∈ S, p ^ m.factorization p :=
    (Nat.prod_primeFactors_pow_factorization hm.ne').trans
      (Finset.prod_subset hsub fun p _ h => by simp [hz p h])
  have hden : (m : ℚ) * (∏ p ∈ S, (p : ℚ)) =
      ∏ p ∈ S, (p : ℚ) ^ (m.factorization p + 1) := by
    simp only [pow_succ, Finset.prod_mul_distrib]
    congr 1
    exact_mod_cast hnp
  rw [hden, hsg, Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  simp only [Nat.cast_sum, Nat.cast_pow, geom_sum_mul]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
  field_simp

set_option maxHeartbeats 700000 in
theorem deficiency_gap_on {n m : ℕ} (hm : 0 < m)
    (hsub : m.primeFactors ⊆ n.primeFactors) (hdef : m.divisors.sum id < 2 * m) :
    (radical n : ℚ) - 2 * denomin n <
      (radical n : ℚ) * ∑ p ∈ n.primeFactors, 1 / (p : ℚ) ^ (m.factorization p + 1) := by
  have hrNat : 0 < radical n := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).pos
  have hdNat : 0 < denomin n := Finset.prod_pos fun p hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hr : (0 : ℚ) < radical n := by exact_mod_cast hrNat
  have hd : (0 : ℚ) < denomin n := by exact_mod_cast hdNat
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hdq : ((m.divisors.sum id : ℕ) : ℚ) < 2 * m := by exact_mod_cast hdef
  have hrad : (radical n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) := by
    simp [radical]
  have hdn : (denomin n : ℚ) = ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) := by
    rw [denomin, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]
  have he := euler_on_support hm hsub
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [← hrad, ← hdn] at he
  have hc := complementary_product n.primeFactors
    (fun p : ℕ => 1 / (p : ℚ) ^ (m.factorization p + 1)) (by
      intro p hp
      have h1 : (1 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      exact ⟨by positivity, (div_le_one (by positivity)).mpr (one_le_pow₀ h1)⟩)
  rw [← he, le_div_iff₀ (mul_pos hmq hr)] at hc
  have hf := lt_of_le_of_lt hc (mul_lt_mul_of_pos_right hdq hd)
  let u : ℚ := ∑ p ∈ n.primeFactors, 1 / (p : ℚ) ^ (m.factorization p + 1)
  change (1 - u) * ((m : ℚ) * radical n) < 2 * m * denomin n at hf
  change (radical n : ℚ) - 2 * denomin n < radical n * u
  rw [mul_comm (m : ℚ), ← mul_assoc, mul_right_comm (2 : ℚ)] at hf
  have hh := (mul_lt_mul_iff_left₀ hmq).mp hf
  rw [sub_mul, one_mul, mul_comm u] at hh
  linarith only [hh]

theorem deficiency_gap {n m : ℕ} (hn : n ≠ 0) (hm : 0 < m)
    (hdiv : m ∣ n) (hdef : m.divisors.sum id < 2 * m) :
    (radical n : ℚ) - 2 * denomin n <
      (radical n : ℚ) * ∑ p ∈ n.primeFactors, 1 / (p : ℚ) ^ (m.factorization p + 1) :=
  deficiency_gap_on hm (Nat.primeFactors_mono hdiv hn) hdef

theorem reciprocal_after_div {n p q : ℕ} (hp : p ∈ n.primeFactors) :
    1 / (q : ℚ) ^ ((n / p).factorization q + 1) =
      (if q = p then (p : ℚ) else 1) / (q : ℚ) ^ (n.factorization q + 1) := by
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply]
  by_cases h : q = p
  · subst q
    have hne : n.factorization p ≠ 0 := by
      simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hprime.ne_zero
    simp only [hprime.factorization_self, ite_true, Nat.sub_add_cancel (by omega : 1 ≤ n.factorization p)]
    rw [pow_succ]
    field_simp
  · simp [hprime.factorization, h]

theorem necessary_gap {n p : ℕ} (hp : p ∈ n.primeFactors)
    (hprim : ∀ d : ℕ, d ∣ n → d < n → d.divisors.sum id < 2*d)
    (hlarge : ∀ q ∈ n.primeFactors, 2 * radical n ≤ q ^ (n.factorization q + 1)) :
    2 * radical n + 1 < 4 * denomin n + n.primeFactors.card + p := by
  obtain ⟨hpprime, hpdiv, hn⟩ := Nat.mem_primeFactors.mp hp
  have hm : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpdiv) hpprime.pos
  have hdvd := Nat.div_dvd_of_dvd hpdiv
  have hdef := hprim (n / p) hdvd (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hpprime.one_lt)
  have hg := deficiency_gap hn hm hdvd hdef
  let R : ℚ := radical n
  let x := fun q : ℕ => 1 / (q : ℚ) ^ ((n / p).factorization q + 1)
  let w := fun q : ℕ => if q = p then (p : ℚ) else 1
  have hb (q : ℕ) (hq : q ∈ n.primeFactors) :
      (2 * R) * x q ≤ w q := by
    have h1 : (2 * R) ≤ (q : ℚ) ^ (n.factorization q + 1) := by
      dsimp [R]
      exact_mod_cast hlarge q hq
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
    have h0 : 0 ≤ w q := by dsimp [w]; split <;> positivity
    dsimp only [x]
    rw [reciprocal_after_div hp, ← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hq0 _)).mpr
    change (2 * R) * w q ≤ w q * _
    rw [mul_comm (2 * R)]
    exact mul_le_mul_of_nonneg_left h1 h0
  have hs := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at hs
  have hw : (∑ q ∈ n.primeFactors, w q) = (n.primeFactors.card : ℚ) + p - 1 := by
    rw [← Finset.sum_erase_add _ _ hp]
    have hx : (∑ q ∈ n.primeFactors.erase p, w q) = ∑ _q ∈ n.primeFactors.erase p, (1 : ℚ) := by
      exact Finset.sum_congr rfl fun q hq => by simp [w, (Finset.mem_erase.mp hq).1]
    rw [hx]
    have hc := Finset.card_erase_add_one hp
    have hcq : ((n.primeFactors.erase p).card : ℚ) + 1 = n.primeFactors.card := by
      exact_mod_cast hc
    simp only [w, ite_true, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  rw [hw] at hs
  change R - 2 * denomin n < R * ∑ q ∈ n.primeFactors, x q at hg
  have hfinal : 2 * R + 1 < 4 * denomin n + (n.primeFactors.card : ℚ) + p := by
    linarith only [hg, hs]
  dsimp only [R] at hfinal
  exact_mod_cast hfinal

theorem positive_gap {n p : ℕ} (hp : p ∈ n.primeFactors)
    (hnondef : 2 * n ≤ n.divisors.sum id) : 2 * denomin n < radical n := by
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have hpw (q : ℕ) (hq : q ∈ n.primeFactors) :
      1 < q ^ (n.factorization q + 1) :=
    one_lt_pow₀ (Nat.prime_of_mem_primeFactors hq).one_lt (by omega)
  have hlt : (∏ q ∈ n.primeFactors, (q ^ (n.factorization q + 1) - 1)) <
      ∏ q ∈ n.primeFactors, q ^ (n.factorization q + 1) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun q hq => by have := hpw q hq; omega)
      (fun q hq => by have := hpw q hq; omega) ⟨p,hp⟩
  rw [← sigma_product hn, ← power_product hn] at hlt
  have h := lt_of_le_of_lt (Nat.mul_le_mul_right (denomin n) hnondef) hlt
  rw [mul_comm 2 n, mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem power_nondeficient {n : ℕ} (hn : 0 < n)
    (hgap : 2 * denomin n < radical n) :
    ∃ t : ℕ, 0 < t ∧ 2 * n ^ t ≤ (n ^ t).divisors.sum id := by
  let t := n.primeFactors.card * radical n + 1
  have ht : 0 < t := by dsimp [t]; omega
  refine ⟨t, ht, ?_⟩
  by_contra! hdef
  have hm : 0 < n^t := pow_pos hn _
  have hsub : (n ^ t).primeFactors ⊆ n.primeFactors := by
    rw [Nat.primeFactors_pow _ ht.ne']
  have h := deficiency_gap_on hm hsub hdef
  have hrNat : 0 < radical n := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).pos
  have hr : (0 : ℚ) < radical n := by exact_mod_cast hrNat
  have hpoint (q : ℕ) (hq : q ∈ n.primeFactors) :
      (1 : ℚ) / (q : ℚ) ^ ((n ^ t).factorization q + 1) ≤ 1 / t := by
    have ha : 1 ≤ n.factorization q := by
      have ha' : n.factorization q ≠ 0 := by
        simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hq
      omega
    have hp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hb : t ≤ (n ^ t).factorization q + 1 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hmul := Nat.mul_le_mul_left t ha
      omega
    have hpow : t ≤ q ^ ((n ^ t).factorization q + 1) :=
      le_trans (Nat.lt_pow_self hp.one_lt).le (Nat.pow_le_pow_right hp.pos hb)
    exact one_div_le_one_div_of_le (by exact_mod_cast ht) (by exact_mod_cast hpow)
  have hs := Finset.sum_le_sum hpoint
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hb := h.trans_le (mul_le_mul_of_nonneg_left hs hr.le)
  have htq : (0 : ℚ) < t := by exact_mod_cast ht
  have hg : (1 : ℚ) ≤ (radical n : ℚ) - 2 * denomin n := by
    have hg' : (2 * denomin n + 1 : ℕ) ≤ radical n := hgap
    have hh : (2 * (denomin n : ℚ) + 1) ≤ radical n := by exact_mod_cast hg'
    linarith
  have hl := lt_of_le_of_lt hg hb
  rw [← mul_assoc, ← div_eq_mul_one_div, lt_div_iff₀ htq, one_mul] at hl
  have hfalse : t < radical n * n.primeFactors.card := by exact_mod_cast hl
  dsimp [t] at hfalse
  rw [Nat.mul_comm (radical n)] at hfalse
  omega

end PrimitiveComponent
