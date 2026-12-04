import Mathlib
open Complex Finset
namespace MajorArcGRH
open ArithmeticFunction

/-! ### The truncated singular series `∑_{q ≤ Q} (μ(q)/φ(q))² c_q(m)` -/

/-- `b ↦ b · [b ∣ m]`. -/
noncomputable def dvdId (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun b => if (b : ℤ) ∣ m then (b : ℝ) else 0, by simp⟩

lemma dvdId_apply (m : ℤ) (b : ℕ) : dvdId m b = if (b : ℤ) ∣ m then (b : ℝ) else 0 := rfl

lemma isMultiplicative_dvdId (m : ℤ) : (dvdId m).IsMultiplicative := by
  refine ⟨by simp [dvdId_apply], fun {a b} hab => ?_⟩
  simp only [dvdId_apply]
  have hiff : (a : ℤ) * (b : ℤ) ∣ m ↔ (a : ℤ) ∣ m ∧ (b : ℤ) ∣ m := by
    constructor
    · intro h; exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
    · rintro ⟨h1, h2⟩; exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd h1 h2
  by_cases h1 : (a : ℤ) ∣ m <;> by_cases h2 : (b : ℤ) ∣ m <;>
    simp [Nat.cast_mul, hiff, h1, h2]

/-- `r_m(q) = ∑_{d ∣ q} μ(d) (q/d) [q/d ∣ m]`; it equals the Ramanujan sum `c_q(m)` (`cq_eq_rr`). -/
noncomputable def rr (m : ℤ) : ArithmeticFunction ℝ :=
  ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * dvdId m

lemma isMultiplicative_rr (m : ℤ) : (rr m).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (isMultiplicative_dvdId m)

lemma rr_apply (m : ℤ) (q : ℕ) :
    rr m q = ∑ d ∈ q.divisors, ((moebius d : ℤ) : ℝ) * dvdId m (q / d) := by
  unfold rr
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun x y => ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) x * dvdId m y)]
  simp [intCoe_apply]

/-- The summand of the singular series, `g_m(q) = μ(q)² r_m(q)/φ(q)²`. -/
noncomputable def gS (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun q => ((moebius q : ℤ) : ℝ) ^ 2 * rr m q / (q.totient : ℝ) ^ 2, by simp⟩

lemma gS_apply (m : ℤ) (q : ℕ) :
    gS m q = ((moebius q : ℤ) : ℝ) ^ 2 * rr m q / (q.totient : ℝ) ^ 2 := rfl

lemma isMultiplicative_gS (m : ℤ) : (gS m).IsMultiplicative := by
  refine ⟨by simp [gS_apply, (isMultiplicative_rr m).map_one], fun {a b} hab => ?_⟩
  simp only [gS_apply]
  rw [isMultiplicative_moebius.map_mul_of_coprime hab,
    (isMultiplicative_rr m).map_mul_of_coprime hab, Nat.totient_mul hab]
  push_cast; ring
lemma gS_prime (m : ℤ) {p : ℕ} (hp : p.Prime) :
    gS m p = (if (p : ℤ) ∣ m then ((p : ℝ) - 1) else -1) / ((p : ℝ) - 1) ^ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h1 : dvdId m 1 = 1 := by simp [dvdId_apply]
  rw [gS_apply, moebius_apply_prime hp, Nat.totient_prime hp, rr_apply, Nat.Prime.sum_divisors hp,
    Nat.div_self hp.pos, Nat.div_one, moebius_apply_prime hp, moebius_apply_one, h1, dvdId_apply,
    Nat.cast_sub hp.one_lt.le]
  split_ifs with h <;> push_cast <;> ring

/-- The primes up to `Q`. -/
def primesTo (Q : ℕ) : Finset ℕ := (range (Q + 1)).filter Nat.Prime

lemma squarefree_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [prod_insert ha, Nat.squarefree_mul_iff]
      have hpa := hP a (mem_insert_self a s)
      refine ⟨Nat.Coprime.prod_right fun i hi => ?_, hpa.prime.squarefree,
        ih fun p hp => hP p (mem_insert_of_mem hp)⟩
      exact (Nat.coprime_primes hpa (hP i (mem_insert_of_mem hi))).mpr
        (fun h => ha (h ▸ hi))

/-- Euler product over the primes up to `Q`. -/
lemma euler_sum (m : ℤ) (Q : ℕ) (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative) :
    ∑ d ∈ (∏ p ∈ primesTo Q, p).divisors, f d = ∏ p ∈ primesTo Q, (1 + f p) := by
  have hP : ∀ p ∈ primesTo Q, p.Prime := fun p hp => (mem_filter.mp hp).2
  rw [← hf.prodPrimeFactors_one_add_of_squarefree (squarefree_prod_primes _ hP),
    Nat.primeFactors_prod hP]

lemma prod_primesTo_ne_zero (Q : ℕ) : ∏ p ∈ primesTo Q, p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => (mem_filter.mp hp).2.ne_zero

/-- Truncation: the sum over `q ≤ Q` is the sum over divisors `d ≤ Q` of the primorial. -/
lemma trunc_eq (m : ℤ) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, gS m q =
      ∑ d ∈ (∏ p ∈ primesTo Q, p).divisors.filter (· ≤ Q), gS m d := by
  symm
  refine Finset.sum_subset (fun d hd => ?_) (fun x hx hnot => ?_)
  · obtain ⟨hdiv, hle⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv, hle⟩
  · obtain ⟨hx1, hxQ⟩ := mem_Icc.mp hx
    by_contra hne
    apply hnot
    have hsq : Squarefree x := by
      by_contra hns
      apply hne
      rw [gS_apply, moebius_eq_zero_of_not_squarefree hns]; simp
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, prod_primesTo_ne_zero Q⟩, hxQ⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpx : p ≤ x := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpp⟩

end MajorArcGRH

namespace MajorArcGRH

open ArithmeticFunction

lemma prod_range_half (n : ℕ) :
    ∏ i ∈ range n, (1 - 1 / ((i : ℝ) + 2) ^ 2) = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [prod_range_succ, ih]; push_cast
      field_simp; ring

lemma prod_le_prod_subset {U T : Finset ℕ} (hTU : T ⊆ U) (F : ℕ → ℝ) (h0 : ∀ x ∈ U, 0 ≤ F x)
    (h1 : ∀ x ∈ U, F x ≤ 1) : ∏ x ∈ U, F x ≤ ∏ x ∈ T, F x := by
  rw [← prod_sdiff hTU]
  have hT0 : 0 ≤ ∏ x ∈ T, F x := prod_nonneg fun x hx => h0 x (hTU hx)
  have hle : ∏ x ∈ U \ T, F x ≤ 1 :=
    prod_le_one₀ (fun x hx => h0 x (mem_sdiff.mp hx).1) fun x hx => h1 x (mem_sdiff.mp hx).1
  nlinarith

lemma subset_image_add_three (T : Finset ℕ) (hT : ∀ p ∈ T, 3 ≤ p) :
    T ⊆ (range (T.sup id + 1)).image (fun i => i + 3) := by
  intro p hp
  have hle : p ≤ T.sup id := Finset.le_sup (f := id) hp
  exact mem_image.mpr ⟨p - 3, mem_range.mpr (by omega), by have := hT p hp; omega⟩

/-- `∏_{p ∈ T} (1 - 1/(p-1)²) ≥ 1/2` for any finite set of integers `p ≥ 3`. -/
lemma half_le_prod (T : Finset ℕ) (hT : ∀ p ∈ T, 3 ≤ p) :
    1 / 2 ≤ ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  set n := T.sup id + 1
  have hsub := subset_image_add_three T hT
  have hF : ∀ x : ℕ, x ∈ (range n).image (fun i => i + 3) →
      0 ≤ 1 - 1 / ((x : ℝ) - 1) ^ 2 ∧ 1 - 1 / ((x : ℝ) - 1) ^ 2 ≤ 1 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    have h2 : (2 : ℝ) ≤ ((i + 3 : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hsq : (4 : ℝ) ≤ (((i + 3 : ℕ) : ℝ) - 1) ^ 2 := by nlinarith
    have hpos : (0 : ℝ) < (((i + 3 : ℕ) : ℝ) - 1) ^ 2 := by linarith
    constructor
    · rw [sub_nonneg, div_le_one hpos]; linarith
    · have : 0 ≤ 1 / (((i + 3 : ℕ) : ℝ) - 1) ^ 2 := by positivity
      linarith
  have himg : ∏ x ∈ (range n).image (fun i => i + 3), (1 - 1 / ((x : ℕ) - 1 : ℝ) ^ 2) =
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
    rw [prod_image (fun a _ b _ h => Nat.add_right_cancel h), ← prod_range_half n]
    refine prod_congr rfl fun i _ => ?_
    push_cast; ring
  have hhalf : (1 : ℝ) / 2 ≤ ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  calc (1 : ℝ) / 2 ≤ ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := hhalf
    _ = ∏ x ∈ (range n).image (fun i => i + 3), (1 - 1 / ((x : ℕ) - 1 : ℝ) ^ 2) := himg.symm
    _ ≤ ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
        prod_le_prod_subset hsub (fun x : ℕ => 1 - 1 / ((x : ℝ) - 1) ^ 2)
          (fun x hx => (hF x hx).1) (fun x hx => (hF x hx).2)

lemma two_mem_primesTo {Q : ℕ} (hQ : 2 ≤ Q) : 2 ∈ primesTo Q :=
  mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩

/-- For even `m`, the Euler product over the primes up to `Q` is at least `1`. -/
lemma euler_lower (m : ℤ) (hm : Even m) {Q : ℕ} (hQ : 2 ≤ Q) :
    1 ≤ ∏ p ∈ primesTo Q, (1 + gS m p) := by
  have h2m : (2 : ℤ) ∣ m := even_iff_two_dvd.mp hm
  rw [← mul_prod_erase _ _ (two_mem_primesTo hQ), gS_prime m Nat.prime_two]
  have hg2 : (1 : ℝ) + (if ((2 : ℕ) : ℤ) ∣ m then ((2 : ℕ) : ℝ) - 1 else -1) /
      (((2 : ℕ) : ℝ) - 1) ^ 2 = 2 := by
    rw [if_pos (by exact_mod_cast h2m)]; norm_num
  rw [hg2]
  have hT : ∀ p ∈ (primesTo Q).erase 2, 3 ≤ p := by
    intro p hp
    obtain ⟨hne, hpP⟩ := mem_erase.mp hp
    have := (mem_filter.mp hpP).2.two_le
    omega
  have hlow : ∀ p ∈ (primesTo Q).erase 2,
      1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 + gS m p := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
    have hpr := (mem_filter.mp (mem_erase.mp hp).2).2
    rw [gS_prime m hpr]
    have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    split_ifs
    · have : 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := div_nonneg (by linarith) hpos.le
      have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    · rw [neg_div]; linarith
  have h0 : ∀ p ∈ (primesTo Q).erase 2, 0 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hprod := prod_le_prod₀ h0 hlow
  have hhalf := half_le_prod _ hT
  linarith

/-- `|g_m| · √` as a multiplicative arithmetic function (Rankin's trick). -/
noncomputable def gSq (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun d => |gS m d| * Real.sqrt d, by simp⟩

lemma isMultiplicative_gSq (m : ℤ) : (gSq m).IsMultiplicative := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · show |gS m 1| * Real.sqrt ((1 : ℕ) : ℝ) = 1
    rw [(isMultiplicative_gS m).map_one]; simp
  · show |gS m (a * b)| * Real.sqrt ((a * b : ℕ) : ℝ) =
      (|gS m a| * Real.sqrt (a : ℝ)) * (|gS m b| * Real.sqrt (b : ℝ))
    rw [(isMultiplicative_gS m).map_mul_of_coprime hab, abs_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    ring

/-- **Lower bound with the Rankin tail.** For even `m` and `Q ≥ 2`:
`∑_{q ≤ Q} g_m(q) ≥ 1 - Q^{-1/2} ∏_{p ≤ Q} (1 + |g_m(p)| √p)`. -/
lemma singular_ge_rankin (m : ℤ) (hm : Even m) {Q : ℕ} (hQ : 2 ≤ Q) :
    1 - (1 / Real.sqrt Q) * ∏ p ∈ primesTo Q, (1 + |gS m p| * Real.sqrt p) ≤
      ∑ q ∈ Icc 1 Q, gS m q := by
  rw [trunc_eq]
  set D := (∏ p ∈ primesTo Q, p).divisors with hD
  have hQ0 : (0 : ℝ) < Real.sqrt Q := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < Q by omega))
  have hfull : ∑ d ∈ D, gS m d = ∏ p ∈ primesTo Q, (1 + gS m p) :=
    euler_sum m Q (gS m) (isMultiplicative_gS m)
  have hfullA : ∑ d ∈ D, gSq m d = ∏ p ∈ primesTo Q, (1 + |gS m p| * Real.sqrt p) :=
    euler_sum m Q (gSq m) (isMultiplicative_gSq m)
  have hsplit := sum_filter_add_sum_filter_not D (· ≤ Q) (fun d => gS m d)
  have htail : |∑ d ∈ D.filter (fun d => ¬ d ≤ Q), gS m d| ≤
      (1 / Real.sqrt Q) * ∑ d ∈ D, gSq m d := by
    calc _ ≤ ∑ d ∈ D.filter (fun d => ¬ d ≤ Q), |gS m d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D.filter (fun d => ¬ d ≤ Q), (1 / Real.sqrt Q) * gSq m d := by
          refine sum_le_sum fun d hd => ?_
          have hdQ : Q < d := by have := (mem_filter.mp hd).2; omega
          have hsq : Real.sqrt Q ≤ Real.sqrt d := Real.sqrt_le_sqrt (by exact_mod_cast hdQ.le)
          show |gS m d| ≤ 1 / Real.sqrt Q * (|gS m d| * Real.sqrt d)
          rw [show 1 / Real.sqrt Q * (|gS m d| * Real.sqrt d) =
            |gS m d| * (Real.sqrt d / Real.sqrt Q) by ring]
          have : 1 ≤ Real.sqrt d / Real.sqrt Q := by rw [le_div_iff₀ hQ0]; linarith
          nlinarith [abs_nonneg (gS m d)]
      _ ≤ ∑ d ∈ D, (1 / Real.sqrt Q) * gSq m d := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => ?_
          show 0 ≤ 1 / Real.sqrt Q * (|gS m d| * Real.sqrt d)
          positivity
      _ = (1 / Real.sqrt Q) * ∑ d ∈ D, gSq m d := by rw [mul_sum]
  have hE := euler_lower m hm hQ
  rw [hfullA] at htail
  have := le_abs_self (∑ d ∈ D.filter (fun d => ¬ d ≤ Q), gS m d)
  linarith

lemma sqrt_le_two_mul {x : ℝ} (hx : 2 ≤ x) : Real.sqrt x ≤ 2 * (x - 1) := by
  have h1 : Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_sq (by linarith)] at h1
  linarith

/-- One term of the telescoping bound: `√p/(p-1)² ≤ 2√2 (1/√(p-2) - 1/√(p-1))` for `p ≥ 3`. -/
lemma term_le_telescope {x : ℝ} (hx : 3 ≤ x) :
    Real.sqrt x / (x - 1) ^ 2 ≤
      2 * Real.sqrt 2 * (1 / Real.sqrt (x - 2) - 1 / Real.sqrt (x - 1)) := by
  set a := Real.sqrt (x - 2) with ha
  set b := Real.sqrt (x - 1) with hb
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = x - 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = x - 1 := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hc : Real.sqrt x ≤ Real.sqrt 2 * b := by
    rw [hb, ← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  have h1 : (b - a) * (b + a) = 1 := by nlinarith
  have h2 : a * b * (a + b) ≤ 2 * b ^ 3 := by nlinarith [mul_le_mul hab hab ha0.le hb0.le]
  have key : a * b ≤ (b - a) * (2 * b ^ 3) := by
    calc a * b = a * b * ((b - a) * (b + a)) := by rw [h1, mul_one]
      _ = (a * b * (a + b)) * (b - a) := by ring
      _ ≤ (2 * b ^ 3) * (b - a) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = (b - a) * (2 * b ^ 3) := by ring
  have hinv : 1 / (2 * b ^ 3) ≤ 1 / a - 1 / b := by
    rw [div_sub_div _ _ ha0.ne' hb0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hx1 : (x - 1) ^ 2 = b ^ 4 := by rw [← hb2]; ring
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  calc Real.sqrt x / (x - 1) ^ 2 ≤ Real.sqrt 2 * b / b ^ 4 := by
        rw [hx1]; gcongr
    _ = 2 * Real.sqrt 2 * (1 / (2 * b ^ 3)) := by field_simp
    _ ≤ 2 * Real.sqrt 2 * (1 / a - 1 / b) := by gcongr

/-- `∑_{p ∈ T} √p/(p-1)² ≤ 3` for any finite set of integers `p ≥ 3`. -/
lemma sum_sqrt_div_le (T : Finset ℕ) (hT : ∀ p ∈ T, 3 ≤ p) :
    ∑ p ∈ T, Real.sqrt p / ((p : ℝ) - 1) ^ 2 ≤ 3 := by
  set n := T.sup id + 1
  have hsub := subset_image_add_three T hT
  set τ : ℕ → ℝ := fun p => 2 * Real.sqrt 2 *
    (1 / Real.sqrt ((p : ℝ) - 2) - 1 / Real.sqrt ((p : ℝ) - 1)) with hτ
  have hτ0 : ∀ x : ℕ, x ∈ (range n).image (fun i => i + 3) → 0 ≤ τ x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hle : Real.sqrt (((i + 3 : ℕ) : ℝ) - 2) ≤ Real.sqrt (((i + 3 : ℕ) : ℝ) - 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hp : 0 < Real.sqrt (((i + 3 : ℕ) : ℝ) - 2) := Real.sqrt_pos.mpr (by push_cast; linarith)
    have : 1 / Real.sqrt (((i + 3 : ℕ) : ℝ) - 1) ≤ 1 / Real.sqrt (((i + 3 : ℕ) : ℝ) - 2) :=
      one_div_le_one_div_of_le hp hle
    simp only [hτ]
    have := Real.sqrt_nonneg 2
    nlinarith
  have hsumU : ∑ x ∈ (range n).image (fun i => i + 3), τ x = 2 * Real.sqrt 2 *
      (1 - 1 / Real.sqrt ((n : ℝ) + 1)) := by
    rw [sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
    have : ∀ i ∈ range n, τ (i + 3) =
        2 * Real.sqrt 2 * ((fun j : ℕ => 1 / Real.sqrt ((j : ℝ) + 1)) i -
          (fun j : ℕ => 1 / Real.sqrt ((j : ℝ) + 1)) (i + 1)) := by
      intro i _; simp only [hτ]; push_cast; ring_nf
    rw [sum_congr rfl this, ← mul_sum, sum_range_sub']
    simp
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hlast : 0 ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by positivity
  calc ∑ p ∈ T, Real.sqrt p / ((p : ℝ) - 1) ^ 2 ≤ ∑ p ∈ T, τ p :=
        sum_le_sum fun p hp => term_le_telescope (by exact_mod_cast hT p hp)
    _ ≤ ∑ x ∈ (range n).image (fun i => i + 3), τ x := sum_le_sum_of_subset_of_nonneg hsub
        fun x hx _ => hτ0 x hx
    _ = 2 * Real.sqrt 2 * (1 - 1 / Real.sqrt ((n : ℝ) + 1)) := hsumU
    _ ≤ 3 := by nlinarith [Real.sqrt_nonneg 2]

/-- Number of primes `p ≤ Q` dividing `m`. -/
noncomputable def omegaQ (Q : ℕ) (m : ℤ) : ℕ := ((primesTo Q).filter fun p : ℕ => (p : ℤ) ∣ m).card

lemma exp_three_lt : Real.exp 3 < 21 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [pow_lt_pow_left₀ h h0.le (by norm_num : (3 : ℕ) ≠ 0)]

/-- The Rankin product is at most `21 · 3^{ω_Q(m)}` for even `m`. -/
lemma rankin_prod_le (m : ℤ) (hm : Even m) (Q : ℕ) :
    ∏ p ∈ primesTo Q, (1 + |gS m p| * Real.sqrt p) ≤ 21 * 3 ^ omegaQ Q m := by
  have h2m : (2 : ℤ) ∣ m := even_iff_two_dvd.mp hm
  rw [← prod_filter_mul_prod_filter_not (primesTo Q) (fun p : ℕ => (p : ℤ) ∣ m)]
  have hA : ∏ p ∈ (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ m), (1 + |gS m p| * Real.sqrt p) ≤
      3 ^ omegaQ Q m := by
    rw [omegaQ, ← prod_const]
    refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
    obtain ⟨hpP, hdiv⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hpP).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    rw [gS_prime m hpr, if_pos hdiv]
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have e : ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 = 1 / ((p : ℝ) - 1) := by field_simp
    rw [e, abs_of_pos (by positivity)]
    have hs := sqrt_le_two_mul hp2
    have : 1 / ((p : ℝ) - 1) * Real.sqrt p ≤ 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp1]; linarith
    linarith
  have hB : ∏ p ∈ (primesTo Q).filter (fun p : ℕ => ¬ (p : ℤ) ∣ m), (1 + |gS m p| * Real.sqrt p) ≤
      21 := by
    set T := (primesTo Q).filter (fun p : ℕ => ¬ (p : ℤ) ∣ m)
    have hT : ∀ p ∈ T, 3 ≤ p := by
      intro p hp
      obtain ⟨hpP, hndiv⟩ := mem_filter.mp hp
      have hpr := (mem_filter.mp hpP).2
      have hne : p ≠ 2 := by rintro rfl; exact hndiv (by exact_mod_cast h2m)
      have := hpr.two_le; omega
    have hterm : ∀ p ∈ T, 1 + |gS m p| * Real.sqrt p ≤
        Real.exp (Real.sqrt p / ((p : ℝ) - 1) ^ 2) := by
      intro p hp
      obtain ⟨hpP, hndiv⟩ := mem_filter.mp hp
      have hpr := (mem_filter.mp hpP).2
      rw [gS_prime m hpr, if_neg hndiv, abs_div, abs_neg, abs_one,
        abs_of_pos (by have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
                       nlinarith)]
      have := Real.add_one_le_exp (Real.sqrt p / ((p : ℝ) - 1) ^ 2)
      rw [show 1 / ((p : ℝ) - 1) ^ 2 * Real.sqrt p = Real.sqrt p / ((p : ℝ) - 1) ^ 2 by ring]
      linarith
    calc _ ≤ ∏ p ∈ T, Real.exp (Real.sqrt p / ((p : ℝ) - 1) ^ 2) :=
          prod_le_prod₀ (fun p _ => by positivity) hterm
      _ = Real.exp (∑ p ∈ T, Real.sqrt p / ((p : ℝ) - 1) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 3 := Real.exp_le_exp.mpr (sum_sqrt_div_le T hT)
      _ ≤ 21 := exp_three_lt.le
  have hA0 : 0 ≤ ∏ p ∈ (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ m),
      (1 + |gS m p| * Real.sqrt p) := prod_nonneg fun p _ => by positivity
  have hB0 : 0 ≤ ∏ p ∈ (primesTo Q).filter (fun p : ℕ => ¬ (p : ℤ) ∣ m),
      (1 + |gS m p| * Real.sqrt p) := prod_nonneg fun p _ => by positivity
  calc _ ≤ 3 ^ omegaQ Q m * 21 := mul_le_mul hA hB hB0 (by positivity)
    _ = 21 * 3 ^ omegaQ Q m := by ring

end MajorArcGRH


open Finset ArithmeticFunction

namespace MajorArcGRH

private theorem sqrt_mass_on_initial_segment (m : ℤ) (Q : ℕ) (hm : Even m) :
    ∑ q ∈ Icc 1 Q, gSq m q ≤ 21 * 3 ^ omegaQ Q m := by
  classical
  let D := (∏ p ∈ primesTo Q, p).divisors
  let S := Icc 1 Q
  have hpos (q : ℕ) : 0 ≤ gSq m q := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hsupp {q : ℕ} (hq : q ∈ S) (h : gS m q ≠ 0) : q ∈ D := by
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hns
      apply h
      rw [gS_apply, moebius_eq_zero_of_not_squarefree hns]
      simp
    apply Nat.mem_divisors.mpr
    refine ⟨?_, prod_primesTo_ne_zero Q⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    have hle := Nat.le_of_dvd (by omega : 0 < q) (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ = ∑ q ∈ S.filter (· ∈ D), gSq m q := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq hout
      have hz : gS m q = 0 := by
        by_contra hn
        exact hout (mem_filter.mpr ⟨hq, hsupp hq hn⟩)
      change |gS m q| * Real.sqrt q = 0
      simp [hz]
    _ ≤ ∑ q ∈ D, gSq m q := sum_le_sum_of_subset_of_nonneg
      (fun _ h => (mem_filter.mp h).2) (fun q _ _ => hpos q)
    _ = ∏ p ∈ primesTo Q, (1 + |gS m p| * Real.sqrt p) :=
      euler_sum m Q (gSq m) (isMultiplicative_gSq m)
    _ ≤ _ := rankin_prod_le m hm Q

/-- The singular-integral truncation error in PR 94, uniform in both segments. -/
theorem singular_integral_tail_rankin (mq : ℕ → ℂ) (cq : ℕ → ℤ → ℂ) (mq_sq_cq : ∀ {q : ℕ}, 0 < q → ∀ m : ℤ, mq q ^ 2 * cq q m = ((gS m q : ℝ) : ℂ)) {Q : ℕ} (hQ : 0 < Q) (N : ℕ) (m : ℤ) (hm : Even m) :
    ∑ q ∈ Icc 1 Q, ‖mq q ^ 2 * cq q m‖ * ((q : ℝ) * N / (2 * Q)) ≤
      21 * 3 ^ omegaQ Q m * ((N : ℝ) / (2 * Real.sqrt Q)) := by
  have hs : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, gSq m q * ((N : ℝ) / (2 * Real.sqrt Q)) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
      rw [mq_sq_cq (by omega : 0 < q) m, Complex.norm_real, Real.norm_eq_abs]
      change _ ≤ (|gS m q| * Real.sqrt q) * _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hqq : (q : ℝ) ≤ Real.sqrt q * Real.sqrt Q := by
        calc
          _ = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hqQ))
            (Real.sqrt_nonneg _)
      have hscale : (q : ℝ) * N / (2 * Q) =
          ((q : ℝ) / Real.sqrt Q) * ((N : ℝ) / (2 * Real.sqrt Q)) := by
        rw [div_mul_div_comm]
        congr 1
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg Q)]
      rw [hscale]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr hqq) (by positivity)
    _ = (∑ q ∈ Icc 1 Q, gSq m q) * ((N : ℝ) / (2 * Real.sqrt Q)) :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_mass_on_initial_segment m Q hm) (by positivity)

end MajorArcGRH

#print axioms MajorArcGRH.singular_integral_tail_rankin
