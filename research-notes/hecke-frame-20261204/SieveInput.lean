import FrozenHecke
import Conjectures.Goldbach.CentralSieveUpper

open Finset Filter
open scoped BigOperators Topology

namespace HeckeSieve

private noncomputable def sg (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1+1/((p:ℝ)-2))

private theorem sg_sq (s : Finset ℕ) (H : ∀ p ∈ s, 3 ≤ p ∧ p % 2 = 1) :
    (sg s)^2 ≤ if s = ∅ then 1 else 4*(s.card:ℝ) := by
  classical
  revert H
  refine Finset.induction_on_max (motive := fun t => (∀ p ∈ t, 3 ≤ p ∧ p % 2 = 1) → (sg t)^2 ≤ if t = ∅ then 1 else 4*(t.card:ℝ)) s ?_ ?_
  · simp [sg]
  intro a t htop ih hall
  have hat : a ∉ t := fun h => (htop a h).false
  have ha := hall a (mem_insert_self ..)
  have ht (p : ℕ) (hp : p ∈ t) := hall p (mem_insert_of_mem hp)
  have ha3 : (3:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha.1
  have hden : 0 < (a:ℝ)-2 := by linarith
  have cardlim : t.card ≤ a/2-1 := by
    have hh : t.card ≤ (Icc 1 (a/2-1)).card := by
      apply Finset.card_le_card_of_injOn (fun p => p/2)
      · intro p hp
        have hh := ht p hp
        have hlt := htop p hp
        change p / 2 ∈ Icc 1 (a/2-1)
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro p hp q hq heq
        have hh := ht p hp
        change p/2 = q/2 at heq
        have hq' := ht q hq
        omega
    simpa using hh
  have hane : 2*t.card + 3 ≤ a := by omega
  have hs : sg (insert a t) = (1+1/((a:ℝ)-2)) * sg t := by
    simp [sg, hat]
  rw [hs, mul_pow, ite_eq_right (Finset.insert_nonempty _ _).ne_empty, card_insert_of_notMem hat]
  by_cases hte : t = ∅
  · subst t
    simp only [sg, prod_empty, one_pow, mul_one, card_empty, zero_add, Nat.cast_one]
    have h1 : 1 ≤ (a:ℝ)-2 := by linarith
    have hrec : 1/((a:ℝ)-2) ≤ 1 := (div_le_one hden).2 h1
    have hpos : 0 ≤ 1/((a:ℝ)-2) := by positivity
    nlinarith [sq_nonneg (1-1/((a:ℝ)-2)), mul_nonneg hpos (sub_nonneg.mpr hrec)]
  · have hold := ih ht
    rw [ite_eq_right hte] at hold
    have hk : 0 ≤ (t.card:ℝ) := by positivity
    have hc : 2*(t.card:ℝ) + 1 ≤ (a:ℝ)-2 := by
      have hcast : 2*(t.card:ℝ)+3 ≤ (a:ℝ) := by exact_mod_cast hane
      linarith
    have hcut : 1 / ((a:ℝ)-2) ≤ 1 / (2*(t.card:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) hc
    have hsq : (1+1/((a:ℝ)-2))^2 ≤ (1+1/(2*(t.card:ℝ)+1))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    refine (mul_le_mul hsq hold (sq_nonneg _) (by positivity)).trans ?_
    push_cast
    field_simp
    nlinarith

private theorem sg_bound {n : ℕ} (hn : 0 < n) :
    sg (n.primeFactors.filter (fun p => 2<p)) ^ 2 ≤ 4 * (Real.log n / Real.log 2 + 1) := by
  let s := n.primeFactors.filter (fun p => 2<p)
  have hs := sg_sq s (fun p hp => by
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨b, hb'⟩ := (Nat.prime_of_mem_primeFactors ha).odd_of_ne_two (by omega)
    exact ⟨by omega, by omega⟩)
  have pow_le : 2^s.card ≤ n := by
    calc
      2^s.card = ∏ _p ∈ s, 2 := by simp
      _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega)
      _ ≤ ∏ p ∈ n.primeFactors, p := Nat.le_of_dvd (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
      _ ≤ n := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hc : (s.card:ℝ)*Real.log 2 ≤ Real.log n := by
    have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^s.card)
      (by exact_mod_cast pow_le : (2:ℝ)^s.card ≤ n)
    simpa only [Real.log_pow] using hlog
  have hr : (s.card:ℝ) ≤ Real.log n / Real.log 2 := (le_div_iff₀ (Real.log_pos (by norm_num))).2 hc
  change sg s ^ 2 ≤ _
  split at hs <;> linarith [show 0 ≤ (s.card:ℝ) by positivity]

private noncomputable def wt (p : ℕ) := if p.Prime then Real.log (p:ℝ) else 0

private def center (n : ℕ) :=
  (range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n)

private noncomputable def centralSum (n : ℕ) :=
  ∑ p ∈ center n, wt p * wt (n-p)

def bad (n : ℕ) (a : Fin 30) :=
  MomentRepair.paired (FrozenHecke.primes n) (fun p => n-p)
    (MomentRepair.sector (FrozenHecke.primes n) FrozenHecke.label a)

private theorem wt_nonneg (p : ℕ) : 0 ≤ wt p := by
  unfold wt
  split
  · next h => exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

private theorem bad_log_le (n : ℕ) (hn : 9 ≤ n) (a : Fin 30) :
    (∑ p ∈ bad n a, Real.log (p:ℝ)) * Real.log n ≤ 2*centralSum n := by
  have mem_bad (p : ℕ) (hp : p ∈ bad n a) :
      p ∈ FrozenHecke.primes n ∧ n-p ∈ FrozenHecke.primes n := by
    have hb := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp hb.1).1,hb.2⟩
  have member (p : ℕ) (hp : p ∈ FrozenHecke.primes n) :
      n ≤ 3*p ∧ 3*p ≤ 2*n ∧ p.Prime := by
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    have hs := Finset.mem_Icc.mp hi
    exact ⟨by omega, by omega, hp⟩
  have sub : bad n a ⊆ center n := by
    intro p hp
    obtain ⟨h1,h2,-⟩ := member p (mem_bad p hp).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h1,h2⟩
  have hsum : (∑ p ∈ bad n a, wt p * wt (n-p)) ≤ centralSum n :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => mul_nonneg (wt_nonneg _) (wt_nonneg _))
  calc
    _ ≤ ∑ p ∈ bad n a, 2*(wt p * wt (n-p)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpi,hqi⟩ := mem_bad p hp
      obtain ⟨-, -, hpr⟩ := member p hpi
      obtain ⟨hN, -, hqr⟩ := member (n-p) hqi
      have hq : 3 ≤ n-p := by omega
      have hsq : n ≤ (n-p)^2 := hN.trans (by nlinarith [Nat.mul_le_mul_right (n-p) hq])
      have hl := Real.log_le_log (show 0 < (n:ℝ) by positivity)
        (by exact_mod_cast hsq : (n:ℝ) ≤ ((n-p:ℕ):ℝ)^2)
      rw [Real.log_pow] at hl
      change Real.log (n:ℝ) ≤ 2 * Real.log ((n-p:ℕ):ℝ) at hl
      simp only [wt, hpr, hqr, ite_true]
      have hpos : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      nlinarith only [mul_le_mul_of_nonneg_left hl hpos]
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

/-- The frozen deletion budget holds for every residue class at all sufficiently
large even scales. The sole community input is the central binary upper sieve. -/
theorem eventual_bad_budget_scaled (C : ℝ) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n → ∀ a : Fin 30,
    C*(((2*FrozenHecke.degree n:ℕ):ℝ)+1)^3 *
      (∑ p ∈ bad n a, Real.log (p:ℝ)) ≤ (n:ℝ)/64 := by
  obtain ⟨K,hK,N,hN⟩ := Conjectures.Goldbach.CentralSieveUpper
  let z (n : ℕ) := (Real.log (n:ℝ))^(1/8:ℝ)
  have hzInf : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/8:ℝ))).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hzInf.eventually_ge_atTop (max 1 (13824*C*K)))
  refine ⟨max 9 (max N N₀),?_⟩
  intro n hn he a
  have hn9 : 9 ≤ n := by omega
  have hnz : 0 < n := by omega
  have hnt : 0 ≤ (n:ℝ) := by positivity
  have hL : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hz1 : 1 ≤ z n := (le_max_left _ _).trans (hN₀ n (by omega))
  have hzK : 13824*C*K ≤ z n := (le_max_right _ _).trans (hN₀ n (by omega))
  have hzpos : 0 < z n := by linarith
  have hz8 : z n ^ 8 = Real.log (n:ℝ) := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
    norm_num
  have hlarge : 1 ≤ Real.log (n:ℝ) := by
    rw [← hz8]
    exact one_le_pow₀ hz1
  let S := sg (n.primeFactors.filter (fun p => 2<p))
  have hS : S ≤ 4 * z n ^ 4 := by
    have hh := sg_bound hnz
    change S^2 ≤ _ at hh
    have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
      norm_num at h ⊢
      linarith only [h]
    have hdiv : Real.log (n:ℝ) / Real.log 2 ≤ 2 * Real.log (n:ℝ) := by
      apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
      nlinarith only [mul_le_mul_of_nonneg_right h2 hL]
    have hsmall : S ^ 2 ≤ (4*z n^4)^2 := by
      nlinarith only [hh, hdiv, hlarge, hz8]
    exact (le_abs_self S).trans ((sq_le_sq₀ (abs_nonneg S) (by positivity)).mp (by simpa using hsmall))
  let B := ∑ p ∈ bad n a, Real.log (p:ℝ)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun p hp => by
    have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
    exact Real.log_nonneg (by exact_mod_cast Nat.Prime.one_le hp'))
  have hSieve := hN n (by omega) he
  change centralSum n ≤ K*(n:ℝ)*S at hSieve
  have hc := bad_log_le n hn9 a
  change B*Real.log (n:ℝ) ≤ 2*centralSum n at hc
  have hB4 : B*(z n)^4 ≤ 8*K*n := by
    apply le_of_mul_le_mul_right (a := (z n)^4) _ (by positivity)
    have hKS := mul_le_mul_of_nonneg_left hS (show 0 ≤ K*(n:ℝ) by positivity)
    rw [← hz8] at hc
    nlinarith only [hc, hSieve, hKS]
  have hd : (FrozenHecke.degree n:ℝ) ≤ z n := Nat.floor_le (by positivity : 0 ≤ z n)
  have horder : (((2*FrozenHecke.degree n:ℕ):ℝ)+1)^3 ≤ (3*z n)^3 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  change C*(_+1)^3*B ≤ _
  calc
    _ ≤ 27*C*z n^3*B := by
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right horder hB) hC.le]
    _ ≤ (n:ℝ)/64 := by
      apply le_of_mul_le_mul_right (a := z n) _ hzpos
      have hscale := mul_le_mul_of_nonneg_right hzK hnt
      nlinarith only [mul_le_mul_of_nonneg_left hB4 (show 0 ≤ 27*C by positivity), hscale]

theorem eventual_bad_budget : ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n → ∀ a : Fin 30,
    2*(((2*FrozenHecke.degree n:ℕ):ℝ)+1)^3 *
      (∑ p ∈ bad n a, Real.log (p:ℝ)) ≤ (n:ℝ)/64 :=
  eventual_bad_budget_scaled 2 (by norm_num)

end HeckeSieve
