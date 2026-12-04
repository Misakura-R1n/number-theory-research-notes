import Mathlib

namespace P647Template

open Finset

def knownPart (S : Finset ℕ) (h : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∏ p ∈ S, p ^ (j + h p).factorization p

def period (S : Finset ℕ) (E : ℕ) : ℕ := ∏ p ∈ S, p ^ E

theorem valuation_of_shift {p n j h E : ℕ} (hp : p.Prime) (hj : 0 < j) (hjn : j < n)
    (hsmall : j + h < p ^ E) (hdiv : p ^ E ∣ n + h) :
    (n - j).factorization p = (j + h).factorization p := by
  have hn0 : n - j ≠ 0 := by omega
  have hj0 : j + h ≠ 0 := by omega
  let e := (j+h).factorization p
  have he : e < E := (pow_lt_pow_iff_right₀ hp.one_lt).mp
    ((Nat.ordProj_le p hj0).trans_lt hsmall)
  have htransfer (i : ℕ) (hi : i ≤ E) : p^i ∣ n-j ↔ p^i ∣ j+h := by
    have hsum : p^i ∣ n+h := (pow_dvd_pow p hi).trans hdiv
    constructor
    · intro hd
      simpa only [show n+h-(n-j) = j+h by omega] using Nat.dvd_sub hsum hd
    · intro hd
      simpa only [show n+h-(j+h) = n-j by omega] using Nat.dvd_sub hsum hd
  have hlo := (hp.pow_dvd_iff_le_factorization hn0).mp
    ((htransfer e he.le).mpr (Nat.ordProj_dvd (j+h) p))
  have hhi : ¬ e+1 ≤ (n-j).factorization p := by
    intro hle
    exact Nat.pow_succ_factorization_not_dvd hj0 hp
      ((htransfer (e+1) he).mp ((hp.pow_dvd_iff_le_factorization hn0).mpr hle))
  change (n-j).factorization p = e
  omega

private theorem split_known (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    ∃ c : ℕ, m = (∏ p ∈ S, p ^ m.factorization p) * c ∧ ∀ p ∈ S, p.Coprime c := by
  let F (p : ℕ) := p ^ m.factorization p
  let A := m.primeFactors
  have hsub : (A.filter (· ∈ S)) ⊆ S := fun _ hp => (mem_filter.mp hp).2
  have hprod : (A.filter (· ∈ S)).prod F = S.prod F := by
    apply Finset.prod_subset hsub
    intro p hps hp
    have hpd : ¬ p ∣ m := fun hd => hp (mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hS p hps, hd, hm⟩, hps⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hpd]
  refine ⟨(A.filter (· ∉ S)).prod F, ?_, ?_⟩
  · change m = S.prod F * (A.filter (· ∉ S)).prod F
    rw [← hprod, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization hm
  · intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hqm, hqn⟩ := mem_filter.mp hq
    exact ((Nat.coprime_primes (hS p hp) (Nat.prime_of_mem_primeFactors hqm)).mpr
      (fun e => hqn (e ▸ hp))).pow_right _

theorem finite_template (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (h : ℕ → ℕ) (K E : ℕ) (hcap : ∀ p ∈ S, K + h p < p ^ E) :
    0 < period S E ∧ ∃ a : ℕ, K < a ∧ ∀ t j : ℕ, 0 < j → j ≤ K →
      ∃ c : ℕ, a + t * period S E - j = knownPart S h j * c ∧ ∀ p ∈ S, p.Coprime c := by
  let M (p : ℕ) := p ^ E
  let r (p : ℕ) := M p - h p
  have hpos (p : ℕ) (hp : p ∈ S) : 0 < M p := pow_pos (hS p hp).pos E
  have stepPos : 0 < period S E := Finset.prod_pos hpos
  let x := Nat.chineseRemainderOfFinset r M S (fun p hp => (hpos p hp).ne') (by
    intro p hp q hq hpq
    exact (((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq).pow_left E).pow_right E)
  have hcrt (p : ℕ) (hp : p ∈ S) : M p ∣ x.val + h p := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hc := (x.property p hp).add_right (h p)
    have he : r p + h p = M p := Nat.sub_add_cancel (by
      have := hcap p hp
      change h p ≤ p ^ E
      omega)
    exact hc.trans (he ▸ Nat.modulus_modEq_zero)
  let a := x.val + (K+1) * period S E
  have ha : K < a := by
    have hl := Nat.mul_le_mul_left (K+1) stepPos
    dsimp [a]
    omega
  refine ⟨stepPos, a, ha, fun t j hj hjK => ?_⟩
  let n := a + t * period S E
  have hjn : j < n := by dsimp [n]; omega
  have hval (p : ℕ) (hp : p ∈ S) : (n-j).factorization p = (j+h p).factorization p := by
    apply valuation_of_shift (hS p hp) hj hjn ((Nat.add_le_add_right hjK _).trans_lt (hcap p hp))
    have hd : M p ∣ period S E := Finset.dvd_prod_of_mem M hp
    have htotal := dvd_add (hcrt p hp) (dvd_mul_of_dvd_right hd (K+1+t))
    convert htotal using 1
    dsimp [n, a, M]
    ring
  obtain ⟨c, hc, hcop⟩ := split_known S hS (m := n-j) (by omega)
  refine ⟨c, ?_, hcop⟩
  change n-j = knownPart S h j * c
  rw [hc]
  congr 1
  exact Finset.prod_congr rfl fun p hp => congrArg (p ^ ·) (hval p hp)

theorem knownPart_replace (S U : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hU : U ⊆ S)
    {j : ℕ} (hj : j ≠ 0) (hsup : j.primeFactors ⊆ S) (h : ℕ → ℕ)
    (hzero : ∀ p ∈ S, p ∉ U → h p = 0) :
    knownPart S h j = j / (∏ p ∈ U, p ^ j.factorization p) * knownPart U h j := by
  let F (p : ℕ) := p ^ j.factorization p
  let G (p : ℕ) := p ^ (j + h p).factorization p
  have hfull : j.primeFactors.prod F = S.prod F := by
    apply Finset.prod_subset hsup
    intro p hps hp
    have hnd : ¬ p ∣ j := fun hd => hp (Nat.mem_primeFactors.mpr ⟨hS p hps, hd, hj⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  have hJ : (S \ U).prod F * U.prod F = j :=
    (Finset.prod_sdiff hU).trans (hfull.symm.trans (Nat.prod_primeFactors_pow_factorization hj).symm)
  have hpos : 0 < U.prod F := Finset.prod_pos fun p hp => pow_pos (hS p (hU hp)).pos _
  have hdiv : j / U.prod F = (S \ U).prod F := by
    calc
      _ = ((S \ U).prod F * U.prod F) / U.prod F := congrArg (· / U.prod F) hJ.symm
      _ = _ := Nat.mul_div_cancel _ hpos
  have hrest : (S \ U).prod G = (S \ U).prod F := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hps, hpu⟩ := mem_sdiff.mp hp
    simp [G, F, hzero p hps hpu]
  change S.prod G = j / U.prod F * U.prod G
  rw [← Finset.prod_sdiff hU, hrest, hdiv]

def shiftedPrimes : Finset ℕ := {2, 17, 19}

def threeShift (h2 h17 h19 p : ℕ) : ℕ :=
  if p = 2 then h2 else if p = 17 then h17 else if p = 19 then h19 else 0

def threePart (h2 h17 h19 j : ℕ) : ℕ :=
  j / (∏ p ∈ shiftedPrimes, p ^ j.factorization p) *
    knownPart shiftedPrimes (threeShift h2 h17 h19) j

theorem three_shift_progression (K R h2 h17 h19 : ℕ)
    (hh2 : h2 ≤ 18) (hh17 : h17 ≤ 18) (hh19 : h19 ≤ 18) :
    ∃ P > 0, ∃ a > K, ∀ t j : ℕ, 0 < j → j ≤ K →
      ∃ c : ℕ, a + t * P - j = threePart h2 h17 h19 j * c ∧
        (threePart h2 h17 h19 j).Coprime c ∧
        ∀ p : ℕ, p.Prime → p ≤ R → p.Coprime c := by
  let B := max (max R K) 19
  let S := (range (B+1)).filter Nat.Prime
  have hpr : ∀ p ∈ S, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  have memS {p : ℕ} (hp : p.Prime) (h : p ≤ B) : p ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
  have hBK : K ≤ B := (le_max_right R K).trans (le_max_left _ _)
  have hBR : R ≤ B := (le_max_left R K).trans (le_max_left _ _)
  have hB19 : 19 ≤ B := le_max_right _ _
  let h := threeShift h2 h17 h19
  have hcap (p : ℕ) (hp : p ∈ S) : K + h p < p ^ (K+18) := by
    have h18 : h p ≤ 18 := by
      dsimp [h, threeShift]
      split_ifs <;> omega
    exact ((Nat.add_le_add_left h18 K).trans_lt (K+18).lt_two_pow_self).trans_le
      (Nat.pow_le_pow_left (hpr p hp).two_le _)
  obtain ⟨hP, a, ha, ht⟩ := finite_template S hpr h K (K+18) hcap
  refine ⟨period S (K+18), hP, a, ha, fun t j hj hjK => ?_⟩
  obtain ⟨c, hc, hcop⟩ := ht t j hj hjK
  have hU : shiftedPrimes ⊆ S := by
    intro p hp
    have hp' : p = 2 ∨ p = 17 ∨ p = 19 := by simpa [shiftedPrimes] using hp
    rcases hp' with rfl | rfl | rfl <;> exact memS (by decide) (by omega)
  have hsup : j.primeFactors ⊆ S := fun p hp =>
    memS (Nat.prime_of_mem_primeFactors hp) ((Nat.le_of_dvd hj (Nat.dvd_of_mem_primeFactors hp)).trans
      (hjK.trans hBK))
  have hzero (p : ℕ) (_ : p ∈ S) (hp : p ∉ shiftedPrimes) : h p = 0 := by
    simp only [shiftedPrimes, mem_insert, mem_singleton, not_or] at hp
    simp [h, threeShift, hp.1, hp.2.1, hp.2.2]
  have hpart : knownPart S h j = threePart h2 h17 h19 j :=
    knownPart_replace S shiftedPrimes hpr hU hj.ne' hsup h hzero
  have hcopPart : (knownPart S h j).Coprime c :=
    Nat.Coprime.prod_left fun p hp => (hcop p hp).pow_left _
  rw [hpart] at hc hcopPart
  exact ⟨c, hc, hcopPart, fun p hp hR => hcop p (memS hp (hR.trans hBR))⟩

end P647Template
