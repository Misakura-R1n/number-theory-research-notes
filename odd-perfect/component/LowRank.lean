import LocalFinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open Finset
namespace PrimitiveComponent

theorem denomin_three {n : ℕ} (h : 3 ∈ n.primeFactors) :
    ((denomin n : ℕ) : ZMod 3) = 0 ∨ ((denomin n : ℕ) : ZMod 3) = 2 := by
  let S := n.primeFactors.erase 3
  have factor (q : ℕ) (hq : q ∈ S) :
      ((q - 1 : ℕ) : ZMod 3) = 0 ∨ ((q - 1 : ℕ) : ZMod 3) = 1 := by
    obtain ⟨hq3,hqn⟩ := Finset.mem_erase.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hqn
    have hz : (q : ZMod 3) ≠ 0 := by
      intro eq
      have dv := (ZMod.natCast_eq_zero_iff q 3).mp eq
      exact hq3 ((Nat.dvd_prime hprime).mp dv |>.resolve_left (by decide)).symm
    rw [Nat.cast_sub hprime.one_le, Nat.cast_one]
    generalize hy : (q : ZMod 3) = y at hz ⊢
    fin_cases y
    · exact (hz rfl).elim
    · decide
    · decide
  have split : (∏ q ∈ S, ((q - 1 : ℕ) : ZMod 3)) = 0 ∨
      (∏ q ∈ S, ((q - 1 : ℕ) : ZMod 3)) = 1 := by
    by_cases hex : ∃ q ∈ S, ((q - 1 : ℕ) : ZMod 3) = 0
    · obtain ⟨q,hq,eq⟩ := hex
      exact Or.inl (Finset.prod_eq_zero hq eq)
    · right
      apply Finset.prod_eq_one
      intro q hq
      exact (factor q hq).resolve_left (fun eq => hex ⟨q,hq,eq⟩)
  have e := Finset.prod_erase_mul n.primeFactors (fun q : ℕ => ((q-1 : ℕ) : ZMod 3)) h
  rw [denomin, Nat.cast_prod, ← e]
  rcases split with z | o
  · left
    simpa [S] using congrArg (fun x : ZMod 3 => x * ((3-1 : ℕ) : ZMod 3)) z
  · right
    simpa [S] using congrArg (fun x : ZMod 3 => x * ((3-1 : ℕ) : ZMod 3)) o

theorem no_gap_one_with_three {n : ℕ} (h : 3 ∈ n.primeFactors) :
    radical n ≠ 2 * denomin n + 1 := by
  intro heq
  have hdiv : 3 ∣ radical n := Finset.dvd_prod_of_mem _ h
  have hz := (ZMod.natCast_eq_zero_iff (radical n) 3).mpr hdiv
  rw [heq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hz
  rcases denomin_three h with h0 | h2
  · rw [h0] at hz
    exact (by decide : ¬(2*(0:ZMod 3)+1=0)) hz
  · rw [h2] at hz
    exact (by decide : ¬(2*(2:ZMod 3)+1=0)) hz

private theorem seven_bound (S : Finset ℕ) (h : ∀ p ∈ S, 7 ≤ p) :
    6 ^ S.card * LocalFinite.rad S ≤ 7 ^ S.card * LocalFinite.den S := by
  have hprod : (∏ p ∈ S, (6*p)) ≤ ∏ p ∈ S, 7*(p-1) := by
    apply Finset.prod_le_prod
    intro p hp
    have := h p hp
    omega
  have e : (∏ p ∈ S, 6*p) = (∏ _p ∈ S, (6:ℕ)) * ∏ p ∈ S, p :=
    Finset.prod_mul_distrib
  rw [e] at hprod
  simpa [Finset.prod_mul_distrib, LocalFinite.rad, LocalFinite.den] using hprod

theorem four_small_exclude {n : ℕ} (hk : n.primeFactors.card ≤ 4)
    (hNo2 : 2 ∉ n.primeFactors) (hNo3 : 3 ∉ n.primeFactors) :
    radical n ≤ 2 * denomin n := by
  let S := n.primeFactors
  have h7 (q : ℕ) (hq : q ∈ S) (hn5 : q ≠ 5) : 7 ≤ q := by
    have hpri := Nat.prime_of_mem_primeFactors hq
    by_contra! hh
    interval_cases q <;> contradiction
  change LocalFinite.rad S ≤ 2 * LocalFinite.den S
  by_cases h5 : 5 ∈ S
  · let T := S.erase 5
    have bound := seven_bound T (fun q hq => h7 q (mem_erase.mp hq).2 (mem_erase.mp hq).1)
    have hcard : T.card + 1 = S.card := card_erase_add_one h5
    have hsmall : T.card ≤ 3 := by change S.card ≤ 4 at hk; omega
    have hR : LocalFinite.rad T * 5 = LocalFinite.rad S := S.prod_erase_mul id h5
    have hF : LocalFinite.den T * 4 = LocalFinite.den S := S.prod_erase_mul (fun p => p-1) h5
    rw [← hR, ← hF]
    generalize T.card = k at bound hsmall
    interval_cases k <;> norm_num at bound <;> omega
  · have bound := seven_bound S (fun q hq => h7 q hq (fun e => h5 (e ▸ hq)))
    change S.card ≤ 4 at hk
    generalize S.card = k at bound hk
    interval_cases k <;> norm_num at bound <;> omega

theorem witness_four {n : ℕ} (hn : 0 < n) (hsig : 2*n ≤ n.divisors.sum id)
    (hprim : isPrimitive n) (hcard : n.primeFactors.card ≤ 4) :
    ∃ p ∈ n.primeFactors, p ^ (n.factorization p + 1) < 2 * radical n := by
  by_contra! hlarge
  have hcase : counterOn n := ⟨n,hn,rfl,hsig,hprim,hlarge⟩
  have hg := (support_necessity hcase).1
  by_cases he : 2 ∣ n
  · obtain ⟨p,hp,hw⟩ := even_witness n hn he hsig hprim
    exact (not_lt_of_ge (hlarge p hp)) hw
  have ht : 2 ∉ n.primeFactors := fun h => he (Nat.dvd_of_mem_primeFactors h)
  have h3 : 3 ∈ n.primeFactors := by
    by_contra h
    exact (not_lt_of_ge (four_small_exclude hcard ht h)) hg
  have hneq := no_gap_one_with_three h3
  have hb := necessary_gap h3 hprim hlarge
  have htwo : radical n ≠ 2 * denomin n + 2 := by
    intro eq
    apply he
    have hrd : 2 ∣ radical n := ⟨denomin n + 1, by omega⟩
    exact dvd_trans hrd (Nat.prod_primeFactors_dvd n)
  omega
end PrimitiveComponent


