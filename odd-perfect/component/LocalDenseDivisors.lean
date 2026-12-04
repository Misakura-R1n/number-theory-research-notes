import LocalFinite
import Mathlib.Basic.Real.Basic

open Finset

namespace PrimitiveComponent.LocalFinite

theorem divisor_cover (S : Finset ℕ) (H : ℕ) (hH : 1 ≤ H)
    (hpos : ∀ x ∈ S, 0 < x) (hg : ∀ p ∈ S, p ≤ H * rad (S.filter (· < p))) :
    ∀ y : ℝ, 1 ≤ y → y ≤ rad S →
      ∃ a : ℕ, a ∣ rad S ∧ (a : ℝ) ≤ y ∧ y ≤ H * (a : ℝ) := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro y hyl hyh
    refine ⟨1,one_dvd _,hyl,?_⟩
    simpa [rad] using (le_trans hyh (show (rad ∅ : ℝ) ≤ H by simpa [rad] using hH))
  | insert p S hp ih =>
    have hnot : p ∉ S := fun hs => (lt_irrefl p) (hp p hs)
    have hnew := hpos p (mem_insert_self p S)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hnew
    have hsmall : ∀ q ∈ S, q ≤ H * rad (S.filter (· < q)) := by
      intro q hq
      simpa [Finset.filter_insert, not_lt_of_ge (hp q hq).le] using
        hg q (mem_insert_of_mem hq)
    have hprev := ih (fun q hq => hpos q (mem_insert_of_mem hq)) hsmall
    have hgap : p ≤ H * rad S := by
      simpa [Finset.filter_insert,Finset.filter_true_of_mem hp] using hg p (mem_insert_self p S)
    have hr : rad (insert p S) = p * rad S := Finset.prod_insert hnot
    intro y hyl hyh
    rw [hr, Nat.cast_mul] at hyh
    rw [hr]
    by_cases hleft : y ≤ rad S
    · obtain ⟨a,ha,hl,hu⟩ := hprev y hyl hleft
      exact ⟨a,dvd_trans ha (dvd_mul_left _ _),hl,hu⟩
    by_cases hright : (p : ℝ) ≤ y
    · have hlo : 1 ≤ y/p := (le_div_iff₀ hp0).mpr (by simpa using hright)
      have hhi : y/p ≤ rad S := (div_le_iff₀ hp0).mpr (by simpa [mul_comm] using hyh)
      obtain ⟨a,ha,hl,hu⟩ := hprev (y/p) hlo hhi
      refine ⟨p*a, mul_dvd_mul_left p ha, ?_, ?_⟩
      · rw [Nat.cast_mul, mul_comm]
        exact (le_div_iff₀ hp0).mp hl
      · rw [Nat.cast_mul]
        have hh := (div_le_iff₀ hp0).mp hu
        linarith only [hh]
    · refine ⟨rad S,dvd_mul_left _ _,(lt_of_not_ge hleft).le,?_⟩
      have h := (not_le.mp hright).le
      exact h.trans (by exact_mod_cast hgap)

theorem counter_divisor_cover {n : ℕ} (hn : counterOn n) :
    ∀ y : ℝ, 1 ≤ y → y ≤ radical n →
      ∃ a : ℕ, a ∣ radical n ∧ (a : ℝ) ≤ y ∧
        y ≤ (2*n.primeFactors.card : ℕ) * (a : ℝ) := by
  obtain ⟨m,hm,hS,hnd,hpr,hbig⟩ := hn
  have hr := (support_invariants hS).1
  rw [← hr, ← hS]
  have hm1 : m ≠ 1 := by rintro rfl; norm_num at hnd
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hm1
  have hmem := hp.mem_primeFactors hpd hm.ne'
  have hcard := Finset.card_pos.mpr (show m.primeFactors.Nonempty from ⟨p,hmem⟩)
  apply divisor_cover m.primeFactors (2*m.primeFactors.card) (by omega)
    (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  intro q hq
  exact (counter_next_prime hm hnd hpr hbig hq).le.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)))

theorem totient_modulus {R a D : ℕ} (ha : a ∣ R) (hg : R = 2 * R.totient + D) :
    2 * a.totient ∣ R - D := by
  have h := Nat.totient_dvd_of_dvd ha
  rw [show R-D=2*R.totient by omega]
  exact mul_dvd_mul_left 2 h

end PrimitiveComponent.LocalFinite


