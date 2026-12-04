import PrimeDeletions
import Mathlib.Data.Nat.Factorization.Basic

namespace PrimitiveComponent

def supportedNondeficientMultiples (n₀ : ℕ) : Set ℕ :=
  {n | 0 < n ∧ n₀ ∣ n ∧ n.primeFactors = n₀.primeFactors ∧ 2 ≤ n.abundancyIndex}

theorem exists_least_supported_multiple {n₀ : ℕ}
    (hex : (supportedNondeficientMultiples n₀).Nonempty) :
    ∃ N, IsLeast (supportedNondeficientMultiples n₀) N := by
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩

theorem baseline_dvd_deletion_iff {n₀ N p : ℕ} (hN : 0 < N) (hbase : n₀ ∣ N)
    (hp : p ∈ N.primeFactors) :
    n₀ ∣ N / p ↔ n₀.factorization p < N.factorization p := by
  have h₀ := (Nat.pos_of_dvd_of_pos hbase hN).ne'
  obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  have hd := (Nat.div_pos (Nat.le_of_dvd hN hpd) hprime.pos).ne'
  have hpos := hprime.factorization_pos_of_dvd hN.ne' hpd
  have hle : n₀.factorization ≤ N.factorization :=
    (Nat.factorization_le_iff_dvd h₀ hN.ne').mpr hbase
  rw [← Nat.factorization_le_iff_dvd h₀ hd, Nat.factorization_div hpd]
  constructor
  · intro h
    have h' := h p
    simp only [Finsupp.tsub_apply, hprime.factorization_self] at h'
    omega
  · intro h r
    by_cases hr : r = p
    · subst r
      simp only [Finsupp.tsub_apply, hprime.factorization_self]
      omega
    · simpa [Finsupp.tsub_apply, hprime.factorization, Finsupp.single_eq_of_ne hr] using hle r

theorem least_deletion_deficient_of_increased {n₀ N p : ℕ}
    (hmin : IsLeast (supportedNondeficientMultiples n₀) N)
    (hp : p ∈ N.primeFactors) (hgt : n₀.factorization p < N.factorization p) :
    (N / p).abundancyIndex < 2 := by
  obtain ⟨hN, hb, hs, _⟩ := hmin.1
  obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  have hdpos := Nat.div_pos (Nat.le_of_dvd hN hpd) hprime.pos
  have hdvd := (baseline_dvd_deletion_iff hN hb hp).mpr hgt
  have hs₁ := Nat.primeFactors_mono hdvd hdpos.ne'
  have hs₂ := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpd) hN.ne'
  rw [hs] at hs₂
  by_contra! h
  exact (Nat.not_le_of_lt (Nat.div_lt_self hN hprime.one_lt))
    (hmin.2 ⟨hdpos, hdvd, Finset.Subset.antisymm hs₂ hs₁, h⟩)

theorem least_nondeficient_deletion_at_baseline {n₀ N p : ℕ}
    (hmin : IsLeast (supportedNondeficientMultiples n₀) N)
    (hp : p ∈ N.primeFactors) (hbad : 2 ≤ (N / p).abundancyIndex) :
    N.factorization p = n₀.factorization p := by
  obtain ⟨hN, hb, _, _⟩ := hmin.1
  have hd := (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos hb hN).ne' hN.ne').mpr hb
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h =>
    (not_lt_of_ge hbad) (least_deletion_deficient_of_increased hmin hp h)) (hd p)

theorem exists_other_increased_deletion {n₀ N p : ℕ}
    (hmin : IsLeast (supportedNondeficientMultiples n₀) N)
    (hne : n₀ ≠ N) (hp : p ∈ N.primeFactors) (hbad : 2 ≤ (N / p).abundancyIndex) :
    ∃ q ∈ N.primeFactors, q ≠ p ∧ n₀.factorization q < N.factorization q ∧
      (N / q).abundancyIndex < 2 := by
  obtain ⟨hN, hb, _, _⟩ := hmin.1
  obtain ⟨q, hq, hqd, hdiv⟩ := Nat.exists_prime_and_dvd_and_dvd_div hb hne
  have hqm := Nat.mem_primeFactors.mpr ⟨hq, hqd, hN.ne'⟩
  have hgt := (baseline_dvd_deletion_iff hN hb hqm).mp hdiv
  have hdef := least_deletion_deficient_of_increased hmin hqm hgt
  have heq := least_nondeficient_deletion_at_baseline hmin hp hbad
  exact ⟨q, hqm, fun h => by subst q; omega, hgt, hdef⟩

theorem least_nonprimitive_deletions {n₀ N : ℕ}
    (hmin : IsLeast (supportedNondeficientMultiples n₀) N)
    (hbase : ∀ p ∈ n₀.primeFactors, (n₀ / p).abundancyIndex < 2)
    (hfailure : ¬ ∀ d : ℕ, d ∣ N → d < N → d.divisors.sum id < 2 * d) :
    ∃ p ∈ N.primeFactors, N.factorization p = n₀.factorization p ∧
      2 ≤ (N / p).abundancyIndex ∧ ∃ q ∈ N.primeFactors, q ≠ p ∧
        n₀.factorization q < N.factorization q ∧ (N / q).abundancyIndex < 2 := by
  have hN : 0 < N := hmin.1.1
  rw [primitive_iff_prime_deletions N hN] at hfailure
  push Not at hfailure
  obtain ⟨p, hp, hbad⟩ := hfailure
  have hne : n₀ ≠ N := by
    rintro rfl
    exact (not_lt_of_ge hbad) (hbase p hp)
  exact ⟨p, hp, least_nondeficient_deletion_at_baseline hmin hp hbad, hbad,
    exists_other_increased_deletion hmin hne hp hbad⟩

end PrimitiveComponent
