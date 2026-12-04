import Mathlib

namespace DivisorModel

open Finset

theorem equal_card_transfer (s p c : Finset ℕ) (Q : ℕ)
    (hp : p ⊆ s) (hc : c ⊆ s) (hpc : Disjoint p c) (hsize : p.card ≤ c.card)
    (hrough : ∀ d, 1 < d → d ≤ Q → ∀ x ∈ p ∪ c, ¬ d ∣ x) :
    ∃ w : ℕ → ℝ,
      (∀ x, 0 ≤ w x ∧ w x ≤ 2) ∧
      (∀ x ∈ p, w x = 0) ∧
      (∀ x ∉ p, 1 ≤ w x) ∧
      ∀ d, 0 < d → d ≤ Q →
        (∑ x ∈ s.filter (fun x => d ∣ x), w x) = (s.filter (fun x => d ∣ x)).card := by
  classical
  obtain ⟨t, htc, hcard⟩ := Finset.exists_subset_card_eq hsize
  let w (x : ℕ) : ℝ := 1 + (if x ∈ t then 1 else 0) - (if x ∈ p then 1 else 0)
  have hpt : ∀ x ∈ p, x ∉ t := fun x hx ht => Finset.disjoint_left.mp hpc hx (htc ht)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases ht : x ∈ t <;> by_cases hx : x ∈ p <;> norm_num [w, ht, hx]
  · intro x hx
    simp [w, hx, hpt x hx]
  · intro x hx
    by_cases ht : x ∈ t <;> simp [w, hx, ht]
  · intro d hd hdQ
    by_cases h1 : d = 1
    · subst d
      have hts : t ⊆ s := fun _ ht => hc (htc ht)
      have hst : s.filter (fun x => x ∈ t) = t := by
        ext x
        simp only [mem_filter]
        exact ⟨And.right, fun h => ⟨hts h, h⟩⟩
      have hsp : s.filter (fun x => x ∈ p) = p := by
        ext x
        simp only [mem_filter]
        exact ⟨And.right, fun h => ⟨hp h, h⟩⟩
      simp only [one_dvd, Finset.filter_true, w, sum_sub_distrib, sum_add_distrib,
        ← Finset.sum_filter, hst, hsp, sum_const, nsmul_eq_mul, mul_one, hcard]
      ring
    · have hone (x : ℕ) (hs : x ∈ s.filter (fun x => d ∣ x)) : w x = 1 := by
        have hx := (mem_filter.mp hs).2
        have hnc : x ∉ t := fun ht => hrough d (by omega) hdQ x (mem_union_right _ (htc ht)) hx
        have hnp : x ∉ p := fun h => hrough d (by omega) hdQ x (mem_union_left _ h) hx
        simp [w, hnc, hnp]
      rw [sum_congr rfl hone]
      simp

end DivisorModel
