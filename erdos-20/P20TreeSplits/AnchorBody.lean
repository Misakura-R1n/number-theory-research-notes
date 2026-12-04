namespace SunflowerSplits

open OAI.Combinatorics.Sunflower OAI.Combinatorics.Sunflower.Placement
open scoped Classical

theorem anchor_obstruction {n : ℕ} (hn : 0 < n) {E : Type*} (F : Finset E)
    (a : E → ℝ) (c : E → Site n → Bool)
    (ha : ∀ e ∈ F, 0 ≤ a e)
    (hcompat : ∀ e ∈ F, ∀ f ∈ F, Compatible (c e) (c f))
    (hdef : (∑ g : Fin (n + 2), price F a c (fiber g)) < price F a c Finset.univ) :
    ∃ q ∈ anchorRules (0 : Fin (n + 2)) 1, ∀ d : RuleSites q, ¬ d.Works (price F a c) := by
  classical
  obtain ⟨e,he,hpos,hcross,hnog⟩ := deficit_edge ha fiber Finset.univ hdef
  let pick (g : Fin (n + 2)) := (fiber_nonempty g).choose
  let col (g : Fin (n + 2)) := c e (pick g)
  have mono (s : Site n) : c e s = col (group s) := by
    by_contra hz
    apply hnog (group s)
    exact cross_of_two (mem_fiber.mpr rfl) (fiber_nonempty (group s)).choose_spec hz
  have hbad : ∃ q ∈ anchorRules (0 : Fin (n + 2)) 1, ¬ q.Holds col := by
    by_contra! hall
    rcases admissible_of_anchorRules (Fin.zero_ne_one : (0 : Fin (n + 2)) ≠ 1) col hall with h | h
    · obtain ⟨s,_,hs⟩ := hcross false
      obtain ⟨t,_,ht⟩ := hcross true
      have eq := (mono s).trans ((h (group s) (group t)).trans (mono t).symm)
      simp [hs,ht] at eq
    · have hb : n + 2 ≤ 2 := by simpa using Fintype.card_le_of_injective col h
      omega
  obtain ⟨q,hq,hbadq⟩ := hbad
  obtain ⟨hlr,hlt⟩ := (q.not_holds_iff col).mp hbadq
  refine ⟨q,hq,?_⟩
  intro d
  have hw := separated_union ha he hpos (hcompat e he)
    (d.hL.mono (Finset.subset_union_left (s₂ := d.R))) d.hT hlt
    (fun s hs => (mono s).trans (d.antecedent_const col hlr s hs))
    (fun s hs => (mono s).trans (d.target_const col s hs))
  have hnT := price_nonneg ha c d.T
  intro hworks
  rcases hworks with hgap | ⟨s,hT,hcopy⟩
  · linarith
  · rw [hT] at hnT
    rw [hT, Finset.union_singleton, hcopy] at hw
    linarith

end SunflowerSplits