import ErdosPlateauResult
import JumpSpectrum

open Filter
open scoped Classical

namespace DistanceConfigurations

theorem jump_vertex_cover {n : ℕ} {Y U : Finset Plane} {δ : ℝ}
    (hjump : minimum n < minimum (n+1)) (hY : (lengths Y).card = minimum n + 1)
    (hδ : δ ∈ lengths Y) (hcover : δ ∉ lengths (Y \ U)) : Y.card ≤ n + U.card := by
  have hsub : lengths (Y \ U) ⊆ (lengths Y).erase δ := by
    intro t ht
    exact Finset.mem_erase.mpr ⟨fun h => hcover (h ▸ ht),lengths_mono Finset.sdiff_subset ht⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hδ,hY] at hcard
  have hsize : (Y \ U).card ≤ n := by
    by_contra! ht
    have hm : minimum (n+1) ≤ minimum (Y \ U).card := minimum_mono ht
    have hu := minimum_le (A := Y \ U) rfl
    omega
  have hu : Y ⊆ (Y \ U) ∪ U := by intro x hx; by_cases h : x ∈ U <;> simp [hx,h]
  exact (Finset.card_le_card hu).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hsize U.card))

theorem eventually_iff_at_jumps :
    (∀ᶠ n : ℕ in atTop, ∃ A B : Finset Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B) ↔
    (∀ᶠ n : ℕ in atTop, minimum n < minimum (n+1) →
      ∃ A B : Finset Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B) := by
  constructor
  · intro ht
    exact ht.mono fun _ h _ => h
  · intro ht
    filter_upwards [ht,eventually_ge_atTop 90000] with n h hn
    rcases (minimum_mono (Nat.le_succ n)).eq_or_lt with he | hj
    · exact explicit_plateau hn he
    · exact h hj

end DistanceConfigurations

