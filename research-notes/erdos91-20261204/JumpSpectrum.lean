import Plateau

open scoped Classical

namespace DistanceConfigurations

theorem optimal_and_lengths_of_avoided_distance {n : ℕ} {Y S : Finset Plane} {δ : ℝ}
    (hY : (lengths Y).card = minimum n + 1) (hδ : δ ∈ lengths Y)
    (hSY : S ⊆ Y) (hS : S.card = n) (havoid : δ ∉ lengths S) :
    Optimal S n ∧ lengths S = (lengths Y).erase δ := by
  have hsub : lengths S ⊆ (lengths Y).erase δ := by
    intro t ht
    exact Finset.mem_erase.mpr ⟨fun h => havoid (h ▸ ht), lengths_mono hSY ht⟩
  have hcard : ((lengths Y).erase δ).card = minimum n := by
    rw [Finset.card_erase_of_mem hδ, hY, Nat.add_sub_cancel]
  have heq := Finset.eq_of_subset_of_card_le hsub (hcard ▸ minimum_le hS)
  refine ⟨⟨hS, ?_⟩, heq⟩
  intro T hT
  rw [heq, hcard]
  exact minimum_le hT

theorem diam_le_of_lengths_subset {A B : Finset Plane} (h : lengths A ⊆ lengths B) :
    Metric.diam (A : Set Plane) ≤ Metric.diam (B : Set Plane) := by
  apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
  intro x hx y hy
  by_cases hxy : x = y
  · simpa [hxy] using (Metric.diam_nonneg : 0 ≤ Metric.diam (B : Set Plane))
  have hmem : dist x y ∈ lengths A := Finset.mem_image.mpr
    ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
  obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.mem_image.mp (h hmem)
  obtain ⟨hu, hv, _⟩ := Finset.mem_offDiag.mp huv
  exact heq ▸ Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hu hv

theorem diam_eq_of_lengths_eq {A B : Finset Plane} (h : lengths A = lengths B) :
    Metric.diam (A : Set Plane) = Metric.diam (B : Set Plane) :=
  le_antisymm (diam_le_of_lengths_subset h.le) (diam_le_of_lengths_subset h.ge)

end DistanceConfigurations
