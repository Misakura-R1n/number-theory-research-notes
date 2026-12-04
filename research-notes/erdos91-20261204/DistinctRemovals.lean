import JumpSpectrum

open scoped Classical

namespace DistanceConfigurations

private theorem lengths_subset_of_isometry {A B : Finset Plane} (e : Plane ≃ᵢ Plane)
    (he : e '' (A : Set Plane) = (B : Set Plane)) : lengths A ⊆ lengths B := by
  intro r hr
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
  have maps (z : Plane) (hz : z ∈ A) : e z ∈ B := by
    change e z ∈ (B : Set Plane)
    rw [←he]
    exact Set.mem_image_of_mem e hz
  exact Finset.mem_image.mpr
    ⟨(e x, e y), Finset.mem_offDiag.mpr ⟨maps x hx, maps y hy, e.injective.ne hne⟩, e.dist_eq x y⟩

theorem lengths_eq_of_isometry {A B : Finset Plane} (e : Plane ≃ᵢ Plane)
    (he : e '' (A : Set Plane) = (B : Set Plane)) : lengths A = lengths B := by
  apply Finset.Subset.antisymm (lengths_subset_of_isometry e he)
  apply lengths_subset_of_isometry e.symm
  rw [←he, Set.image_image]
  simp

private theorem diam_eq_of_retaining_length {S Y : Finset Plane} (hSY : S ⊆ Y)
    (hD : Metric.diam (Y : Set Plane) ∈ lengths S) :
    Metric.diam (S : Set Plane) = Metric.diam (Y : Set Plane) := by
  apply le_antisymm (diam_le_of_lengths_subset (lengths_mono hSY))
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := Finset.mem_image.mp hD
  obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hxy
  exact hmax ▸ Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hy

/-- Omitting two different nonmaximal lengths gives two nonsimilar optima. -/
theorem nonsimilar_optima_of_distinct_removals {n : ℕ} {Y A B : Finset Plane} {δ η : ℝ}
    (hY : (lengths Y).card = minimum n + 1) (hYcard : 1 < Y.card)
    (hδ : δ ∈ lengths Y) (hη : η ∈ lengths Y) (hne : δ ≠ η)
    (hδlt : δ < Metric.diam (Y : Set Plane)) (hηlt : η < Metric.diam (Y : Set Plane))
    (hAY : A ⊆ Y) (hBY : B ⊆ Y) (hA : A.card = n) (hB : B.card = n)
    (hmissA : δ ∉ lengths A) (hmissB : η ∉ lengths B) :
    Optimal A n ∧ Optimal B n ∧ ¬ Similar A B := by
  obtain ⟨optA,hLA⟩ := optimal_and_lengths_of_avoided_distance hY hδ hAY hA hmissA
  obtain ⟨optB,hLB⟩ := optimal_and_lengths_of_avoided_distance hY hη hBY hB hmissB
  refine ⟨optA,optB,?_⟩
  intro hsim
  obtain ⟨x,hx,y,hy,hxy,hD⟩ := diam_endpoints Y hYcard
  have hpos : 0 < Metric.diam (Y : Set Plane) := hD ▸ dist_pos.mpr hxy
  have hmem : Metric.diam (Y : Set Plane) ∈ lengths Y := Finset.mem_image.mpr
    ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩, hD⟩
  have dA := diam_eq_of_retaining_length hAY
    (hLA ▸ Finset.mem_erase.mpr ⟨hδlt.ne', hmem⟩)
  have dB := diam_eq_of_retaining_length hBY
    (hLB ▸ Finset.mem_erase.mpr ⟨hηlt.ne', hmem⟩)
  obtain ⟨e,he⟩ := equal_diam_isometry (dA ▸ hpos) (dA.trans dB.symm) hsim
  apply hmissB
  rw [←lengths_eq_of_isometry e he, hLA]
  exact Finset.mem_erase.mpr ⟨hne.symm, hη⟩

end DistanceConfigurations
