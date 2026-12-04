import Mathlib

open scoped Classical

namespace PlanarCircleBound

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem two_circle_card_le (C : Finset Plane) {o p : Plane} (hop : o ≠ p) {r s : ℝ}
    (ho : ∀ x ∈ C, dist x o = r) (hp : ∀ x ∈ C, dist x p = s) :
    C.card ≤ 2 := by
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hdim hop hab
    (ho a ha) (ho b hb) (ho c hc) (hp a ha) (hp b hb) (hp c hc) with hca | hcb
  · exact hac hca.symm
  · exact hbc hcb.symm

/-- A circle carrying points whose nonzero mutual distances belong to a list
of size d contains at most 2d+1 of the points. -/
theorem circle_card_le (C : Finset Plane) (o : Plane) (r : ℝ) (D : Finset ℝ)
    (ho : ∀ x ∈ C, dist x o = r)
    (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → dist x y ∈ D) :
    C.card ≤ 2 * D.card + 1 := by
  by_cases hr : r = 0
  · have hsub : C ⊆ {o} := by
      intro x hx
      exact Finset.mem_singleton.mpr (dist_eq_zero.mp ((ho x hx).trans hr))
    have hcard : C.card ≤ 1 := by simpa using Finset.card_le_card hsub
    omega
  obtain hC | ⟨p, hp⟩ := C.eq_empty_or_nonempty
  · simp [hC]
  have hop : o ≠ p := by
    rintro rfl
    exact hr (by simpa using (ho o hp).symm)
  have hm (x : Plane) (hx : x ∈ C.erase p) : dist x p ∈ D := by
    obtain ⟨hxp, hxC⟩ := Finset.mem_erase.mp hx
    exact hD x hxC p hp hxp
  have hcard := Finset.card_le_mul_card_image_of_maps_to hm 2 (by
    intro s hs
    apply two_circle_card_le _ hop (r := r) (s := s)
    · intro x hx
      exact ho x (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1)
    · intro x hx
      exact (Finset.mem_filter.mp hx).2)
  have he := Finset.card_erase_add_one hp
  omega

theorem circle_subset_card_le (X C : Finset Plane) (hCX : C ⊆ X)
    (o : Plane) (r : ℝ) (ho : ∀ x ∈ C, dist x o = r) :
    C.card ≤ 2 * (X.offDiag.image (fun z => dist z.1 z.2)).card + 1 := by
  apply circle_card_le C o r _ ho
  intro x hx y hy hxy
  exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr ⟨hCX hx, hCX hy, hxy⟩, rfl⟩

end PlanarCircleBound
