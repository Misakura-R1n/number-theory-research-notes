import Mathlib

open Finset Filter

namespace DistanceConfigurations

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def lengths (A : Finset Plane) : Finset ℝ := by
  classical
  exact A.offDiag.image (fun p => dist p.1 p.2)

def Optimal (A : Finset Plane) (n : ℕ) : Prop :=
  A.card = n ∧ ∀ T : Finset Plane, T.card = n → (lengths A).card ≤ (lengths T).card

def Similar (A B : Finset Plane) : Prop :=
  ∃ f : Plane ≃ᵈ Plane, f '' (A : Set Plane) = (B : Set Plane)

theorem lengths_mono {A B : Finset Plane} (h : A ⊆ B) : lengths A ⊆ lengths B := by
  classical
  apply Finset.image_mono
  intro p hp
  obtain ⟨hx,hy,hd⟩ := Finset.mem_offDiag.mp hp
  exact Finset.mem_offDiag.mpr ⟨h hx,h hy,hd⟩

theorem exists_optimal (n : ℕ) : ∃ A : Finset Plane, Optimal A n := by
  classical
  have H : ∃ k : ℕ, ∃ A : Finset Plane, A.card = n ∧ (lengths A).card = k := by
    obtain ⟨A,hA⟩ := Infinite.exists_subset_card_eq Plane n
    exact ⟨_,A,hA,rfl⟩
  obtain ⟨A,hA,hk⟩ := Nat.find_spec H
  refine ⟨A,hA,?_⟩
  intro T hT
  rw [hk]
  exact Nat.find_min' H ⟨T,hT,rfl⟩

theorem diam_endpoints {E : Type*} [MetricSpace E] (X : Finset E) (hX : 1 < X.card) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ dist u v = Metric.diam (X : Set E) := by
  classical
  obtain ⟨s,hs,t,ht,hst⟩ := Finset.one_lt_card.mp hX
  have hstp : (s,t) ∈ X ×ˢ X := Finset.mem_product.mpr ⟨hs,ht⟩
  obtain ⟨⟨u,v⟩,huv,hmax⟩ := Finset.exists_max_image (X ×ˢ X)
    (fun p : E × E => dist p.1 p.2) ⟨_,hstp⟩
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  have hd : 0 < dist u v := (dist_pos.mpr hst).trans_le (hmax _ hstp)
  refine ⟨u,hu,v,hv,dist_pos.mp hd,le_antisymm ?_ ?_⟩
  · exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hu hv
  · apply Metric.diam_le_of_forall_dist_le hd.le
    intro x hx y hy
    exact hmax (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)

theorem diam_erase {X : Finset Plane} {u v x : Plane} (hu : u ∈ X) (hv : v ∈ X)
    (hmax : dist u v = Metric.diam (X : Set Plane)) (hux : u ≠ x) (hvx : v ≠ x) :
    Metric.diam (↑(X.erase x) : Set Plane) = Metric.diam (X : Set Plane) := by
  apply le_antisymm
  · exact Metric.diam_mono (by exact_mod_cast Finset.erase_subset x X) X.finite_toSet.isBounded
  · rw [← hmax]
    exact Metric.dist_le_diam_of_mem (X.erase x).finite_toSet.isBounded
      (Finset.mem_erase.mpr ⟨hux,hu⟩) (Finset.mem_erase.mpr ⟨hvx,hv⟩)

theorem equal_diam_isometry {A B : Finset Plane}
    (ha : 0 < Metric.diam (A : Set Plane))
    (hab : Metric.diam (A : Set Plane) = Metric.diam (B : Set Plane)) (h : Similar A B) :
    ∃ e : Plane ≃ᵢ Plane, e '' (A : Set Plane) = (B : Set Plane) := by
  obtain ⟨f,hf⟩ := h
  have hr := Dilation.diam_image f (A : Set Plane)
  rw [hf, ← hab] at hr
  have hratio : (Dilation.ratio f : ℝ) = 1 := by nlinarith
  have hi : Isometry f := isometry_iff_dist_eq.mpr (fun x y => by
    rw [Dilation.dist_eq f x y, hratio, one_mul])
  exact ⟨⟨f.toEquiv,hi⟩,hf⟩

end DistanceConfigurations

