import Mathlib

open Finset
open scoped BigOperators Classical InnerProductSpace

namespace DeletionMoment

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def total (X : Finset V) (x : V) : ℝ :=
  ∑ y ∈ X, dist x y ^ 2

def pairMass (X : Finset V) : ℝ := ∑ x ∈ X, total X x

def center (X : Finset V) : V := (X.card : ℝ)⁻¹ • ∑ y ∈ X, y

omit [InnerProductSpace ℝ V] in
private theorem erase_mass (X : Finset V) (x : V) (hx : x ∈ X) :
    pairMass (X.erase x) + 2 * total X x = pairMass X := by
  let T := X.erase x
  have hT : x ∉ T := Finset.notMem_erase x X
  have hU : insert x T = X := Finset.insert_erase hx
  change pairMass T + 2 * total X x = pairMass X
  rw [← hU]
  simp only [pairMass, total, Finset.sum_insert hT, dist_self, zero_pow (by decide : 2 ≠ 0),
    zero_add, Finset.sum_add_distrib]
  simp_rw [dist_comm _ x]
  ring

omit [InnerProductSpace ℝ V] in
private theorem mass_image (f : V ≃ᵢ V) (X : Finset V) :
    pairMass (X.image f) = pairMass X := by
  simp [pairMass, total, Finset.sum_image f.injective.injOn, f.dist_eq]

omit [InnerProductSpace ℝ V] in
/-- Congruent deletions have identical incident squared-distance totals. -/
theorem total_eq_of_congruent_erase {X : Finset V} {x z : V} (hx : x ∈ X) (hz : z ∈ X)
    (h : ∃ f : V ≃ᵢ V, f '' (↑(X.erase x) : Set V) = (↑(X.erase z) : Set V)) :
    total X x = total X z := by
  obtain ⟨f,hf⟩ := h
  have hm : (X.erase x).image f = X.erase z := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image] using hf
  have he := mass_image f (X.erase x)
  rw [hm] at he
  linarith [erase_mass X x hx, erase_mass X z hz]

private theorem total_expand (X : Finset V) (x : V) :
    total X x = X.card * ‖x‖ ^ 2 - 2 * ⟪x, ∑ y ∈ X, y⟫_ℝ + ∑ y ∈ X, ‖y‖ ^ 2 := by
  simp [total, dist_eq_norm, norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    inner_sum, Finset.mul_sum]

/-- Huygens' identity, written as a difference to remove the common variance. -/
theorem total_sub_total (X : Finset V) (hX : X.Nonempty) (x z : V) :
    total X x - total X z =
      (X.card : ℝ) * (dist x (center X) ^ 2 - dist z (center X) ^ 2) := by
  have hN : (X.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hX)
  simp only [total_expand, center, dist_eq_norm, norm_sub_sq_real, inner_smul_right]
  field_simp
  ring

theorem total_eq_iff_dist_center_eq (X : Finset V) (hX : X.Nonempty) (x z : V) :
    total X x = total X z ↔ dist x (center X) = dist z (center X) := by
  have hN : (X.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hX)
  rw [← sub_eq_zero, total_sub_total X hX, mul_eq_zero, or_iff_right hN, sub_eq_zero]
  exact sq_eq_sq₀ dist_nonneg dist_nonneg

theorem dist_center_eq_of_congruent_erase {X : Finset V} {x z : V} (hx : x ∈ X) (hz : z ∈ X)
    (h : ∃ f : V ≃ᵢ V, f '' (↑(X.erase x) : Set V) = (↑(X.erase z) : Set V)) :
    dist x (center X) = dist z (center X) :=
  (total_eq_iff_dist_center_eq X ⟨x,hx⟩ x z).mp (total_eq_of_congruent_erase hx hz h)

/-- For similar deletions of the same positive diameter the similarity must be an isometry. -/
theorem dist_center_eq_of_similar_erase {X : Finset V} {x z : V} (hx : x ∈ X) (hz : z ∈ X)
    (hpos : 0 < Metric.diam (↑(X.erase x) : Set V))
    (hd : Metric.diam (↑(X.erase x) : Set V) = Metric.diam (↑(X.erase z) : Set V))
    (h : ∃ f : V ≃ᵈ V, f '' (↑(X.erase x) : Set V) = (↑(X.erase z) : Set V)) :
    dist x (center X) = dist z (center X) := by
  obtain ⟨f,hf⟩ := h
  have he := Dilation.diam_image f (↑(X.erase x) : Set V)
  rw [hf, ← hd] at he
  have hr : (Dilation.ratio f : ℝ) = 1 := by
    exact (mul_right_cancel₀ hpos.ne' (he.symm.trans (one_mul _).symm))
  have hi : Isometry f := Isometry.of_dist_eq fun x y => by
    rw [Dilation.dist_eq, hr, one_mul]
  let g : V ≃ᵢ V := { f.toEquiv with isometry_toFun := hi }
  exact dist_center_eq_of_congruent_erase hx hz ⟨g,hf⟩

end

end DeletionMoment
