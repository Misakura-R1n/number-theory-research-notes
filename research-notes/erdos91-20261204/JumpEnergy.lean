import DeletionMoment

open Finset
open scoped BigOperators Classical InnerProductSpace

namespace JumpEnergy
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Add the chosen endpoint from each of the two pairs to the common base. -/
def config (B : Finset V) (p q : V) : Finset V := insert p (insert q B)

omit [InnerProductSpace ℝ V] in
private theorem insert_mass (B : Finset V) (p : V) (hp : p ∉ B) :
    DeletionMoment.pairMass (insert p B) =
      DeletionMoment.pairMass B + 2 * DeletionMoment.total B p := by
  simp only [DeletionMoment.pairMass, DeletionMoment.total, Finset.sum_insert hp,
    dist_self, zero_pow (by decide : 2 ≠ 0), zero_add, Finset.sum_add_distrib]
  simp_rw [dist_comm _ p]
  ring

omit [InnerProductSpace ℝ V] in
private theorem config_mass (B : Finset V) (p q : V) (hp : p ∉ B) (hq : q ∉ B) (hpq : p ≠ q) :
    DeletionMoment.pairMass (config B p q) =
      DeletionMoment.pairMass B + 2 * DeletionMoment.total B p +
        2 * DeletionMoment.total B q + 2 * dist p q ^ 2 := by
  have h : p ∉ insert q B := by simp [hpq, hp]
  rw [config, insert_mass _ _ h, insert_mass _ _ hq]
  simp only [DeletionMoment.total, Finset.sum_insert hq]
  ring

/-- Mixed difference of the squared-distance sum over ordered pairs of points.
The displacements are directed from the false endpoints to the true ones. -/
theorem mixed_difference (B : Finset V) (a b : Bool → V)
    (ha : ∀ i, a i ∉ B) (hb : ∀ j, b j ∉ B) (hab : ∀ i j, a i ≠ b j) :
    DeletionMoment.pairMass (config B (a true) (b true)) -
      DeletionMoment.pairMass (config B (a true) (b false)) -
      DeletionMoment.pairMass (config B (a false) (b true)) +
      DeletionMoment.pairMass (config B (a false) (b false)) =
        -4 * ⟪a true - a false, b true - b false⟫_ℝ := by
  simp only [config_mass B _ _ (ha _) (hb _) (hab _ _), dist_eq_norm, norm_sub_sq_real,
    inner_sub_left, inner_sub_right]
  ring

/-- At least one of the other three configurations differs in mass from the original choice. -/
theorem exists_mass_ne (B : Finset V) (a b : Bool → V)
    (ha : ∀ i, a i ∉ B) (hb : ∀ j, b j ∉ B) (hab : ∀ i j, a i ≠ b j)
    (h : ⟪a true - a false, b true - b false⟫_ℝ ≠ 0) :
    ∃ i j : Bool, DeletionMoment.pairMass (config B (a i) (b j)) ≠
      DeletionMoment.pairMass (config B (a false) (b false)) := by
  by_contra! hall
  have he := mixed_difference B a b ha hb hab
  rw [hall true true, hall true false, hall false true] at he
  apply h
  linarith

end
end JumpEnergy
