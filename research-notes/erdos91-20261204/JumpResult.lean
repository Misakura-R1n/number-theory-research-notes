import JumpEnergy
import JumpSpectrum
import MassInvariant

open scoped Classical InnerProductSpace

namespace DistanceConfigurations

theorem two_switches {n : ℕ} (B Y : Finset Plane) (a b : Bool → Plane) (δ : ℝ)
    (hc : B.card + 2 = n) (hY : (lengths Y).card = minimum n + 1) (hδ : δ ∈ lengths Y)
    (ha : ∀ i, a i ∉ B) (hb : ∀ j, b j ∉ B) (hab : ∀ i j, a i ≠ b j)
    (hsub : ∀ i j, JumpEnergy.config B (a i) (b j) ⊆ Y)
    (havoid : ∀ i j, δ ∉ lengths (JumpEnergy.config B (a i) (b j)))
    (hdirs : ⟪a true - a false, b true - b false⟫_ℝ ≠ 0) :
    ∃ A C : Finset Plane, Optimal A n ∧ Optimal C n ∧ ¬ Similar A C := by
  let S := fun i j => JumpEnergy.config B (a i) (b j)
  have S_card (i j) : (S i j).card = n := by
    have h : a i ∉ insert (b j) B := by simp [hab i j,ha i]
    have he : S i j = insert (a i) (insert (b j) B) := by
      ext x
      simp only [S,JumpEnergy.config,Finset.mem_insert]
    rw [he,Finset.card_insert_of_notMem h,Finset.card_insert_of_notMem (hb j)]
    exact hc
  have full (i j) : Optimal (S i j) n ∧ lengths (S i j) = (lengths Y).erase δ :=
    optimal_and_lengths_of_avoided_distance hY hδ (hsub i j) (S_card i j) (havoid i j)
  obtain ⟨i,j,hne⟩ := JumpEnergy.exists_mass_ne B a b ha hb hab hdirs
  refine ⟨S i j,S false false,(full i j).1,(full false false).1,?_⟩
  intro hsim
  exact hne (invariant_of_similar (by rw [S_card]; omega)
    (diam_eq_of_lengths_eq ((full i j).2.trans (full false false).2.symm)) hsim)

end DistanceConfigurations

