import JumpResult
import JumpDirections

open scoped Classical InnerProductSpace

namespace DistanceConfigurations

noncomputable def tripleChoice (B : Finset Plane) (x y z : Plane) : Finset Plane :=
  insert x (insert y (insert z B))

theorem three_switches {n : ℕ} (B Y : Finset Plane) (a b c : Bool → Plane) (δ : ℝ)
    (hcard : B.card + 3 = n) (hY : (lengths Y).card = minimum n + 1) (hδ : δ ∈ lengths Y)
    (ha : ∀ i, a i ∉ B) (hb : ∀ j, b j ∉ B) (hc : ∀ k, c k ∉ B)
    (hpairA : a true ≠ a false) (hpairB : b true ≠ b false) (hpairC : c true ≠ c false)
    (hab : ∀ i j, a i ≠ b j) (hac : ∀ i k, a i ≠ c k) (hbc : ∀ j k, b j ≠ c k)
    (hsub : ∀ i j k, tripleChoice B (a i) (b j) (c k) ⊆ Y)
    (havoid : ∀ i j k, δ ∉ lengths (tripleChoice B (a i) (b j) (c k))) :
    ∃ A C : Finset Plane, Optimal A n ∧ Optimal C n ∧ ¬ Similar A C := by
  have size (z : Plane) (hz : z ∉ B) : (insert z B).card + 2 = n := by
    rw [Finset.card_insert_of_notMem hz]
    omega
  have outside {x z : Plane} (hxz : x ≠ z) (hx : x ∉ B) : x ∉ insert z B := by
    simp [hxz, hx]
  have freezeC (i j : Bool) : JumpEnergy.config (insert (c false) B) (a i) (b j) =
      tripleChoice B (a i) (b j) (c false) := by
    ext x
    simp [JumpEnergy.config, tripleChoice]
  have freezeB (i k : Bool) : JumpEnergy.config (insert (b false) B) (a i) (c k) =
      tripleChoice B (a i) (b false) (c k) := by
    ext x
    simp only [JumpEnergy.config, tripleChoice, Finset.mem_insert]
    tauto
  have freezeA (j k : Bool) : JumpEnergy.config (insert (a false) B) (b j) (c k) =
      tripleChoice B (a false) (b j) (c k) := by
    ext x
    simp only [JumpEnergy.config, tripleChoice, Finset.mem_insert]
    tauto
  rcases JumpDirections.one_of_three (a true - a false) (b true - b false) (c true - c false)
    (sub_ne_zero.mpr hpairA) (sub_ne_zero.mpr hpairB) (sub_ne_zero.mpr hpairC) with h | h | h
  · exact two_switches (insert (c false) B) Y a b δ (size _ (hc false)) hY hδ
      (fun i => outside (hac i false) (ha i)) (fun j => outside (hbc j false) (hb j)) hab
      (fun i j => (freezeC i j) ▸ hsub i j false) (fun i j => (freezeC i j) ▸ havoid i j false) h
  · apply two_switches (insert (b false) B) Y a c δ (size _ (hb false)) hY hδ
      (fun i => outside (hab i false) (ha i)) (fun k => outside (hbc false k).symm (hc k)) hac
      _ _ h
    · intro i k
      exact (freezeB i k) ▸ hsub i false k
    · intro i k
      exact (freezeB i k) ▸ havoid i false k
  · apply two_switches (insert (a false) B) Y b c δ (size _ (ha false)) hY hδ
      (fun j => outside (hab false j).symm (hb j)) (fun k => outside (hac false k).symm (hc k))
      hbc _ _ h
    · intro j k
      exact (freezeA j k) ▸ hsub false j k
    · intro j k
      exact (freezeA j k) ▸ havoid false j k

end DistanceConfigurations
