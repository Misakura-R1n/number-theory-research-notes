import TripleSwitch

open Finset
open scoped Classical

namespace DistanceConfigurations

/-- The unordered edge joining the two alternatives of a switch. -/
def oppositeEndpoints (a : Bool → Plane) (x y : Plane) : Prop :=
  (x = a false ∧ y = a true) ∨ (x = a true ∧ y = a false)

private theorem not_opposite_of_one_choice {S : Finset Plane} {a : Bool → Plane} (i : Bool)
    (hne : a true ≠ a false) (h : ∀ t, a t ∈ S → a t = a i)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) : ¬ oppositeEndpoints a x y := by
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact hne ((h true hy).trans (h false hx).symm)
  · exact hne ((h true hx).trans (h false hy).symm)

private theorem tripleChoice_subset {B U : Finset Plane} (hB : B ⊆ U)
    {x y z : Plane} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    tripleChoice B x y z ⊆ U := by
  simpa only [tripleChoice, Finset.insert_subset_iff] using And.intro hx ⟨hy,hz,hB⟩

/-- If all edges of length δ in a candidate set U occur within the three
disjoint switches, every transversal deletes δ.  One may take U to consist
only of B and the six endpoints, or take U = Y. -/
theorem matching_certificate {n : ℕ} (B U Y : Finset Plane) (a b c : Bool → Plane) (δ : ℝ)
    (hcard : B.card + 3 = n) (hY : (lengths Y).card = minimum n + 1) (hδ : δ ∈ lengths Y)
    (hBU : B ⊆ U) (hUY : U ⊆ Y)
    (haU : ∀ i, a i ∈ U) (hbU : ∀ j, b j ∈ U) (hcU : ∀ k, c k ∈ U)
    (ha : ∀ i, a i ∉ B) (hb : ∀ j, b j ∉ B) (hc : ∀ k, c k ∉ B)
    (hpairA : a true ≠ a false) (hpairB : b true ≠ b false) (hpairC : c true ≠ c false)
    (hab : ∀ i j, a i ≠ b j) (hac : ∀ i k, a i ≠ c k) (hbc : ∀ j k, b j ≠ c k)
    (hedge : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → dist x y = δ →
      oppositeEndpoints a x y ∨ oppositeEndpoints b x y ∨ oppositeEndpoints c x y) :
    ∃ A C : Finset Plane, Optimal A n ∧ Optimal C n ∧ ¬ Similar A C := by
  have hsub (i j k : Bool) : tripleChoice B (a i) (b j) (c k) ⊆ U :=
    tripleChoice_subset hBU (haU i) (hbU j) (hcU k)
  apply three_switches B Y a b c δ hcard hY hδ ha hb hc hpairA hpairB hpairC hab hac hbc
    (fun i j k => (hsub i j k).trans hUY)
  intro i j k hbad
  obtain ⟨⟨x,y⟩,hxy,hδxy⟩ := Finset.mem_image.mp hbad
  rcases Finset.mem_offDiag.mp hxy with ⟨hx,hy,hne⟩
  rcases hedge x (hsub i j k hx) y (hsub i j k hy) hne hδxy with hp | hp | hp
  · apply not_opposite_of_one_choice i hpairA _ hx hy hp
    intro t ht
    simpa [tripleChoice, ha t, hab t j, hac t k] using ht
  · apply not_opposite_of_one_choice j hpairB _ hx hy hp
    intro t ht
    simpa [tripleChoice, hb t, (hab i t).symm, hbc t k] using ht
  · apply not_opposite_of_one_choice k hpairC _ hx hy hp
    intro t ht
    simpa [tripleChoice, hc t, (hac i t).symm, (hbc j t).symm] using ht

end DistanceConfigurations
