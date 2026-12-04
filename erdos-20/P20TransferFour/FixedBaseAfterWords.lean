section
open scoped Classical BigOperators
namespace OAI.Combinatorics.Sunflower

universe u

theorem erdosRadoSunflower (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  obtain ⟨D, _, hword⟩ := fixedBase_words r hr
  obtain ⟨C, hC, hsets⟩ := fixedBase_of_wordBound.{u} (D := D) hword
  exact ⟨C, hC, fun k α F => hsets k α F⟩

end OAI.Combinatorics.Sunflower
end
