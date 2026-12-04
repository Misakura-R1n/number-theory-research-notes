import Mathlib

open scoped BigOperators Pointwise
open Finset

namespace CubicSumsetEnergy

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]

def collisions (X : Finset α) (f : α → β) : Finset (α × α) :=
  (X ×ˢ X).filter fun z => f z.1 = f z.2

private theorem collisions_card (X : Finset α) (f : α → β) (T : Finset β)
    (hT : ∀ x ∈ X, f x ∈ T) :
    (collisions X f).card = ∑ t ∈ T, ((X.filter fun x => f x = t).card)^2 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : α × α => f z.1) (t := T)
    (s := collisions X f) (by
      intro z hz
      exact hT z.1 (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)]
  apply Finset.sum_congr rfl
  intro t ht
  have heq : ((collisions X f).filter fun z => f z.1 = t) =
      (X.filter fun x => f x = t) ×ˢ (X.filter fun x => f x = t) := by
    ext z
    simp only [collisions, Finset.mem_filter, Finset.mem_product]
    aesop
  rw [heq, Finset.card_product, pow_two]

/-- Recording a second label can reduce the number of collisions by at most
the number of distinct allowed labels. -/
theorem collisions_le_labels_mul (X : Finset α) (f : α → β) (g : α → γ)
    (S : Finset γ) (hS : ∀ x ∈ X, g x ∈ S) :
    (collisions X f).card ≤ S.card * (collisions X (fun x => (f x, g x))).card := by
  let T := X.image f
  have hT (x : α) (hx : x ∈ X) : f x ∈ T := Finset.mem_image_of_mem _ hx
  rw [collisions_card X f T hT,
      collisions_card X (fun x => (f x, g x)) (T ×ˢ S)
        (fun x hx => Finset.mem_product.mpr ⟨hT x hx, hS x hx⟩),
      Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  let F := X.filter fun x => f x = t
  have hF : F.card = ∑ s ∈ S, (F.filter fun x => g x = s).card :=
    Finset.card_eq_sum_card_fiberwise (f := g) (fun x hx => hS x (Finset.mem_filter.mp hx).1)
  change F.card^2 ≤ _
  rw [hF]
  refine (sq_sum_le_card_mul_sum_sq (s := S) (f := fun s => (F.filter fun x => g x = s).card)).trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  have heq : (F.filter fun x => g x = s) =
      X.filter fun x => (f x, g x) = (t, s) := by
    ext x
    simp [F, and_assoc]
  rw [heq]

abbrev Pair (A : Finset ℕ) := (↥A) × (↥A)
abbrev Quad (A : Finset ℕ) := Pair A × Pair A

def total {A : Finset ℕ} (P : ℕ → ℤ) (x : Quad A) : ℤ :=
  (P x.1.1 + P x.1.2) + (P x.2.1 + P x.2.2)

def firstSum {A : Finset ℕ} (x : Quad A) : ℕ := (x.1.1 : ℕ) + (x.1.2 : ℕ)

def energy (A : Finset ℕ) (P : ℕ → ℤ) : ℕ :=
  ((Finset.univ : Finset (Quad A × Quad A)).filter fun z =>
    total P z.1 = total P z.2).card

def jointEnergy (A : Finset ℕ) (P : ℕ → ℤ) : ℕ :=
  ((Finset.univ : Finset (Quad A × Quad A)).filter fun z =>
    total P z.1 = total P z.2 ∧ firstSum z.1 = firstSum z.2).card

theorem energy_le_sumset_mul_jointEnergy (A : Finset ℕ) (P : ℕ → ℤ) :
    energy A P ≤ (A + A).card * jointEnergy A P := by
  have h := collisions_le_labels_mul (Finset.univ : Finset (Quad A)) (total P) firstSum
    (A + A) (fun x _ => Finset.add_mem_add x.1.1.property x.1.2.property)
  simpa [energy, jointEnergy, collisions, Prod.ext_iff] using h

end CubicSumsetEnergy
