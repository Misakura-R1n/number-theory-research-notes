import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic

namespace TuranDeletion

open Finset

abbrev Edges (n : ℕ) := Finset (Finset (Fin n))

def Uniform {n : ℕ} (E : Edges n) := ∀ e ∈ E, e.card = 3

def TetraFree {n : ℕ} (E : Edges n) :=
  ∀ q : Finset (Fin n), q.card = 4 → ¬ q.powersetCard 3 ⊆ E

def Upper (n b : ℕ) := ∀ E : Edges n, Uniform E → TetraFree E → E.card ≤ b

def delete {n : ℕ} (E : Edges n) (v : Fin n) : Edges n :=
  E.filter fun e => v ∉ e

theorem deletion_sum {n : ℕ} (E : Edges n) (h : Uniform E) :
    (n - 3) * E.card = ∑ v : Fin n, (delete E v).card := by
  classical
  have hs := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := E) (t := (Finset.univ : Finset (Fin n))) (fun e v => v ∉ e)
  change (∑ e ∈ E, ((univ : Finset (Fin n)).filter fun v => v ∉ e).card) =
    ∑ v : Fin n, (delete E v).card at hs
  rw [← hs]
  calc
    _ = ∑ _e ∈ E, (n - 3) := by simp [Nat.mul_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      have hc : ((univ : Finset (Fin n)).filter fun v => v ∉ e) = eᶜ := by ext; simp
      simp [hc, Finset.card_compl, h e he]

theorem deletion_bound {n b : ℕ} (E : Edges n) (h : Uniform E)
    (hb : ∀ v, (delete E v).card ≤ b) : (n - 3) * E.card ≤ n * b := by
  rw [deletion_sum E h]
  simpa using Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => hb v)

/-- Restrict to the vertices different from v, renumbered by the ordered bijection. -/
def restrict {n : ℕ} (E : Edges (n + 1)) (v : Fin (n + 1)) : Edges n :=
  ((univ : Finset (Fin n)).powersetCard 3).filter fun e => e.map v.succAboveEmb ∈ E

theorem restrict_uniform {n : ℕ} (E : Edges (n + 1)) (v : Fin (n + 1)) :
    Uniform (restrict E v) := by
  intro e he
  exact (mem_powersetCard.mp (mem_filter.mp he).1).2

theorem restrict_tetraFree {n : ℕ} (E : Edges (n + 1)) (v : Fin (n + 1))
    (h : TetraFree E) : TetraFree (restrict E v) := by
  intro q hq hall
  apply h (q.map v.succAboveEmb) (by simpa using hq)
  intro e he
  rw [powersetCard_map] at he
  obtain ⟨s, hs, rfl⟩ := mem_map.mp he
  exact (mem_filter.mp (hall hs)).2

theorem restrict_card {n : ℕ} (E : Edges (n + 1)) (v : Fin (n + 1))
    (h : Uniform E) : (restrict E v).card = (delete E v).card := by
  have equality :
      (restrict E v).map (mapEmbedding v.succAboveEmb).toEmbedding = delete E v := by
    ext e
    constructor
    · intro he
      obtain ⟨s, hs, rfl⟩ := mem_map.mp he
      refine mem_filter.mpr ⟨(mem_filter.mp hs).2, ?_⟩
      intro hv
      obtain ⟨u, _, eq⟩ := mem_map.mp hv
      exact Fin.succAbove_ne v u eq
    · intro he
      obtain ⟨hm, hv⟩ := mem_filter.mp he
      have in_image : e ∈ (((univ : Finset (Fin n)).map v.succAboveEmb).powersetCard 3) := by
        refine mem_powersetCard.mpr ⟨?_, h e hm⟩
        intro a ha
        obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq (show a ≠ v from fun h => hv (h ▸ ha))
        exact mem_map.mpr ⟨u, mem_univ _, hu⟩
      rw [powersetCard_map] at in_image
      obtain ⟨s, hs, heq⟩ := mem_map.mp in_image
      change s.map v.succAboveEmb = e at heq
      exact mem_map.mpr ⟨s, mem_filter.mpr ⟨hs, heq.symm ▸ hm⟩, heq⟩
  rw [← equality, card_map]

theorem upper_step {n b : ℕ} (hn : 3 ≤ n) (h : Upper n b) :
    Upper (n + 1) ((n + 1) * b / (n + 1 - 3)) := by
  intro E hE hK
  have hb (v : Fin (n + 1)) : (delete E v).card ≤ b := by
    rw [← restrict_card E v hE]
    exact h _ (restrict_uniform E v) (restrict_tetraFree E v hK)
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  simpa [Nat.mul_comm] using deletion_bound E hE hb

theorem upper_fifteen (h : Upper 14 220) : Upper 15 275 :=
  upper_step (by decide) h

/-- Colors 0, 1 and 2 are the three consecutive five-point parts.
    Edge types are one of each color, or two of one and one of its successor. -/
def cyclic15Good (s : Finset (Fin 15)) : Bool :=
  decide ((s.image (fun i => i.val / 5)).card = 3 ∨ (∑ i ∈ s, i.val / 5).mod 3 = 1)

def cyclic15 : Edges 15 :=
  ((univ : Finset (Fin 15)).powersetCard 3).filter fun s => cyclic15Good s

theorem cyclic15_uniform : Uniform cyclic15 := by
  intro e he
  exact (mem_powersetCard.mp (mem_filter.mp he).1).2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem cyclic15_card : cyclic15.card = 275 := by decide +kernel

private def color (v : Fin 15) : Fin 3 := ⟨v.val / 5, by omega⟩

private def goodColors (a b c : Fin 3) : Prop :=
  (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨ (a.val + b.val + c.val).mod 3 = 1

private theorem no_four_colors (a b c d : Fin 3) :
    ¬ (goodColors a b c ∧ goodColors a b d ∧ goodColors a c d ∧ goodColors b c d) := by
  unfold goodColors
  decide +revert

private theorem good_of_triple (x y z : Fin 15) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hm : {x, y, z} ∈ cyclic15) : goodColors (color x) (color y) (color z) := by
  have ht := (mem_filter.mp hm).2
  change cyclic15Good {x, y, z} = true at ht
  simp only [cyclic15Good, decide_eq_true_eq, image_insert, image_singleton] at ht
  rcases ht with hc | hs
  · left
    by_cases h₁ : x.val / 5 = y.val / 5 <;> by_cases h₂ : x.val / 5 = z.val / 5 <;>
      by_cases h₃ : y.val / 5 = z.val / 5 <;>
      simp_all [color, Fin.ext_iff, card_insert_of_notMem]
  · right
    simpa [color, Nat.add_assoc, sum_insert, hxy, hxz, hyz] using hs

theorem cyclic15_tetraFree : TetraFree cyclic15 := by
  intro q hq hall
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.mp hq
  apply no_four_colors (color a) (color b) (color c) (color d)
  refine ⟨good_of_triple a b c hab hac hbc (hall ?_),
    good_of_triple a b d hab had hbd (hall ?_),
    good_of_triple a c d hac had hcd (hall ?_),
    good_of_triple b c d hbc hbd hcd (hall ?_)⟩ <;>
    simp [mem_powersetCard, Finset.insert_subset_iff, *]

end TuranDeletion
