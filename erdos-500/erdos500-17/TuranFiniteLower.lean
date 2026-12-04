import TuranDeletion

namespace TuranFiniteLower

open Finset TuranDeletion

def block {n : ℕ} (a b : ℕ) (i : Fin n) : Fin 3 :=
  if i.val < a then 0 else if i.val < b then 1 else 2

def goodColors (a b c : Fin 3) : Prop :=
  (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨ (a.val + b.val + c.val).mod 3 = 1

private theorem colorObstruction (a b c d : Fin 3) :
    ¬ (goodColors a b c ∧ goodColors a b d ∧ goodColors a c d ∧ goodColors b c d) := by
  unfold goodColors
  decide +revert

def cyclic {n : ℕ} (color : Fin n → Fin 3) : Edges n :=
  ((univ : Finset (Fin n)).powersetCard 3).filter fun s =>
    (s.image color).card = 3 ∨ (∑ i ∈ s, (color i).val).mod 3 = 1

theorem uniform {n : ℕ} (color : Fin n → Fin 3) : Uniform (cyclic color) := by
  intro e he
  exact (mem_powersetCard.mp (mem_filter.mp he).1).2

private theorem goodOfTriple {n : ℕ} (color : Fin n → Fin 3) (x y z : Fin n)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hm : {x,y,z} ∈ cyclic color) :
    goodColors (color x) (color y) (color z) := by
  have h := (mem_filter.mp hm).2
  rcases h with hc | hs
  · left
    simp only [image_insert,image_singleton] at hc
    by_cases h₁ : color x = color y <;> by_cases h₂ : color x = color z <;>
      by_cases h₃ : color y = color z <;> simp_all [card_insert_of_notMem]
  · right
    simpa [Nat.add_assoc,sum_insert,hxy,hxz,hyz] using hs

theorem tetraFree {n : ℕ} (color : Fin n → Fin 3) : TetraFree (cyclic color) := by
  intro q hq hall
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp hq
  apply colorObstruction (color a) (color b) (color c) (color d)
  refine ⟨goodOfTriple color a b c hab hac hbc (hall ?_),
    goodOfTriple color a b d hab had hbd (hall ?_),
    goodOfTriple color a c d hac had hcd (hall ?_),
    goodOfTriple color b c d hbc hbd hcd (hall ?_)⟩ <;>
    simp [mem_powersetCard, Finset.insert_subset_iff, *]

def graph (n a b : ℕ) : Edges n := cyclic (block a b)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem fourteen : (graph 14 4 9).card = 220 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem sixteen : (graph 16 5 10).card = 335 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem seventeen : (graph 17 5 11).card = 405 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem eighteen : (graph 18 6 12).card = 486 := by decide +kernel

theorem upper_eighteen (h : Upper 17 405) : Upper 18 486 :=
  upper_step (by decide) h

end TuranFiniteLower
