import Mathlib

namespace GridSavings
open Finset

def triangle (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range m) ×ˢ (range m)).filter fun p => p.2 ≤ p.1

def sqNorm (p : ℕ × ℕ) : ℕ := p.1^2 + p.2^2

theorem mem_triangle {m : ℕ} {p : ℕ × ℕ} :
    p ∈ triangle m ↔ p.1 < m ∧ p.2 ≤ p.1 := by
  simp only [triangle, mem_filter, mem_product, mem_range]
  omega

theorem triangle_card (m : ℕ) : (triangle m).card = m*(m+1)/2 := by
  have twice (n : ℕ) : 2*(triangle n).card = n*(n+1) := by
    induction n with
    | zero => simp [triangle]
    | succ n ih =>
      let row := (range (n+1)).image (fun y => (n,y))
      have decomp : triangle (n+1) = triangle n ∪ row := by
        ext ⟨x,y⟩
        simp only [mem_triangle, mem_union, row, mem_image, mem_range, Prod.mk.injEq]
        grind
      have disj : Disjoint (triangle n) row := by
        apply disjoint_left.mpr
        intro p hp hrow
        obtain ⟨y, _, rfl⟩ := mem_image.mp hrow
        exact (Nat.lt_irrefl n) (mem_triangle.mp hp).1
      have rowsize : row.card = n+1 := by
        rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_range]
      rw [decomp, card_union_of_disjoint disj, rowsize]
      nlinarith
  have h := twice m
  omega

private def box (k : ℕ) : Finset (ℕ × ℕ) := (range k) ×ˢ (range k)

private def low (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let a := 4*k+p.1
  let b := p.2+1
  (2*a+b, a-2*b)

private def high (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let a := 4*k+p.1
  let b := p.2+1
  (2*a-b, a+2*b)

private theorem bounds {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ box k) :
    p.1 < k ∧ p.2 < k := by simpa [box] using hp

private theorem low_mem {k m : ℕ} (hm : 12*k ≤ m) {p : ℕ × ℕ} (hp : p ∈ box k) :
    low k p ∈ triangle m := by
  obtain ⟨hx,hy⟩ := bounds hp
  apply mem_triangle.mpr
  dsimp only [low]
  omega

private theorem high_mem {k m : ℕ} (hm : 12*k ≤ m) {p : ℕ × ℕ} (hp : p ∈ box k) :
    high k p ∈ triangle m := by
  obtain ⟨hx,hy⟩ := bounds hp
  apply mem_triangle.mpr
  dsimp only [high]
  omega

private theorem low_inj (k : ℕ) : Set.InjOn (low k) (box k) := by
  intro p hp q hq he
  obtain ⟨hp₁,hp₂⟩ := bounds hp
  obtain ⟨hq₁,hq₂⟩ := bounds hq
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp only [low] at hx hy
  apply Prod.ext <;> omega

private theorem high_inj (k : ℕ) : Set.InjOn (high k) (box k) := by
  intro p hp q hq he
  obtain ⟨hp₁,hp₂⟩ := bounds hp
  obtain ⟨hq₁,hq₂⟩ := bounds hq
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp only [high] at hx hy
  apply Prod.ext <;> omega

private theorem separate {k : ℕ} {p q : ℕ × ℕ} (hp : p ∈ box k) (hq : q ∈ box k) :
    low k p ≠ high k q := by
  obtain ⟨hp₁,hp₂⟩ := bounds hp
  obtain ⟨hq₁,hq₂⟩ := bounds hq
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp only [low, high] at hx hy
  omega

private theorem matched {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ box k) :
    sqNorm (low k p) = sqNorm (high k p) := by
  obtain ⟨hx,hy⟩ := bounds hp
  have ha : 2*(p.2+1) ≤ 4*k+p.1 := by omega
  have hb : p.2+1 ≤ 2*(4*k+p.1) := by omega
  dsimp only [sqNorm, low, high]
  zify [ha,hb]
  ring

private def removed (k : ℕ) := (box k).image (low k)

private theorem removed_size (k : ℕ) : (removed k).card = k^2 := by
  rw [removed, card_image_of_injOn (low_inj k), box, card_product, card_range, sq]

private theorem removed_subset {k m : ℕ} (hm : 12*k ≤ m) : removed k ⊆ triangle m := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact low_mem hm hq

private theorem image_eq_after_deleting {k m : ℕ} (hm : 12*k ≤ m) :
    (triangle m).image sqNorm = ((triangle m) \ (removed k)).image sqNorm := by
  apply Subset.antisymm _ (image_subset_image sdiff_subset)
  intro v hv
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  by_cases h : q ∈ removed k
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    apply mem_image.mpr
    refine ⟨high k p, mem_sdiff.mpr ⟨high_mem hm hp, ?_⟩, (matched hp).symm⟩
    intro hhigh
    obtain ⟨r,hr,he⟩ := mem_image.mp hhigh
    exact separate hr hp he
  · exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hq,h⟩)

theorem image_card_bound (m : ℕ) :
    ((triangle m).image sqNorm).card + (m/12)^2 ≤ m*(m+1)/2 := by
  have hm : 12*(m/12) ≤ m := by omega
  rw [image_eq_after_deleting hm, ← triangle_card, ← removed_size]
  exact (Nat.add_le_add_right card_image_le _).trans_eq
    (card_sdiff_add_card_eq_card (removed_subset hm))

end GridSavings
