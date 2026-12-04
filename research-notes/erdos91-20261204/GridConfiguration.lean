import Mathlib

open Finset
open scoped Classical BigOperators

namespace GridConfiguration

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def coordinates (p : ℕ × ℕ) : Plane := WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

def triangle (m : ℕ) : Finset (ℕ × ℕ) :=
  (((range m).product (range m)).filter fun p => p.2 ≤ p.1)

def squareSums (m : ℕ) : Finset ℕ := (triangle m).image fun p => p.1 ^ 2 + p.2 ^ 2

noncomputable def grid (m : ℕ) : Finset Plane :=
  ((range m).product (range m)).image coordinates

noncomputable def lengths (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image fun p => dist p.1 p.2

private theorem coordinates_injective : Function.Injective coordinates := by
  intro p q h
  apply Prod.ext
  · have hx := congrArg (fun a : Plane => a 0) h
    simpa [coordinates] using hx
  · have hy := congrArg (fun a : Plane => a 1) h
    simpa [coordinates] using hy

theorem grid_card (m : ℕ) : (grid m).card = m ^ 2 := by
  simp [grid, card_image_of_injective _ coordinates_injective, pow_two]

private def gap (a b : ℕ) : ℕ := if a ≤ b then b-a else a-b

private theorem gap_lt {a b m : ℕ} (ha : a < m) (hb : b < m) : gap a b < m := by
  unfold gap
  split <;> omega

private theorem coord_dist (a b : ℕ) : dist (a : ℝ) (b : ℝ) = gap a b := by
  unfold gap
  rw [Real.dist_eq]
  split
  next h =>
    rw [Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  next h =>
    have h' : b ≤ a := by omega
    rw [Nat.cast_sub h', abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))]

private theorem grid_dist (p q : ℕ × ℕ) :
    dist (coordinates p) (coordinates q) =
      Real.sqrt ((gap p.1 q.1 ^ 2 + gap p.2 q.2 ^ 2 : ℕ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change Real.sqrt (dist (p.1 : ℝ) (q.1 : ℝ) ^ 2 + dist (p.2 : ℝ) (q.2 : ℝ) ^ 2) = _
  simp only [coord_dist, Nat.cast_add, Nat.cast_pow]

private theorem sorted_mem {a b m : ℕ} (ha : a < m) (hb : b < m) :
    a ^ 2 + b ^ 2 ∈ squareSums m := by
  by_cases h : b ≤ a
  · exact mem_image.mpr ⟨(a,b), by simp [triangle,ha,hb,h],rfl⟩
  · have h' : a ≤ b := by omega
    exact mem_image.mpr ⟨(b,a), by simp [triangle,ha,hb,h'],add_comm _ _⟩

theorem lengths_card_le_of_subset {m : ℕ} {A : Finset Plane} (hA : A ⊆ grid m) :
    (lengths A).card ≤ (squareSums m).card := by
  let roots := (squareSums m).image (fun n : ℕ => Real.sqrt (n : ℝ))
  have hs : lengths A ⊆ roots := by
    intro r hr
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hr
    rcases Finset.mem_offDiag.mp hxy with ⟨hx,hy,_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hA hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hA hy)
    change p ∈ (range m).product (range m) at hp
    change q ∈ (range m).product (range m) at hq
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    have hp' : a < m ∧ b < m := ⟨mem_range.mp (mem_product.mp hp).1,
      mem_range.mp (mem_product.mp hp).2⟩
    have hq' : c < m ∧ d < m := ⟨mem_range.mp (mem_product.mp hq).1,
      mem_range.mp (mem_product.mp hq).2⟩
    exact mem_image.mpr ⟨_, sorted_mem (gap_lt hp'.1 hq'.1) (gap_lt hp'.2 hq'.2),
      (grid_dist (a,b) (c,d)).symm⟩
  exact (card_le_card hs).trans card_image_le

theorem exists_points_le_squareSums (m n : ℕ) (hn : n ≤ m ^ 2) :
    ∃ A : Finset Plane, A.card = n ∧ (lengths A).card ≤ (squareSums m).card := by
  obtain ⟨A,hA,hcard⟩ := Finset.exists_subset_card_eq (hn.trans_eq (grid_card m).symm)
  exact ⟨A,hcard,lengths_card_le_of_subset hA⟩

end GridConfiguration
