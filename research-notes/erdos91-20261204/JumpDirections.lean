import Mathlib

open scoped InnerProductSpace

namespace JumpDirections

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem exists_nonorthogonal_pair (v : Fin 3 → Plane) (hv : ∀ i, v i ≠ 0) :
    ∃ i j : Fin 3, i ≠ j ∧ ⟪v i, v j⟫_ℝ ≠ 0 := by
  by_contra! h
  have hOrtho : LinearMap.BilinForm.iIsOrtho (innerₗ Plane) v := by
    intro i j hij
    exact h i j hij
  have hSelf (i : Fin 3) : (innerₗ Plane) (v i) (v i) ≠ 0 := by
    exact (real_inner_self_pos.mpr (hv i)).ne'
  have hi := (LinearMap.BilinForm.linearIndependent_of_iIsOrtho hOrtho hSelf).fintype_card_le_finrank
  simp [Plane] at hi

theorem one_of_three (u v w : Plane) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    ⟪u,v⟫_ℝ ≠ 0 ∨ ⟪u,w⟫_ℝ ≠ 0 ∨ ⟪v,w⟫_ℝ ≠ 0 := by
  let f : Fin 3 → Plane := ![u,v,w]
  have hf (i) : f i ≠ 0 := by fin_cases i <;> simp_all [f]
  obtain ⟨i,j,hij,h⟩ := exists_nonorthogonal_pair f hf
  by_contra! hn
  obtain ⟨huv,huw,hvw⟩ := hn
  have hvu := (real_inner_comm u v).trans huv
  have hwu := (real_inner_comm u w).trans huw
  have hwv := (real_inner_comm v w).trans hvw
  fin_cases i <;> fin_cases j <;> simp_all [f]

end JumpDirections
