import MixedCount
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

namespace PairCollision

open Finset

def weight (P : Polynomial ℤ) {A : Finset ℕ} (x : (↥A) × (↥A)) : ℤ :=
  P.eval (x.1.val : ℤ) + P.eval (x.2.val : ℤ)

theorem bound (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Icc 1 M →
      (MixedCount.single (weight P (A := A)) : ℝ) ≤ C * (M : ℝ)^ε * (A.card : ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b P (by omega) ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA
  apply le_trans ?_ (h M hM A hA)
  let e := finTwoArrowEquiv (↥A)
  suffices hc : MixedCount.single (weight P (A := A)) =
      (univ.filter fun q : (Fin 2 → ↥A) × (Fin 2 → ↥A) =>
        (∑ i, P.eval ((q.1 i).val : ℤ)) = ∑ i, P.eval ((q.2 i).val : ℤ)).card by
    exact_mod_cast hc.le
  classical
  simp only [MixedCount.single, card_filter]
  symm
  apply Fintype.sum_equiv (e.prodCongr e)
  intro ⟨x,y⟩
  simp only [Fin.sum_univ_two]
  rfl

end PairCollision
