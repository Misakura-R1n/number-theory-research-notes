import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace ParityCover

def Covers {k : ℕ} (m : Fin k → ℕ) (a : Fin k → ℤ) : Prop :=
  ∀ z : ℤ, ∃ i, z ≡ a i [ZMOD (m i : ℤ)]

theorem ofPeriod {k P : ℕ} (m : Fin k → ℕ) (a : Fin k → ℤ)
    (hp : 0 < P) (hm : ∀ i, m i ∣ P)
    (hc : ∀ j : Fin P, ∃ i, (j.val : ℤ) ≡ a i [ZMOD (m i : ℤ)]) : Covers m a := by
  intro z
  have hp' : (0 : ℤ) < P := by exact_mod_cast hp
  have h0 := Int.emod_nonneg z (ne_of_gt hp')
  have hlt := Int.emod_lt_of_pos z hp'
  let j : Fin P := ⟨(z % P).toNat, by omega⟩
  obtain ⟨i, hi⟩ := hc j
  have hj : (j.val : ℤ) = z % P := Int.toNat_of_nonneg h0
  rw [hj] at hi
  have hd : (m i : ℤ) ∣ (P : ℤ) := by exact_mod_cast hm i
  exact ⟨i, (Int.ModEq.of_dvd hd (Int.mod_modEq z (P : ℤ)).symm).trans hi⟩

theorem merge {k l : ℕ} {m : Fin k → ℕ} {a : Fin k → ℤ}
    {n : Fin l → ℕ} {b : Fin l → ℤ}
    (hi : Function.Injective m) (hj : Function.Injective n)
    (hd : ∀ i j, m i ≠ n j)
    (hm : ∀ i, (2*m i+1).Prime ∧ 5 ≤ 2*m i+1)
    (hn : ∀ j, (2*n j+1).Prime ∧ 5 ≤ 2*n j+1)
    (he : Covers m a) (ho : Covers n b) :
    ∃ (d : ℕ) (s : Fin d → ℕ) (r : Fin d → ℤ), Function.Injective s ∧
      (∀ i, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s i = p-1) ∧ Covers s r := by
  classical
  let s : Fin k ⊕ Fin l → ℕ := Sum.elim (fun i => 2*m i) (fun j => 2*n j)
  let r : Fin k ⊕ Fin l → ℤ := Sum.elim (fun i => 2*a i) (fun j => 2*b j+1)
  have hinj : Function.Injective s := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y <;> simp [s] at h ⊢
    · exact hi h
    · exact hd x y h
    · exact hd y x h.symm
    · exact hj h
  have hp (u : Fin k ⊕ Fin l) : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s u = p-1 := by
    cases u with
    | inl i => exact ⟨2*m i+1,(hm i).1,(hm i).2,by simp [s]⟩
    | inr j => exact ⟨2*n j+1,(hn j).1,(hn j).2,by simp [s]⟩
  have hcov (z : ℤ) : ∃ u, z ≡ r u [ZMOD (s u : ℤ)] := by
    obtain ⟨t, h|h⟩ := Int.even_or_odd' z
    · obtain ⟨i, hi'⟩ := he t
      refine ⟨Sum.inl i, ?_⟩
      simpa [h,r,s] using (Int.ModEq.mul_left' (c := 2) hi')
    · obtain ⟨j, hj'⟩ := ho t
      refine ⟨Sum.inr j, ?_⟩
      simpa [h,r,s] using (Int.ModEq.mul_left' (c := 2) hj').add_right 1
  let e := Fintype.equivFin (Fin k ⊕ Fin l)
  refine ⟨_,s ∘ e.symm,r ∘ e.symm,hinj.comp e.symm.injective,fun i => hp (e.symm i), ?_⟩
  intro z
  obtain ⟨u, hu⟩ := hcov z
  exact ⟨e u, by simpa using hu⟩

def ClassCover {k : ℕ} (m : Fin k → ℕ) (a : Fin k → ℤ) (r d : ℤ) : Prop :=
  ∀ w : ℤ, ∃ i, r+d*w ≡ a i [ZMOD (m i : ℤ)]

theorem classLeaf {k : ℕ} {m : Fin k → ℕ} {a : Fin k → ℤ} {r d : ℤ} (i : Fin k)
    (hr : r ≡ a i [ZMOD (m i : ℤ)]) (hd : (m i : ℤ) ∣ d) : ClassCover m a r d := by
  intro w
  refine ⟨i, Int.modEq_iff_dvd.mpr ?_⟩
  have h₁ := Int.modEq_iff_dvd.mp hr
  have h₂ : (m i : ℤ) ∣ d*w := dvd_mul_of_dvd_left hd w
  convert dvd_sub h₁ h₂ using 1
  ring

theorem classSplit {k q : ℕ} {m : Fin k → ℕ} {a : Fin k → ℤ} {r d : ℤ}
    (hq : 0 < q) (parts : ∀ j : Fin q, ClassCover m a (r+d*(j.val : ℤ)) (d*(q : ℤ))) :
    ClassCover m a r d := by
  intro w
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hn := Int.emod_nonneg w (ne_of_gt hq')
  have hl := Int.emod_lt_of_pos w hq'
  let j : Fin q := ⟨(w % q).toNat,by omega⟩
  have hj : (j.val : ℤ) = w % q := Int.toNat_of_nonneg hn
  obtain ⟨i, hi⟩ := parts j (w/q)
  refine ⟨i, ?_⟩
  have heq : r+d*(j.val : ℤ) + d*(q : ℤ)*(w/q) = r+d*w := by
    rw [hj]
    calc
      _ = r+d*(w % q+q*(w/q)) := by ring
      _ = _ := by rw [Int.emod_add_mul_ediv]
  rwa [heq] at hi

end ParityCover


namespace HalfCoverWitness

open ParityCover

def M : Fin 10 → ℕ := ![2,3,6,8,9,18,36,48,96,288]

def A : Fin 10 → ℤ := ![0,1,3,1,5,11,35,5,29,269]
private theorem node_2_0 : ClassCover M A 0 2 := by
  exact classLeaf (⟨0, by decide⟩ : Fin 10) (by decide) (by decide)
private theorem node_6_1 : ClassCover M A 1 6 := by
  exact classLeaf (⟨1, by decide⟩ : Fin 10) (by decide) (by decide)
private theorem node_6_3 : ClassCover M A 3 6 := by
  exact classLeaf (⟨2, by decide⟩ : Fin 10) (by decide) (by decide)
private theorem node_18_5 : ClassCover M A 5 18 := by
  exact classLeaf (⟨4, by decide⟩ : Fin 10) (by decide) (by decide)
private theorem node_18_11 : ClassCover M A 11 18 := by
  exact classLeaf (⟨5, by decide⟩ : Fin 10) (by decide) (by decide)
private theorem node_72_17 : ClassCover M A 17 72 := by
  exact classLeaf (⟨3, by decide⟩ : Fin 10) (by decide) (by decide)
private theorem node_144_53 : ClassCover M A 53 144 := by
  exact classLeaf (⟨7, by decide⟩ : Fin 10) (by decide) (by decide)
private theorem node_288_125 : ClassCover M A 125 288 := by
  exact classLeaf (⟨8, by decide⟩ : Fin 10) (by decide) (by decide)
private theorem node_288_269 : ClassCover M A 269 288 := by
  exact classLeaf (⟨9, by decide⟩ : Fin 10) (by decide) (by decide)
private theorem node_144_125 : ClassCover M A 125 144 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_288_125
  · exact node_288_269
private theorem node_72_53 : ClassCover M A 53 72 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_144_53
  · exact node_144_125
private theorem node_36_17 : ClassCover M A 17 36 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_72_17
  · exact node_72_53
private theorem node_36_35 : ClassCover M A 35 36 := by
  exact classLeaf (⟨6, by decide⟩ : Fin 10) (by decide) (by decide)
private theorem node_18_17 : ClassCover M A 17 18 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_36_17
  · exact node_36_35
private theorem node_6_5 : ClassCover M A 5 6 := by
  apply classSplit (q := 3) (by decide)
  intro j
  fin_cases j
  · exact node_18_5
  · exact node_18_11
  · exact node_18_17
private theorem node_2_1 : ClassCover M A 1 2 := by
  apply classSplit (q := 3) (by decide)
  intro j
  fin_cases j
  · exact node_6_1
  · exact node_6_3
  · exact node_6_5
private theorem node_1_0 : ClassCover M A 0 1 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_2_0
  · exact node_2_1
theorem covers : Covers M A := by
  intro z
  simpa using node_1_0 z
theorem distinct : Function.Injective M := by decide
theorem admissible : ∀ i, (2*M i+1).Prime ∧ 5 ≤ 2*M i+1 := by
  intro i
  fin_cases i <;> norm_num [M, Matrix.cons_val_zero, Matrix.cons_val_succ]
end HalfCoverWitness
