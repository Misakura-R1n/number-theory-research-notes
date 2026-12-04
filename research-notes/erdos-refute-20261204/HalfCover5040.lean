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

def M : Fin 24 → ℕ := ![2,5,6,8,9,14,15,18,20,21,30,35,36,48,63,90,96,105,120,140,168,210,288,315]

def A : Fin 24 → ℤ := ![0,1,1,1,8,1,9,11,7,6,3,30,23,5,24,45,29,75,117,35,21,165,77,255]
private theorem node_2_0 : ClassCover M A 0 2 := by
  exact classLeaf (⟨0, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_6_1 : ClassCover M A 1 6 := by
  exact classLeaf (⟨2, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_30_3 : ClassCover M A 3 30 := by
  exact classLeaf (⟨10, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_30_9 : ClassCover M A 9 30 := by
  exact classLeaf (⟨6, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_210_15 : ClassCover M A 15 210 := by
  exact classLeaf (⟨5, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_630_45 : ClassCover M A 45 630 := by
  exact classLeaf (⟨15, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_630_255 : ClassCover M A 255 630 := by
  exact classLeaf (⟨23, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_630_465 : ClassCover M A 465 630 := by
  exact classLeaf (⟨14, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_210_45 : ClassCover M A 45 210 := by
  apply classSplit (q := 3) (by decide)
  intro j
  fin_cases j
  · exact node_630_45
  · exact node_630_255
  · exact node_630_465
private theorem node_210_75 : ClassCover M A 75 210 := by
  exact classLeaf (⟨17, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_840_105 : ClassCover M A 105 840 := by
  exact classLeaf (⟨3, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_840_525 : ClassCover M A 525 840 := by
  exact classLeaf (⟨20, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_420_105 : ClassCover M A 105 420 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_840_105
  · exact node_840_525
private theorem node_420_315 : ClassCover M A 315 420 := by
  exact classLeaf (⟨19, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_210_105 : ClassCover M A 105 210 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_420_105
  · exact node_420_315
private theorem node_210_135 : ClassCover M A 135 210 := by
  exact classLeaf (⟨11, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_210_165 : ClassCover M A 165 210 := by
  exact classLeaf (⟨21, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_210_195 : ClassCover M A 195 210 := by
  exact classLeaf (⟨9, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_30_15 : ClassCover M A 15 30 := by
  apply classSplit (q := 7) (by decide)
  intro j
  fin_cases j
  · exact node_210_15
  · exact node_210_45
  · exact node_210_75
  · exact node_210_105
  · exact node_210_135
  · exact node_210_165
  · exact node_210_195
private theorem node_30_21 : ClassCover M A 21 30 := by
  exact classLeaf (⟨1, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_60_27 : ClassCover M A 27 60 := by
  exact classLeaf (⟨8, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_120_57 : ClassCover M A 57 120 := by
  exact classLeaf (⟨3, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_120_117 : ClassCover M A 117 120 := by
  exact classLeaf (⟨18, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_60_57 : ClassCover M A 57 60 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_120_57
  · exact node_120_117
private theorem node_30_27 : ClassCover M A 27 30 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_60_27
  · exact node_60_57
private theorem node_6_3 : ClassCover M A 3 6 := by
  apply classSplit (q := 5) (by decide)
  intro j
  fin_cases j
  · exact node_30_3
  · exact node_30_9
  · exact node_30_15
  · exact node_30_21
  · exact node_30_27
private theorem node_144_5 : ClassCover M A 5 144 := by
  exact classLeaf (⟨13, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_288_77 : ClassCover M A 77 288 := by
  exact classLeaf (⟨22, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_288_221 : ClassCover M A 221 288 := by
  exact classLeaf (⟨16, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_144_77 : ClassCover M A 77 144 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_288_77
  · exact node_288_221
private theorem node_72_5 : ClassCover M A 5 72 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_144_5
  · exact node_144_77
private theorem node_72_41 : ClassCover M A 41 72 := by
  exact classLeaf (⟨3, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_36_5 : ClassCover M A 5 36 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_72_5
  · exact node_72_41
private theorem node_36_23 : ClassCover M A 23 36 := by
  exact classLeaf (⟨12, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_18_5 : ClassCover M A 5 18 := by
  apply classSplit (q := 2) (by decide)
  intro j
  fin_cases j
  · exact node_36_5
  · exact node_36_23
private theorem node_18_11 : ClassCover M A 11 18 := by
  exact classLeaf (⟨7, by decide⟩ : Fin 24) (by decide) (by decide)
private theorem node_18_17 : ClassCover M A 17 18 := by
  exact classLeaf (⟨4, by decide⟩ : Fin 24) (by decide) (by decide)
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
