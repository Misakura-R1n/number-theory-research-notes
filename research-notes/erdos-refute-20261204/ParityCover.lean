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
