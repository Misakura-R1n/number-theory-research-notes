import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace TuranParentExchange

variable {C E : Type*} [DecidableEq C] [DecidableEq E]

def Compatible (faces : C → Finset E) (P : Finset C) (L : Finset E) : Prop :=
  ∀ t ∈ P, ¬ faces t ⊆ L

theorem addOne (faces : C → Finset E) (P : Finset C) (L : Finset E) (t : C)
    (ht : t ∉ P) (hf : (faces t).Nonempty) (hc : Compatible faces P L) :
    ∃ L' ⊆ L, Compatible faces (insert t P) L' ∧
      P.card + L.card ≤ (insert t P).card + L'.card := by
  classical
  obtain ⟨e, he⟩ := hf
  refine ⟨L.erase e, Finset.erase_subset _ _, ?_, ?_⟩
  · intro u hu hs
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.notMem_erase e L (hs he)
    · exact hc u hu (hs.trans (Finset.erase_subset _ _))
  · rw [Finset.card_insert_of_notMem ht]
    by_cases h : e ∈ L
    · have hh := Finset.card_erase_add_one h
      omega
    · rw [Finset.erase_eq_of_notMem h]
      omega

theorem addMany (faces : C → Finset E) (P : Finset C) (L : Finset E)
    (hc : Compatible faces P L) (D : Finset C)
    (hd : Disjoint D P) (hf : ∀ t ∈ D, (faces t).Nonempty) :
    ∃ L' ⊆ L, Compatible faces (D ∪ P) L' ∧ P.card + L.card ≤ (D ∪ P).card + L'.card := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨L, fun _ h => h, by simpa using hc, by simp⟩
  | @insert t D ht ih =>
    have hd' : Disjoint D P :=
      Finset.disjoint_left.mpr fun u hu hp => Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem hu) hp
    obtain ⟨L₁, h₁, hc₁, hsize₁⟩ := ih hd' (fun u hu => hf u (Finset.mem_insert_of_mem hu))
    have htP : t ∉ P := fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) h
    have hnew : t ∉ D ∪ P := by simpa [ht, htP]
    obtain ⟨L₂, h₂, hc₂, hsize₂⟩ :=
      addOne faces (D ∪ P) L₁ t hnew (hf t (Finset.mem_insert_self _ _)) hc₁
    exact ⟨L₂, h₂.trans h₁, by simpa using hc₂, by simpa using hsize₁.trans hsize₂⟩

theorem parentExtension {V : Type*} [DecidableEq V]
    (P Q : Finset (Finset V)) (hPQ : P ⊆ Q)
    (hQ : ∀ t ∈ Q, t.card = 3) (L : Finset (Finset V))
    (hc : Compatible (fun t : Finset V => t.powersetCard 2) P L) :
    ∃ L' ⊆ L, Compatible (fun t : Finset V => t.powersetCard 2) Q L' ∧
      P.card + L.card ≤ Q.card + L'.card := by
  classical
  have hf : ∀ t ∈ Q \ P, (t.powersetCard 2).Nonempty := by
    intro t ht
    have h3 := hQ t (Finset.mem_sdiff.mp ht).1
    exact Finset.powersetCard_nonempty.mpr (by omega)
  have H := addMany (fun t : Finset V => t.powersetCard 2) P L hc (Q \ P)
    Finset.sdiff_disjoint hf
  have hUnion : (Q \ P) ∪ P = Q := by
    ext e
    by_cases he : e ∈ P
    · simp [he, hPQ he]
    · simp [he]
  rwa [hUnion] at H

end TuranParentExchange
