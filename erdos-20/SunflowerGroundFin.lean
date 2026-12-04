import Mathlib

open scoped Classical

namespace SunflowerGround

def Threshold (V : Type) (r n m : ℕ) : Prop :=
  ∀ F : Finset (Finset V), (∀ A ∈ F, A.card = n) → m ≤ F.card →
    ∃ B ⊆ F, B.card = r ∧ ∃ K : Finset V, ∀ A ∈ B, ∀ T ∈ B, A ≠ T → A ∩ T = K

theorem allGrounds_iff_fin (r n m : ℕ) :
    (∀ V : Type, Threshold V r n m) ↔ (∀ d : ℕ, Threshold (Fin d) r n m) := by
  constructor
  · exact fun h d => h (Fin d)
  intro h V F hcard hm
  classical
  let U := F.biUnion id
  let e : Fin U.card ↪ V :=
    ⟨fun i => (U.equivFin.symm i).val, Subtype.val_injective.comp U.equivFin.symm.injective⟩
  let E : Finset (Fin U.card) ↪ Finset V := ⟨Finset.map e, Finset.map_injective e⟩
  let G : Finset (Finset (Fin U.card)) := Finset.univ.filter (fun A => E A ∈ F)
  have hGF : G.map E = F := by
    ext A
    constructor
    · rintro ha
      obtain ⟨T, hT, rfl⟩ := Finset.mem_map.mp ha
      exact (Finset.mem_filter.mp hT).2
    · intro ha
      let T := Finset.univ.filter (fun i : Fin U.card => e i ∈ A)
      have hT : E T = A := by
        ext x
        constructor
        · rintro hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
          exact (Finset.mem_filter.mp hi).2
        · intro hx
          have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, ha, hx⟩
          let i : Fin U.card := U.equivFin ⟨x, hxU⟩
          have hei : e i = x := by simp [e, i]
          exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei ▸ hx⟩, hei⟩
      exact Finset.mem_map.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT ▸ ha⟩, hT⟩
  have hGc : ∀ A ∈ G, A.card = n := by
    intro A hA
    simpa [E] using hcard _ (Finset.mem_filter.mp hA).2
  obtain ⟨B,hBG,hB,K,hK⟩ := h U.card G hGc (by simpa [← hGF] using hm)
  refine ⟨B.map E, ?_, by simpa using hB, K.map e, ?_⟩
  · intro A ha
    obtain ⟨T,hT,rfl⟩ := Finset.mem_map.mp ha
    exact (Finset.mem_filter.mp (hBG hT)).2
  · intro A hA T hT hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hT
    let _ : DecidableEq (Fin U.card) := fun a b => Classical.propDecidable (a = b)
    change a.map e ∩ b.map e = K.map e
    rw [← Finset.map_inter]
    exact congrArg (Finset.map e) (hK a ha b hb (fun hab => hne (congrArg E hab)))

theorem equal_least_thresholds (r n : ℕ) :
    sInf {m : ℕ | ∀ V : Type, Threshold V r n m} =
      sInf {m : ℕ | ∀ d : ℕ, Threshold (Fin d) r n m} := by
  congr 1
  ext m
  exact allGrounds_iff_fin r n m

theorem frozen_iff_fin : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let f (n k : ℕ) := sInf {m : ℕ | ∀ (V : Type) (F : Finset (Finset V)),
  (∀ S ∈ F, S.card = n) → m ≤ F.card → ∃ B ⊆ F, B.card = k ∧
    ∃ core : Finset V, ∀ S ∈ B, ∀ T ∈ B, S ≠ T → S ∩ T = core};
∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n → f n k < c ^ n
) ↔ (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let f (n k : ℕ) := sInf {m : ℕ | ∀ (d : ℕ) (F : Finset (Finset (Fin d))),
  (∀ S ∈ F, S.card = n) → m ≤ F.card → ∃ B ⊆ F, B.card = k ∧
    ∃ core : Finset (Fin d), ∀ S ∈ B, ∀ T ∈ B, S ≠ T → S ∩ T = core};
∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n → f n k < c ^ n
) := by
  change (∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    sInf {m : ℕ | ∀ V : Type, Threshold V k n m} < c ^ n) ↔
    (∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    sInf {m : ℕ | ∀ d : ℕ, Threshold (Fin d) k n m} < c ^ n)
  simp only [equal_least_thresholds]

end SunflowerGround