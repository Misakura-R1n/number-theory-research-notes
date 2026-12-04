import MomentRepair

open scoped BigOperators InnerProductSpace

namespace MomentRepair

variable {ι α E : Type*} [DecidableEq ι] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def sector (P : Finset ι) (label : ι → α) (a : α) : Finset ι :=
  P.filter (fun i => label i = a)

def paired (P : Finset ι) (partner : ι → ι) (s : Finset ι) : Finset ι :=
  s.filter (fun i => partner i ∈ P)

private theorem split_sum {V : Type*} [AddCommMonoid V] (P F : Finset ι)
    (partner : ι → ι) (f : ι → V) :
    (∑ i ∈ F.filter (fun i => partner i ∉ P), f i) +
      ∑ i ∈ paired P partner F, f i = ∑ i ∈ F, f i := by
  rw [add_comm]
  exact Finset.sum_filter_add_sum_filter_not F (fun i => partner i ∈ P) f

theorem repair_partition (P : Finset ι) (label : ι → α) (partner : ι → ι)
    (u : ι → E) (w : ι → ℝ) (L M : ℝ) (hL : 0 < L) (hM : 0 ≤ M)
    (hw : ∀ i ∈ P, 0 ≤ w i) (hu : ∀ i ∈ P, ‖u i‖ ≤ M)
    (hframe : ∀ a, (sector P label a).Nonempty → ∀ v : E,
      L * ‖v‖ ^ 2 ≤ ∑ i ∈ sector P label a, w i * ⟪u i, v⟫_ℝ ^ 2)
    (hbudget : ∀ a, (sector P label a).Nonempty →
      2 * M ^ 2 * (∑ i ∈ paired P partner (sector P label a), w i) ≤ L) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 2) ∧ (∀ i ∉ P, h i = 0) ∧
      (∀ i ∈ P, h i * h (partner i) = 0) ∧ ∀ a,
        (∑ i ∈ sector P label a, (h i * w i) • u i) =
          ∑ i ∈ sector P label a, w i • u i := by
  classical
  let F := sector P label
  let S (a : α) := (F a).filter (fun i => partner i ∉ P)
  have sub (a : α) : F a ⊆ P := Finset.filter_subset _ _
  have each (a : α) : ∃ g : ι → ℝ,
      (∀ i, 0 ≤ g i ∧ g i ≤ 2) ∧ (∀ i ∉ S a, g i = 0) ∧
      ∑ i ∈ F a, (g i * w i) • u i = ∑ i ∈ F a, w i • u i := by
    by_cases hn : (F a).Nonempty
    · have hs : S a ⊆ P := (Finset.filter_subset _ _).trans (sub a)
      have ht : paired P partner (F a) ⊆ P := (Finset.filter_subset _ _).trans (sub a)
      obtain ⟨g, gb, gz, ge⟩ := repair_after_erasing (S a) (paired P partner (F a))
        u w L M hL hM (fun i hi => hw i (ht hi)) (fun i hi => hu i (hs hi))
        (fun i hi => hu i (ht hi))
        (fun v => (hframe a hn v).trans_eq (split_sum P (F a) partner _).symm) (hbudget a hn)
      refine ⟨g, gb, gz, ?_⟩
      have restrict : ∑ i ∈ S a, (g i * w i) • u i =
          ∑ i ∈ F a, (g i * w i) • u i := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        simp [gz i hi]
      exact restrict.symm.trans (ge.trans (split_sum P (F a) partner _))
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      exact ⟨fun _ => 0, fun _ => ⟨le_rfl, by norm_num⟩, fun _ _ => rfl, by simp [he]⟩
  choose g gb gz ge using each
  refine ⟨fun i => g (label i) i, fun i => gb _ _, ?_, ?_, ?_⟩
  · intro i hi
    apply gz
    intro mem
    exact hi (sub _ (Finset.mem_filter.mp mem).1)
  · intro i _
    by_cases hp : partner i ∈ P
    · have hz : g (label i) i = 0 := gz _ _ (fun h => (Finset.mem_filter.mp h).2 hp)
      simp [hz]
    · have hz : g (label (partner i)) (partner i) = 0 :=
        gz _ _ (fun h => hp (sub _ (Finset.mem_filter.mp h).1))
      simp [hz]
  · intro a
    refine (Finset.sum_congr rfl ?_).trans (ge a)
    intro i hi
    have eq : label i = a := (Finset.mem_filter.mp hi).2
    simp [eq]

end MomentRepair
