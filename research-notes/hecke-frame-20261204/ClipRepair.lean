import SectorRepair

open scoped BigOperators InnerProductSpace

namespace MomentRepair

variable {ι α E : Type*} [DecidableEq ι] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Restore a sector after discarding its forbidden points and its oversized feature vectors. -/
theorem repair_clipped (F B : Finset ι) (hBF : B ⊆ F) (u : ι → E) (w : ι → ℝ)
    (L M : ℝ) (hL : 0 < L) (hM : 0 < M) (hw : ∀ i ∈ F, 0 ≤ w i)
    (hframe : ∀ v : E, L * ‖v‖^2 ≤ ∑ i ∈ F, w i * ⟪u i,v⟫_ℝ^2)
    (hbudget : M^2 * (∑ i ∈ B, w i) + (∑ i ∈ F, w i * ‖u i‖^4)/M^2 ≤ L/2) :
    ∃ g : ι → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 2) ∧ (∀ i ∉ F, g i = 0) ∧
      (∀ i ∈ B, g i = 0) ∧
      ∑ i ∈ F, (g i * w i) • u i = ∑ i ∈ F, w i • u i := by
  classical
  let keep (i : ι) := i ∉ B ∧ ‖u i‖ ≤ M
  let S := F.filter keep
  let T := F.filter (fun i => ¬keep i)
  have hs : S ⊆ F := Finset.filter_subset _ _
  have ht : T ⊆ F := Finset.filter_subset _ _
  let c (i : ι) : ℝ := (if i ∈ B then w i else 0)*M^2 + w i * ‖u i‖^4/M^2
  have hc (i : ι) (hi : i ∈ F) : 0 ≤ c i := by
    have := hw i hi
    dsimp [c]
    split_ifs <;> positivity
  have hsum : (∑ i ∈ T, c i) ≤ L/2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ht (fun i hi _ => hc i hi)).trans ?_
    have hfilter : F.filter (fun i => i ∈ B) = B := by
      ext i
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨hBF h,h⟩⟩
    simp only [c, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      ← Finset.sum_filter, hfilter]
    linarith only [hbudget]
  have controls (i : ι) (hi : i ∈ T) :
      w i * ‖u i‖^2 ≤ c i ∧ M * (w i * ‖u i‖) ≤ c i := by
    have hwi := hw i (ht hi)
    have hr := norm_nonneg (u i)
    by_cases small : ‖u i‖ ≤ M
    · have hb : i ∈ B := by
        by_contra hb
        exact (Finset.mem_filter.mp hi).2 ⟨hb,small⟩
      have h1 := mul_self_le_mul_self hr small
      have h2 := mul_le_mul_of_nonneg_left small hM.le
      have htail : 0 ≤ w i * ‖u i‖^4 / M^2 := by positivity
      simp only [c, hb, ite_true]
      constructor
      · nlinarith only [htail, mul_le_mul_of_nonneg_left h1 hwi]
      · nlinarith only [htail, mul_le_mul_of_nonneg_left h2 hwi]
    · have large : M ≤ ‖u i‖ := le_of_lt (lt_of_not_ge small)
      have h1 : ‖u i‖^2 ≤ ‖u i‖^4 / M^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
        have h := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hM.le large)
          (sq_nonneg ‖u i‖)
        nlinarith only [h]
      have h2 := mul_le_mul_of_nonneg_right large hr
      have hbase : 0 ≤ (if i ∈ B then w i else 0) * M^2 := by split_ifs <;> positivity
      have hbig := mul_le_mul_of_nonneg_left h1 hwi
      rw [← mul_div_assoc] at hbig
      dsimp only [c]
      constructor
      · linarith only [hbase, hbig]
      · nlinarith only [hbase, hbig, mul_le_mul_of_nonneg_left h2 hwi]
  have frameS (v : E) : L/2 * ‖v‖^2 ≤ ∑ i ∈ S, w i * ⟪u i,v⟫_ℝ^2 := by
    have hT : (∑ i ∈ T, w i * ⟪u i,v⟫_ℝ^2) ≤ (∑ i ∈ T, c i)*‖v‖^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have habs := abs_real_inner_le_norm (u i) v
      have hsq : ⟪u i,v⟫_ℝ^2 ≤ ‖u i‖^2 * ‖v‖^2 := by
        have hh := mul_self_le_mul_self (abs_nonneg _) habs
        nlinarith only [hh, sq_abs ⟪u i,v⟫_ℝ]
      have hwi := hw i (ht hi)
      nlinarith only [mul_le_mul_of_nonneg_left hsq hwi,
        mul_le_mul_of_nonneg_right (controls i hi).1 (sq_nonneg ‖v‖)]
    have h : L * ‖v‖^2 ≤ (∑ i ∈ S, w i * ⟪u i,v⟫_ℝ^2) + ∑ i ∈ T, w i * ⟪u i,v⟫_ℝ^2 :=
      (hframe v).trans_eq (Finset.sum_filter_add_sum_filter_not F keep _).symm
    nlinarith only [hT, h, mul_le_mul_of_nonneg_right hsum (sq_nonneg ‖v‖)]
  have momentT : M * ‖∑ i ∈ T, w i • u i‖ ≤ L/2 := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hM.le).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i hi => ?_)).trans hsum
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i (ht hi))]
    exact (controls i hi).2
  obtain ⟨g, gb, gz, ge⟩ := repair S u w (∑ i ∈ T, w i • u i)
    (L/2) M (by linarith) hM.le frameS (fun i hi => (Finset.mem_filter.mp hi).2.2) momentT
  refine ⟨g, gb, fun i hi => gz i (fun h => hi (hs h)), ?_, ?_⟩
  · intro i hi
    exact gz i (fun h => (Finset.mem_filter.mp h).2.1 hi)
  · have restrict : (∑ i ∈ S, (g i * w i) • u i) = ∑ i ∈ F, (g i * w i) • u i := by
      exact Finset.sum_subset hs (fun i _ hi => by simp [gz i hi])
    exact restrict.symm.trans (ge.trans (Finset.sum_filter_add_sum_filter_not F keep _))

/-- Use the fourth moment separately on each residue class and assemble one global weight. -/
theorem repair_clipped_partition_varying (P : Finset ι) (label : ι → α) (partner : ι → ι)
    (u : ι → E) (w : ι → ℝ) (L M : α → ℝ)
    (hL : ∀ a, (sector P label a).Nonempty → 0 < L a)
    (hM : ∀ a, (sector P label a).Nonempty → 0 < M a)
    (hw : ∀ i ∈ P, 0 ≤ w i)
    (hframe : ∀ a, (sector P label a).Nonempty → ∀ v : E,
      L a * ‖v‖ ^ 2 ≤ ∑ i ∈ sector P label a, w i * ⟪u i, v⟫_ℝ ^ 2)
    (hbudget : ∀ a, (sector P label a).Nonempty →
      (M a)^2 * (∑ i ∈ paired P partner (sector P label a), w i) +
        (∑ i ∈ sector P label a, w i * ‖u i‖^4)/(M a)^2 ≤ L a/2) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 2) ∧ (∀ i ∉ P, h i = 0) ∧
      (∀ i ∈ P, h i * h (partner i) = 0) ∧ ∀ a,
        (∑ i ∈ sector P label a, (h i * w i) • u i) =
          ∑ i ∈ sector P label a, w i • u i := by
  classical
  let F := sector P label
  have sub (a : α) : F a ⊆ P := Finset.filter_subset _ _
  have each (a : α) : ∃ g : ι → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 2) ∧
      (∀ i ∉ F a, g i = 0) ∧ (∀ i ∈ paired P partner (F a), g i = 0) ∧
      ∑ i ∈ F a, (g i * w i) • u i = ∑ i ∈ F a, w i • u i := by
    by_cases hn : (F a).Nonempty
    · exact repair_clipped (F a) (paired P partner (F a)) (Finset.filter_subset _ _)
        u w (L a) (M a) (hL a hn) (hM a hn) (fun i hi => hw i (sub a hi))
        (hframe a hn) (hbudget a hn)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      exact ⟨fun _ => 0, fun _ => ⟨le_rfl, by norm_num⟩, fun _ _ => rfl,
        fun _ _ => rfl, by simp [he]⟩
  choose g gb gout gpair gsum using each
  refine ⟨fun i => g (label i) i, fun i => gb _ _, ?_, ?_, ?_⟩
  · intro i hi
    exact gout _ _ (fun h => hi (sub _ h))
  · intro i hi
    by_cases hp : partner i ∈ P
    · have hF : i ∈ F (label i) := Finset.mem_filter.mpr ⟨hi,rfl⟩
      have hz := gpair (label i) i (Finset.mem_filter.mpr ⟨hF,hp⟩)
      simp [hz]
    · have hz := gout (label (partner i)) (partner i) (fun h => hp (sub _ h))
      simp [hz]
  · intro a
    refine (Finset.sum_congr rfl ?_).trans (gsum a)
    intro i hi
    have he : label i = a := (Finset.mem_filter.mp hi).2
    simp [he]

theorem repair_clipped_partition (P : Finset ι) (label : ι → α) (partner : ι → ι)
    (u : ι → E) (w : ι → ℝ) (L M : ℝ) (hL : 0 < L) (hM : 0 < M)
    (hw : ∀ i ∈ P, 0 ≤ w i)
    (hframe : ∀ a, (sector P label a).Nonempty → ∀ v : E,
      L * ‖v‖ ^ 2 ≤ ∑ i ∈ sector P label a, w i * ⟪u i, v⟫_ℝ ^ 2)
    (hbudget : ∀ a, (sector P label a).Nonempty →
      M^2 * (∑ i ∈ paired P partner (sector P label a), w i) +
        (∑ i ∈ sector P label a, w i * ‖u i‖^4)/M^2 ≤ L/2) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 2) ∧ (∀ i ∉ P, h i = 0) ∧
      (∀ i ∈ P, h i * h (partner i) = 0) ∧ ∀ a,
        (∑ i ∈ sector P label a, (h i * w i) • u i) =
          ∑ i ∈ sector P label a, w i • u i :=
  repair_clipped_partition_varying P label partner u w (fun _ => L) (fun _ => M)
    (fun _ _ => hL) (fun _ _ => hM) hw hframe hbudget

end MomentRepair
