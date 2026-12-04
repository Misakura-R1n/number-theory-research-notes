namespace SunflowerSplits

open OAI.Combinatorics.Sunflower OAI.Combinatorics.Sunflower.Placement
open scoped Classical

noncomputable def prefixCut {S I : Type*} (path : S → List I) (u : List I) (s : S) : Bool :=
  decide (u <+: path s)

theorem compatible_prefix {S I : Type*} (path : S → List I) (u v : List I) :
    Compatible (prefixCut path u) (prefixCut path v) := by
  classical
  by_cases huv : u <+: v
  · refine ⟨false,true,fun x h₁ h₂ => ?_⟩
    have hnu : ¬ u <+: path x := by simpa [prefixCut] using h₁
    have hv : v <+: path x := by simpa [prefixCut] using h₂
    exact hnu (huv.trans hv)
  by_cases hvu : v <+: u
  · refine ⟨true,false,fun x h₁ h₂ => ?_⟩
    have hu : u <+: path x := by simpa [prefixCut] using h₁
    have hnv : ¬ v <+: path x := by simpa [prefixCut] using h₂
    exact hnv (hvu.trans hu)
  · refine ⟨true,true,fun x h₁ h₂ => ?_⟩
    have hu : u <+: path x := by simpa [prefixCut] using h₁
    have hv : v <+: path x := by simpa [prefixCut] using h₂
    exact (List.prefix_or_prefix_of_prefix hu hv).elim huv hvu

theorem rooted_tree_obstruction {n : ℕ} (hn : 0 < n) {I E : Type*}
    (F : Finset E) (a : E → ℝ) (path : Site n → List I) (childPath : E → List I)
    (ha : ∀ e ∈ F, 0 ≤ a e)
    (hdef : (∑ g : Fin (n + 2), price F a (fun e => prefixCut path (childPath e)) (fiber g)) <
      price F a (fun e => prefixCut path (childPath e)) Finset.univ) :
    ∃ q ∈ anchorRules (0 : Fin (n + 2)) 1, ∀ d : RuleSites q,
      ¬ d.Works (price F a (fun e => prefixCut path (childPath e))) :=
  anchor_obstruction hn F a _ ha (fun e _ f _ => compatible_prefix path (childPath e) (childPath f)) hdef

end SunflowerSplits