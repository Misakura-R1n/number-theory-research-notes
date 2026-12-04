import Mathlib

open scoped Classical

namespace SunflowerSplits

variable {S E G : Type*}

def Cross (c : S → Bool) (P : Finset S) : Prop :=
  ∀ b, ∃ x ∈ P, c x = b

def Compatible (c d : S → Bool) : Prop :=
  ∃ i j : Bool, ∀ x, c x = i → d x ≠ j

noncomputable def toll (a : ℝ) (c : S → Bool) (P : Finset S) : ℝ :=
  if Cross c P then a else 0

noncomputable def price (F : Finset E) (a : E → ℝ) (c : E → S → Bool) (P : Finset S) : ℝ :=
  ∑ e ∈ F, toll (a e) (c e) P

theorem toll_nonneg {a : ℝ} (h : 0 ≤ a) (c : S → Bool) (P : Finset S) :
    0 ≤ toll a c P := by
  unfold toll
  split <;> positivity

theorem price_nonneg {F : Finset E} {a : E → ℝ} (ha : ∀ e ∈ F, 0 ≤ a e)
    (c : E → S → Bool) (P : Finset S) : 0 ≤ price F a c P :=
  Finset.sum_nonneg fun e he => toll_nonneg (ha e he) _ _

theorem cross_mono {c : S → Bool} {P Q : Finset S} (h : Cross c P) (hd : P ⊆ Q) :
    Cross c Q := by
  intro b
  obtain ⟨x,hx,he⟩ := h b
  exact ⟨x,hd hx,he⟩

theorem cross_of_two {c : S → Bool} {P : Finset S} {x y : S} (hx : x ∈ P)
    (hy : y ∈ P) (hn : c x ≠ c y) : Cross c P := by
  intro b
  by_cases h : c x = b
  · exact ⟨x,hx,h⟩
  · exact ⟨y,hy,by cases b <;> cases hc : c x <;> cases hd : c y <;> simp_all⟩

theorem deficit_edge [Fintype G] {F : Finset E} {a : E → ℝ} {c : E → S → Bool}
    (ha : ∀ e ∈ F, 0 ≤ a e) (fib : G → Finset S) (U : Finset S)
    (hdef : (∑ g, price F a c (fib g)) < price F a c U) :
    ∃ e ∈ F, 0 < a e ∧ Cross (c e) U ∧ ∀ g, ¬ Cross (c e) (fib g) := by
  classical
  simp only [price] at hdef
  rw [Finset.sum_comm] at hdef
  by_contra! hn
  apply hdef.not_ge
  refine Finset.sum_le_sum fun e he => ?_
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun g _ => toll_nonneg (ha e he) (c e) (fib g))
  by_cases hc : Cross (c e) U
  · rw [toll,ite_eq_left hc]
    by_cases hp : 0 < a e
    · obtain ⟨g,hg⟩ := hn e he hp hc
      have hh := Finset.single_le_sum (f := fun j => toll (a e) (c e) (fib j))
        (fun j _ => toll_nonneg (ha e he) _ _) (Finset.mem_univ g)
      simpa only [toll, ite_eq_left hg] using hh
    · exact (le_of_not_gt hp).trans hsum
  · simpa only [toll,ite_eq_right hc] using hsum

theorem separated_union [DecidableEq S] {F : Finset E} {a : E → ℝ} {c : E → S → Bool}
    (ha : ∀ f ∈ F, 0 ≤ a f) {e : E} (he : e ∈ F) (hpos : 0 < a e)
    (hc : ∀ f ∈ F, Compatible (c e) (c f)) {P T : Finset S}
    (hp : P.Nonempty) (ht : T.Nonempty) {b d : Bool} (hbd : b ≠ d)
    (hP : ∀ x ∈ P, c e x = b) (hT : ∀ x ∈ T, c e x = d) :
    price F a c P + price F a c T < price F a c (P ∪ T) := by
  classical
  simp only [price, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum ?_ ⟨e,he,?_⟩
  · intro f hf
    have noBoth (hx : Cross (c f) P) (hy : Cross (c f) T) : False := by
      obtain ⟨i,j,hij⟩ := hc f hf
      by_cases h : i = b
      · obtain ⟨x,hxP,hxj⟩ := hx j
        exact hij x ((hP x hxP).trans h.symm) hxj
      · have hid : i = d := by cases i <;> cases b <;> cases d <;> simp_all
        obtain ⟨x,hxT,hxj⟩ := hy j
        exact hij x ((hT x hxT).trans hid.symm) hxj
    by_cases h1 : Cross (c f) P
    · have h2 : ¬ Cross (c f) T := noBoth h1
      have h3 := cross_mono h1 (Finset.subset_union_left (s₂ := T))
      simp [toll,h1,h2,h3]
    · by_cases h2 : Cross (c f) T
      · have h3 := cross_mono h2 (Finset.subset_union_right (s₁ := P))
        simp [toll,h1,h2,h3]
      · simpa only [toll, ite_eq_right h1, ite_eq_right h2, zero_add] using toll_nonneg (ha f hf) (c f) (P ∪ T)
  · obtain ⟨x,hx⟩ := hp
    obtain ⟨y,hy⟩ := ht
    have h1 : ¬ Cross (c e) P := by
      intro hcP
      obtain ⟨z,hz,hv⟩ := hcP d
      exact hbd ((hP z hz).symm.trans hv)
    have h2 : ¬ Cross (c e) T := by
      intro hcT
      obtain ⟨z,hz,hv⟩ := hcT b
      exact hbd (hv.symm.trans (hT z hz))
    have h3 : Cross (c e) (P ∪ T) :=
      cross_of_two (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy)
        (by rwa [hP x hx,hT y hy])
    simpa [toll,h1,h2,h3] using hpos

end SunflowerSplits