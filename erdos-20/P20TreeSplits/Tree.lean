import Mathlib

section

namespace OAI
namespace Combinatorics
namespace Sunflower

variable {ι I α β : Type*}

def IsConstant (f : ι → β) : Prop :=
  ∀ i j, f i = f j

def Admissible (f : ι → β) : Prop :=
  IsConstant f ∨ Function.Injective f

def WordAdmissible (w : ι → I → β) : Prop :=
  ∀ c, Admissible (fun i => w i c)

def WordFree (r : ℕ) (W : Finset (I → β)) : Prop :=
  ∀ w : Fin r → I → β, (∀ i, w i ∈ W) → WordAdmissible w → IsConstant w

theorem WordAdmissible.isConstant_of_repeat {w : ι → I → β} (h : WordAdmissible w)
    {i j : ι} (hne : i ≠ j) (hw : w i = w j) : IsConstant w := by
  intro a b
  funext c
  rcases h c with hc | hc
  · exact hc a b
  · exact (hne (hc (congrFun hw c))).elim

theorem WordAdmissible.injective_of_not_isConstant {w : ι → I → β}
    (h : WordAdmissible w) (hn : ¬ IsConstant w) : Function.Injective w := by
  intro i j heq
  by_contra hne
  exact hn (h.isConstant_of_repeat hne heq)

def HasSunflower [DecidableEq α] (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

theorem hasSunflower_of_indexed [DecidableEq α] {r : ℕ} {F : Finset (Finset α)}
    {w : Fin r → Finset α} (hmem : ∀ i, w i ∈ F) (hinj : Function.Injective w)
    {K : Finset α} (hcore : ∀ i j, i ≠ j → w i ∩ w j = K) : HasSunflower r F := by
  let e : Fin r ↪ Finset α := ⟨w, hinj⟩
  refine ⟨Finset.univ.map e, ?_, by simp, K, ?_⟩
  · intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hA
    exact hmem i
  · intro A hA B hB hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hB
    exact hcore i j (fun heq => hne (congrArg e heq))

theorem hasSunflower_iff_indexed [DecidableEq α] {r : ℕ} {F : Finset (Finset α)} :
    HasSunflower r F ↔ ∃ w : Fin r → Finset α, (∀ i, w i ∈ F) ∧
      Function.Injective w ∧ ∃ K : Finset α, ∀ i j, i ≠ j → w i ∩ w j = K := by
  constructor
  · rintro ⟨G, hG, hcard, K, hK⟩
    let e := (G.equivFinOfCardEq hcard).symm
    have hinj : Function.Injective (fun i => (e i).val) :=
      Subtype.val_injective.comp e.injective
    exact ⟨_, fun i => hG (e i).property, hinj, K, fun i j hij =>
      hK _ (e i).property _ (e j).property (fun heq => hij (hinj heq))⟩
  · rintro ⟨w, hmem, hinj, K, hcore⟩
    exact hasSunflower_of_indexed hmem hinj hcore

theorem zero_uniform_card_le_one {F : Finset (Finset α)} (hF : ∀ A ∈ F, A.card = 0) :
    F.card ≤ 1 :=
  Finset.card_le_one.mpr fun A hA B hB =>
    (Finset.card_eq_zero.mp (hF A hA)).trans (Finset.card_eq_zero.mp (hF B hB)).symm

end Sunflower
end Combinatorics
end OAI

end


section



namespace OAI
namespace Combinatorics
namespace Sunflower

variable {G I α : Type*}


structure Rule (G : Type*) where
  left : G
  right : G
  target : G
  deriving DecidableEq, Fintype

def Rule.Holds (q : Rule G) (f : G → α) : Prop :=
  f q.left = f q.right → f q.left = f q.target

theorem Rule.not_holds_iff (q : Rule G) (f : G → α) :
    ¬ q.Holds f ↔ f q.left = f q.right ∧ f q.left ≠ f q.target := by
  classical
  simp [Rule.Holds]


inductive IsAnchorRule [LT G] (A B : G) : Rule G → Prop where
  | anchors (i : G) (hiA : i ≠ A) (hiB : i ≠ B) :
      IsAnchorRule A B ⟨A, B, i⟩
  | left (i : G) (hiA : i ≠ A) (hiB : i ≠ B) :
      IsAnchorRule A B ⟨A, i, B⟩
  | right (i : G) (hiA : i ≠ A) (hiB : i ≠ B) :
      IsAnchorRule A B ⟨B, i, A⟩
  | satellites (i j : G) (hiA : i ≠ A) (hiB : i ≠ B) (hjA : j ≠ A) (hjB : j ≠ B)
      (hij : i < j) : IsAnchorRule A B ⟨i, j, A⟩

theorem IsAnchorRule.distinct [Preorder G] {A B : G} {q : Rule G}
    (hq : IsAnchorRule A B q) (hAB : A ≠ B) :
    q.left ≠ q.right ∧ q.left ≠ q.target ∧ q.right ≠ q.target := by
  cases hq with
  | anchors i hiA hiB => exact ⟨hAB, hiA.symm, hiB.symm⟩
  | left i hiA hiB => exact ⟨hiA.symm, hAB, hiB⟩
  | right i hiA hiB => exact ⟨hiB.symm, hAB.symm, hiA⟩
  | satellites i j hiA _ hjA _ hij => exact ⟨ne_of_lt hij, hiA, hjA⟩

noncomputable def anchorRules [Fintype G] [LT G] (A B : G) : Finset (Rule G) := by
  classical
  exact Finset.univ.filter (IsAnchorRule A B)

@[simp] theorem mem_anchorRules [Fintype G] [LT G] {A B : G} {q : Rule G} :
    q ∈ anchorRules A B ↔ IsAnchorRule A B q := by
  classical
  simp [anchorRules]


theorem anchorRules_fin_cases {n : ℕ} {P : Rule (Fin (n + 2)) → Prop}
    (ab : ∀ i : Fin n, P ⟨0, 1, i.succ.succ⟩)
    (az : ∀ i : Fin n, P ⟨0, i.succ.succ, 1⟩)
    (bz : ∀ i : Fin n, P ⟨1, i.succ.succ, 0⟩)
    (zz : ∀ i j : Fin n, i < j → P ⟨i.succ.succ, j.succ.succ, 0⟩)
    {q : Rule (Fin (n + 2))} (hq : q ∈ anchorRules 0 1) : P q := by
  have satellite (i : Fin (n + 2)) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
      ∃ j : Fin n, j.succ.succ = i := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi0
    have hj : j ≠ 0 := fun h => hi1 (h ▸ Fin.succ_zero_eq_one)
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    exact ⟨j', rfl⟩
  cases mem_anchorRules.mp hq with
  | anchors i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact ab i
  | left i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact az i
  | right i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact bz i
  | satellites i j hiA hiB hjA hjB hij =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    obtain ⟨j, rfl⟩ := satellite j hjA hjB
    exact zz i j (by simpa using hij)


theorem admissible_of_isAnchorRule [LinearOrder G] {A B : G} (f : G → α)
    (hr : ∀ q, IsAnchorRule A B q → q.Holds f) : Admissible f := by
  classical
  by_cases hab : f A = f B
  · left
    have hall (i : G) : f A = f i := by
      by_cases hiA : i = A
      · rw [hiA]
      by_cases hiB : i = B
      · simpa only [hiB] using hab
      exact hr _ (.anchors i hiA hiB) hab
    exact fun i j => (hall i).symm.trans (hall j)
  · right
    have left_ne {i : G} (hiA : i ≠ A) : f A ≠ f i := by
      by_cases hiB : i = B
      · simpa only [hiB] using hab
      exact fun h => hab (hr _ (.left i hiA hiB) h)
    have right_ne {i : G} (hiB : i ≠ B) : f B ≠ f i := by
      by_cases hiA : i = A
      · simpa only [hiA] using (Ne.symm hab)
      exact fun h => hab (hr _ (.right i hiA hiB) h).symm
    intro i j hij
    by_contra hne
    by_cases hiA : i = A
    · subst i
      exact left_ne (Ne.symm hne) hij
    by_cases hjA : j = A
    · subst j
      exact left_ne hne hij.symm
    by_cases hiB : i = B
    · subst i
      exact right_ne (Ne.symm hne) hij
    by_cases hjB : j = B
    · subst j
      exact right_ne hne hij.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact left_ne hiA (hr _ (.satellites i j hiA hiB hjA hjB hlt) hij).symm
    · exact left_ne hjA (hr _ (.satellites j i hjA hjB hiA hiB hgt) hij.symm).symm

theorem admissible_of_anchorRules [Fintype G] [LinearOrder G] {A B : G} (_hAB : A ≠ B)
    (f : G → α) (h : ∀ q ∈ anchorRules A B, q.Holds f) : Admissible f :=
  admissible_of_isAnchorRule f fun q hq => h q (mem_anchorRules.mpr hq)


theorem exists_violated_anchorRule {r : ℕ} {W : Finset (I → α)} (hfree : WordFree r W)
    {A B : Fin r} (hAB : A ≠ B) (w : Fin r → I → α) (hmem : ∀ i, w i ∈ W)
    (h : ¬ IsConstant w) :
    ∃ c q, q ∈ anchorRules A B ∧ ¬ q.Holds (fun i => w i c) := by
  classical
  by_contra hn
  apply h
  apply hfree w hmem
  intro c
  apply admissible_of_anchorRules hAB
  intro q hq
  by_contra hv
  exact hn ⟨c, q, hq, hv⟩

end Sunflower
end Combinatorics
end OAI

end

section



namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement


abbrev Site (n : ℕ) := Fin (n + 2) ⊕ (Fin (n + 2) ⊕ Fin n)

variable {n : ℕ}

def a (j : Fin (n + 2)) : Site n := Sum.inl j
def b (j : Fin (n + 2)) : Site n := Sum.inr (Sum.inl j)
def z (i : Fin n) : Site n := Sum.inr (Sum.inr i)


def interior (i : Fin n) : Fin (n + 2) := i.succ.castSucc

@[simp] theorem interior_val (i : Fin n) : (interior i).val = i.val + 1 := rfl

theorem interior_pos (i : Fin n) : 0 < interior i := by
  change 0 < i.val + 1
  omega

theorem interior_lt_last (i : Fin n) : interior i < Fin.last (n + 1) := by
  change i.val + 1 < n + 1
  omega


def group : Site n → Fin (n + 2)
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr i) => i.succ.succ

@[simp] theorem group_a (j : Fin (n + 2)) : group (a j) = 0 := rfl
@[simp] theorem group_b (j : Fin (n + 2)) : group (b j) = 1 := rfl
@[simp] theorem group_z (i : Fin n) : group (z i) = i.succ.succ := rfl

private theorem zero_ne_one : (0 : Fin (n + 2)) ≠ 1 := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

private theorem sat_ne_zero (i : Fin n) : i.succ.succ ≠ (0 : Fin (n + 2)) := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

private theorem sat_ne_one (i : Fin n) : i.succ.succ ≠ (1 : Fin (n + 2)) := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

def fiber (g : Fin (n + 2)) : Finset (Site n) := Finset.univ.filter (group · = g)

@[simp] theorem mem_fiber {s : Site n} {g : Fin (n + 2)} : s ∈ fiber g ↔ group s = g := by
  simp [fiber]

theorem fiber_zero : fiber (0 : Fin (n + 2)) = Finset.univ.image a := by
  ext s
  rcases s with j | (j | i)
  · exact iff_of_true (mem_fiber.mpr (group_a j)) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  · simp [group, a, zero_ne_one.symm]
  · simp [group, a]

theorem fiber_one : fiber (1 : Fin (n + 2)) = Finset.univ.image b := by
  ext s
  rcases s with j | (j | i)
  · simp [group, b]
  · exact iff_of_true (mem_fiber.mpr (group_b j)) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  · simp [group, b, sat_ne_one]

@[simp] theorem fiber_satellite (i : Fin n) : fiber i.succ.succ = {z i} := by
  ext s
  rcases s with j | (j | k)
  · simp [group, z, (sat_ne_zero i).symm]
  · simp [group, z, (sat_ne_one i).symm]
  · simp [group, z]

theorem fiber_nonempty (g : Fin (n + 2)) : (fiber g).Nonempty := by
  refine Fin.cases ?_ (fun g' => ?_) g
  · exact ⟨a 0, mem_fiber.mpr rfl⟩
  refine Fin.cases ?_ (fun i => ?_) g'
  · exact ⟨b 0, mem_fiber.mpr rfl⟩
  · exact ⟨z i, mem_fiber.mpr rfl⟩

theorem group_surjective : Function.Surjective (@group n) :=
  fun g => let ⟨s, hs⟩ := fiber_nonempty g; ⟨s, mem_fiber.mp hs⟩


theorem exists_satellite_index {g : Fin (n + 2)} (h0 : g ≠ 0) (h1 : g ≠ 1) :
    ∃ i : Fin n, g = i.succ.succ := by
  revert h0 h1
  refine Fin.cases (by simp) (fun j => ?_) g
  refine Fin.cases (by simp) (fun i _ _ => ⟨i, rfl⟩) j


theorem sum_fibers_eq_add_of_zero_satellites {M : Type*} [AddCommMonoid M]
    (v : Finset (Site n) → M) (hz : ∀ i : Fin n, v {z i} = 0) :
    ∑ g : Fin (n + 2), v (fiber g) = v (fiber 0) + v (fiber 1) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [hz]

end Placement
end Sunflower
end Combinatorics
end OAI

end

section



namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

variable {n : ℕ} {q : Rule (Fin (n + 2))}


structure RuleSites {n : ℕ} (q : Rule (Fin (n + 2))) where
  L : Finset (Site n)
  R : Finset (Site n)
  T : Finset (Site n)
  hL : L.Nonempty
  hR : R.Nonempty
  hT : T.Nonempty
  left_sub : L ⊆ fiber q.left
  right_sub : R ⊆ fiber q.right
  target_sub : T ⊆ fiber q.target

namespace RuleSites

variable (d : RuleSites q)


def Works (w : Finset (Site n) → ℝ) : Prop :=
  0 < w (d.L ∪ d.R) + w d.T - w ((d.L ∪ d.R) ∪ d.T) ∨
    ∃ s, d.T = {s} ∧ w (insert s (d.L ∪ d.R)) = w (d.L ∪ d.R)

theorem disjoint (hlt : q.left ≠ q.target) (hrt : q.right ≠ q.target) :
    Disjoint (d.L ∪ d.R) d.T := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx ht
  have he := mem_fiber.mp (d.target_sub ht)
  rcases Finset.mem_union.mp hx with h | h
  · exact hlt ((mem_fiber.mp (d.left_sub h)).symm.trans he)
  · exact hrt ((mem_fiber.mp (d.right_sub h)).symm.trans he)

theorem antecedent_const {α : Type*} (f : Fin (n + 2) → α) (h : f q.left = f q.right) :
    ∀ s ∈ d.L ∪ d.R, f (group s) = f q.left := by
  intro s hs
  rcases Finset.mem_union.mp hs with hL | hR
  · rw [mem_fiber.mp (d.left_sub hL)]
  · rw [mem_fiber.mp (d.right_sub hR), h]

theorem target_const {α : Type*} (f : Fin (n + 2) → α) :
    ∀ s ∈ d.T, f (group s) = f q.target :=
  fun _ hs => congrArg f (mem_fiber.mp (d.target_sub hs))

theorem works_normalize {w v : Finset (Site n) → ℝ} {D : ℝ} (hD : 0 < D)
    (h : ∀ s : Finset (Site n), s.Nonempty → v s = w s / D)
    (hw : d.Works w) : d.Works v := by
  have hp := d.hL.mono (Finset.subset_union_left (s₂ := d.R))
  rcases hw with hg | ⟨s, hs, he⟩
  · left
    rw [h _ hp, h _ d.hT, h _ (hp.mono Finset.subset_union_left), ← add_div, ← sub_div]
    exact div_pos hg hD
  · right
    exact ⟨s, hs, by rw [h _ (Finset.insert_nonempty ..), he, h _ hp]⟩

end RuleSites

end Placement
end Sunflower
end Combinatorics
end OAI

end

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

namespace SunflowerSplits

open OAI.Combinatorics.Sunflower OAI.Combinatorics.Sunflower.Placement
open scoped Classical

theorem anchor_obstruction {n : ℕ} (hn : 0 < n) {E : Type*} (F : Finset E)
    (a : E → ℝ) (c : E → Site n → Bool)
    (ha : ∀ e ∈ F, 0 ≤ a e)
    (hcompat : ∀ e ∈ F, ∀ f ∈ F, Compatible (c e) (c f))
    (hdef : (∑ g : Fin (n + 2), price F a c (fiber g)) < price F a c Finset.univ) :
    ∃ q ∈ anchorRules (0 : Fin (n + 2)) 1, ∀ d : RuleSites q, ¬ d.Works (price F a c) := by
  classical
  obtain ⟨e,he,hpos,hcross,hnog⟩ := deficit_edge ha fiber Finset.univ hdef
  let pick (g : Fin (n + 2)) := (fiber_nonempty g).choose
  let col (g : Fin (n + 2)) := c e (pick g)
  have mono (s : Site n) : c e s = col (group s) := by
    by_contra hz
    apply hnog (group s)
    exact cross_of_two (mem_fiber.mpr rfl) (fiber_nonempty (group s)).choose_spec hz
  have hbad : ∃ q ∈ anchorRules (0 : Fin (n + 2)) 1, ¬ q.Holds col := by
    by_contra! hall
    rcases admissible_of_anchorRules (Fin.zero_ne_one : (0 : Fin (n + 2)) ≠ 1) col hall with h | h
    · obtain ⟨s,_,hs⟩ := hcross false
      obtain ⟨t,_,ht⟩ := hcross true
      have eq := (mono s).trans ((h (group s) (group t)).trans (mono t).symm)
      simp [hs,ht] at eq
    · have hb : n + 2 ≤ 2 := by simpa using Fintype.card_le_of_injective col h
      omega
  obtain ⟨q,hq,hbadq⟩ := hbad
  obtain ⟨hlr,hlt⟩ := (q.not_holds_iff col).mp hbadq
  refine ⟨q,hq,?_⟩
  intro d
  have hw := separated_union ha he hpos (hcompat e he)
    (d.hL.mono (Finset.subset_union_left (s₂ := d.R))) d.hT hlt
    (fun s hs => (mono s).trans (d.antecedent_const col hlr s hs))
    (fun s hs => (mono s).trans (d.target_const col s hs))
  have hnT := price_nonneg ha c d.T
  intro hworks
  rcases hworks with hgap | ⟨s,hT,hcopy⟩
  · linarith
  · rw [hT] at hnT
    rw [hT, Finset.union_singleton, hcopy] at hw
    linarith

end SunflowerSplits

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