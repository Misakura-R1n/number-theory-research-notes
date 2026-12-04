import Mathlib

section

open Finset Filter

namespace DistanceConfigurations

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def lengths (A : Finset Plane) : Finset ℝ := by
  classical
  exact A.offDiag.image (fun p => dist p.1 p.2)

def Optimal (A : Finset Plane) (n : ℕ) : Prop :=
  A.card = n ∧ ∀ T : Finset Plane, T.card = n → (lengths A).card ≤ (lengths T).card

def Similar (A B : Finset Plane) : Prop :=
  ∃ f : Plane ≃ᵈ Plane, f '' (A : Set Plane) = (B : Set Plane)

theorem lengths_mono {A B : Finset Plane} (h : A ⊆ B) : lengths A ⊆ lengths B := by
  classical
  apply Finset.image_mono
  intro p hp
  obtain ⟨hx,hy,hd⟩ := Finset.mem_offDiag.mp hp
  exact Finset.mem_offDiag.mpr ⟨h hx,h hy,hd⟩

theorem exists_optimal (n : ℕ) : ∃ A : Finset Plane, Optimal A n := by
  classical
  have H : ∃ k : ℕ, ∃ A : Finset Plane, A.card = n ∧ (lengths A).card = k := by
    obtain ⟨A,hA⟩ := Infinite.exists_subset_card_eq Plane n
    exact ⟨_,A,hA,rfl⟩
  obtain ⟨A,hA,hk⟩ := Nat.find_spec H
  refine ⟨A,hA,?_⟩
  intro T hT
  rw [hk]
  exact Nat.find_min' H ⟨T,hT,rfl⟩

theorem diam_endpoints {E : Type*} [MetricSpace E] (X : Finset E) (hX : 1 < X.card) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ dist u v = Metric.diam (X : Set E) := by
  classical
  obtain ⟨s,hs,t,ht,hst⟩ := Finset.one_lt_card.mp hX
  have hstp : (s,t) ∈ X ×ˢ X := Finset.mem_product.mpr ⟨hs,ht⟩
  obtain ⟨⟨u,v⟩,huv,hmax⟩ := Finset.exists_max_image (X ×ˢ X)
    (fun p : E × E => dist p.1 p.2) ⟨_,hstp⟩
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  have hd : 0 < dist u v := (dist_pos.mpr hst).trans_le (hmax _ hstp)
  refine ⟨u,hu,v,hv,dist_pos.mp hd,le_antisymm ?_ ?_⟩
  · exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hu hv
  · apply Metric.diam_le_of_forall_dist_le hd.le
    intro x hx y hy
    exact hmax (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)

theorem diam_erase {X : Finset Plane} {u v x : Plane} (hu : u ∈ X) (hv : v ∈ X)
    (hmax : dist u v = Metric.diam (X : Set Plane)) (hux : u ≠ x) (hvx : v ≠ x) :
    Metric.diam (↑(X.erase x) : Set Plane) = Metric.diam (X : Set Plane) := by
  apply le_antisymm
  · exact Metric.diam_mono (by exact_mod_cast Finset.erase_subset x X) X.finite_toSet.isBounded
  · rw [← hmax]
    exact Metric.dist_le_diam_of_mem (X.erase x).finite_toSet.isBounded
      (Finset.mem_erase.mpr ⟨hux,hu⟩) (Finset.mem_erase.mpr ⟨hvx,hv⟩)

theorem equal_diam_isometry {A B : Finset Plane}
    (ha : 0 < Metric.diam (A : Set Plane))
    (hab : Metric.diam (A : Set Plane) = Metric.diam (B : Set Plane)) (h : Similar A B) :
    ∃ e : Plane ≃ᵢ Plane, e '' (A : Set Plane) = (B : Set Plane) := by
  obtain ⟨f,hf⟩ := h
  have hr := Dilation.diam_image f (A : Set Plane)
  rw [hf, ← hab] at hr
  have hratio : (Dilation.ratio f : ℝ) = 1 := by nlinarith
  have hi : Isometry f := isometry_iff_dist_eq.mpr (fun x y => by
    rw [Dilation.dist_eq f x y, hratio, one_mul])
  exact ⟨⟨f.toEquiv,hi⟩,hf⟩

end DistanceConfigurations

end

section

open scoped Classical

namespace PlanarCircleBound

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem two_circle_card_le (C : Finset Plane) {o p : Plane} (hop : o ≠ p) {r s : ℝ}
    (ho : ∀ x ∈ C, dist x o = r) (hp : ∀ x ∈ C, dist x p = s) :
    C.card ≤ 2 := by
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hdim hop hab
    (ho a ha) (ho b hb) (ho c hc) (hp a ha) (hp b hb) (hp c hc) with hca | hcb
  · exact hac hca.symm
  · exact hbc hcb.symm

/-- A circle carrying points whose nonzero mutual distances belong to a list
of size d contains at most 2d+1 of the points. -/
theorem circle_card_le (C : Finset Plane) (o : Plane) (r : ℝ) (D : Finset ℝ)
    (ho : ∀ x ∈ C, dist x o = r)
    (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → dist x y ∈ D) :
    C.card ≤ 2 * D.card + 1 := by
  by_cases hr : r = 0
  · have hsub : C ⊆ {o} := by
      intro x hx
      exact Finset.mem_singleton.mpr (dist_eq_zero.mp ((ho x hx).trans hr))
    have hcard : C.card ≤ 1 := by simpa using Finset.card_le_card hsub
    omega
  obtain hC | ⟨p, hp⟩ := C.eq_empty_or_nonempty
  · simp [hC]
  have hop : o ≠ p := by
    rintro rfl
    exact hr (by simpa using (ho o hp).symm)
  have hm (x : Plane) (hx : x ∈ C.erase p) : dist x p ∈ D := by
    obtain ⟨hxp, hxC⟩ := Finset.mem_erase.mp hx
    exact hD x hxC p hp hxp
  have hcard := Finset.card_le_mul_card_image_of_maps_to hm 2 (by
    intro s hs
    apply two_circle_card_le _ hop (r := r) (s := s)
    · intro x hx
      exact ho x (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1)
    · intro x hx
      exact (Finset.mem_filter.mp hx).2)
  have he := Finset.card_erase_add_one hp
  omega

theorem circle_subset_card_le (X C : Finset Plane) (hCX : C ⊆ X)
    (o : Plane) (r : ℝ) (ho : ∀ x ∈ C, dist x o = r) :
    C.card ≤ 2 * (X.offDiag.image (fun z => dist z.1 z.2)).card + 1 := by
  apply circle_card_le C o r _ ho
  intro x hx y hy hxy
  exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr ⟨hCX hx, hCX hy, hxy⟩, rfl⟩

end PlanarCircleBound

end

section

open Finset
open scoped BigOperators Classical InnerProductSpace

namespace DeletionMoment

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def total (X : Finset V) (x : V) : ℝ :=
  ∑ y ∈ X, dist x y ^ 2

def pairMass (X : Finset V) : ℝ := ∑ x ∈ X, total X x

def center (X : Finset V) : V := (X.card : ℝ)⁻¹ • ∑ y ∈ X, y

omit [InnerProductSpace ℝ V] in
private theorem erase_mass (X : Finset V) (x : V) (hx : x ∈ X) :
    pairMass (X.erase x) + 2 * total X x = pairMass X := by
  let T := X.erase x
  have hT : x ∉ T := Finset.notMem_erase x X
  have hU : insert x T = X := Finset.insert_erase hx
  change pairMass T + 2 * total X x = pairMass X
  rw [← hU]
  simp only [pairMass, total, Finset.sum_insert hT, dist_self, zero_pow (by decide : 2 ≠ 0),
    zero_add, Finset.sum_add_distrib]
  simp_rw [dist_comm _ x]
  ring

omit [InnerProductSpace ℝ V] in
private theorem mass_image (f : V ≃ᵢ V) (X : Finset V) :
    pairMass (X.image f) = pairMass X := by
  simp [pairMass, total, Finset.sum_image f.injective.injOn, f.dist_eq]

omit [InnerProductSpace ℝ V] in
/-- Congruent deletions have identical incident squared-distance totals. -/
theorem total_eq_of_congruent_erase {X : Finset V} {x z : V} (hx : x ∈ X) (hz : z ∈ X)
    (h : ∃ f : V ≃ᵢ V, f '' (↑(X.erase x) : Set V) = (↑(X.erase z) : Set V)) :
    total X x = total X z := by
  obtain ⟨f,hf⟩ := h
  have hm : (X.erase x).image f = X.erase z := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image] using hf
  have he := mass_image f (X.erase x)
  rw [hm] at he
  linarith [erase_mass X x hx, erase_mass X z hz]

private theorem total_expand (X : Finset V) (x : V) :
    total X x = X.card * ‖x‖ ^ 2 - 2 * ⟪x, ∑ y ∈ X, y⟫_ℝ + ∑ y ∈ X, ‖y‖ ^ 2 := by
  simp [total, dist_eq_norm, norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    inner_sum, Finset.mul_sum]

/-- Huygens' identity, written as a difference to remove the common variance. -/
theorem total_sub_total (X : Finset V) (hX : X.Nonempty) (x z : V) :
    total X x - total X z =
      (X.card : ℝ) * (dist x (center X) ^ 2 - dist z (center X) ^ 2) := by
  have hN : (X.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hX)
  simp only [total_expand, center, dist_eq_norm, norm_sub_sq_real, inner_smul_right]
  field_simp
  ring

theorem total_eq_iff_dist_center_eq (X : Finset V) (hX : X.Nonempty) (x z : V) :
    total X x = total X z ↔ dist x (center X) = dist z (center X) := by
  have hN : (X.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hX)
  rw [← sub_eq_zero, total_sub_total X hX, mul_eq_zero, or_iff_right hN, sub_eq_zero]
  exact sq_eq_sq₀ dist_nonneg dist_nonneg

theorem dist_center_eq_of_congruent_erase {X : Finset V} {x z : V} (hx : x ∈ X) (hz : z ∈ X)
    (h : ∃ f : V ≃ᵢ V, f '' (↑(X.erase x) : Set V) = (↑(X.erase z) : Set V)) :
    dist x (center X) = dist z (center X) :=
  (total_eq_iff_dist_center_eq X ⟨x,hx⟩ x z).mp (total_eq_of_congruent_erase hx hz h)

/-- For similar deletions of the same positive diameter the similarity must be an isometry. -/
theorem dist_center_eq_of_similar_erase {X : Finset V} {x z : V} (hx : x ∈ X) (hz : z ∈ X)
    (hpos : 0 < Metric.diam (↑(X.erase x) : Set V))
    (hd : Metric.diam (↑(X.erase x) : Set V) = Metric.diam (↑(X.erase z) : Set V))
    (h : ∃ f : V ≃ᵈ V, f '' (↑(X.erase x) : Set V) = (↑(X.erase z) : Set V)) :
    dist x (center X) = dist z (center X) := by
  obtain ⟨f,hf⟩ := h
  have he := Dilation.diam_image f (↑(X.erase x) : Set V)
  rw [hf, ← hd] at he
  have hr : (Dilation.ratio f : ℝ) = 1 := by
    exact (mul_right_cancel₀ hpos.ne' (he.symm.trans (one_mul _).symm))
  have hi : Isometry f := Isometry.of_dist_eq fun x y => by
    rw [Dilation.dist_eq, hr, one_mul]
  let g : V ≃ᵢ V := { f.toEquiv with isometry_toFun := hi }
  exact dist_center_eq_of_congruent_erase hx hz ⟨g,hf⟩

end

end DeletionMoment

end

section

open Finset
open scoped Classical BigOperators

namespace GridConfiguration

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def coordinates (p : ℕ × ℕ) : Plane := WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

def triangle (m : ℕ) : Finset (ℕ × ℕ) :=
  (((range m).product (range m)).filter fun p => p.2 ≤ p.1)

def squareSums (m : ℕ) : Finset ℕ := (triangle m).image fun p => p.1 ^ 2 + p.2 ^ 2

noncomputable def grid (m : ℕ) : Finset Plane :=
  ((range m).product (range m)).image coordinates

noncomputable def lengths (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image fun p => dist p.1 p.2

private theorem coordinates_injective : Function.Injective coordinates := by
  intro p q h
  apply Prod.ext
  · have hx := congrArg (fun a : Plane => a 0) h
    simpa [coordinates] using hx
  · have hy := congrArg (fun a : Plane => a 1) h
    simpa [coordinates] using hy

theorem grid_card (m : ℕ) : (grid m).card = m ^ 2 := by
  simp [grid, card_image_of_injective _ coordinates_injective, pow_two]

private def gap (a b : ℕ) : ℕ := if a ≤ b then b-a else a-b

private theorem gap_lt {a b m : ℕ} (ha : a < m) (hb : b < m) : gap a b < m := by
  unfold gap
  split <;> omega

private theorem coord_dist (a b : ℕ) : dist (a : ℝ) (b : ℝ) = gap a b := by
  unfold gap
  rw [Real.dist_eq]
  split
  next h =>
    rw [Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  next h =>
    have h' : b ≤ a := by omega
    rw [Nat.cast_sub h', abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))]

private theorem grid_dist (p q : ℕ × ℕ) :
    dist (coordinates p) (coordinates q) =
      Real.sqrt ((gap p.1 q.1 ^ 2 + gap p.2 q.2 ^ 2 : ℕ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change Real.sqrt (dist (p.1 : ℝ) (q.1 : ℝ) ^ 2 + dist (p.2 : ℝ) (q.2 : ℝ) ^ 2) = _
  simp only [coord_dist, Nat.cast_add, Nat.cast_pow]

private theorem sorted_mem {a b m : ℕ} (ha : a < m) (hb : b < m) :
    a ^ 2 + b ^ 2 ∈ squareSums m := by
  by_cases h : b ≤ a
  · exact mem_image.mpr ⟨(a,b), by simp [triangle,ha,hb,h],rfl⟩
  · have h' : a ≤ b := by omega
    exact mem_image.mpr ⟨(b,a), by simp [triangle,ha,hb,h'],add_comm _ _⟩

theorem lengths_card_le_of_subset {m : ℕ} {A : Finset Plane} (hA : A ⊆ grid m) :
    (lengths A).card ≤ (squareSums m).card := by
  let roots := (squareSums m).image (fun n : ℕ => Real.sqrt (n : ℝ))
  have hs : lengths A ⊆ roots := by
    intro r hr
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hr
    rcases Finset.mem_offDiag.mp hxy with ⟨hx,hy,_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hA hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hA hy)
    change p ∈ (range m).product (range m) at hp
    change q ∈ (range m).product (range m) at hq
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    have hp' : a < m ∧ b < m := ⟨mem_range.mp (mem_product.mp hp).1,
      mem_range.mp (mem_product.mp hp).2⟩
    have hq' : c < m ∧ d < m := ⟨mem_range.mp (mem_product.mp hq).1,
      mem_range.mp (mem_product.mp hq).2⟩
    exact mem_image.mpr ⟨_, sorted_mem (gap_lt hp'.1 hq'.1) (gap_lt hp'.2 hq'.2),
      (grid_dist (a,b) (c,d)).symm⟩
  exact (card_le_card hs).trans card_image_le

theorem exists_points_le_squareSums (m n : ℕ) (hn : n ≤ m ^ 2) :
    ∃ A : Finset Plane, A.card = n ∧ (lengths A).card ≤ (squareSums m).card := by
  obtain ⟨A,hA,hcard⟩ := Finset.exists_subset_card_eq (hn.trans_eq (grid_card m).symm)
  exact ⟨A,hcard,lengths_card_le_of_subset hA⟩

end GridConfiguration

end

section

namespace GridSavings
open Finset

def triangle (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range m) ×ˢ (range m)).filter fun p => p.2 ≤ p.1

def sqNorm (p : ℕ × ℕ) : ℕ := p.1^2 + p.2^2

theorem mem_triangle {m : ℕ} {p : ℕ × ℕ} :
    p ∈ triangle m ↔ p.1 < m ∧ p.2 ≤ p.1 := by
  simp only [triangle, mem_filter, mem_product, mem_range]
  omega

theorem triangle_card (m : ℕ) : (triangle m).card = m*(m+1)/2 := by
  have twice (n : ℕ) : 2*(triangle n).card = n*(n+1) := by
    induction n with
    | zero => simp [triangle]
    | succ n ih =>
      let row := (range (n+1)).image (fun y => (n,y))
      have decomp : triangle (n+1) = triangle n ∪ row := by
        ext ⟨x,y⟩
        simp only [mem_triangle, mem_union, row, mem_image, mem_range, Prod.mk.injEq]
        grind
      have disj : Disjoint (triangle n) row := by
        apply disjoint_left.mpr
        intro p hp hrow
        obtain ⟨y, _, rfl⟩ := mem_image.mp hrow
        exact (Nat.lt_irrefl n) (mem_triangle.mp hp).1
      have rowsize : row.card = n+1 := by
        rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_range]
      rw [decomp, card_union_of_disjoint disj, rowsize]
      nlinarith
  have h := twice m
  omega

private def box (k : ℕ) : Finset (ℕ × ℕ) := (range k) ×ˢ (range k)

private def low (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let a := 4*k+p.1
  let b := p.2+1
  (2*a+b, a-2*b)

private def high (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let a := 4*k+p.1
  let b := p.2+1
  (2*a-b, a+2*b)

private theorem bounds {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ box k) :
    p.1 < k ∧ p.2 < k := by simpa [box] using hp

private theorem low_mem {k m : ℕ} (hm : 12*k ≤ m) {p : ℕ × ℕ} (hp : p ∈ box k) :
    low k p ∈ triangle m := by
  obtain ⟨hx,hy⟩ := bounds hp
  apply mem_triangle.mpr
  dsimp only [low]
  omega

private theorem high_mem {k m : ℕ} (hm : 12*k ≤ m) {p : ℕ × ℕ} (hp : p ∈ box k) :
    high k p ∈ triangle m := by
  obtain ⟨hx,hy⟩ := bounds hp
  apply mem_triangle.mpr
  dsimp only [high]
  omega

private theorem low_inj (k : ℕ) : Set.InjOn (low k) (box k) := by
  intro p hp q hq he
  obtain ⟨hp₁,hp₂⟩ := bounds hp
  obtain ⟨hq₁,hq₂⟩ := bounds hq
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp only [low] at hx hy
  apply Prod.ext <;> omega

private theorem high_inj (k : ℕ) : Set.InjOn (high k) (box k) := by
  intro p hp q hq he
  obtain ⟨hp₁,hp₂⟩ := bounds hp
  obtain ⟨hq₁,hq₂⟩ := bounds hq
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp only [high] at hx hy
  apply Prod.ext <;> omega

private theorem separate {k : ℕ} {p q : ℕ × ℕ} (hp : p ∈ box k) (hq : q ∈ box k) :
    low k p ≠ high k q := by
  obtain ⟨hp₁,hp₂⟩ := bounds hp
  obtain ⟨hq₁,hq₂⟩ := bounds hq
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp only [low, high] at hx hy
  omega

private theorem matched {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ box k) :
    sqNorm (low k p) = sqNorm (high k p) := by
  obtain ⟨hx,hy⟩ := bounds hp
  have ha : 2*(p.2+1) ≤ 4*k+p.1 := by omega
  have hb : p.2+1 ≤ 2*(4*k+p.1) := by omega
  dsimp only [sqNorm, low, high]
  zify [ha,hb]
  ring

private def removed (k : ℕ) := (box k).image (low k)

private theorem removed_size (k : ℕ) : (removed k).card = k^2 := by
  rw [removed, card_image_of_injOn (low_inj k), box, card_product, card_range, sq]

private theorem removed_subset {k m : ℕ} (hm : 12*k ≤ m) : removed k ⊆ triangle m := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact low_mem hm hq

private theorem image_eq_after_deleting {k m : ℕ} (hm : 12*k ≤ m) :
    (triangle m).image sqNorm = ((triangle m) \ (removed k)).image sqNorm := by
  apply Subset.antisymm _ (image_subset_image sdiff_subset)
  intro v hv
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  by_cases h : q ∈ removed k
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    apply mem_image.mpr
    refine ⟨high k p, mem_sdiff.mpr ⟨high_mem hm hp, ?_⟩, (matched hp).symm⟩
    intro hhigh
    obtain ⟨r,hr,he⟩ := mem_image.mp hhigh
    exact separate hr hp he
  · exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hq,h⟩)

theorem image_card_bound (m : ℕ) :
    ((triangle m).image sqNorm).card + (m/12)^2 ≤ m*(m+1)/2 := by
  have hm : 12*(m/12) ≤ m := by omega
  rw [image_eq_after_deleting hm, ← triangle_card, ← removed_size]
  exact (Nat.add_le_add_right card_image_le _).trans_eq
    (card_sdiff_add_card_eq_card (removed_subset hm))

end GridSavings

end

section

namespace GridAsymptotic

theorem grid_capacity (n : ℕ) :
    n + 1 ≤ (Nat.sqrt n + 1)^2 :=
  Nat.lt_succ_sqrt' n

theorem distance_margin {n d : ℕ} (hn : 90000 ≤ n)
    (hd : 2 * d + 2 * ((Nat.sqrt n + 1) / 12)^2 ≤
      (Nat.sqrt n + 1) * ((Nat.sqrt n + 1) + 1)) :
    2 * d + 4 < n := by
  let s := Nat.sqrt n
  let k := (s + 1) / 12
  have hs : 300 ≤ s := Nat.le_sqrt'.mpr (by norm_num; exact hn)
  have hk : 25 ≤ k := by dsimp [k]; omega
  have hstep : s + 1 < 12 * (k + 1) := by dsimp [k]; omega
  have hk2 : 25 * k ≤ k * k := Nat.mul_le_mul_right k hk
  have hgap : 3 * s + 6 < 2 * k^2 := by nlinarith only [hk, hstep, hk2]
  have hs2 : s^2 ≤ n := Nat.sqrt_le' n
  change 2 * d + 2 * k^2 ≤ (s + 1) * ((s + 1) + 1) at hd
  nlinarith only [hs2, hgap, hd]

end GridAsymptotic

end

section

open Finset Filter
open scoped Classical

namespace DistanceConfigurations

noncomputable def rep (n : ℕ) : Finset Plane := (exists_optimal n).choose
theorem rep_optimal (n : ℕ) : Optimal (rep n) n := (exists_optimal n).choose_spec

noncomputable def minimum (n : ℕ) := (lengths (rep n)).card

theorem minimum_le {n : ℕ} {A : Finset Plane} (hA : A.card = n) :
    minimum n ≤ (lengths A).card := (rep_optimal n).2 A hA

theorem minimum_mono : Monotone minimum := by
  intro m n hmn
  obtain ⟨X,hX,hm⟩ := Finset.exists_subset_card_eq (s := rep n) (n := m)
    (by simpa only [(rep_optimal n).1] using hmn)
  exact (minimum_le hm).trans (Finset.card_le_card (lengths_mono hX))

theorem erase_optimal {n : ℕ} (X : Finset Plane) (hX : Optimal X (n+1))
    (hflat : minimum n = (lengths X).card) (x : Plane) (hx : x ∈ X) :
    Optimal (X.erase x) n := by
  refine ⟨by rw [Finset.card_erase_of_mem hx,hX.1]; omega, ?_⟩
  intro T hT
  exact (Finset.card_le_card (lengths_mono (Finset.erase_subset x X))).trans
    (hflat ▸ minimum_le hT)

noncomputable def radius (X : Finset Plane) (x : Plane) := dist x (DeletionMoment.center X)

theorem deletion_labels (X : Finset Plane) (hX : 1 < X.card) :
    ∃ R : Finset Plane, R ⊆ X ∧ R.card = X.card - 2 ∧
    R.card ≤ (2 * (lengths X).card + 1) * (R.image (radius X)).card ∧
    ∀ x ∈ R, ∀ z ∈ R, Similar (X.erase x) (X.erase z) → radius X x = radius X z := by
  obtain ⟨u,hu,v,hv,huv,hmax⟩ := diam_endpoints X hX
  let R := (X.erase u).erase v
  have hRX : R ⊆ X := (Finset.erase_subset v _).trans (Finset.erase_subset u X)
  have hc : R.card = X.card - 2 := by
    rw [show R = (X.erase u).erase v from rfl, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm,hv⟩),
      Finset.card_erase_of_mem hu]
    omega
  refine ⟨R,hRX,hc,?_,?_⟩
  · apply Finset.card_le_mul_card_image_of_maps_to (f := radius X)
      (fun x hx => Finset.mem_image_of_mem _ hx)
    intro r _
    exact PlanarCircleBound.circle_subset_card_le X _
      ((Finset.filter_subset _ R).trans hRX) (DeletionMoment.center X) r
      (fun y hy => (Finset.mem_filter.mp hy).2)
  · intro x hx z hz hsim
    have hd (w : Plane) (hw : w ∈ R) :
        Metric.diam (↑(X.erase w) : Set Plane) = Metric.diam (X : Set Plane) := by
      obtain ⟨hwv,ht⟩ := Finset.mem_erase.mp hw
      exact diam_erase hu hv hmax (Finset.mem_erase.mp ht).1.symm hwv.symm
    have hpos : 0 < Metric.diam (↑(X.erase x) : Set Plane) := by rw [hd x hx,←hmax]; exact dist_pos.mpr huv
    have he (w : Plane) :
        @Finset.erase Plane (fun a b => Classical.propDecidable (a = b)) X w = X.erase w := by
      ext t
      simp only [Finset.mem_erase]
    apply DeletionMoment.dist_center_eq_of_similar_erase (hRX hx) (hRX hz)
    · simpa only [he] using hpos
    · simpa only [he] using (hd x hx).trans (hd z hz).symm
    · simpa only [Similar,he] using hsim

theorem nonsimilar_at_plateau (n : ℕ) (hflat : minimum n = minimum (n+1))
    (hsize : 2 * minimum (n+1) + 4 < n) :
    ∃ A B : Finset Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B := by
  let X := rep (n+1)
  have hX : Optimal X (n+1) := rep_optimal _
  have hcount : (lengths X).card = minimum (n+1) := rfl
  obtain ⟨R,hRX,hR,hb,hs⟩ := deletion_labels X (by rw [hX.1]; omega)
  have ht : 1 < (R.image (radius X)).card := by
    by_contra! he
    have hsmall := (Nat.mul_le_mul_left (2 * (lengths X).card + 1) he)
    rw [Nat.mul_one] at hsmall
    have hc := hX.1
    omega
  obtain ⟨a,ha,b,hb',hab⟩ := Finset.one_lt_card.mp ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb'
  refine ⟨X.erase x,X.erase z,erase_optimal X hX hflat x (hRX hx),
    erase_optimal X hX hflat z (hRX hz),?_⟩
  exact fun h => hab (hs x hx z hz h)

end DistanceConfigurations

end

section

open Filter
open scoped Classical

namespace DistanceConfigurations

theorem minimum_margin {n : ℕ} (hn : 90000 ≤ n) : 2 * minimum (n+1) + 4 < n := by
  let m := Nat.sqrt n + 1
  obtain ⟨A,hA,hcount⟩ := GridConfiguration.exists_points_le_squareSums m (n+1)
    (GridAsymptotic.grid_capacity n)
  have hm : minimum (n+1) ≤ (GridConfiguration.squareSums m).card :=
    (minimum_le hA).trans hcount
  have hb := GridSavings.image_card_bound m
  change (GridConfiguration.squareSums m).card + (m / 12)^2 ≤ m * (m+1)/2 at hb
  apply GridAsymptotic.distance_margin hn
  change 2 * minimum (n+1) + 2 * (m/12)^2 ≤ m * (m+1)
  omega

theorem explicit_plateau {n : ℕ} (hn : 90000 ≤ n) (hflat : minimum n = minimum (n+1)) :
    ∃ A B : Finset Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B :=
  nonsimilar_at_plateau n hflat (minimum_margin hn)

theorem exists_plateau_in_block {N : ℕ} (hN : 90000 ≤ N) :
    ∃ n : ℕ, N ≤ n ∧ n < 2*N ∧ minimum n = minimum (n+1) := by
  have hm := minimum_margin (n := 2*N) (by omega)
  have hmono := minimum_mono (show 2*N ≤ 2*N+1 by omega)
  by_contra! hh
  have hs (j : ℕ) (hj : j ≤ N) : j ≤ minimum (N+j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have hne := hh (N+j) (by omega) (by omega)
      have hle := minimum_mono (show N+j ≤ (N+j)+1 by omega)
      have hprev := ih (by omega)
      change j + 1 ≤ minimum ((N+j)+1)
      omega
  have hc := hs N (by omega)
  rw [← two_mul] at hc
  omega

theorem nonsimilar_in_block {N : ℕ} (hN : 90000 ≤ N) :
    ∃ n : ℕ, N ≤ n ∧ n < 2*N ∧
      ∃ A B : Finset Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B := by
  obtain ⟨n,hlo,hhi,hflat⟩ := exists_plateau_in_block hN
  exact ⟨n,hlo,hhi,explicit_plateau (hN.trans hlo) hflat⟩

theorem frequently_nonsimilar :
    ∃ᶠ n : ℕ in atTop, ∃ A B : Finset Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B := by
  apply Filter.frequently_atTop.2
  intro N
  obtain ⟨n,hlo,_,hgood⟩ := nonsimilar_in_block (N := max N 90000) (le_max_right _ _)
  exact ⟨n,(le_max_left _ _).trans hlo,hgood⟩

end DistanceConfigurations

end

section

open scoped Classical

namespace DistanceConfigurations

theorem optimal_and_lengths_of_avoided_distance {n : ℕ} {Y S : Finset Plane} {δ : ℝ}
    (hY : (lengths Y).card = minimum n + 1) (hδ : δ ∈ lengths Y)
    (hSY : S ⊆ Y) (hS : S.card = n) (havoid : δ ∉ lengths S) :
    Optimal S n ∧ lengths S = (lengths Y).erase δ := by
  have hsub : lengths S ⊆ (lengths Y).erase δ := by
    intro t ht
    exact Finset.mem_erase.mpr ⟨fun h => havoid (h ▸ ht), lengths_mono hSY ht⟩
  have hcard : ((lengths Y).erase δ).card = minimum n := by
    rw [Finset.card_erase_of_mem hδ, hY, Nat.add_sub_cancel]
  have heq := Finset.eq_of_subset_of_card_le hsub (hcard ▸ minimum_le hS)
  refine ⟨⟨hS, ?_⟩, heq⟩
  intro T hT
  rw [heq, hcard]
  exact minimum_le hT

theorem diam_le_of_lengths_subset {A B : Finset Plane} (h : lengths A ⊆ lengths B) :
    Metric.diam (A : Set Plane) ≤ Metric.diam (B : Set Plane) := by
  apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
  intro x hx y hy
  by_cases hxy : x = y
  · simpa [hxy] using (Metric.diam_nonneg : 0 ≤ Metric.diam (B : Set Plane))
  have hmem : dist x y ∈ lengths A := Finset.mem_image.mpr
    ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
  obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.mem_image.mp (h hmem)
  obtain ⟨hu, hv, _⟩ := Finset.mem_offDiag.mp huv
  exact heq ▸ Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hu hv

theorem diam_eq_of_lengths_eq {A B : Finset Plane} (h : lengths A = lengths B) :
    Metric.diam (A : Set Plane) = Metric.diam (B : Set Plane) :=
  le_antisymm (diam_le_of_lengths_subset h.le) (diam_le_of_lengths_subset h.ge)

end DistanceConfigurations

end

section

open Finset
open scoped Classical

namespace DistanceConfigurations

theorem invariant_of_similar {A B : Finset Plane} (hA : 1 < A.card)
    (hd : Metric.diam (A : Set Plane) = Metric.diam (B : Set Plane))
    (hs : Similar A B) : DeletionMoment.pairMass A = DeletionMoment.pairMass B := by
  obtain ⟨x,_,y,_,hxy,hm⟩ := diam_endpoints A hA
  obtain ⟨f,hf⟩ := equal_diam_isometry (hm ▸ dist_pos.mpr hxy) hd hs
  have hAB : A.image f = B := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image] using hf
  rw [← hAB]
  simp [DeletionMoment.pairMass, DeletionMoment.total, Finset.sum_image f.injective.injOn,
    f.dist_eq]

end DistanceConfigurations

end

section

open scoped InnerProductSpace

namespace JumpDirections

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem exists_nonorthogonal_pair (v : Fin 3 → Plane) (hv : ∀ i, v i ≠ 0) :
    ∃ i j : Fin 3, i ≠ j ∧ ⟪v i, v j⟫_ℝ ≠ 0 := by
  by_contra! h
  have hOrtho : LinearMap.BilinForm.iIsOrtho (innerₗ Plane) v := by
    intro i j hij
    exact h i j hij
  have hSelf (i : Fin 3) : (innerₗ Plane) (v i) (v i) ≠ 0 := by
    exact (real_inner_self_pos.mpr (hv i)).ne'
  have hi := (LinearMap.BilinForm.linearIndependent_of_iIsOrtho hOrtho hSelf).fintype_card_le_finrank
  simp [Plane] at hi

theorem one_of_three (u v w : Plane) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    ⟪u,v⟫_ℝ ≠ 0 ∨ ⟪u,w⟫_ℝ ≠ 0 ∨ ⟪v,w⟫_ℝ ≠ 0 := by
  let f : Fin 3 → Plane := ![u,v,w]
  have hf (i) : f i ≠ 0 := by fin_cases i <;> simp_all [f]
  obtain ⟨i,j,hij,h⟩ := exists_nonorthogonal_pair f hf
  by_contra! hn
  obtain ⟨huv,huw,hvw⟩ := hn
  have hvu := (real_inner_comm u v).trans huv
  have hwu := (real_inner_comm u w).trans huw
  have hwv := (real_inner_comm v w).trans hvw
  fin_cases i <;> fin_cases j <;> simp_all [f]

end JumpDirections

end

section

open Finset
open scoped BigOperators Classical InnerProductSpace

namespace JumpEnergy
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Add the chosen endpoint from each of the two pairs to the common base. -/
def config (B : Finset V) (p q : V) : Finset V := insert p (insert q B)

omit [InnerProductSpace ℝ V] in
private theorem insert_mass (B : Finset V) (p : V) (hp : p ∉ B) :
    DeletionMoment.pairMass (insert p B) =
      DeletionMoment.pairMass B + 2 * DeletionMoment.total B p := by
  simp only [DeletionMoment.pairMass, DeletionMoment.total, Finset.sum_insert hp,
    dist_self, zero_pow (by decide : 2 ≠ 0), zero_add, Finset.sum_add_distrib]
  simp_rw [dist_comm _ p]
  ring

omit [InnerProductSpace ℝ V] in
private theorem config_mass (B : Finset V) (p q : V) (hp : p ∉ B) (hq : q ∉ B) (hpq : p ≠ q) :
    DeletionMoment.pairMass (config B p q) =
      DeletionMoment.pairMass B + 2 * DeletionMoment.total B p +
        2 * DeletionMoment.total B q + 2 * dist p q ^ 2 := by
  have h : p ∉ insert q B := by simp [hpq, hp]
  rw [config, insert_mass _ _ h, insert_mass _ _ hq]
  simp only [DeletionMoment.total, Finset.sum_insert hq]
  ring

/-- Mixed difference of the squared-distance sum over ordered pairs of points.
The displacements are directed from the false endpoints to the true ones. -/
theorem mixed_difference (B : Finset V) (a b : Bool → V)
    (ha : ∀ i, a i ∉ B) (hb : ∀ j, b j ∉ B) (hab : ∀ i j, a i ≠ b j) :
    DeletionMoment.pairMass (config B (a true) (b true)) -
      DeletionMoment.pairMass (config B (a true) (b false)) -
      DeletionMoment.pairMass (config B (a false) (b true)) +
      DeletionMoment.pairMass (config B (a false) (b false)) =
        -4 * ⟪a true - a false, b true - b false⟫_ℝ := by
  simp only [config_mass B _ _ (ha _) (hb _) (hab _ _), dist_eq_norm, norm_sub_sq_real,
    inner_sub_left, inner_sub_right]
  ring

/-- At least one of the other three configurations differs in mass from the original choice. -/
theorem exists_mass_ne (B : Finset V) (a b : Bool → V)
    (ha : ∀ i, a i ∉ B) (hb : ∀ j, b j ∉ B) (hab : ∀ i j, a i ≠ b j)
    (h : ⟪a true - a false, b true - b false⟫_ℝ ≠ 0) :
    ∃ i j : Bool, DeletionMoment.pairMass (config B (a i) (b j)) ≠
      DeletionMoment.pairMass (config B (a false) (b false)) := by
  by_contra! hall
  have he := mixed_difference B a b ha hb hab
  rw [hall true true, hall true false, hall false true] at he
  apply h
  linarith

end
end JumpEnergy

end

section

open scoped Classical InnerProductSpace

namespace DistanceConfigurations

theorem two_switches {n : ℕ} (B Y : Finset Plane) (a b : Bool → Plane) (δ : ℝ)
    (hc : B.card + 2 = n) (hY : (lengths Y).card = minimum n + 1) (hδ : δ ∈ lengths Y)
    (ha : ∀ i, a i ∉ B) (hb : ∀ j, b j ∉ B) (hab : ∀ i j, a i ≠ b j)
    (hsub : ∀ i j, JumpEnergy.config B (a i) (b j) ⊆ Y)
    (havoid : ∀ i j, δ ∉ lengths (JumpEnergy.config B (a i) (b j)))
    (hdirs : ⟪a true - a false, b true - b false⟫_ℝ ≠ 0) :
    ∃ A C : Finset Plane, Optimal A n ∧ Optimal C n ∧ ¬ Similar A C := by
  let S := fun i j => JumpEnergy.config B (a i) (b j)
  have S_card (i j) : (S i j).card = n := by
    have h : a i ∉ insert (b j) B := by simp [hab i j,ha i]
    have he : S i j = insert (a i) (insert (b j) B) := by
      ext x
      simp only [S,JumpEnergy.config,Finset.mem_insert]
    rw [he,Finset.card_insert_of_notMem h,Finset.card_insert_of_notMem (hb j)]
    exact hc
  have full (i j) : Optimal (S i j) n ∧ lengths (S i j) = (lengths Y).erase δ :=
    optimal_and_lengths_of_avoided_distance hY hδ (hsub i j) (S_card i j) (havoid i j)
  obtain ⟨i,j,hne⟩ := JumpEnergy.exists_mass_ne B a b ha hb hab hdirs
  refine ⟨S i j,S false false,(full i j).1,(full false false).1,?_⟩
  intro hsim
  exact hne (invariant_of_similar (by rw [S_card]; omega)
    (diam_eq_of_lengths_eq ((full i j).2.trans (full false false).2.symm)) hsim)

end DistanceConfigurations

end

section

open scoped Classical InnerProductSpace

namespace DistanceConfigurations

noncomputable def tripleChoice (B : Finset Plane) (x y z : Plane) : Finset Plane :=
  insert x (insert y (insert z B))

theorem three_switches {n : ℕ} (B Y : Finset Plane) (a b c : Bool → Plane) (δ : ℝ)
    (hcard : B.card + 3 = n) (hY : (lengths Y).card = minimum n + 1) (hδ : δ ∈ lengths Y)
    (ha : ∀ i, a i ∉ B) (hb : ∀ j, b j ∉ B) (hc : ∀ k, c k ∉ B)
    (hpairA : a true ≠ a false) (hpairB : b true ≠ b false) (hpairC : c true ≠ c false)
    (hab : ∀ i j, a i ≠ b j) (hac : ∀ i k, a i ≠ c k) (hbc : ∀ j k, b j ≠ c k)
    (hsub : ∀ i j k, tripleChoice B (a i) (b j) (c k) ⊆ Y)
    (havoid : ∀ i j k, δ ∉ lengths (tripleChoice B (a i) (b j) (c k))) :
    ∃ A C : Finset Plane, Optimal A n ∧ Optimal C n ∧ ¬ Similar A C := by
  have size (z : Plane) (hz : z ∉ B) : (insert z B).card + 2 = n := by
    rw [Finset.card_insert_of_notMem hz]
    omega
  have outside {x z : Plane} (hxz : x ≠ z) (hx : x ∉ B) : x ∉ insert z B := by
    simp [hxz, hx]
  have freezeC (i j : Bool) : JumpEnergy.config (insert (c false) B) (a i) (b j) =
      tripleChoice B (a i) (b j) (c false) := by
    ext x
    simp [JumpEnergy.config, tripleChoice]
  have freezeB (i k : Bool) : JumpEnergy.config (insert (b false) B) (a i) (c k) =
      tripleChoice B (a i) (b false) (c k) := by
    ext x
    simp only [JumpEnergy.config, tripleChoice, Finset.mem_insert]
    tauto
  have freezeA (j k : Bool) : JumpEnergy.config (insert (a false) B) (b j) (c k) =
      tripleChoice B (a false) (b j) (c k) := by
    ext x
    simp only [JumpEnergy.config, tripleChoice, Finset.mem_insert]
    tauto
  rcases JumpDirections.one_of_three (a true - a false) (b true - b false) (c true - c false)
    (sub_ne_zero.mpr hpairA) (sub_ne_zero.mpr hpairB) (sub_ne_zero.mpr hpairC) with h | h | h
  · exact two_switches (insert (c false) B) Y a b δ (size _ (hc false)) hY hδ
      (fun i => outside (hac i false) (ha i)) (fun j => outside (hbc j false) (hb j)) hab
      (fun i j => (freezeC i j) ▸ hsub i j false) (fun i j => (freezeC i j) ▸ havoid i j false) h
  · apply two_switches (insert (b false) B) Y a c δ (size _ (hb false)) hY hδ
      (fun i => outside (hab i false) (ha i)) (fun k => outside (hbc false k).symm (hc k)) hac
      _ _ h
    · intro i k
      exact (freezeB i k) ▸ hsub i false k
    · intro i k
      exact (freezeB i k) ▸ havoid i false k
  · apply two_switches (insert (a false) B) Y b c δ (size _ (ha false)) hY hδ
      (fun j => outside (hab false j).symm (hb j)) (fun k => outside (hac false k).symm (hc k))
      hbc _ _ h
    · intro j k
      exact (freezeA j k) ▸ hsub false j k
    · intro j k
      exact (freezeA j k) ▸ havoid false j k

end DistanceConfigurations

end

section

open Finset
open scoped Classical

namespace DistanceConfigurations

/-- The unordered edge joining the two alternatives of a switch. -/
def oppositeEndpoints (a : Bool → Plane) (x y : Plane) : Prop :=
  (x = a false ∧ y = a true) ∨ (x = a true ∧ y = a false)

private theorem not_opposite_of_one_choice {S : Finset Plane} {a : Bool → Plane} (i : Bool)
    (hne : a true ≠ a false) (h : ∀ t, a t ∈ S → a t = a i)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) : ¬ oppositeEndpoints a x y := by
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact hne ((h true hy).trans (h false hx).symm)
  · exact hne ((h true hx).trans (h false hy).symm)

private theorem tripleChoice_subset {B U : Finset Plane} (hB : B ⊆ U)
    {x y z : Plane} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    tripleChoice B x y z ⊆ U := by
  simpa only [tripleChoice, Finset.insert_subset_iff] using And.intro hx ⟨hy,hz,hB⟩

/-- If all edges of length δ in a candidate set U occur within the three
disjoint switches, every transversal deletes δ.  One may take U to consist
only of B and the six endpoints, or take U = Y. -/
theorem matching_certificate {n : ℕ} (B U Y : Finset Plane) (a b c : Bool → Plane) (δ : ℝ)
    (hcard : B.card + 3 = n) (hY : (lengths Y).card = minimum n + 1) (hδ : δ ∈ lengths Y)
    (hBU : B ⊆ U) (hUY : U ⊆ Y)
    (haU : ∀ i, a i ∈ U) (hbU : ∀ j, b j ∈ U) (hcU : ∀ k, c k ∈ U)
    (ha : ∀ i, a i ∉ B) (hb : ∀ j, b j ∉ B) (hc : ∀ k, c k ∉ B)
    (hpairA : a true ≠ a false) (hpairB : b true ≠ b false) (hpairC : c true ≠ c false)
    (hab : ∀ i j, a i ≠ b j) (hac : ∀ i k, a i ≠ c k) (hbc : ∀ j k, b j ≠ c k)
    (hedge : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → dist x y = δ →
      oppositeEndpoints a x y ∨ oppositeEndpoints b x y ∨ oppositeEndpoints c x y) :
    ∃ A C : Finset Plane, Optimal A n ∧ Optimal C n ∧ ¬ Similar A C := by
  have hsub (i j k : Bool) : tripleChoice B (a i) (b j) (c k) ⊆ U :=
    tripleChoice_subset hBU (haU i) (hbU j) (hcU k)
  apply three_switches B Y a b c δ hcard hY hδ ha hb hc hpairA hpairB hpairC hab hac hbc
    (fun i j k => (hsub i j k).trans hUY)
  intro i j k hbad
  obtain ⟨⟨x,y⟩,hxy,hδxy⟩ := Finset.mem_image.mp hbad
  rcases Finset.mem_offDiag.mp hxy with ⟨hx,hy,hne⟩
  rcases hedge x (hsub i j k hx) y (hsub i j k hy) hne hδxy with hp | hp | hp
  · apply not_opposite_of_one_choice i hpairA _ hx hy hp
    intro t ht
    simpa [tripleChoice, ha t, hab t j, hac t k] using ht
  · apply not_opposite_of_one_choice j hpairB _ hx hy hp
    intro t ht
    simpa [tripleChoice, hb t, (hab i t).symm, hbc t k] using ht
  · apply not_opposite_of_one_choice k hpairC _ hx hy hp
    intro t ht
    simpa [tripleChoice, hc t, (hac i t).symm, (hbc j t).symm] using ht

end DistanceConfigurations

end

section

open scoped Classical

namespace DistanceConfigurations

private theorem lengths_subset_of_isometry {A B : Finset Plane} (e : Plane ≃ᵢ Plane)
    (he : e '' (A : Set Plane) = (B : Set Plane)) : lengths A ⊆ lengths B := by
  intro r hr
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
  have maps (z : Plane) (hz : z ∈ A) : e z ∈ B := by
    change e z ∈ (B : Set Plane)
    rw [←he]
    exact Set.mem_image_of_mem e hz
  exact Finset.mem_image.mpr
    ⟨(e x, e y), Finset.mem_offDiag.mpr ⟨maps x hx, maps y hy, e.injective.ne hne⟩, e.dist_eq x y⟩

theorem lengths_eq_of_isometry {A B : Finset Plane} (e : Plane ≃ᵢ Plane)
    (he : e '' (A : Set Plane) = (B : Set Plane)) : lengths A = lengths B := by
  apply Finset.Subset.antisymm (lengths_subset_of_isometry e he)
  apply lengths_subset_of_isometry e.symm
  rw [←he, Set.image_image]
  simp

private theorem diam_eq_of_retaining_length {S Y : Finset Plane} (hSY : S ⊆ Y)
    (hD : Metric.diam (Y : Set Plane) ∈ lengths S) :
    Metric.diam (S : Set Plane) = Metric.diam (Y : Set Plane) := by
  apply le_antisymm (diam_le_of_lengths_subset (lengths_mono hSY))
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := Finset.mem_image.mp hD
  obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hxy
  exact hmax ▸ Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hy

/-- Omitting two different nonmaximal lengths gives two nonsimilar optima. -/
theorem nonsimilar_optima_of_distinct_removals {n : ℕ} {Y A B : Finset Plane} {δ η : ℝ}
    (hY : (lengths Y).card = minimum n + 1) (hYcard : 1 < Y.card)
    (hδ : δ ∈ lengths Y) (hη : η ∈ lengths Y) (hne : δ ≠ η)
    (hδlt : δ < Metric.diam (Y : Set Plane)) (hηlt : η < Metric.diam (Y : Set Plane))
    (hAY : A ⊆ Y) (hBY : B ⊆ Y) (hA : A.card = n) (hB : B.card = n)
    (hmissA : δ ∉ lengths A) (hmissB : η ∉ lengths B) :
    Optimal A n ∧ Optimal B n ∧ ¬ Similar A B := by
  obtain ⟨optA,hLA⟩ := optimal_and_lengths_of_avoided_distance hY hδ hAY hA hmissA
  obtain ⟨optB,hLB⟩ := optimal_and_lengths_of_avoided_distance hY hη hBY hB hmissB
  refine ⟨optA,optB,?_⟩
  intro hsim
  obtain ⟨x,hx,y,hy,hxy,hD⟩ := diam_endpoints Y hYcard
  have hpos : 0 < Metric.diam (Y : Set Plane) := hD ▸ dist_pos.mpr hxy
  have hmem : Metric.diam (Y : Set Plane) ∈ lengths Y := Finset.mem_image.mpr
    ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩, hD⟩
  have dA := diam_eq_of_retaining_length hAY
    (hLA ▸ Finset.mem_erase.mpr ⟨hδlt.ne', hmem⟩)
  have dB := diam_eq_of_retaining_length hBY
    (hLB ▸ Finset.mem_erase.mpr ⟨hηlt.ne', hmem⟩)
  obtain ⟨e,he⟩ := equal_diam_isometry (dA ▸ hpos) (dA.trans dB.symm) hsim
  apply hmissB
  rw [←lengths_eq_of_isometry e he, hLA]
  exact Finset.mem_erase.mpr ⟨hne.symm, hη⟩

end DistanceConfigurations

end

section

open Filter
open scoped Classical

namespace DistanceConfigurations

theorem jump_vertex_cover {n : ℕ} {Y U : Finset Plane} {δ : ℝ}
    (hjump : minimum n < minimum (n+1)) (hY : (lengths Y).card = minimum n + 1)
    (hδ : δ ∈ lengths Y) (hcover : δ ∉ lengths (Y \ U)) : Y.card ≤ n + U.card := by
  have hsub : lengths (Y \ U) ⊆ (lengths Y).erase δ := by
    intro t ht
    exact Finset.mem_erase.mpr ⟨fun h => hcover (h ▸ ht),lengths_mono Finset.sdiff_subset ht⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hδ,hY] at hcard
  have hsize : (Y \ U).card ≤ n := by
    by_contra! ht
    have hm : minimum (n+1) ≤ minimum (Y \ U).card := minimum_mono ht
    have hu := minimum_le (A := Y \ U) rfl
    omega
  have hu : Y ⊆ (Y \ U) ∪ U := by intro x hx; by_cases h : x ∈ U <;> simp [hx,h]
  exact (Finset.card_le_card hu).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hsize U.card))

theorem eventually_iff_at_jumps :
    (∀ᶠ n : ℕ in atTop, ∃ A B : Finset Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B) ↔
    (∀ᶠ n : ℕ in atTop, minimum n < minimum (n+1) →
      ∃ A B : Finset Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B) := by
  constructor
  · intro ht
    exact ht.mono fun _ h _ => h
  · intro ht
    filter_upwards [ht,eventually_ge_atTop 90000] with n h hn
    rcases (minimum_mono (Nat.le_succ n)).eq_or_lt with he | hj
    · exact explicit_plateau hn he
    · exact h hj

end DistanceConfigurations

end

theorem erdos91_frequently : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let Plane := EuclideanSpace ℝ (Fin 2);
let distances (S : Finset Plane) := (S.offDiag.image (fun p => dist p.1 p.2)).card;
let optimal (A : Finset Plane) (n : ℕ) := A.card = n ∧
  ∀ T : Finset Plane, T.card = n → distances A ≤ distances T;
∃ᶠ n : ℕ in atTop, ∃ A B : Finset Plane, optimal A n ∧ optimal B n ∧
  ¬ ∃ f : Plane ≃ᵈ Plane, f '' (A : Set Plane) = (B : Set Plane)
) := by
  exact DistanceConfigurations.frequently_nonsimilar

open Filter DistanceConfigurations in
theorem erdos91_frozen_iff_jumps : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let Plane := EuclideanSpace ℝ (Fin 2);
let distances (S : Finset Plane) := (S.offDiag.image (fun p => dist p.1 p.2)).card;
let optimal (A : Finset Plane) (n : ℕ) := A.card = n ∧
  ∀ T : Finset Plane, T.card = n → distances A ≤ distances T;
∀ᶠ n : ℕ in atTop, ∃ A B : Finset Plane, optimal A n ∧ optimal B n ∧
  ¬ ∃ f : Plane ≃ᵈ Plane, f '' (A : Set Plane) = (B : Set Plane)
) ↔
    (∀ᶠ n : ℕ in atTop, minimum n < minimum (n+1) →
      ∃ A B : Finset DistanceConfigurations.Plane, Optimal A n ∧ Optimal B n ∧ ¬ Similar A B) :=
  eventually_iff_at_jumps

#print axioms DistanceConfigurations.deletion_labels
#print axioms DistanceConfigurations.explicit_plateau
#print axioms DistanceConfigurations.nonsimilar_in_block
#print axioms DistanceConfigurations.matching_certificate
#print axioms DistanceConfigurations.jump_vertex_cover
#print axioms DistanceConfigurations.nonsimilar_optima_of_distinct_removals
#print axioms erdos91_frozen_iff_jumps
#print axioms erdos91_frequently
