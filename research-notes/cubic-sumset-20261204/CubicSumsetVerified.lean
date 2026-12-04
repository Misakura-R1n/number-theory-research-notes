import Mathlib
import Conjectures.Goldbach.CubicFixedLinearDefect
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace CubicFourier

abbrev Quad (T : Type*) := (T × T) × (T × T)

def fourSum {T : Type*} (L : T → ℤ) (q : Quad T) : ℤ :=
  (L q.1.1 + L q.1.2) + (L q.2.1 + L q.2.2)

private noncomputable def character (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ))

private lemma character_add (k l : ℤ) (t : ℝ) :
    character (k + l) t = character k t * character l t := by
  unfold character
  rw [← Complex.exp_add, Int.cast_add]
  congr 1
  ring

private lemma character_conj (k : ℤ) (t : ℝ) :
    conj (character k t) = character (-k) t := by
  unfold character
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

private lemma character_integral (k : ℤ) :
    (∫ t in (0:ℝ)..1, character k t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [character]
  · have hc : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero) (by exact_mod_cast hk)
    simp only [character, ite_eq_right hk]
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [mul_comm (2 * (Real.pi : ℂ) * Complex.I) _, Complex.exp_int_mul_two_pi_mul_I]
    simp

private lemma product_sum {U V : Type*} [Fintype U] [Fintype V]
    (f : U → ℤ) (g : V → ℤ) (t : ℝ) :
    (∑ u, character (f u) t) * (∑ v, character (g v) t) =
      ∑ q : U × V, character (f q.1 + g q.2) t := by
  rw [Fintype.sum_prod_type]
  simp only [character_add, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma fourth {T : Type*} [Fintype T] (L : T → ℤ) (t : ℝ) :
    (∑ i, character (L i) t) ^ 4 = ∑ q : Quad T, character (fourSum L q) t := by
  let P : T × T → ℤ := fun q => L q.1 + L q.2
  have h : (∑ i, character (L i) t) ^ 2 = ∑ q, character (P q) t := by
    simpa [pow_two, P] using product_sum L L t
  calc
    _ = (∑ i, character (L i) t) ^ 2 * (∑ i, character (L i) t) ^ 2 := by ring
    _ = _ := by rw [h]; exact product_sum P P t

private lemma eighth {T : Type*} [Fintype T] (L : T → ℤ) (t : ℝ) :
    ((‖∑ i, character (L i) t‖ ^ 8 : ℝ) : ℂ) =
      ∑ q : Quad T × Quad T, character (fourSum L q.1 - fourSum L q.2) t := by
  let z := ∑ i, character (L i) t
  change ((‖z‖ ^ 8 : ℝ) : ℂ) = _
  calc
    _ = ((‖z‖ : ℂ) ^ 2) ^ 4 := by push_cast; ring
    _ = (z * conj z) ^ 4 := by rw [Complex.mul_conj']
    _ = z ^ 4 * conj (z ^ 4) := by rw [mul_pow, map_pow]
    _ = _ := by
      change (∑ i, character (L i) t) ^ 4 * conj ((∑ i, character (L i) t) ^ 4) = _
      rw [fourth, map_sum]
      simp only [character_conj]
      simpa only [sub_eq_add_neg] using product_sum (fourSum L) (fun q => -fourSum L q) t

theorem eighthMoment_eq_energy {T : Type*} [Fintype T] (L : T → ℤ) :
    (∫ t in (0:ℝ)..1, ‖∑ i, Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (L i : ℂ) * (t : ℂ))‖ ^ 8) =
      ((Finset.univ.filter fun q : Quad T × Quad T =>
        fourSum L q.1 = fourSum L q.2).card : ℝ) := by
  classical
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  change (∫ t in (0:ℝ)..1, ((‖∑ i, character (L i) t‖ ^ 8 : ℝ) : ℂ)) = _
  simp_rw [eighth]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [character_integral, sub_eq_zero]
    simp [Finset.sum_boole]
  · intro q _
    apply Continuous.intervalIntegrable
    unfold character
    fun_prop

end CubicFourier



open Finset

namespace MixedCount

variable {D : Type*} [Fintype D]
abbrev Q (D : Type*) := D × D

def diff (w : D → ℤ) (q : Q D) := w q.1 - w q.2

def overlap (w l : D → ℤ) : ℕ :=
  (univ.filter fun e : Q D × Q D =>
    w e.1.1 + w e.1.2 = w e.2.1 + w e.2.2 ∧ l e.1.1 = l e.2.1).card

def single (w : D → ℤ) : ℕ :=
  (univ.filter fun q : Q D => w q.1 = w q.2).card

def fiber (w l : D → ℤ) (d : ℤ) : ℕ :=
  (univ.filter fun q : Q D => l q.1 = l q.2 ∧ diff w q = d).card

private def regroup : Q D × Q D ≃ Q D × Q D where
  toFun e := ((e.2.2,e.1.2),(e.1.1,e.2.1))
  invFun e := ((e.2.1,e.1.2),(e.2.2,e.1.1))
  left_inv := by rintro ⟨⟨a,b⟩,c,d⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,c,d⟩; rfl

private theorem split (w l : D → ℤ) :
    overlap w l = ∑ q : Q D, fiber w l (diff w q) := by
  classical
  simp only [overlap, fiber, card_filter, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv regroup
  rintro ⟨⟨a,b⟩,c,d⟩
  dsimp [regroup, diff]
  congr 1
  apply propext
  omega

theorem overlap_bound (w l : D → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ d : ℤ, d ≠ 0 → (fiber w l d : ℝ) ≤ B) :
    (overlap w l : ℝ) ≤ (single w : ℝ)^2 + (Fintype.card D : ℝ)^2 * B := by
  classical
  let Z := univ.filter fun q : Q D => w q.1 = w q.2
  let U := univ.filter fun q : Q D => w q.1 ≠ w q.2
  have hcard : (U.card : ℝ) ≤ (Fintype.card D : ℝ)^2 := by
    have h := Finset.card_le_card (Finset.filter_subset (fun q : Q D => w q.1 ≠ w q.2) univ)
    simpa [U, Fintype.card_prod, pow_two] using (Nat.cast_le (α := ℝ)).mpr h
  have h0 : fiber w l 0 ≤ single w := by
    apply Finset.card_le_card
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact sub_eq_zero.mp hx.2
  have hz (q) (hq : q ∈ Z) : (fiber w l (diff w q) : ℝ) ≤ single w := by
    have he := (Finset.mem_filter.mp hq).2
    rw [show diff w q = 0 by simp [diff, he]]
    exact_mod_cast h0
  have hu (q) (hq : q ∈ U) : (fiber w l (diff w q) : ℝ) ≤ B :=
    hf _ (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2)
  rw [split, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not univ (fun q : Q D => w q.1 = w q.2)]
  change (∑ q ∈ Z, _) + (∑ q ∈ U, _) ≤ _
  calc
    _ ≤ (∑ _q ∈ Z, (single w : ℝ)) + ∑ _q ∈ U, B :=
      add_le_add (sum_le_sum hz) (sum_le_sum hu)
    _ = (single w : ℝ)^2 + U.card * B := by simp [Z, single, nsmul_eq_mul, pow_two]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hB)

end MixedCount



namespace PairFiber
open Finset

abbrev Quad (A : Finset ℕ) := (↥A × ↥A) × (↥A × ↥A)

def lin {A : Finset ℕ} (u : ↥A × ↥A) : ℤ := (u.1.val : ℤ) + u.2.val

def wt (P : Polynomial ℤ) {A : Finset ℕ} (u : ↥A × ↥A) : ℤ :=
  P.eval (u.1.val : ℤ) + P.eval (u.2.val : ℤ)

def fiber (P : Polynomial ℤ) (A : Finset ℕ) (d : ℤ) : Finset (Quad A) :=
  univ.filter fun q => lin q.1 = lin q.2 ∧ wt P q.1 - wt P q.2 = d

private theorem eval_cubic (P : Polynomial ℤ) (hP : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 3 * x^3 + P.coeff 2 * x^2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  ring

theorem difference_eq (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (x y z w : ℤ) (hs : x + y = z + w) :
    P.eval x + P.eval y - (P.eval z + P.eval w) =
      (3 * P.coeff 3 * (x+y) + 2 * P.coeff 2) * (x-z) * (x-w) := by
  rw [show y = z+w-x by omega]
  simp only [eval_cubic P hP]
  ring

private def signed (n : ℕ) : Finset ℤ :=
  (n.divisors.image (fun k : ℕ => (k : ℤ))) ∪ (n.divisors.image (fun k : ℕ => -(k : ℤ)))

private theorem mem_signed {k d : ℤ} (hk : k ∣ d) (hd : d ≠ 0) : k ∈ signed d.natAbs := by
  obtain ⟨l, hl⟩ := hk
  have hdiv : k.natAbs ∣ d.natAbs := ⟨l.natAbs, by rw [hl, Int.natAbs_mul]⟩
  have hh := Nat.mem_divisors.mpr ⟨hdiv, Int.natAbs_ne_zero.mpr hd⟩
  by_cases h : 0 ≤ k
  · exact mem_union_left _ (mem_image.mpr ⟨_, hh, by rw [Int.natCast_natAbs, abs_of_nonneg h]⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_, hh, by rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge h), neg_neg]⟩)

private theorem card_signed (n : ℕ) : (signed n).card ≤ 2 * n.divisors.card :=
  (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)

private def firstFactor (P : Polynomial ℤ) {A : Finset ℕ} (q : Quad A) : ℤ :=
  3 * P.coeff 3 * lin q.1 + 2 * P.coeff 2

private def leftDiff {A : Finset ℕ} (q : Quad A) : ℤ := (q.1.1.val : ℤ) - q.2.1.val

private def rightDiff {A : Finset ℕ} (q : Quad A) : ℤ := (q.1.1.val : ℤ) - q.2.2.val

private theorem product_eq (P : Polynomial ℤ) (hP : P.natDegree = 3)
    {A : Finset ℕ} {d : ℤ} {q : Quad A} (hq : q ∈ fiber P A d) :
    firstFactor P q * leftDiff q * rightDiff q = d := by
  obtain ⟨hs, hw⟩ := (mem_filter.mp hq).2
  exact (difference_eq P hP _ _ _ _ hs).symm.trans hw

theorem card_le_divisors (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℕ) (d : ℤ) (hd : d ≠ 0) :
    (fiber P A d).card ≤ (2 * d.natAbs.divisors.card)^2 := by
  let f (q : Quad A) := (leftDiff q, rightDiff q)
  let V := signed d.natAbs
  have maps : Set.MapsTo f (fiber P A d) (↑(V ×ˢ V : Finset (ℤ × ℤ))) := by
    intro q hq
    have h := product_eq P hP hq
    apply mem_product.mpr
    constructor
    · exact mem_signed ⟨firstFactor P q * rightDiff q, by rw [←h]; ring⟩ hd
    · exact mem_signed ⟨firstFactor P q * leftDiff q, by rw [←h]; ring⟩ hd
  have inj : Set.InjOn f (fiber P A d) := by
    intro q hq r hr he
    have hl : leftDiff q = leftDiff r := congrArg Prod.fst he
    have hw : rightDiff q = rightDiff r := congrArg Prod.snd he
    have hqprod := product_eq P hP hq
    have hrprod := product_eq P hP hr
    rw [mul_assoc, hl, hw] at hqprod
    rw [mul_assoc] at hrprod
    have hn : leftDiff r * rightDiff r ≠ 0 := by rintro h; simp [h, hd.symm] at hrprod
    have hc := mul_right_cancel₀ hn (hqprod.trans hrprod.symm)
    have hc3 : 3 * P.coeff 3 ≠ 0 := mul_ne_zero (by decide) (CubicDefect.leading_ne_zero P hP)
    have hs : lin q.1 = lin r.1 := mul_left_cancel₀ hc3 (add_right_cancel hc)
    have hqs := (mem_filter.mp hq).2.1
    have hrs := (mem_filter.mp hr).2.1
    dsimp only [lin, leftDiff, rightDiff] at hs hqs hrs hl hw
    apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext <;> omega
  calc
    _ ≤ (V ×ˢ V).card := card_le_card_of_injOn f maps inj
    _ = V.card^2 := by rw [card_product, sq]
    _ ≤ _ := Nat.pow_le_pow_left (card_signed _) _

private theorem sub_bound {M x z : ℕ} (hx : x ≤ M) (hz : z ≤ M) :
    ((x : ℤ) - z).natAbs ≤ M := by
  have h : |(x : ℤ) - z| ≤ M := abs_le.mpr ⟨by omega, by omega⟩
  rw [←Int.natCast_natAbs] at h
  exact_mod_cast h

private theorem value_bound (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (M : ℕ) (hM : 2 ≤ M) (A : Finset ℕ) (hA : A ⊆ Icc 1 M)
    (d : ℤ) (h : (fiber P A d).Nonempty) :
    d.natAbs ≤ (6 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M^3 := by
  obtain ⟨q, hq⟩ := h
  have bound (x : ↥A) : x.val ≤ M := (mem_Icc.mp (hA x.property)).2
  have hs : (lin q.1).natAbs ≤ 2*M := by
    dsimp only [lin]
    rw [←Nat.cast_add, Int.natAbs_natCast]
    have hx := bound q.1.1
    have hy := bound q.1.2
    omega
  have hf : (firstFactor P q).natAbs ≤ (6 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs)*M := by
    unfold firstFactor
    calc
      _ ≤ _ := Int.natAbs_add_le _ _
      _ = 3 * (P.coeff 3).natAbs * (lin q.1).natAbs + 2 * (P.coeff 2).natAbs := by
        simp only [Int.natAbs_mul]; rfl
      _ ≤ 3 * (P.coeff 3).natAbs * (2*M) + 2 * (P.coeff 2).natAbs*M :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.le_mul_of_pos_right _ (by omega))
      _ = _ := by ring
  rw [←product_eq P hP hq, Int.natAbs_mul, Int.natAbs_mul]
  calc
    _ ≤ ((6 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs)*M) * M * M :=
      Nat.mul_le_mul (Nat.mul_le_mul hf (sub_bound (bound q.1.1) (bound q.2.1)))
        (sub_bound (bound q.1.1) (bound q.2.2))
    _ = _ := by ring

theorem uniform (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      ∀ d : ℤ, d ≠ 0 → ((fiber P A d).card : ℝ) ≤ C * (M : ℝ)^ε := by
  obtain ⟨C, hC, hdiv⟩ := CubicDivisor.uniform
    (6 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA d hd
  by_cases h : (fiber P A d).Nonempty
  · exact (show ((fiber P A d).card : ℝ) ≤ (2 * (d.natAbs.divisors.card : ℝ))^2 by
      exact_mod_cast card_le_divisors P hP A d hd).trans
        (hdiv M hM d (value_bound P hP M hM A hA d h))
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    positivity

end PairFiber



namespace PairCollision

open Finset

def weight (P : Polynomial ℤ) {A : Finset ℕ} (x : (↥A) × (↥A)) : ℤ :=
  P.eval (x.1.val : ℤ) + P.eval (x.2.val : ℤ)

theorem bound (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Icc 1 M →
      (MixedCount.single (weight P (A := A)) : ℝ) ≤ C * (M : ℝ)^ε * (A.card : ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b P (by omega) ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA
  apply le_trans ?_ (h M hM A hA)
  let e := finTwoArrowEquiv (↥A)
  suffices hc : MixedCount.single (weight P (A := A)) =
      (univ.filter fun q : (Fin 2 → ↥A) × (Fin 2 → ↥A) =>
        (∑ i, P.eval ((q.1 i).val : ℤ)) = ∑ i, P.eval ((q.2 i).val : ℤ)).card by
    exact_mod_cast hc.le
  classical
  simp only [MixedCount.single, card_filter]
  symm
  apply Fintype.sum_equiv (e.prodCongr e)
  intro ⟨x,y⟩
  simp only [Fin.sum_univ_two]
  rfl

end PairCollision



open scoped BigOperators Pointwise
open Finset

namespace CubicSumsetEnergy

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]

def collisions (X : Finset α) (f : α → β) : Finset (α × α) :=
  (X ×ˢ X).filter fun z => f z.1 = f z.2

private theorem collisions_card (X : Finset α) (f : α → β) (T : Finset β)
    (hT : ∀ x ∈ X, f x ∈ T) :
    (collisions X f).card = ∑ t ∈ T, ((X.filter fun x => f x = t).card)^2 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : α × α => f z.1) (t := T)
    (s := collisions X f) (by
      intro z hz
      exact hT z.1 (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)]
  apply Finset.sum_congr rfl
  intro t ht
  have heq : ((collisions X f).filter fun z => f z.1 = t) =
      (X.filter fun x => f x = t) ×ˢ (X.filter fun x => f x = t) := by
    ext z
    simp only [collisions, Finset.mem_filter, Finset.mem_product]
    aesop
  rw [heq, Finset.card_product, pow_two]

/-- Recording a second label can reduce the number of collisions by at most
the number of distinct allowed labels. -/
theorem collisions_le_labels_mul (X : Finset α) (f : α → β) (g : α → γ)
    (S : Finset γ) (hS : ∀ x ∈ X, g x ∈ S) :
    (collisions X f).card ≤ S.card * (collisions X (fun x => (f x, g x))).card := by
  let T := X.image f
  have hT (x : α) (hx : x ∈ X) : f x ∈ T := Finset.mem_image_of_mem _ hx
  rw [collisions_card X f T hT,
      collisions_card X (fun x => (f x, g x)) (T ×ˢ S)
        (fun x hx => Finset.mem_product.mpr ⟨hT x hx, hS x hx⟩),
      Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  let F := X.filter fun x => f x = t
  have hF : F.card = ∑ s ∈ S, (F.filter fun x => g x = s).card :=
    Finset.card_eq_sum_card_fiberwise (f := g) (fun x hx => hS x (Finset.mem_filter.mp hx).1)
  change F.card^2 ≤ _
  rw [hF]
  refine (sq_sum_le_card_mul_sum_sq (s := S) (f := fun s => (F.filter fun x => g x = s).card)).trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  have heq : (F.filter fun x => g x = s) =
      X.filter fun x => (f x, g x) = (t, s) := by
    ext x
    simp [F, and_assoc]
  rw [heq]

abbrev Pair (A : Finset ℕ) := (↥A) × (↥A)
abbrev Quad (A : Finset ℕ) := Pair A × Pair A

def total {A : Finset ℕ} (P : ℕ → ℤ) (x : Quad A) : ℤ :=
  (P x.1.1 + P x.1.2) + (P x.2.1 + P x.2.2)

def firstSum {A : Finset ℕ} (x : Quad A) : ℕ := (x.1.1 : ℕ) + (x.1.2 : ℕ)

def energy (A : Finset ℕ) (P : ℕ → ℤ) : ℕ :=
  ((Finset.univ : Finset (Quad A × Quad A)).filter fun z =>
    total P z.1 = total P z.2).card

def jointEnergy (A : Finset ℕ) (P : ℕ → ℤ) : ℕ :=
  ((Finset.univ : Finset (Quad A × Quad A)).filter fun z =>
    total P z.1 = total P z.2 ∧ firstSum z.1 = firstSum z.2).card

theorem energy_le_sumset_mul_jointEnergy (A : Finset ℕ) (P : ℕ → ℤ) :
    energy A P ≤ (A + A).card * jointEnergy A P := by
  have h := collisions_le_labels_mul (Finset.univ : Finset (Quad A)) (total P) firstSum
    (A + A) (fun x _ => Finset.add_mem_add x.1.1.property x.1.2.property)
  simpa [energy, jointEnergy, collisions, Prod.ext_iff] using h

end CubicSumsetEnergy



open Finset MeasureTheory
open scoped Pointwise

namespace CubicSumset

private theorem joint_eq (P : Polynomial ℤ) (A : Finset ℕ) :
    CubicSumsetEnergy.jointEnergy A (fun n => P.eval (n : ℤ)) =
    MixedCount.overlap (PairFiber.wt P (A := A)) PairFiber.lin := by
  unfold CubicSumsetEnergy.jointEnergy MixedCount.overlap
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro q _
  apply and_congr_right
  intro _
  simp only [CubicSumsetEnergy.firstSum, PairFiber.lin, ← Nat.cast_add (R := ℤ), Nat.cast_inj]

theorem energy_bound (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Icc 1 M →
      (CubicSumsetEnergy.energy A (fun n => P.eval (n : ℤ)) : ℝ) ≤
        C * (M : ℝ)^ε * ((A+A).card : ℝ) * (A.card : ℝ)^4 := by
  obtain ⟨C₀,hC₀,h₀⟩ := PairCollision.bound P hP (ε/2) (half_pos hε)
  obtain ⟨C₁,hC₁,h₁⟩ := PairFiber.uniform P hP ε hε
  refine ⟨C₀^2 + C₁, by positivity, ?_⟩
  intro M hM A hA
  let Z : ℝ := (A.card : ℝ)
  have hMpos : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hb := MixedCount.overlap_bound (D := (↥A) × (↥A)) (PairFiber.wt P) PairFiber.lin
    (C₁ * (M:ℝ)^ε) (by positivity) (h₁ M hM A hA)
  have hs : (MixedCount.single (PairFiber.wt P (A := A)) : ℝ)^2 ≤
      (C₀ * (M:ℝ)^(ε/2) * Z^2)^2 :=
    pow_le_pow_left₀ (by positivity) (h₀ M hM A hA) 2
  have hpow : ((M:ℝ)^(ε/2))^2 = (M:ℝ)^ε := by
    rw [pow_two, ← Real.rpow_add hMpos]; congr 1; ring
  have hmain : (CubicSumsetEnergy.jointEnergy A (fun n => P.eval (n:ℤ)) : ℝ) ≤
      (C₀^2 + C₁) * (M:ℝ)^ε * Z^4 := by
    rw [joint_eq]
    apply hb.trans
    apply le_trans (add_le_add hs le_rfl)
    simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
    rw [mul_pow, mul_pow, hpow]
    dsimp only [Z]
    exact le_of_eq (by ring)
  calc
    _ ≤ ((A+A).card : ℝ) * CubicSumsetEnergy.jointEnergy A (fun n => P.eval (n:ℤ)) := by
      exact_mod_cast CubicSumsetEnergy.energy_le_sumset_mul_jointEnergy A (fun n => P.eval (n:ℤ))
    _ ≤ ((A+A).card : ℝ) * ((C₀^2 + C₁) * (M:ℝ)^ε * Z^4) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

noncomputable def moment (P : Polynomial ℤ) (A : Finset ℕ) : ℝ :=
  ∫ t in (0:ℝ)..1, ‖∑ n ∈ A, Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))‖^8

theorem moment_eq (P : Polynomial ℤ) (A : Finset ℕ) :
    moment P A = CubicSumsetEnergy.energy A (fun n => P.eval (n:ℤ)) := by
  classical
  let f (t : ℝ) (n : ℕ) := Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))
  have he (t : ℝ) : (∑ i : ↥A, f t i.val) = ∑ n ∈ A, f t n :=
    Finset.sum_coe_sort A (f t)
  change (∫ t in (0:ℝ)..1, ‖∑ n ∈ A, f t n‖^8) = _
  simp_rw [← he]
  exact CubicFourier.eighthMoment_eq_energy (T := ↥A) (fun n => P.eval (n.val : ℤ))

theorem moment_bound (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Icc 1 M →
      moment P A ≤ C * (M : ℝ)^ε * ((A+A).card : ℝ) * (A.card : ℝ)^4 := by
  simpa only [moment_eq] using energy_bound P hP ε hε

theorem frozen_bound_for_small_sumset (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Icc 1 M →
      ((A+A).card : ℝ) ≤ K * ((M:ℝ)^(7/8:ℝ) + A.card) →
      moment P A ≤ C * (M:ℝ)^ε * ((M:ℝ)^(7/8:ℝ) * (A.card:ℝ)^4 + (A.card:ℝ)^5) := by
  obtain ⟨C,hC,h⟩ := moment_bound P hP ε hε
  refine ⟨C*K, mul_pos hC hK, ?_⟩
  intro M hM A hA hS
  apply (h M hM A hA).trans
  calc
    _ ≤ C * (M:ℝ)^ε * (K * ((M:ℝ)^(7/8:ℝ) + A.card)) * (A.card:ℝ)^4 := by
      gcongr
    _ = _ := by ring

end CubicSumset

open scoped Pointwise
namespace CubicSumset

theorem restricted_frozen (K : ℝ) (hK : 0 < K) : (by
  classical
  exact ∀ P : Polynomial ℤ, P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
    (((A + A).card : ℝ) ≤ K * ((M:ℝ)^(7/8:ℝ) + A.card)) →
      let Z : ℝ := A.card
      let K := fun t : ℝ => ∑ n ∈ A, Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))
      intervalIntegral (fun t : ℝ => ‖K t‖^8) 0 1 MeasureTheory.volume ≤
        C * (M : ℝ)^ε * ((M : ℝ)^(7/8 : ℝ) * Z^4 + Z^5)) := by
  intro P hP ε hε
  exact frozen_bound_for_small_sumset P hP ε K hε hK

end CubicSumset
