import Mathlib
import Conjectures.Goldbach.CubicFixedLinearDefect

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
