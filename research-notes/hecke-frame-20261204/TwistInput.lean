import ArithmeticReduction
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds

open Finset
open scoped BigOperators

namespace TwistInput

variable {ι : Type*}

noncomputable def twist {q : ℕ} (S : Finset ι) (tag : ι → ℕ) (w : ι → ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ := ∑ t ∈ S, χ (tag t : ZMod q) * (w t : ℂ)

/-- Fourier inversion of a finite real measure at any reduced residue class. -/
theorem orthogonality {q : ℕ} [NeZero q] (S : Finset ι) (tag : ι → ℕ) (w : ι → ℝ)
    (a : Fin q) (ha : a.val.Coprime q) :
    ∑ χ : DirichletCharacter ℂ q, χ (a.val : ZMod q)⁻¹ * twist S tag w χ =
      (q.totient:ℂ) * ((∑ t ∈ S.filter (fun t => tag t % q = a.val), w t : ℝ):ℂ) := by
  classical
  have hu := (ZMod.isUnit_iff_coprime a.val q).mpr ha
  have residue (t : ι) : (a.val:ZMod q) = (tag t:ZMod q) ↔ tag t % q = a.val := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.isLt]
    exact eq_comm
  unfold twist
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, residue]
  simp only [Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  split_ifs <;> simp

/-- If every character twist is bounded by ε, every reduced class is bounded
by the same ε. The number of characters cancels exactly against Euler's totient. -/
theorem class_bound {q : ℕ} [NeZero q] (S : Finset ι) (tag : ι → ℕ) (w : ι → ℝ)
    (a : Fin q) (ha : a.val.Coprime q) (ε : ℝ)
    (ht : ∀ χ : DirichletCharacter ℂ q, ‖twist S tag w χ‖ ≤ ε) :
    |∑ t ∈ S.filter (fun t => tag t % q = a.val), w t| ≤ ε := by
  classical
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  apply le_of_mul_le_mul_left (a := (q.totient:ℝ)) _ hp
  calc
    _ = ‖(q.totient:ℂ) * ((∑ t ∈ S.filter (fun t => tag t % q = a.val), w t : ℝ):ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (a.val:ZMod q)⁻¹ * twist S tag w χ‖ :=
      congrArg norm (orthogonality S tag w a ha).symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ (a.val:ZMod q)⁻¹ * twist S tag w χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, ε := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (ht χ)
    _ = _ := by simp [hc]

open FrozenHecke

noncomputable def primeWeight (k p : ℕ) : ℝ :=
  Real.log (p:ℝ) * (Polynomial.Chebyshev.U ℝ k).eval (x p)

def TwistedThrough (n limit : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ limit →
    ∀ χ : DirichletCharacter ℂ 30,
      ‖twist (primes n) id (primeWeight k) χ‖ ≤ errorBudget n

/-- Fixed-modulus character bounds on the central interval yield the remaining
positive-moment hypothesis of the exact frozen target. -/
theorem sector_moments_through {n limit : ℕ} (hn : 100 ≤ n) (ht : TwistedThrough n limit)
    (a : Fin 30) (hne : (MomentRepair.sector (primes n) label a).Nonempty)
    (k : ℕ) (hk : 0 < k) (hk' : k ≤ limit) :
    |∑ p ∈ MomentRepair.sector (primes n) label a,
      Real.log (p:ℝ) * (Polynomial.Chebyshev.U ℝ k).eval (x p)| ≤ errorBudget n := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hP, ha⟩ := mem_filter.mp hp
  obtain ⟨hi, hpr⟩ := mem_filter.mp hP
  have hlo := (mem_Icc.mp hi).1
  have hpc : p.Coprime 30 := hpr.coprime_iff_not_dvd.mpr
    (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 30) hd; omega)
  have hval : p % 30 = a.val := congrArg Fin.val ha
  have hc : a.val.Coprime 30 := by
    rw [← hval, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec 30 p, Nat.gcd_comm]
    exact hpc
  have hs : MomentRepair.sector (primes n) label a =
      (primes n).filter (fun p => id p % 30 = a.val) := by
    ext p
    simp [MomentRepair.sector, label, Fin.ext_iff]
  rw [hs]
  exact class_bound (primes n) id (primeWeight k) a hc (errorBudget n) (ht k hk hk')

/-- Discrete Abel summation on a closed natural-number window. Only the
unweighted global prefixes from the left endpoint through one past the right are used. -/
theorem weighted_window_of_prefix (g : ℕ → ℂ) (f : ℕ → ℝ) {l r : ℕ}
    (hlr : l ≤ r) (hf0 : 0 ≤ f l) (hmono : MonotoneOn f (Set.Icc l r)) (B : ℝ)
    (hb : ∀ t ∈ Icc l (r+1), ‖∑ p ∈ range t, g p‖ ≤ B) :
    ‖∑ p ∈ Icc l r, f p • g p‖ ≤ 2*f r*B := by
  let G (t : ℕ) := ∑ p ∈ range t, g p
  have fm : f l ≤ f r := hmono ⟨le_rfl,hlr⟩ ⟨hlr,le_rfl⟩ hlr
  have hf (i : ℕ) (hi : i ∈ Ico l r) : 0 ≤ f (i+1) - f i := by
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
    exact sub_nonneg.mpr (hmono ⟨h1,h2.le⟩ ⟨by omega,by omega⟩ (by omega))
  have hrange : Icc l r = Ico l (r+1) := by ext p; simp
  rw [hrange, Finset.sum_Ico_by_parts f g (show l < r+1 by omega)]
  simp only [Nat.add_sub_cancel]
  change ‖f r • G (r+1) - f l • G l - ∑ i ∈ Ico l r, (f (i+1)-f i) • G (i+1)‖ ≤ _
  have hb' (i : ℕ) (hi : i ∈ Ico l r) : ‖G (i+1)‖ ≤ B := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact hb _ (mem_Icc.mpr ⟨by omega, by omega⟩)
  have ht : ‖∑ i ∈ Ico l r, (f (i+1)-f i) • G (i+1)‖ ≤ (f r-f l)*B := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_Ico_sub f hlr, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf i hi)]
    exact mul_le_mul_of_nonneg_left (hb' _ hi) (hf _ hi)
  have hleft : ‖f l • G l‖ ≤ f l*B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hf0]
    exact mul_le_mul_of_nonneg_left (hb _ (mem_Icc.mpr ⟨le_rfl,by omega⟩)) hf0
  have hright : ‖f r • G (r+1)‖ ≤ f r*B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0.trans fm)]
    exact mul_le_mul_of_nonneg_left (hb _ (mem_Icc.mpr ⟨by omega,le_rfl⟩)) (hf0.trans fm)
  calc
    _ ≤ ‖f r • G (r+1) - f l • G l‖ + ‖∑ i ∈ Ico l r, (f (i+1)-f i) • G (i+1)‖ := norm_sub_le _ _
    _ ≤ (‖f r • G (r+1)‖ + ‖f l • G l‖) + (f r-f l)*B := add_le_add (norm_sub_le _ _) ht
    _ ≤ _ := by nlinarith only [hleft,hright]

/-- The unweighted sum over primes below a cutoff in Thorner's Proposition 6.2. -/
noncomputable def coeff (χ : DirichletCharacter ℂ 30) (k p : ℕ) : ℂ :=
  if p.Prime then χ (p:ZMod 30) * (((Polynomial.Chebyshev.U ℝ k).eval (x p):ℝ):ℂ) else 0

def PrefixThrough (n limit : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ limit → ∀ χ : DirichletCharacter ℂ 30,
    ∀ t ∈ Icc ((n+2)/3) (2*n/3+1), ‖∑ p ∈ range t, coeff χ k p‖ ≤
      errorBudget n / (2*Real.log n)

theorem twisted_through_of_prefix {n limit : ℕ} (hn : 100 ≤ n) (H : PrefixThrough n limit) :
    TwistedThrough n limit := by
  intro k hk hk' χ
  let l := (n+2)/3
  let r := 2*n/3
  let B := errorBudget n / (2*Real.log n)
  have hlr : l ≤ r := by dsimp [l,r]; omega
  have hl : 1 ≤ l := by dsimp [l]; omega
  have hr : r ≤ n := by dsimp [r]; omega
  have hpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hB : 0 ≤ B := by unfold B errorBudget; positivity
  have hw := weighted_window_of_prefix (coeff χ k) (fun t => Real.log (t:ℝ))
    hlr (Real.log_nonneg (by exact_mod_cast hl)) (by
      intro t ht s hs hts
      exact Real.log_le_log (by exact_mod_cast (show 0<t by have := ht.1; omega))
        (by exact_mod_cast hts)) B (H k hk hk' χ)
  have identical : twist (primes n) id (primeWeight k) χ =
      ∑ p ∈ Icc l r, Real.log (p:ℝ) • coeff χ k p := by
    unfold twist primes
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : p.Prime
    · simp [h, coeff, primeWeight, Complex.real_smul, mul_left_comm]
    · simp [h, coeff]
  rw [identical]
  calc
    _ ≤ 2*Real.log r * B := hw
    _ ≤ 2*Real.log n * B := by
      have hlog := Real.log_le_log (show 0 < (r:ℝ) by exact_mod_cast (by omega : 0 < r))
        (show (r:ℝ) ≤ (n:ℝ) by exact_mod_cast hr)
      exact mul_le_mul_of_nonneg_right (by linarith) hB
    _ = _ := by unfold B; field_simp

abbrev PrefixAt (n : ℕ) := PrefixThrough n (2 * order n)
abbrev TwistedAt (n : ℕ) := TwistedThrough n (2 * order n)

theorem twisted_of_prefix {n : ℕ} (hn : 100 ≤ n) (H : PrefixAt n) : TwistedAt n :=
  twisted_through_of_prefix hn H

theorem sector_moments_of_twisted {n : ℕ} (hn : 100 ≤ n) (ht : TwistedAt n)
    (a : Fin 30) (hne : (MomentRepair.sector (primes n) label a).Nonempty)
    (k : ℕ) (hk : 0 < k) (hk' : k ≤ 2*order n) :
    |∑ p ∈ MomentRepair.sector (primes n) label a,
      Real.log (p:ℝ) * (Polynomial.Chebyshev.U ℝ k).eval (x p)| ≤ errorBudget n :=
  sector_moments_through hn ht a hne k hk hk'

end TwistInput
