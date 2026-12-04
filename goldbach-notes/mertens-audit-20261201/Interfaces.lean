import Mathlib
import Conjectures.Goldbach.MertensSmallRangeCert
import Conjectures.Cuts.Task405ad22f3ddbf08b772029c0

/- Local feasibility check for the parent Mertens estimate. All missing estimates
   are explicit hypotheses. The sum uses p < x, including at integral values. -/

namespace MertensCoverageAudit

noncomputable section

abbrev M : ℝ := Real.eulerMascheroniConstant +
  ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))

abbrev S (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

abbrev center (x : ℝ) : ℝ := Real.log (Real.log x) + M
abbrev lo (x : ℝ) : Prop := center x - 2.964e-6 / Real.log x ≤ S x
abbrev upperMiddle (x : ℝ) : Prop := S x ≤ center x + 2 / (Real.sqrt x * Real.log x)
abbrev upperTail (x : ℝ) : Prop := S x ≤ center x + 6.836e-6 / Real.log x
abbrev upperSmall (x : ℝ) : Prop :=
  S x ≤ center x + (if Real.log x > 8.9 then (1.614e-3 : ℝ) else 1)

theorem lo_of_grid
    (a b : ℕ) (ha : 2 ≤ a)
    (grid : ∀ n : ℕ, a < n → n ≤ b →
      Real.log (Real.log (n : ℝ)) + M - 2.964e-6 / Real.log (n : ℝ) ≤
        ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    {x : ℝ} (hax : (a : ℝ) < x) (hxb : x ≤ (b : ℝ)) : lo x := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have h1 : 1 < x := by linarith
  have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hlx := Real.log_pos h1
  have hl := Real.log_le_log (by linarith : 0 < x) hceil
  have hll := Real.log_le_log hlx hl
  have hc := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (2.964e-6 : ℝ)) hlx hl
  have hg := grid ⌈x⌉₊ (Nat.lt_ceil.mpr hax) (Nat.ceil_le.mpr hxb)
  unfold lo center S
  linarith only [hll, hc, hg]

private theorem exp10_lt_million : Real.exp (10 : ℝ) < 10^6 := by
  calc
    Real.exp (10 : ℝ) = Real.exp 1 ^ (10 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (3 : ℝ) ^ (10 : ℕ) := by
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    _ < _ := by norm_num

/- The exact result as written in the parent catalogue. -/
abbrev Parent : Prop :=
  let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)); let E_lo : ℝ → ℝ := fun x => (2.964e-6 : ℝ) / Real.log x; let E_hi : ℝ → ℝ := fun x => if x > (10 : ℝ) ^ 12 then (6.836e-6 : ℝ) / Real.log x else if Real.log x > 10 then 2 / (Real.sqrt x * Real.log x) else if Real.log x > 8.9 then (1.614e-3 : ℝ) else (1 : ℝ); (0.261497 ≤ M0 ∧ M0 ≤ 0.261498) ∧ ∀ x : ℝ, 2 ≤ x → Real.log (Real.log x) + M0 - E_lo x ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + M0 + E_hi x

theorem assemble
    (hsmall : (0.261497 ≤ M ∧ M ≤ 0.261498) ∧
      ∀ x : ℝ, 2 ≤ x → x ≤ Real.exp 10 → lo x ∧ upperSmall x)
    (hMillion : ∀ x : ℝ, Real.exp 10 < x → x ≤ 10^6 → lo x ∧ upperMiddle x)
    (hBillion : ∀ x : ℝ, 10^6 < x → x ≤ 10^9 → lo x ∧ upperMiddle x)
    (hGridLow : ∀ n : ℕ, 10^8 < n → n ≤ 10^10 →
      Real.log (Real.log (n : ℝ)) + M - 2.964e-6 / Real.log (n : ℝ) ≤
        ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (hTenBillionUpper : ∀ x : ℝ, 10^8 < x → x ≤ 10^12 → x ≤ 10^10 → upperMiddle x)
    (hHighLo : ∀ x : ℝ, 10^12 < x → x ≤ 10^15 → 10^14 ≤ x → lo x)
    (hHighHi : ∀ x : ℝ, 10^12 < x → x ≤ 10^15 → 10^14 ≤ x → upperTail x)
    (hAbove : ∀ x : ℝ, 10^15 < x → lo x ∧ upperTail x)
    (remainingLow : ∀ x : ℝ, 10^10 < x → x < 10^14 → lo x)
    (remainingUpperMid : ∀ x : ℝ, 10^10 < x → x ≤ 10^12 → upperMiddle x)
    (remainingUpperTail : ∀ x : ℝ, 10^12 < x → x < 10^14 → upperTail x) :
    Parent := by
  refine ⟨hsmall.1, ?_⟩
  intro x hx
  change lo x ∧ S x ≤ center x + (if x > (10 : ℝ)^12 then 6.836e-6 / Real.log x else
    if Real.log x > 10 then 2 / (Real.sqrt x * Real.log x) else
    if Real.log x > 8.9 then 1.614e-3 else 1)
  by_cases hs : x ≤ Real.exp 10
  · have hlog := (Real.log_le_iff_le_exp (by linarith : 0 < x)).2 hs
    have h12 : x ≤ (10 : ℝ)^12 := le_trans hs (exp10_lt_million.le.trans (by norm_num))
    rw [ite_eq_right (not_lt.mpr h12), ite_eq_right (not_lt.mpr hlog)]
    exact hsmall.2 x hx hs
  have hg := lt_of_not_ge hs
  have hlog := (Real.lt_log_iff_exp_lt (by linarith : 0 < x)).2 hg
  by_cases h12 : x ≤ (10 : ℝ)^12
  · rw [ite_eq_right (not_lt.mpr h12), ite_eq_left hlog]
    by_cases h6 : x ≤ (10 : ℝ)^6
    · exact hMillion x hg h6
    by_cases h9 : x ≤ (10 : ℝ)^9
    · exact hBillion x (lt_of_not_ge h6) h9
    have hnine := lt_of_not_ge h9
    have h8 : (10 : ℝ)^8 < x := lt_trans (by norm_num : (10 : ℝ)^8 < 10^9) hnine
    by_cases h10 : x ≤ (10 : ℝ)^10
    · refine ⟨?_, hTenBillionUpper x h8 h12 h10⟩
      apply lo_of_grid (10^8) (10^10) (by norm_num) hGridLow
      · simpa only [Nat.cast_pow, Nat.cast_ofNat] using h8
      · simpa only [Nat.cast_pow, Nat.cast_ofNat] using h10
    · exact ⟨remainingLow x (lt_of_not_ge h10) (h12.trans_lt (by norm_num)),
        remainingUpperMid x (lt_of_not_ge h10) h12⟩
  · have ht := lt_of_not_ge h12
    rw [ite_eq_left ht]
    by_cases h15 : (10 : ℝ)^15 < x
    · exact hAbove x h15
    by_cases h14 : (10 : ℝ)^14 ≤ x
    · exact ⟨hHighLo x ht (le_of_not_gt h15) h14, hHighHi x ht (le_of_not_gt h15) h14⟩
    · exact ⟨remainingLow x (lt_trans (by norm_num : (10 : ℝ)^10 < 10^12) ht)
        (lt_of_not_ge h14), remainingUpperTail x ht (lt_of_not_ge h14)⟩

end
end MertensCoverageAudit

#print axioms MertensCoverageAudit.assemble

namespace MertensCoverageAudit

theorem replayActualInterfaces
    (t0 : ((have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (6 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (9 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2))))
    (t1 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (10 : ℕ) → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5))
    (t2 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → x2 ≤ (10 : ℝ) ^ (10 : ℕ) → ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)))
    (t3 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → (10 : ℝ) ^ (14 : ℕ) ≤ x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6))
    (t4 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → (10 : ℝ) ^ (14 : ℕ) ≤ x2 →
      ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2))
    (t5 : ((have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ∧ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2)))
    (lowerGap : ∀ x : ℝ, 10^10 < x → x < 10^14 → lo x)
    (upperGap1 : ∀ x : ℝ, 10^10 < x → x ≤ 10^12 → upperMiddle x)
    (upperGap2 : ∀ x : ℝ, 10^12 < x → x < 10^14 → upperTail x) :
    Parent := by
  exact assemble Conjectures.Goldbach.MertensSmallRangeCert
    Conjectures.Cuts.Task405ad22f3ddbf08b772029c0 t0 t1 t2 t3 t4 t5
    lowerGap upperGap1 upperGap2
end MertensCoverageAudit

#print axioms MertensCoverageAudit.replayActualInterfaces
