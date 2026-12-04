import ResidueMass

namespace ResidueMass

open Finset

noncomputable def primeWeight (m : ℕ) : ℝ := if m.Prime then Real.log m else 0

theorem prime_count_necessary {n Q : ℕ} (hn : 5 ≤ n) (hQ : 1 ≤ Q) (w : ℕ → ℝ)
    (hnonneg : ∀ m, 0 ≤ w m)
    (hout : ∀ m ∉ Ioc (n ^ 2 - 4*n) (n ^ 2 + 6*n), m ∈ Icc 1 (2*n^2) → w m = primeWeight m)
    (hmass : ∀ q ∈ Icc 1 Q, ∀ r < q,
      ∑ i ∈ (Icc 1 (2*n^2)).filter (fun i => i % q = r), (w i - primeWeight i) = 0)
    {p : ℕ} (hp : p.Prime) (hw : p ∈ Ioc (n^2) (n^2+2*n)) (hz : w p = 0) :
    (Q : ℝ) * Real.log 2 - Real.log (Q+1 : ℕ) ≤
      (((Ioc (n ^ 2 - 4*n) (n ^ 2 + 6*n)).filter Nat.Prime).card : ℝ) *
        Real.log (10*n : ℕ) := by
  classical
  let s := Icc 1 (2*n^2)
  let b := Ioc (n ^ 2 - 4*n) (n ^ 2 + 6*n)
  let f (i : ℕ) := w i - primeWeight i
  have inside (i : ℕ) (hs : i ∈ s) (h : f i ≠ 0) : i ∈ b := by
    by_contra hno
    exact h (sub_eq_zero.mpr (hout i hno hs))
  have dist_bound (i : ℕ) (hi : i ∈ s) (hfi : 0 < f i) (j : ℕ) (hj : j ∈ s)
      (hfj : f j < 0) : Nat.dist i j ≤ 10*n := by
    obtain ⟨hi1,hi2⟩ := mem_Ioc.mp (inside i hi hfi.ne')
    obtain ⟨hj1,hj2⟩ := mem_Ioc.mp (inside j hj hfj.ne)
    unfold Nat.dist
    omega
  have hn2 : 2*n ≤ n^2 := by nlinarith
  have hs : p ∈ s := by
    obtain ⟨_, hp2⟩ := mem_Ioc.mp hw
    exact mem_Icc.mpr ⟨hp.one_lt.le, by omega⟩
  have hfp : f p < 0 := by
    have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    simpa [f, hz, primeWeight, hp] using hlog
  have hcount : (s.filter (fun i => f i < 0)).card ≤ (b.filter Nat.Prime).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hfi⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨inside i hi hfi.ne, ?_⟩
    by_contra hno
    simp [f, primeWeight, hno, not_lt_of_ge (hnonneg i)] at hfi
  have hbound : Nat.lcmUpto Q ≤ (10*n)^(b.filter Nat.Prime).card :=
    (lcm_bound s f Q (10*n) hQ hmass dist_bound hs hfp).trans
      (Nat.pow_le_pow_right (by omega) hcount)
  have hlog := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos Q)
    (show (Nat.lcmUpto Q : ℝ) ≤ (((10*n)^(b.filter Nat.Prime).card : ℕ) : ℝ) by exact_mod_cast hbound)
  rw [Nat.cast_pow, Real.log_pow] at hlog
  have hpsi := Chebyshev.psi_ge Q
  rw [Chebyshev.psi_eq_log_lcmUpto] at hpsi
  simpa only [Nat.cast_add, Nat.cast_one] using hpsi.trans hlog

end ResidueMass
