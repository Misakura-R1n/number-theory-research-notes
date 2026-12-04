import Mathlib

open Finset

namespace ResidueMass

theorem both_signs {s : Finset ℕ} {f : ℕ → ℝ}
    (hz : ∑ i ∈ s, f i = 0) {i : ℕ} (hi : i ∈ s) (hpos : 0 < f i) :
    ∃ j ∈ s, f j < 0 := by
  by_contra! hn
  exact hpos.ne' ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i hi)

theorem lcm_bound (s : Finset ℕ) (f : ℕ → ℝ) (Q D : ℕ)
    (hQ : 1 ≤ Q)
    (hzero : ∀ q ∈ Icc 1 Q, ∀ r < q, ∑ i ∈ s.filter (fun i => i % q = r), f i = 0)
    (hd : ∀ i ∈ s, 0 < f i → ∀ j ∈ s, f j < 0 → Nat.dist i j ≤ D)
    {p : ℕ} (hp : p ∈ s) (hloss : f p < 0) :
    Nat.lcmUpto Q ≤ D ^ (s.filter (fun j => f j < 0)).card := by
  classical
  let neg := s.filter (fun j => f j < 0)
  have hz : ∑ i ∈ s, f i = 0 := by
    have hf : s.filter (fun i => i % 1 = 0) = s :=
      Finset.filter_true_of_mem (fun _ _ => Nat.mod_one _)
    simpa only [hf] using hzero 1 (by simpa) 0 (by decide)
  obtain ⟨i, hi, hf⟩ := both_signs (f := fun j => -f j)
    (by simpa using congrArg Neg.neg hz) hp (by linarith)
  have hpos : 0 < f i := by linarith
  have hdiv : Nat.lcmUpto Q ∣ ∏ j ∈ neg, Nat.dist i j := by
    apply Finset.lcm_dvd
    intro q hq
    have hqp : 0 < q := (mem_Icc.mp hq).1
    obtain ⟨j, hj, hjneg⟩ := both_signs (hzero q hq (i % q) (Nat.mod_lt _ hqp))
      (Finset.mem_filter.mpr ⟨hi, rfl⟩) hpos
    obtain ⟨hjs, hjr⟩ := mem_filter.mp hj
    have hmod : Nat.ModEq q j i := hjr
    have hdvd : q ∣ Nat.dist i j := by
      rcases le_total i j with h | h
      · rw [Nat.dist_eq_sub_of_le h]
        exact (Nat.modEq_iff_dvd' h).mp hmod.symm
      · rw [Nat.dist_eq_sub_of_le_right h]
        exact (Nat.modEq_iff_dvd' h).mp hmod
    exact hdvd.trans (Finset.dvd_prod_of_mem (fun j => Nat.dist i j)
      (show j ∈ neg from Finset.mem_filter.mpr ⟨hjs, hjneg⟩))
  have hprod : 0 < ∏ j ∈ neg, Nat.dist i j := by
    apply Finset.prod_pos
    intro j hj
    have hne := (Finset.mem_filter.mp hj).2
    exact Nat.dist_pos_of_ne (by rintro rfl; linarith)
  apply (Nat.le_of_dvd hprod hdiv).trans
  calc
    ∏ j ∈ neg, Nat.dist i j ≤ ∏ _j ∈ neg, D := by
      apply Finset.prod_le_prod
      intro j hj
      exact hd i hi hpos j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    _ = D ^ (s.filter (fun j => f j < 0)).card := by simp [neg]

end ResidueMass
