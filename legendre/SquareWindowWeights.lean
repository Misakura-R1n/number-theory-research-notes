import DivisorModel

namespace DivisorModel

open Finset

def window (n : ℕ) := Ioc (n^2) (n^2+2*n)
def primes (n : ℕ) := (window n).filter Nat.Prime
def receivers (n Q : ℕ) := (window n).filter (fun x => ¬x.Prime ∧ Q < x.minFac)
def threeFactors (n : ℕ) :=
  (window n).filter (fun x => n ≤ x.minFac^4 ∧ x.primeFactorsList.length ≤ 3)

theorem square_window_weights (n Q : ℕ) (hq : Q ≤ n^2)
    (hcapacity : (primes n).card ≤ (receivers n Q).card) :
    ∃ w : ℕ → ℝ,
      (∀ m, 0 ≤ w m ∧ w m ≤ 2) ∧
      (∀ m ∈ window n, m.Prime → w m = 0) ∧
      (∀ d, 0 < d → d ≤ Q →
        (∑ m ∈ (window n).filter (fun m => d ∣ m), w m) =
          ((window n).filter (fun m => d ∣ m)).card) ∧
      (((threeFactors n).filter (fun m => ¬m.Prime)).card : ℝ) ≤
        ∑ m ∈ threeFactors n, w m := by
  classical
  have hdis : Disjoint (primes n) (receivers n Q) := by
    apply Finset.disjoint_left.mpr
    intro x hp hc
    exact (mem_filter.mp hc).2.1 (mem_filter.mp hp).2
  have hrough : ∀ d, 1 < d → d ≤ Q → ∀ x ∈ primes n ∪ receivers n Q, ¬d ∣ x := by
    intro d hd hdQ x hx hdiv
    rcases mem_union.mp hx with hp | hc
    · obtain ⟨hw, hp⟩ := mem_filter.mp hp
      have hx := (mem_Ioc.mp hw).1
      rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
    · obtain ⟨_, _, hmin⟩ := mem_filter.mp hc
      exact (not_lt_of_ge ((Nat.minFac_le_of_dvd hd hdiv).trans hdQ)) hmin
  obtain ⟨w, hw, hzero, hone, hmass⟩ := equal_card_transfer (window n) (primes n)
    (receivers n Q) Q (Finset.filter_subset ..) (Finset.filter_subset ..) hdis hcapacity hrough
  refine ⟨w, hw, (fun m hm hp => hzero _ (mem_filter.mpr ⟨hm, hp⟩)), hmass, ?_⟩
  have term (i : ℕ) (hi : i ∈ threeFactors n) :
      (if ¬i.Prime then (1 : ℝ) else 0) ≤ w i := by
    by_cases hp : i.Prime
    · simpa [hp] using (hw i).1
    · have hnot : i ∉ primes n := fun h => hp (mem_filter.mp h).2
      simpa [hp] using hone i hnot
  have h := Finset.sum_le_sum term
  simpa only [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one] using h

end DivisorModel
