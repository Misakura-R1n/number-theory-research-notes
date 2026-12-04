import Mathlib
import Conjectures.Cuts.Task9c0912d479414b73ff762172
import Conjectures.Cuts.Task29f0e883bf43e0c9910d3fa2
import Conjectures.Cuts.Taskda667fd712ba58ef7afb08f7
import Conjectures.Cuts.Task8e37576b7ffd1e8942a78919

namespace GoldbachBmorFinite

noncomputable def discrepancy (q a n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1) with k % q = a % q,
    ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient

theorem assemble
    (middle : ∀ q a n : ℕ, (q = 17 ∨ q = 19) → a < q → a.Coprime q →
      10 ^ 10 < n → n < 1000000000000 →
      |discrepancy q a n| ≤ (n : ℝ) / (840 * Real.log n)) :
    ∀ (q a n : ℕ), 11 ≤ q → q ≤ 20 → a < q → a.Coprime q →
      8000000000 ≤ n → 15 ≤ q →
      |∑ k ∈ Finset.range (n + 1) with k % q = a % q,
        ArithmeticFunction.vonMangoldt k - (n : ℝ) / q.totient| ≤
        (n : ℝ) / (840 * Real.log n) := by
  intro q a n h11 h20 ha hc hn h15
  by_cases edge : q ≤ 15
  · exact Conjectures.Cuts.Task9c0912d479414b73ff762172 q a n h11 h20 ha hc hn edge
  by_cases hev : Even q
  · exact Conjectures.Cuts.Task282492990738a7ed8a8105e2 q a n (by omega) (by omega)
      (by omega) hev (by omega) h20 ha hc hn
  by_cases small : n ≤ 10 ^ 10
  · exact Conjectures.Cuts.Task29f0e883bf43e0c9910d3fa2 q a n (by omega) (by omega)
      (by omega) ha hc hn small
  by_cases large : 1000000000000 ≤ n
  · exact abs_le.mpr
      ⟨Conjectures.Cuts.Taskda667fd712ba58ef7afb08f7 q a n (by omega) (by omega) (by omega) ha hc large,
       Conjectures.Cuts.Task8e37576b7ffd1e8942a78919 q a n (by omega) (by omega) (by omega) ha hc large⟩
  have oddPair : q = 17 ∨ q = 19 := by
    rw [Nat.even_iff] at hev
    omega
  exact middle q a n oddPair ha hc (by omega) (by omega)

end GoldbachBmorFinite