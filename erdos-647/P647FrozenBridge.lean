import P647Reduction

namespace P647FrozenBridge

theorem frozen_iff :
    (letI := Classical.propDecidable
     open Filter ArithmeticFunction.sigma in
     ∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2) ↔
    ∃ n > 24, P647Reduction.Good n := by
  rfl

end P647FrozenBridge
