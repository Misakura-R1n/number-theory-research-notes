import FiniteDelta
import HighMomentReduction
import ThornerRange

open scoped BigOperators

namespace HeckeDelta

/-- Normalized real Fourier coefficient of the level-one cusp form of weight twelve. -/
noncomputable def normalizedCoefficient (p : ℕ) : ℝ :=
  ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re /
    (2 * (p : ℝ)^(11/2 : ℝ))

theorem normalizedCoefficient_eq (p : ℕ) : normalizedCoefficient p = FrozenHecke.x p := by
  simp [normalizedCoefficient, HeckeFinite.qExpansion_eq_frozen_tau, FrozenHecke.x]

/-- A fixed-modulus quantitative prime number theorem for positive symmetric powers of Δ. -/
def TwistedPrimeBound : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, ∀ j : ℕ, 0 < j → (j : ℝ)^8 ≤ 16^8 * Real.log t →
    ∀ χ : DirichletCharacter ℂ 30,
      ‖∑ p ∈ Finset.range t, (if p.Prime then χ (p : ZMod 30) *
        (((Polynomial.Chebyshev.U ℝ j).eval (normalizedCoefficient p) : ℝ) : ℂ) else 0)‖ ≤
          (t:ℝ)/(Real.log t)^2

theorem frozen_from_twisted_prime_bound (H : TwistedPrimeBound) : FrozenHecke.FrozenTarget := by
  have ht : ThornerRange.ThornerEstimate := by
    simpa only [TwistedPrimeBound, normalizedCoefficient_eq, ThornerRange.ThornerEstimate,
      TwistInput.coeff] using H
  obtain ⟨N₀, h⟩ := ThornerRange.prefix_of_estimate ht
  exact FrozenHecke.frozen_from_twisted_prefix N₀ h

end HeckeDelta
