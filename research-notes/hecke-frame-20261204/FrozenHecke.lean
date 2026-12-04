import SectorRepair
import Mathlib

open scoped BigOperators InnerProductSpace

namespace FrozenHecke

noncomputable def tau (n : ℕ) : ℤ :=
  ((Polynomial.X : Polynomial ℤ) *
    (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n

noncomputable def x (p : ℕ) : ℝ := (tau p : ℝ)/(2*(p : ℝ)^(11/2 : ℝ))

def primes (n : ℕ) : Finset ℕ :=
  (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime

noncomputable def degree (n : ℕ) : ℕ := ⌊(Real.log n)^(1/8 : ℝ)⌋₊

def label (p : ℕ) : Fin 30 := ⟨p % 30, Nat.mod_lt p (by decide)⟩

abbrev geometry (n : ℕ) := EuclideanSpace ℝ (Fin (2*degree n + 1))

/-- Each required monomial can be read by a linear functional on the real feature space. -/
def PowersRepresented (n : ℕ) (u : ℕ → geometry n) : Prop :=
  ∀ k ≤ 2*degree n, ∃ f : geometry n →ₗ[ℝ] ℝ, ∀ p ∈ primes n, f (u p) = (x p)^k

/-- All assumptions on the Hecke features at a fixed even number. -/
def Frames (n : ℕ) : Prop :=
  ∃ (u : ℕ → geometry n) (L M : ℝ), 0 < L ∧ 0 ≤ M ∧
    (∀ p ∈ primes n, ‖u p‖ ≤ M) ∧
    (∀ a : Fin 30, (MomentRepair.sector (primes n) label a).Nonempty →
      ∀ v : geometry n, L * ‖v‖ ^ 2 ≤
        ∑ p ∈ MomentRepair.sector (primes n) label a, Real.log p * ⟪u p, v⟫_ℝ ^ 2) ∧
    (∀ a : Fin 30, (MomentRepair.sector (primes n) label a).Nonempty →
      2*M^2 * (∑ p ∈ MomentRepair.paired (primes n) (fun p => n-p)
        (MomentRepair.sector (primes n) label a), Real.log p) ≤ L) ∧
    PowersRepresented n u

def VectorWeights (n : ℕ) : Prop :=
  ∃ (u : ℕ → geometry n) (h : ℕ → ℝ), PowersRepresented n u ∧
    (∀ i, 0 ≤ h i ∧ h i ≤ 2) ∧ (∀ i ∉ primes n, h i = 0) ∧
    (∀ i ∈ primes n, h i * h (n-i) = 0) ∧ ∀ a,
      (∑ i ∈ MomentRepair.sector (primes n) label a, (h i * Real.log i) • u i) =
        ∑ i ∈ MomentRepair.sector (primes n) label a, Real.log i • u i

/-- The proposition body is copied exactly from the task's frozen JSON statement. -/
def FrozenTarget : Prop := by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p%30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k

theorem frozen_from_vector_weights (N₀ : ℕ) (assumptions : ∀ n ≥ N₀, Even n → VectorWeights n) :
    FrozenTarget := by
  classical
  refine ⟨N₀, ?_⟩
  intro n hn he
  obtain ⟨u, h, hpowers, hbound, hsupport, hpaired, hvec⟩ := assumptions n hn he
  refine ⟨h, ?_, hsupport, hpaired, ?_⟩
  · intro p
    exact ⟨(hbound p).1, (hbound p).2.trans (by norm_num)⟩
  · intro a k hk
    obtain ⟨f, hf⟩ := hpowers k hk
    let s := MomentRepair.sector (primes n) label a
    have hs : s = (primes n).filter (fun p => p % 30 = a.val) := by
      ext p
      simp [s, MomentRepair.sector, label, Fin.ext_iff]
    change (∑ p ∈ (primes n).filter (fun p => p % 30 = a.val),
      h p * Real.log p * (x p)^k) = ∑ p ∈ (primes n).filter (fun p => p % 30 = a.val),
        Real.log p * (x p)^k
    rw [← hs]
    have hf' (p : ℕ) (hp : p ∈ s) : f (u p) = (x p)^k :=
      hf p (Finset.mem_filter.mp hp).1
    have hm := congrArg (fun v : geometry n => f v) (hvec a)
    change f (∑ p ∈ s, (h p * Real.log p) • u p) =
      f (∑ p ∈ s, Real.log p • u p) at hm
    simp only [map_sum, map_smul, smul_eq_mul] at hm
    calc
      _ = ∑ p ∈ s, h p * Real.log p * f (u p) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hf' p hp]
      _ = _ := hm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hf' p hp]

theorem frozen_from_frames (N₀ : ℕ) (assumptions : ∀ n ≥ N₀, Even n → Frames n) :
    FrozenTarget := by
  apply frozen_from_vector_weights N₀
  intro n hn he
  obtain ⟨u, L, M, hL, hM, hu, hframe, hbudget, hpowers⟩ := assumptions n hn he
  have hw (p : ℕ) (hp : p ∈ primes n) : 0 ≤ Real.log (p : ℝ) := by
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    exact Real.log_nonneg (by exact_mod_cast hprime.one_le)
  obtain ⟨h, hb, hs, hp, hv⟩ := MomentRepair.repair_partition (primes n) label
    (fun p => n-p) u (fun p => Real.log (p:ℝ)) L M hL hM hw hu hframe hbudget
  exact ⟨u, h, hpowers, hb, hs, hp, hv⟩

end FrozenHecke
