import FrozenHecke
import GramEntries
import ChebyshevFeatures
import ProductMoments

open scoped BigOperators InnerProductSpace

namespace FrozenHecke

noncomputable abbrev order (n : ℕ) := 2 * degree n

noncomputable def errorBudget (n : ℕ) : ℝ :=
  (n : ℝ) / (64 * ((order n : ℝ) + 1) ^ 2)

/-- Explicit arithmetic estimates at one scale. The positive moments concern only one prime. -/
def ArithmeticAt (n : ℕ) : Prop :=
  (∀ p ∈ primes n, |x p| ≤ 1) ∧
  ∀ a : Fin 30, let F := MomentRepair.sector (primes n) label a
    F.Nonempty →
    (n : ℝ) / 32 ≤ (∑ p ∈ F, Real.log p) ∧
    2 * ((order n : ℝ) + 1) ^ 3 *
      (∑ p ∈ MomentRepair.paired (primes n) (fun p => n-p) F, Real.log p) ≤ (n : ℝ)/64 ∧
    ∀ k : ℕ, 0 < k → k ≤ 2 * order n →
      |∑ p ∈ F, Real.log p * (Polynomial.Chebyshev.U ℝ k).eval (x p)| ≤ errorBudget n

theorem frame_of_sector_moments (n : ℕ) (a : Fin 30)
    (hmass : (n:ℝ)/32 ≤ ∑ p ∈ MomentRepair.sector (primes n) label a, Real.log p)
    (hmom : ∀ k : ℕ, 0 < k → k ≤ 2*order n →
      |∑ p ∈ MomentRepair.sector (primes n) label a,
        Real.log p * (Polynomial.Chebyshev.U ℝ k).eval (x p)| ≤ errorBudget n)
    (v : geometry n) : (n:ℝ)/64 * ‖v‖^2 ≤ ∑ p ∈ MomentRepair.sector (primes n) label a,
      Real.log p * ⟪ChebyshevFeatures.feature (order n) (x p), v⟫_ℝ ^ 2 := by
  classical
  let m := order n
  let u (p : ℕ) := ChebyshevFeatures.feature m (x p)
  let F := MomentRepair.sector (primes n) label a
  let W := ∑ p ∈ F, Real.log p
  have hε : 0 ≤ errorBudget n := by unfold errorBudget; positivity
  have hentry (i j : Fin (m+1)) :
      |(∑ p ∈ F, Real.log p * u p i * u p j) - (if i=j then W else 0)| ≤
      ((m:ℝ)+1) * errorBudget n := by
    simpa only [u, ChebyshevFeatures.feature_apply, ChebyshevFeatures.value, Fin.ext_iff,
      W] using ProductMoments.gram_entry_bound F (fun p => Real.log p) x m
        (errorBudget n) hε hmom i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  have hgram := MomentRepair.frame_of_entries F u (fun p => Real.log p) W
    (((m:ℝ)+1) * errorBudget n) (by positivity) hentry v
  have hdim : (Fintype.card (Fin (m+1)) : ℝ) * (((m:ℝ)+1) * errorBudget n) = (n:ℝ)/64 := by
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, errorBudget, ← show order n = m from rfl]
    field_simp
  rw [hdim] at hgram
  have hlow : (n:ℝ)/64 ≤ W - (n:ℝ)/64 := by change (n:ℝ)/32 ≤ W at hmass; linarith
  exact (mul_le_mul_of_nonneg_right hlow (sq_nonneg ‖v‖)).trans hgram

theorem frames_of_arithmetic {n : ℕ} (hn : 0 < n) (ha : ArithmeticAt n) : Frames n := by
  classical
  let m := order n
  let u (p : ℕ) := ChebyshevFeatures.feature m (x p)
  let M := Real.sqrt (((m : ℝ) + 1)^3)
  have hs : M ^ 2 = ((m : ℝ) + 1)^3 := Real.sq_sqrt (by positivity)
  refine ⟨u, (n : ℝ)/64, M, by positivity, Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h := ChebyshevFeatures.norm_sq_le m (x p) (ha.1 p hp)
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (h.trans_eq hs.symm)
  · intro a hne v
    obtain ⟨hmass, _, hmom⟩ := ha.2 a hne
    exact frame_of_sector_moments n a hmass hmom v
  · intro a hne
    rw [hs]
    exact (ha.2 a hne).2.1
  · intro k hk
    obtain ⟨f,hf⟩ := ChebyshevFeatures.powers_represented m k hk
    exact ⟨f, fun p _ => hf (x p)⟩

theorem frozen_from_arithmetic (N₀ : ℕ) (H : ∀ n ≥ N₀, Even n → ArithmeticAt n) :
    FrozenTarget := by
  apply frozen_from_frames (max 1 N₀)
  intro n hn he
  exact frames_of_arithmetic (by omega) (H n (by omega) he)

end FrozenHecke
