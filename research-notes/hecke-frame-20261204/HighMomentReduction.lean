import APInput
import SieveInput
import TwistInput
import FourthMoment
import ClipRepair

open scoped BigOperators InnerProductSpace

namespace FrozenHecke

/-- Higher single-prime moment estimates give exact reflected-pair-free moment matching. -/
theorem frozen_from_twisted_prefix (N₀ : ℕ)
    (H : ∀ n ≥ N₀, Even n → TwistInput.PrefixThrough n (4*order n)) : FrozenTarget := by
  classical
  obtain ⟨N₁, hmass⟩ := eventually_sector_mass
  obtain ⟨N₂, hbad⟩ := HeckeSieve.eventual_bad_budget_scaled 4096 (by norm_num)
  apply frozen_from_vector_weights (max 100 (max N₀ (max N₁ N₂)))
  intro n hn he
  have hn100 : 100 ≤ n := by omega
  have hnpos : 0 < n := by omega
  let F := MomentRepair.sector (primes n) label
  let w (p : ℕ) : ℝ := Real.log p
  let u (p : ℕ) : geometry n := ChebyshevFeatures.feature (order n) (x p)
  let q : ℝ := (order n : ℝ) + 1
  let M := Real.sqrt (1024*q^3)
  have hq : 0 < q := by dsimp [q]; positivity
  have hM : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hsq : M^2 = 1024*q^3 := Real.sq_sqrt (by positivity)
  have hsub (a : Fin 30) : F a ⊆ primes n := Finset.filter_subset _ _
  have hw (p : ℕ) (hp : p ∈ primes n) : 0 ≤ w p :=
    Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
  have twisted := TwistInput.twisted_through_of_prefix hn100 (H n (by omega) he)
  have moments := TwistInput.sector_moments_through hn100 twisted
  have hframe (a : Fin 30) (ha : (F a).Nonempty) (v : geometry n) :
      (n:ℝ)/64 * ‖v‖^2 ≤ ∑ p ∈ F a, w p * ⟪u p,v⟫_ℝ^2 :=
    frame_of_sector_moments n a (hmass n (by omega) a ha)
      (fun k hk hkm => moments a ha k hk (by omega)) v
  have hε : 0 ≤ errorBudget n := by unfold errorBudget; positivity
  have heps : 2 * q^5 * errorBudget n = q^3 * (n:ℝ)/32 := by
    change 2*q^5*((n:ℝ)/(64*q^2)) = _
    field_simp
    ring
  have hbudget (a : Fin 30) (ha : (F a).Nonempty) :
      M^2 * (∑ p ∈ MomentRepair.paired (primes n) (fun p => n-p) (F a), w p) +
          (∑ p ∈ F a, w p * ‖u p‖^4)/M^2 ≤ (n:ℝ)/64/2 := by
    let B := MomentRepair.paired (primes n) (fun p => n-p) (F a)
    have hb := hbad n (by omega) he a
    change 4096*q^3*(∑ p ∈ B, w p) ≤ (n:ℝ)/64 at hb
    have hfirst : M^2*(∑ p ∈ B, w p) ≤ (n:ℝ)/256 := by
      rw [hsq]
      linarith only [hb]
    have h4 := HeckeFourth.feature_fourth_bound (F a) w x
      (fun p hp => hw p (hsub a hp)) (order n) (errorBudget n) hε (moments a ha)
    change (∑ p ∈ F a, w p * ‖u p‖^4) ≤ q^3*(∑ p ∈ F a,w p)+2*q^5*errorBudget n at h4
    have hupper := sector_mass_le n a
    change (∑ p ∈ F a, w p) ≤ 2*(n:ℝ) at hupper
    rw [heps] at h4
    have hsecond : (∑ p ∈ F a, w p * ‖u p‖^4)/M^2 ≤ (n:ℝ)/256 := by
      apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
      rw [hsq]
      have hnq : 0 ≤ q^3*(n:ℝ) := by positivity
      nlinarith only [h4, hnq, mul_le_mul_of_nonneg_left hupper (show 0 ≤ q^3 by positivity)]
    change M^2*(∑ p ∈ B,w p) + _ ≤ _
    linarith only [hfirst,hsecond]
  obtain ⟨g,gb,gs,gp,gm⟩ := MomentRepair.repair_clipped_partition (primes n) label
    (fun p => n-p) u w ((n:ℝ)/64) M (by positivity) hM hw hframe hbudget
  refine ⟨u,g,?_,gb,gs,gp,gm⟩
  intro k hk
  obtain ⟨f,hf⟩ := ChebyshevFeatures.powers_represented (order n) k hk
  exact ⟨f,fun p _ => hf (x p)⟩

end FrozenHecke
