import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.CosetLograngeAp

open scoped BigOperators InnerProductSpace

namespace MomentRepair

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Add a prescribed vector of missing moments using bounded changes to the remaining weights. -/
theorem repair (s : Finset ι) (u : ι → E) (w : ι → ℝ) (b : E)
    (L M : ℝ) (hL : 0 < L) (hM : 0 ≤ M)
    (hframe : ∀ v : E, L * ‖v‖ ^ 2 ≤ ∑ i ∈ s, w i * ⟪u i, v⟫_ℝ ^ 2)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ M) (hbudget : M * ‖b‖ ≤ L) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 2) ∧ (∀ i ∉ s, h i = 0) ∧
      ∑ i ∈ s, (h i * w i) • u i = (∑ i ∈ s, w i • u i) + b := by
  classical
  let T : E →ₗ[ℝ] E := ∑ i ∈ s,
    w i • ((innerSL ℝ (u i)).toLinearMap.smulRight (u i))
  have apply_T (v : E) :
      T v = ∑ i ∈ s, (w i * ⟪u i, v⟫_ℝ) • u i := by
    simp [T, LinearMap.sum_apply, LinearMap.smulRight_apply, smul_smul]
  have coercive (v : E) : L * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ := by
    rw [apply_T, sum_inner]
    simpa only [real_inner_smul_left, pow_two, mul_assoc] using hframe v
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro v hv
    by_contra hn
    have positive : 0 < L * ‖v‖ ^ 2 := mul_pos hL (sq_pos_of_pos (norm_pos_iff.mpr hn))
    have bound := coercive v
    simp [hv] at bound
    exact (not_lt_of_ge bound) positive
  obtain ⟨z, hz⟩ := T.surjective_of_injective hinj b
  have hzbound : L * ‖z‖ ≤ ‖b‖ := by
    by_cases hzero : z = 0
    · simp [hzero]
    · have hc := coercive z
      rw [hz] at hc
      have hb := real_inner_le_norm b z
      have hn := norm_pos_iff.mpr hzero
      exact (le_of_mul_le_mul_right (a := ‖z‖) (by nlinarith) hn)
  have correction (i : ι) (hi : i ∈ s) : |⟪u i, z⟫_ℝ| ≤ 1 := by
    have hprod := mul_le_mul_of_nonneg_left hzbound hM
    have hsmall : M * ‖z‖ ≤ 1 := by nlinarith only [hL, hbudget, hprod]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hu i hi) (norm_nonneg z)).trans hsmall)
  refine ⟨fun i => if i ∈ s then 1 + ⟪u i, z⟫_ℝ else 0, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ s
    · simp only [hi, ite_true]
      have hb := abs_le.mp (correction i hi)
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · norm_num [hi]
  · intro i hi
    simp [hi]
  · rw [← hz, apply_T, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [hi, ite_true, add_mul, one_mul, add_smul, mul_comm (w i)]

/-- A full frame of lower bound L tolerates erased mass W whenever 2 M² W ≤ L. -/
theorem repair_after_erasing (s t : Finset ι) (u : ι → E) (w : ι → ℝ)
    (L M : ℝ) (hL : 0 < L) (hM : 0 ≤ M)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hus : ∀ i ∈ s, ‖u i‖ ≤ M)
    (hut : ∀ i ∈ t, ‖u i‖ ≤ M)
    (hframe : ∀ v : E, L * ‖v‖ ^ 2 ≤
      (∑ i ∈ s, w i * ⟪u i, v⟫_ℝ ^ 2) + ∑ i ∈ t, w i * ⟪u i, v⟫_ℝ ^ 2)
    (hbudget : 2 * M ^ 2 * (∑ i ∈ t, w i) ≤ L) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 2) ∧ (∀ i ∉ s, h i = 0) ∧
      ∑ i ∈ s, (h i * w i) • u i = (∑ i ∈ s, w i • u i) + ∑ i ∈ t, w i • u i := by
  classical
  refine repair s u w _ (L / 2) M (by linarith) hM ?_ hus ?_
  · intro v
    have ht : (∑ i ∈ t, w i * ⟪u i, v⟫_ℝ ^ 2) ≤
        (∑ i ∈ t, w i) * (M * ‖v‖) ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have h := (abs_real_inner_le_norm (u i) v).trans
        (mul_le_mul_of_nonneg_right (hut i hi) (norm_nonneg v))
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      have hh := mul_self_le_mul_self (abs_nonneg _) h
      nlinarith only [hh, sq_abs ⟪u i, v⟫_ℝ]
    have hb := mul_le_mul_of_nonneg_right hbudget (sq_nonneg ‖v‖)
    nlinarith only [ht, hb, hframe v]
  · have ht : ‖∑ i ∈ t, w i • u i‖ ≤ (∑ i ∈ t, w i) * M := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (hut i hi) (hw i hi)
    have hb := mul_le_mul_of_nonneg_left ht hM
    nlinarith only [hb, hbudget]

end MomentRepair

open scoped BigOperators InnerProductSpace

namespace MomentRepair

variable {ι α E : Type*} [DecidableEq ι] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def sector (P : Finset ι) (label : ι → α) (a : α) : Finset ι :=
  P.filter (fun i => label i = a)

def paired (P : Finset ι) (partner : ι → ι) (s : Finset ι) : Finset ι :=
  s.filter (fun i => partner i ∈ P)

private theorem split_sum {V : Type*} [AddCommMonoid V] (P F : Finset ι)
    (partner : ι → ι) (f : ι → V) :
    (∑ i ∈ F.filter (fun i => partner i ∉ P), f i) +
      ∑ i ∈ paired P partner F, f i = ∑ i ∈ F, f i := by
  rw [add_comm]
  exact Finset.sum_filter_add_sum_filter_not F (fun i => partner i ∈ P) f

theorem repair_partition (P : Finset ι) (label : ι → α) (partner : ι → ι)
    (u : ι → E) (w : ι → ℝ) (L M : ℝ) (hL : 0 < L) (hM : 0 ≤ M)
    (hw : ∀ i ∈ P, 0 ≤ w i) (hu : ∀ i ∈ P, ‖u i‖ ≤ M)
    (hframe : ∀ a, (sector P label a).Nonempty → ∀ v : E,
      L * ‖v‖ ^ 2 ≤ ∑ i ∈ sector P label a, w i * ⟪u i, v⟫_ℝ ^ 2)
    (hbudget : ∀ a, (sector P label a).Nonempty →
      2 * M ^ 2 * (∑ i ∈ paired P partner (sector P label a), w i) ≤ L) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 2) ∧ (∀ i ∉ P, h i = 0) ∧
      (∀ i ∈ P, h i * h (partner i) = 0) ∧ ∀ a,
        (∑ i ∈ sector P label a, (h i * w i) • u i) =
          ∑ i ∈ sector P label a, w i • u i := by
  classical
  let F := sector P label
  let S (a : α) := (F a).filter (fun i => partner i ∉ P)
  have sub (a : α) : F a ⊆ P := Finset.filter_subset _ _
  have each (a : α) : ∃ g : ι → ℝ,
      (∀ i, 0 ≤ g i ∧ g i ≤ 2) ∧ (∀ i ∉ S a, g i = 0) ∧
      ∑ i ∈ F a, (g i * w i) • u i = ∑ i ∈ F a, w i • u i := by
    by_cases hn : (F a).Nonempty
    · have hs : S a ⊆ P := (Finset.filter_subset _ _).trans (sub a)
      have ht : paired P partner (F a) ⊆ P := (Finset.filter_subset _ _).trans (sub a)
      obtain ⟨g, gb, gz, ge⟩ := repair_after_erasing (S a) (paired P partner (F a))
        u w L M hL hM (fun i hi => hw i (ht hi)) (fun i hi => hu i (hs hi))
        (fun i hi => hu i (ht hi))
        (fun v => (hframe a hn v).trans_eq (split_sum P (F a) partner _).symm) (hbudget a hn)
      refine ⟨g, gb, gz, ?_⟩
      have restrict : ∑ i ∈ S a, (g i * w i) • u i =
          ∑ i ∈ F a, (g i * w i) • u i := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        simp [gz i hi]
      exact restrict.symm.trans (ge.trans (split_sum P (F a) partner _))
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      exact ⟨fun _ => 0, fun _ => ⟨le_rfl, by norm_num⟩, fun _ _ => rfl, by simp [he]⟩
  choose g gb gz ge using each
  refine ⟨fun i => g (label i) i, fun i => gb _ _, ?_, ?_, ?_⟩
  · intro i hi
    apply gz
    intro mem
    exact hi (sub _ (Finset.mem_filter.mp mem).1)
  · intro i _
    by_cases hp : partner i ∈ P
    · have hz : g (label i) i = 0 := gz _ _ (fun h => (Finset.mem_filter.mp h).2 hp)
      simp [hz]
    · have hz : g (label (partner i)) (partner i) = 0 :=
        gz _ _ (fun h => hp (sub _ (Finset.mem_filter.mp h).1))
      simp [hz]
  · intro a
    refine (Finset.sum_congr rfl ?_).trans (ge a)
    intro i hi
    have eq : label i = a := (Finset.mem_filter.mp hi).2
    simp [eq]

end MomentRepair

open scoped BigOperators InnerProductSpace

namespace MomentRepair

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An entrywise approximation to a scalar Gram matrix gives an explicit lower frame bound. -/
theorem frame_of_entries (s : Finset ι) (u : ι → EuclideanSpace ℝ κ)
    (w : ι → ℝ) (W ε : ℝ) (hε : 0 ≤ ε)
    (entries : ∀ i j : κ, |(∑ p ∈ s, w p * u p i * u p j) -
      (if i = j then W else 0)| ≤ ε) (v : EuclideanSpace ℝ κ) :
    (W - Fintype.card κ * ε) * ‖v‖ ^ 2 ≤ ∑ p ∈ s, w p * ⟪u p, v⟫_ℝ ^ 2 := by
  classical
  let G (i j : κ) := ∑ p ∈ s, w p * u p i * u p j
  let D (i j : κ) := if i = j then W else 0
  have per (i j : κ) :
      v i * v j * D i j ≤ v i * v j * G i j + ε * (v i ^ 2 + v j ^ 2) / 2 := by
    have hdiff : |D i j - G i j| ≤ ε := by simpa [D, G, abs_sub_comm] using entries i j
    have h := (le_abs_self (v i * v j * (D i j - G i j))).trans_eq (abs_mul _ _)
    have hle := mul_le_mul_of_nonneg_left hdiff (abs_nonneg (v i * v j))
    rw [abs_mul] at hle
    rw [abs_mul (v i) (v j)] at h
    have hh : 2 * |v i| * |v j| ≤ v i ^ 2 + v j ^ 2 := by
      nlinarith only [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    have hcross := mul_le_mul_of_nonneg_left hh hε
    nlinarith only [h, hle, hcross]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => per i j))
  have diag : (∑ i : κ, ∑ j : κ, v i * v j * D i j) = W * ∑ i, v i ^ 2 := by
    simp [D, Finset.mul_sum, pow_two, mul_comm]
  have err : (∑ i : κ, ∑ j : κ, ε * (v i ^ 2 + v j ^ 2) / 2) =
      (Fintype.card κ : ℝ) * ε * ∑ i, v i ^ 2 := by
    simp only [mul_add, add_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have expand : (∑ p ∈ s, w p * ⟪u p, v⟫_ℝ ^ 2) =
      ∑ i : κ, ∑ j : κ, v i * v j * G i j := by
    calc
      _ = ∑ p ∈ s, ∑ i : κ, ∑ j : κ, v i * v j * (w p * u p i * u p j) := by
        apply Finset.sum_congr rfl
        intro p _
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two,
          Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i : κ, ∑ p ∈ s, ∑ j : κ, v i * v j * (w p * u p i * u p j) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp [G, Finset.mul_sum]
  simp only [Finset.sum_add_distrib] at bound
  rw [diag, err] at bound
  rw [expand, EuclideanSpace.real_norm_sq_eq]
  linarith only [bound]

end MomentRepair

open scoped BigOperators
open Polynomial.Chebyshev

namespace ChebyshevFeatures

noncomputable def value (j : ℕ) (z : ℝ) : ℝ := (U ℝ (j : ℤ)).eval z

noncomputable def feature (m : ℕ) (z : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (fun i : Fin (m + 1) => value i.val z)

theorem feature_apply (m : ℕ) (z : ℝ) (i : Fin (m + 1)) :
    feature m z i = value i.val z := rfl

private theorem recurrence (j : ℕ) (z : ℝ) :
    value (j+2) z = 2*z*value (j+1) z - value j z := by
  simp [value, Nat.cast_add]

private theorem mixed_represented (m k : ℕ) :
    ∀ j : ℕ, j+k ≤ m → ∃ f : EuclideanSpace ℝ (Fin (m+1)) →ₗ[ℝ] ℝ,
      ∀ z : ℝ, f (feature m z) = value j z * z^k := by
  induction k with
  | zero =>
    intro j hj
    let i : Fin (m+1) := ⟨j, by omega⟩
    refine ⟨PiLp.projₗ 2 (fun _ : Fin (m+1) => ℝ) i, ?_⟩
    intro z
    change value j z = value j z * z^0
    simp
  | succ k ih =>
    intro j hj
    cases j with
    | zero =>
      obtain ⟨f, hf⟩ := ih 1 (by omega)
      refine ⟨(1/2 : ℝ) • f, ?_⟩
      intro z
      simp [hf, value, pow_succ]
      ring
    | succ j =>
      obtain ⟨f, hf⟩ := ih (j+2) (by omega)
      obtain ⟨g, hg⟩ := ih j (by omega)
      refine ⟨(1/2 : ℝ) • (f+g), ?_⟩
      intro z
      simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, hf, hg, pow_succ,
        recurrence]
      ring

theorem powers_represented (m k : ℕ) (hk : k ≤ m) :
    ∃ f : EuclideanSpace ℝ (Fin (m+1)) →ₗ[ℝ] ℝ, ∀ z : ℝ, f (feature m z) = z^k := by
  obtain ⟨f, hf⟩ := mixed_represented m k 0 (by omega)
  exact ⟨f, fun z => by simpa [value] using hf z⟩

theorem abs_value_le (j : ℕ) (z : ℝ) (hz : |z| ≤ 1) : |value j z| ≤ (j : ℝ) + 1 := by
  have hc (i : ℕ) : |(T ℝ (i : ℤ)).eval z| ≤ 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hz
    rw [← Real.cos_arccos hl hu, T_real_cos]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  induction j using Nat.twoStepInduction with
  | zero => simp [value]
  | one =>
    simp [value, abs_mul]
    linarith
  | more j hj _ =>
    have he : value (j+2) z = 2 * (T ℝ ((j+2 : ℕ) : ℤ)).eval z + value j z := by
      simpa [value, Nat.cast_add] using
        congrArg (fun p : Polynomial ℝ => p.eval z) (U_eq_two_mul_T_add_U ℝ j)
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    have h := hc (j+2)
    push_cast at h
    linarith

theorem norm_sq_le (m : ℕ) (z : ℝ) (hz : |z| ≤ 1) :
    ‖feature m z‖ ^ 2 ≤ ((m : ℝ)+1)^3 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin (m+1), ((m : ℝ)+1)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [feature_apply, ← sq_abs]
      have hi : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_value_le i.val z hz).trans (by linarith)) _
    _ = _ := by simp; ring

end ChebyshevFeatures

open Finset Polynomial
open scoped BigOperators

namespace ProductMoments

private noncomputable def u (x : ℝ) (n : ℕ) : ℝ := (Chebyshev.U ℝ n).eval x

private theorem u_zero (x : ℝ) : u x 0 = 1 := by simp [u]

private theorem u_one (x : ℝ) : u x 1 = 2*x := by simp [u]

private theorem recur (x : ℝ) (n : ℕ) : u x (n+2) = 2*x*u x (n+1) - u x n := by
  simp [u]

private theorem product_step (x : ℝ) (i j : ℕ) :
    u x (i+1) * u x (j+1) - u x i * u x j = u x (i+j+2) := by
  induction i generalizing j with
  | zero => simp only [Nat.zero_add, u_one, u_zero, one_mul, recur]
  | succ i ih =>
    calc
      _ = u x (i+1) * u x (j+2) - u x i * u x (j+1) := by
        rw [show i+1+1 = i+2 by omega, recur x i, recur x j]
        ring
      _ = _ := by
        have h := ih (j+1)
        convert h using 1
        congr 1
        omega

/-- A uniform bound for the nonconstant Chebyshev moments controls every entry
of the weighted Gram matrix. The diagonal main term is the total weight. -/
theorem gram_entry_bound {ι : Type*} (P : Finset ι) (w x : ι → ℝ)
    (m : ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (hm : ∀ k : ℕ, 0 < k → k ≤ 2*m →
      |∑ p ∈ P, w p * (Chebyshev.U ℝ k).eval (x p)| ≤ ε)
    (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
    |(∑ p ∈ P, w p * (Chebyshev.U ℝ i).eval (x p) * (Chebyshev.U ℝ j).eval (x p))
      - (if i = j then ∑ p ∈ P, w p else 0)| ≤ ((m:ℝ)+1)*ε := by
  let A : ℕ → ℝ := fun k => ∑ p ∈ P, w p * u (x p) k
  let G : ℕ → ℕ → ℝ := fun a b => ∑ p ∈ P, w p * u (x p) a * u (x p) b
  let W := ∑ p ∈ P, w p
  have A0 : A 0 = W := by simp [A, u_zero, W]
  have G0 (b : ℕ) : G 0 b = A b := by simp [G, A, u_zero]
  have G0' (a : ℕ) : G a 0 = A a := by simp [G, A, u_zero]
  have recursion (a b : ℕ) : G (a+1) (b+1) = G a b + A (a+b+2) := by
    dsimp [G, A]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    linear_combination w p * (product_step (x p) a b)
  have result (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
      |G a b - (if a = b then W else 0)| ≤ ((a:ℝ)+1)*ε := by
    induction a generalizing b with
    | zero =>
      rw [G0]
      rcases b with _ | b
      · simp [A0, he]
      · have hbnd := hm (b+1) (by omega) (by omega)
        change |A (b+1)| ≤ ε at hbnd
        simpa using hbnd
    | succ a ih =>
      rcases b with _ | b
      · simp only [G0', Nat.succ_ne_zero, ite_false, sub_zero]
        have h := hm (a+1) (by omega) (by omega)
        change |A (a+1)| ≤ ε at h
        refine h.trans ?_
        nlinarith [show 0 ≤ (a:ℝ) by positivity]
      · rw [recursion]
        simp only [Nat.succ.injEq]
        have h1 := ih b (by omega) (by omega)
        have h2 := hm (a+b+2) (by omega) (by omega)
        change |A (a+b+2)| ≤ ε at h2
        calc
          _ = |(G a b - (if a = b then W else 0)) + A (a+b+2)| := by ring_nf
          _ ≤ |G a b - (if a = b then W else 0)| + |A (a+b+2)| := abs_add_le _ _
          _ ≤ ((a:ℝ)+1)*ε + ε := add_le_add h1 h2
          _ = _ := by push_cast; ring
  have hcast : (i:ℝ) ≤ (m:ℝ) := by exact_mod_cast hi
  exact (result i j hi hj).trans <|
    mul_le_mul_of_nonneg_right (by linarith only [hcast]) he

end ProductMoments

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
          let F := P.filter (fun p => Nat.mod p 30 = a.val)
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

open Filter Finset
open scoped Topology

namespace HeckeDelta

noncomputable def Q (N : ℕ) : Polynomial ℂ := Polynomial.X *
  ∏ j ∈ Icc 1 N, (1 - (Polynomial.X : Polynomial ℂ) ^ j) ^ 24

private lemma fixed_uniform (f : ℂ → ℂ) :
    TendstoLocallyUniformlyOn (fun _ : ℕ => f) f atTop (Metric.ball 0 1) := by
  intro v hv x hx
  exact ⟨Set.univ, Filter.univ_mem, .of_forall fun _ y _ => refl_mem_uniformity hv⟩

private lemma Q_locally_uniform :
    TendstoLocallyUniformlyOn (fun N z => (Q N).eval z)
      (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant) atTop (Metric.ball 0 1) := by
  let E (q : ℂ) := ∏' i : ℕ, (1 - q ^ (i + 1))
  let F (N : ℕ) (q : ℂ) := ∏ i ∈ range N, (1 - q ^ (i + 1))
  have hl : TendstoLocallyUniformlyOn F E atTop (Metric.ball 0 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hc : ContinuousOn E (Metric.ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have hp (k : ℕ) : TendstoLocallyUniformlyOn (fun N q => (F N q)^k)
      (fun q => E q ^ k) atTop (Metric.ball 0 1) := by
    induction k with
    | zero => simpa using fixed_uniform (fun _ => 1)
    | succ k ih =>
      have hm := ih.mul₀ hl (hc.pow k) hc
      change TendstoLocallyUniformlyOn (fun N q => F N q ^ k * F N q)
        (fun q => E q ^ k * E q) atTop (Metric.ball 0 1) at hm
      simpa only [pow_succ] using hm
  have h := (fixed_uniform id).mul₀ (hp 24) continuousOn_id (hc.pow 24)
  apply (h.congr ?_).congr_right
  · intro q hq
    change q * (E q)^24 = _
    rw [ModularForm.discriminant_cuspFunction_eqOn hq]
    exact congrArg (q * ·) ((ModularForm.multipliable_one_sub_pow (by simpa using hq)).tprod_pow 24).symm
  · intro N q _
    change q * (F N q)^24 = (Q N).eval q
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one]
    have hi : Icc 1 N = Ico 1 (N+1) := by
      ext j
      simp only [mem_Icc, mem_Ico]
      omega
    rw [hi, Finset.prod_Ico_eq_prod_range]
    simp [F, Finset.prod_pow, Nat.add_comm]

private lemma derivatives_uniform (k : ℕ) :
    TendstoLocallyUniformlyOn (fun N z => ((Polynomial.derivative^[k]) (Q N)).eval z)
      (iteratedDeriv k (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant)) atTop
      (Metric.ball 0 1) := by
  induction k with
  | zero => simpa using Q_locally_uniform
  | succ k ih =>
    have h := ih.deriv (.of_forall fun N => (((Polynomial.derivative^[k]) (Q N))).differentiableOn) Metric.isOpen_ball
    rw [iteratedDeriv_succ]
    exact h.congr fun N z _ => by simp [Function.iterate_succ_apply', Function.comp_apply]

theorem tendsto_Q_coeff (n : ℕ) :
    Tendsto (fun N => (Q N).coeff n) atTop
      (𝓝 ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n)) := by
  have h := (derivatives_uniform n).tendsto_at (Metric.mem_ball_self (by norm_num))
  rw [UpperHalfPlane.qExpansion_coeff]
  have hh := h.const_mul (n.factorial : ℂ)⁻¹
  convert hh using 1
  funext N
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [nsmul_eq_mul, Nat.descFactorial_self, Nat.factorial_ne_zero]

end HeckeDelta

open scoped BigOperators Polynomial
open Polynomial Filter

namespace HeckeFinite

noncomputable def deltaPolynomial (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  X * ∏ j ∈ Finset.Icc 1 N, (1-X^j)^24

private theorem coeff_step {R : Type*} [CommRing R] (n N : ℕ) (h : n ≤ N) :
    (deltaPolynomial R (N+1)).coeff n = (deltaPolynomial R N).coeff n := by
  have mulstep : deltaPolynomial R (N+1) =
      deltaPolynomial R N * (1-X^(N+1))^24 := by
    rw [deltaPolynomial, Finset.prod_Icc_succ_top (by omega), deltaPolynomial, mul_assoc]
  have hdiv : (X : R[X])^(N+1) ∣ (1-X^(N+1))^24 - 1 := by
    simpa using (Commute.all (1-(X:R[X])^(N+1)) 1).sub_dvd_pow_sub_pow 24
  have ht : (X : R[X])^(N+1) ∣ deltaPolynomial R (N+1) - deltaPolynomial R N := by
    rw [mulstep, ← mul_sub_one]
    exact dvd_mul_of_dvd_right hdiv _
  have hz := X_pow_dvd_iff.mp ht n (by omega)
  simpa [sub_eq_zero, coeff_sub] using hz

theorem coeff_stable {R : Type*} [CommRing R] {n N : ℕ} (h : n ≤ N) :
    (deltaPolynomial R N).coeff n = (deltaPolynomial R n).coeff n := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hn ih => exact (coeff_step _ _ hn).trans ih

theorem coeff_eq_tau {n N : ℕ} (h : n ≤ N) :
    (deltaPolynomial ℂ N).coeff n = (FrozenHecke.tau n : ℂ) := by
  rw [coeff_stable h]
  have hm : (deltaPolynomial ℤ n).map (Int.castRingHom ℂ) = deltaPolynomial ℂ n := by
    simp [deltaPolynomial, Polynomial.map_prod]
  rw [← hm, Polynomial.coeff_map]
  rfl

theorem qExpansion_eq_frozen_tau (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n = (FrozenHecke.tau n : ℂ) := by
  apply tendsto_nhds_unique (HeckeDelta.tendsto_Q_coeff n)
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop n] with N hN
  exact (coeff_eq_tau hN).symm

end HeckeFinite

namespace FrozenHecke

open Finset Filter

private noncomputable def apWeight (a p : ℕ) : ℝ :=
  if p % 30 = a then if p.Prime then Real.log p else 0 else 0

private theorem ap_sub_le_sector (n : ℕ) (a : Fin 30) :
    (∑ p ∈ range (2*n/3+1), apWeight a.val p) -
      ∑ p ∈ range (n/3+1), apWeight a.val p ≤
        ∑ p ∈ MomentRepair.sector (primes n) label a, Real.log p := by
  classical
  let I := Ico (n/3+1) (2*n/3+1)
  let T := I.filter (fun p => p % 30 = a.val ∧ p.Prime)
  have hi : n/3+1 ≤ 2*n/3+1 := by omega
  rw [← Finset.sum_Ico_eq_sub _ hi]
  have he : (∑ p ∈ I, apWeight a.val p) = ∑ p ∈ T, Real.log p := by
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hr : p % 30 = a.val <;> by_cases hp : p.Prime <;> simp [apWeight, hr, hp]
  rw [show ∑ p ∈ Ico (n/3+1) (2*n/3+1), apWeight a.val p =
      ∑ p ∈ T, Real.log p from he]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hi, ha, hprime⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hprime⟩,
      Fin.ext ha⟩
  · intro p hp _
    have hprime : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
    exact Real.log_nonneg (by exact_mod_cast hprime.one_le)

private theorem coprime_of_sector (n : ℕ) (hn : 100 ≤ n) (a : Fin 30)
    (hne : (MomentRepair.sector (primes n) label a).Nonempty) : a.val.Coprime 30 := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hP, ha⟩ := mem_filter.mp hp
  obtain ⟨hi, hprime⟩ := mem_filter.mp hP
  have hlo := (mem_Icc.mp hi).1
  have hpc : p.Coprime 30 := hprime.coprime_iff_not_dvd.mpr
    (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 30) hd; omega)
  have hval : p % 30 = a.val := congrArg Fin.val ha
  rw [← hval, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec 30 p, Nat.gcd_comm]
  exact hpc

/-- Fixed-modulus prime number theorem on the central window, uniformly over all nonempty sectors. -/
theorem eventually_sector_mass :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ a : Fin 30, (MomentRepair.sector (primes n) label a).Nonempty →
      (n : ℝ) / 32 ≤ ∑ p ∈ MomentRepair.sector (primes n) label a, Real.log p := by
  obtain ⟨C,hC,X,hX⟩ := Conjectures.Goldbach.CosetLograngeAp 1 1
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (max 30 (512*C)))
  refine ⟨3 * (max X Y + 100), ?_⟩
  intro n hn a hne
  let l := n/3
  let u := 2*n/3
  have hlX : X ≤ l := by dsimp [l]; omega
  have hlY : Y ≤ l := by dsimp [l]; omega
  have hlu : l ≤ u := by dsimp [l,u]; omega
  have hcop := coprime_of_sector n (by omega) a hne
  have error (t : ℕ) (ht : l ≤ t) :
      |(∑ p ∈ range (t+1), apWeight a.val p) - (t : ℝ)/8| ≤ (t : ℝ)/512 := by
    have hlog : max 30 (512*C) ≤ Real.log t := hY t (hlY.trans ht)
    have h30 : 30 ≤ Real.log t := (le_max_left _ _).trans hlog
    have h512 : 512*C ≤ Real.log t := (le_max_right _ _).trans hlog
    have h := hX t (hlX.trans ht) 30 (by decide) (by simpa using h30) a.val a.isLt hcop
    have hphi : (30 : ℕ).totient = 8 := by decide
    simp only [sum_filter, hphi, Nat.cast_ofNat, pow_one] at h
    refine h.trans ?_
    apply (div_le_iff₀ (by linarith : 0 < Real.log t)).mpr
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (sub_nonneg.mpr h512)]
  have hlo := (abs_le.mp (error l le_rfl)).2
  have hup := (abs_le.mp (error u hlu)).1
  apply le_trans _ (ap_sub_le_sector n a)
  have hw : (n : ℝ) ≤ 3*(u:ℝ)-3*(l:ℝ)+2 := by
    have hnat : n + 3*l ≤ 3*u+2 := by dsimp [u,l]; omega
    have hreal : (n:ℝ)+3*(l:ℝ) ≤ 3*(u:ℝ)+2 := by exact_mod_cast hnat
    linarith
  have huN : (u : ℝ) ≤ n := by exact_mod_cast (show u ≤ n by dsimp [u]; omega)
  have hlN : (l : ℝ) ≤ n := by exact_mod_cast (show l ≤ n by dsimp [l]; omega)
  have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast (show 100 ≤ n by omega)
  change (n:ℝ)/32 ≤ (∑ p ∈ range (u+1), apWeight a.val p) -
    ∑ p ∈ range (l+1), apWeight a.val p
  linarith

/-- Each sector lies among the primes up to the full scale. -/
theorem sector_mass_le (n : ℕ) (a : Fin 30) :
    (∑ p ∈ MomentRepair.sector (primes n) label a, Real.log p) ≤ 2*(n:ℝ) := by
  have hs : MomentRepair.sector (primes n) label a ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp (mem_filter.mp hp).1
    have hu := (mem_Icc.mp hi).2
    exact Nat.mem_primesLE.mpr ⟨by omega, hp'⟩
  have hlog : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE n, Real.log p :=
      sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    _ = Chebyshev.theta n := (Chebyshev.theta_eq_sum_primesLE_log n).symm
    _ ≤ Real.log 4 * n := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _)

end FrozenHecke

open Finset Filter
open scoped BigOperators Topology

namespace HeckeSieve

private noncomputable def sg (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1+1/((p:ℝ)-2))

private theorem sg_sq (s : Finset ℕ) (H : ∀ p ∈ s, 3 ≤ p ∧ p % 2 = 1) :
    (sg s)^2 ≤ if s = ∅ then 1 else 4*(s.card:ℝ) := by
  classical
  revert H
  refine Finset.induction_on_max (motive := fun t => (∀ p ∈ t, 3 ≤ p ∧ p % 2 = 1) → (sg t)^2 ≤ if t = ∅ then 1 else 4*(t.card:ℝ)) s ?_ ?_
  · simp [sg]
  intro a t htop ih hall
  have hat : a ∉ t := fun h => (htop a h).false
  have ha := hall a (mem_insert_self ..)
  have ht (p : ℕ) (hp : p ∈ t) := hall p (mem_insert_of_mem hp)
  have ha3 : (3:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha.1
  have hden : 0 < (a:ℝ)-2 := by linarith
  have cardlim : t.card ≤ a/2-1 := by
    have hh : t.card ≤ (Icc 1 (a/2-1)).card := by
      apply Finset.card_le_card_of_injOn (fun p => p/2)
      · intro p hp
        have hh := ht p hp
        have hlt := htop p hp
        change p / 2 ∈ Icc 1 (a/2-1)
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro p hp q hq heq
        have hh := ht p hp
        change p/2 = q/2 at heq
        have hq' := ht q hq
        omega
    simpa using hh
  have hane : 2*t.card + 3 ≤ a := by omega
  have hs : sg (insert a t) = (1+1/((a:ℝ)-2)) * sg t := by
    simp [sg, hat]
  rw [hs, mul_pow, ite_eq_right (Finset.insert_nonempty _ _).ne_empty, card_insert_of_notMem hat]
  by_cases hte : t = ∅
  · subst t
    simp only [sg, prod_empty, one_pow, mul_one, card_empty, zero_add, Nat.cast_one]
    have h1 : 1 ≤ (a:ℝ)-2 := by linarith
    have hrec : 1/((a:ℝ)-2) ≤ 1 := (div_le_one hden).2 h1
    have hpos : 0 ≤ 1/((a:ℝ)-2) := by positivity
    nlinarith [sq_nonneg (1-1/((a:ℝ)-2)), mul_nonneg hpos (sub_nonneg.mpr hrec)]
  · have hold := ih ht
    rw [ite_eq_right hte] at hold
    have hk : 0 ≤ (t.card:ℝ) := by positivity
    have hc : 2*(t.card:ℝ) + 1 ≤ (a:ℝ)-2 := by
      have hcast : 2*(t.card:ℝ)+3 ≤ (a:ℝ) := by exact_mod_cast hane
      linarith
    have hcut : 1 / ((a:ℝ)-2) ≤ 1 / (2*(t.card:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) hc
    have hsq : (1+1/((a:ℝ)-2))^2 ≤ (1+1/(2*(t.card:ℝ)+1))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    refine (mul_le_mul hsq hold (sq_nonneg _) (by positivity)).trans ?_
    push_cast
    field_simp
    nlinarith

private theorem sg_bound {n : ℕ} (hn : 0 < n) :
    sg (n.primeFactors.filter (fun p => 2<p)) ^ 2 ≤ 4 * (Real.log n / Real.log 2 + 1) := by
  let s := n.primeFactors.filter (fun p => 2<p)
  have hs := sg_sq s (fun p hp => by
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨b, hb'⟩ := (Nat.prime_of_mem_primeFactors ha).odd_of_ne_two (by omega)
    exact ⟨by omega, by omega⟩)
  have pow_le : 2^s.card ≤ n := by
    calc
      2^s.card = ∏ _p ∈ s, 2 := by simp
      _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega)
      _ ≤ ∏ p ∈ n.primeFactors, p := Nat.le_of_dvd (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
      _ ≤ n := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hc : (s.card:ℝ)*Real.log 2 ≤ Real.log n := by
    have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^s.card)
      (by exact_mod_cast pow_le : (2:ℝ)^s.card ≤ n)
    simpa only [Real.log_pow] using hlog
  have hr : (s.card:ℝ) ≤ Real.log n / Real.log 2 := (le_div_iff₀ (Real.log_pos (by norm_num))).2 hc
  change sg s ^ 2 ≤ _
  split at hs <;> linarith [show 0 ≤ (s.card:ℝ) by positivity]

private noncomputable def wt (p : ℕ) := if p.Prime then Real.log (p:ℝ) else 0

private def center (n : ℕ) :=
  (range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n)

private noncomputable def centralSum (n : ℕ) :=
  ∑ p ∈ center n, wt p * wt (n-p)

def bad (n : ℕ) (a : Fin 30) :=
  MomentRepair.paired (FrozenHecke.primes n) (fun p => n-p)
    (MomentRepair.sector (FrozenHecke.primes n) FrozenHecke.label a)

private theorem wt_nonneg (p : ℕ) : 0 ≤ wt p := by
  unfold wt
  split
  · next h => exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

private theorem bad_log_le (n : ℕ) (hn : 9 ≤ n) (a : Fin 30) :
    (∑ p ∈ bad n a, Real.log (p:ℝ)) * Real.log n ≤ 2*centralSum n := by
  have mem_bad (p : ℕ) (hp : p ∈ bad n a) :
      p ∈ FrozenHecke.primes n ∧ n-p ∈ FrozenHecke.primes n := by
    have hb := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp hb.1).1,hb.2⟩
  have member (p : ℕ) (hp : p ∈ FrozenHecke.primes n) :
      n ≤ 3*p ∧ 3*p ≤ 2*n ∧ p.Prime := by
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    have hs := Finset.mem_Icc.mp hi
    exact ⟨by omega, by omega, hp⟩
  have sub : bad n a ⊆ center n := by
    intro p hp
    obtain ⟨h1,h2,-⟩ := member p (mem_bad p hp).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h1,h2⟩
  have hsum : (∑ p ∈ bad n a, wt p * wt (n-p)) ≤ centralSum n :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => mul_nonneg (wt_nonneg _) (wt_nonneg _))
  calc
    _ ≤ ∑ p ∈ bad n a, 2*(wt p * wt (n-p)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpi,hqi⟩ := mem_bad p hp
      obtain ⟨-, -, hpr⟩ := member p hpi
      obtain ⟨hN, -, hqr⟩ := member (n-p) hqi
      have hq : 3 ≤ n-p := by omega
      have hsq : n ≤ (n-p)^2 := hN.trans (by nlinarith [Nat.mul_le_mul_right (n-p) hq])
      have hl := Real.log_le_log (show 0 < (n:ℝ) by positivity)
        (by exact_mod_cast hsq : (n:ℝ) ≤ ((n-p:ℕ):ℝ)^2)
      rw [Real.log_pow] at hl
      change Real.log (n:ℝ) ≤ 2 * Real.log ((n-p:ℕ):ℝ) at hl
      simp only [wt, hpr, hqr, ite_true]
      have hpos : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      nlinarith only [mul_le_mul_of_nonneg_left hl hpos]
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

/-- The frozen deletion budget holds for every residue class at all sufficiently
large even scales. The sole community input is the central binary upper sieve. -/
theorem eventual_bad_budget_scaled (C : ℝ) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n → ∀ a : Fin 30,
    C*(((2*FrozenHecke.degree n:ℕ):ℝ)+1)^3 *
      (∑ p ∈ bad n a, Real.log (p:ℝ)) ≤ (n:ℝ)/64 := by
  obtain ⟨K,hK,N,hN⟩ := Conjectures.Goldbach.CentralSieveUpper
  let z (n : ℕ) := (Real.log (n:ℝ))^(1/8:ℝ)
  have hzInf : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/8:ℝ))).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hzInf.eventually_ge_atTop (max 1 (13824*C*K)))
  refine ⟨max 9 (max N N₀),?_⟩
  intro n hn he a
  have hn9 : 9 ≤ n := by omega
  have hnz : 0 < n := by omega
  have hnt : 0 ≤ (n:ℝ) := by positivity
  have hL : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hz1 : 1 ≤ z n := (le_max_left _ _).trans (hN₀ n (by omega))
  have hzK : 13824*C*K ≤ z n := (le_max_right _ _).trans (hN₀ n (by omega))
  have hzpos : 0 < z n := by linarith
  have hz8 : z n ^ 8 = Real.log (n:ℝ) := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
    norm_num
  have hlarge : 1 ≤ Real.log (n:ℝ) := by
    rw [← hz8]
    exact one_le_pow₀ hz1
  let S := sg (n.primeFactors.filter (fun p => 2<p))
  have hS : S ≤ 4 * z n ^ 4 := by
    have hh := sg_bound hnz
    change S^2 ≤ _ at hh
    have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
      norm_num at h ⊢
      linarith only [h]
    have hdiv : Real.log (n:ℝ) / Real.log 2 ≤ 2 * Real.log (n:ℝ) := by
      apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
      nlinarith only [mul_le_mul_of_nonneg_right h2 hL]
    have hsmall : S ^ 2 ≤ (4*z n^4)^2 := by
      nlinarith only [hh, hdiv, hlarge, hz8]
    exact (le_abs_self S).trans ((sq_le_sq₀ (abs_nonneg S) (by positivity)).mp (by simpa using hsmall))
  let B := ∑ p ∈ bad n a, Real.log (p:ℝ)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun p hp => by
    have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
    exact Real.log_nonneg (by exact_mod_cast Nat.Prime.one_le hp'))
  have hSieve := hN n (by omega) he
  change centralSum n ≤ K*(n:ℝ)*S at hSieve
  have hc := bad_log_le n hn9 a
  change B*Real.log (n:ℝ) ≤ 2*centralSum n at hc
  have hB4 : B*(z n)^4 ≤ 8*K*n := by
    apply le_of_mul_le_mul_right (a := (z n)^4) _ (by positivity)
    have hKS := mul_le_mul_of_nonneg_left hS (show 0 ≤ K*(n:ℝ) by positivity)
    rw [← hz8] at hc
    nlinarith only [hc, hSieve, hKS]
  have hd : (FrozenHecke.degree n:ℝ) ≤ z n := Nat.floor_le (by positivity : 0 ≤ z n)
  have horder : (((2*FrozenHecke.degree n:ℕ):ℝ)+1)^3 ≤ (3*z n)^3 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  change C*(_+1)^3*B ≤ _
  calc
    _ ≤ 27*C*z n^3*B := by
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right horder hB) hC.le]
    _ ≤ (n:ℝ)/64 := by
      apply le_of_mul_le_mul_right (a := z n) _ hzpos
      have hscale := mul_le_mul_of_nonneg_right hzK hnt
      nlinarith only [mul_le_mul_of_nonneg_left hB4 (show 0 ≤ 27*C by positivity), hscale]

theorem eventual_bad_budget : ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n → ∀ a : Fin 30,
    2*(((2*FrozenHecke.degree n:ℕ):ℝ)+1)^3 *
      (∑ p ∈ bad n a, Real.log (p:ℝ)) ≤ (n:ℝ)/64 :=
  eventual_bad_budget_scaled 2 (by norm_num)

end HeckeSieve

open Finset
open scoped BigOperators

namespace TwistInput

variable {ι : Type*}

noncomputable def twist {q : ℕ} (S : Finset ι) (tag : ι → ℕ) (w : ι → ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ := ∑ t ∈ S, χ (tag t : ZMod q) * (w t : ℂ)

/-- Fourier inversion of a finite real measure at any reduced residue class. -/
theorem orthogonality {q : ℕ} [NeZero q] (S : Finset ι) (tag : ι → ℕ) (w : ι → ℝ)
    (a : Fin q) (ha : a.val.Coprime q) :
    ∑ χ : DirichletCharacter ℂ q, χ (a.val : ZMod q)⁻¹ * twist S tag w χ =
      (q.totient:ℂ) * ((∑ t ∈ S.filter (fun t => tag t % q = a.val), w t : ℝ):ℂ) := by
  classical
  have hu := (ZMod.isUnit_iff_coprime a.val q).mpr ha
  have residue (t : ι) : (a.val:ZMod q) = (tag t:ZMod q) ↔ tag t % q = a.val := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.isLt]
    exact eq_comm
  unfold twist
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, residue]
  simp only [Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  split_ifs <;> simp

/-- If every character twist is bounded by ε, every reduced class is bounded
by the same ε. The number of characters cancels exactly against Euler's totient. -/
theorem class_bound {q : ℕ} [NeZero q] (S : Finset ι) (tag : ι → ℕ) (w : ι → ℝ)
    (a : Fin q) (ha : a.val.Coprime q) (ε : ℝ)
    (ht : ∀ χ : DirichletCharacter ℂ q, ‖twist S tag w χ‖ ≤ ε) :
    |∑ t ∈ S.filter (fun t => tag t % q = a.val), w t| ≤ ε := by
  classical
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  apply le_of_mul_le_mul_left (a := (q.totient:ℝ)) _ hp
  calc
    _ = ‖(q.totient:ℂ) * ((∑ t ∈ S.filter (fun t => tag t % q = a.val), w t : ℝ):ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (a.val:ZMod q)⁻¹ * twist S tag w χ‖ :=
      congrArg norm (orthogonality S tag w a ha).symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ (a.val:ZMod q)⁻¹ * twist S tag w χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, ε := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (ht χ)
    _ = _ := by simp [hc]

open FrozenHecke

noncomputable def primeWeight (k p : ℕ) : ℝ :=
  Real.log (p:ℝ) * (Polynomial.Chebyshev.U ℝ k).eval (x p)

def TwistedThrough (n limit : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ limit →
    ∀ χ : DirichletCharacter ℂ 30,
      ‖twist (primes n) id (primeWeight k) χ‖ ≤ errorBudget n

/-- Fixed-modulus character bounds on the central interval yield the remaining
positive-moment hypothesis of the exact frozen target. -/
theorem sector_moments_through {n limit : ℕ} (hn : 100 ≤ n) (ht : TwistedThrough n limit)
    (a : Fin 30) (hne : (MomentRepair.sector (primes n) label a).Nonempty)
    (k : ℕ) (hk : 0 < k) (hk' : k ≤ limit) :
    |∑ p ∈ MomentRepair.sector (primes n) label a,
      Real.log (p:ℝ) * (Polynomial.Chebyshev.U ℝ k).eval (x p)| ≤ errorBudget n := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hP, ha⟩ := mem_filter.mp hp
  obtain ⟨hi, hpr⟩ := mem_filter.mp hP
  have hlo := (mem_Icc.mp hi).1
  have hpc : p.Coprime 30 := hpr.coprime_iff_not_dvd.mpr
    (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 30) hd; omega)
  have hval : p % 30 = a.val := congrArg Fin.val ha
  have hc : a.val.Coprime 30 := by
    rw [← hval, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec 30 p, Nat.gcd_comm]
    exact hpc
  have hs : MomentRepair.sector (primes n) label a =
      (primes n).filter (fun p => id p % 30 = a.val) := by
    ext p
    simp [MomentRepair.sector, label, Fin.ext_iff]
  rw [hs]
  exact class_bound (primes n) id (primeWeight k) a hc (errorBudget n) (ht k hk hk')

/-- Discrete Abel summation on a closed natural-number window. Only the
unweighted global prefixes from the left endpoint through one past the right are used. -/
theorem weighted_window_of_prefix (g : ℕ → ℂ) (f : ℕ → ℝ) {l r : ℕ}
    (hlr : l ≤ r) (hf0 : 0 ≤ f l) (hmono : MonotoneOn f (Set.Icc l r)) (B : ℝ)
    (hb : ∀ t ∈ Icc l (r+1), ‖∑ p ∈ range t, g p‖ ≤ B) :
    ‖∑ p ∈ Icc l r, f p • g p‖ ≤ 2*f r*B := by
  let G (t : ℕ) := ∑ p ∈ range t, g p
  have fm : f l ≤ f r := hmono ⟨le_rfl,hlr⟩ ⟨hlr,le_rfl⟩ hlr
  have hf (i : ℕ) (hi : i ∈ Ico l r) : 0 ≤ f (i+1) - f i := by
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
    exact sub_nonneg.mpr (hmono ⟨h1,h2.le⟩ ⟨by omega,by omega⟩ (by omega))
  have hrange : Icc l r = Ico l (r+1) := by ext p; simp
  rw [hrange, Finset.sum_Ico_by_parts f g (show l < r+1 by omega)]
  simp only [Nat.add_sub_cancel]
  change ‖f r • G (r+1) - f l • G l - ∑ i ∈ Ico l r, (f (i+1)-f i) • G (i+1)‖ ≤ _
  have hb' (i : ℕ) (hi : i ∈ Ico l r) : ‖G (i+1)‖ ≤ B := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact hb _ (mem_Icc.mpr ⟨by omega, by omega⟩)
  have ht : ‖∑ i ∈ Ico l r, (f (i+1)-f i) • G (i+1)‖ ≤ (f r-f l)*B := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_Ico_sub f hlr, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf i hi)]
    exact mul_le_mul_of_nonneg_left (hb' _ hi) (hf _ hi)
  have hleft : ‖f l • G l‖ ≤ f l*B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hf0]
    exact mul_le_mul_of_nonneg_left (hb _ (mem_Icc.mpr ⟨le_rfl,by omega⟩)) hf0
  have hright : ‖f r • G (r+1)‖ ≤ f r*B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0.trans fm)]
    exact mul_le_mul_of_nonneg_left (hb _ (mem_Icc.mpr ⟨by omega,le_rfl⟩)) (hf0.trans fm)
  calc
    _ ≤ ‖f r • G (r+1) - f l • G l‖ + ‖∑ i ∈ Ico l r, (f (i+1)-f i) • G (i+1)‖ := norm_sub_le _ _
    _ ≤ (‖f r • G (r+1)‖ + ‖f l • G l‖) + (f r-f l)*B := add_le_add (norm_sub_le _ _) ht
    _ ≤ _ := by nlinarith only [hleft,hright]

/-- The unweighted sum over primes below a cutoff in Thorner's Proposition 6.2. -/
noncomputable def coeff (χ : DirichletCharacter ℂ 30) (k p : ℕ) : ℂ :=
  if p.Prime then χ (p:ZMod 30) * (((Polynomial.Chebyshev.U ℝ k).eval (x p):ℝ):ℂ) else 0

def PrefixThrough (n limit : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ limit → ∀ χ : DirichletCharacter ℂ 30,
    ∀ t ∈ Icc ((n+2)/3) (2*n/3+1), ‖∑ p ∈ range t, coeff χ k p‖ ≤
      errorBudget n / (2*Real.log n)

theorem twisted_through_of_prefix {n limit : ℕ} (hn : 100 ≤ n) (H : PrefixThrough n limit) :
    TwistedThrough n limit := by
  intro k hk hk' χ
  let l := (n+2)/3
  let r := 2*n/3
  let B := errorBudget n / (2*Real.log n)
  have hlr : l ≤ r := by dsimp [l,r]; omega
  have hl : 1 ≤ l := by dsimp [l]; omega
  have hr : r ≤ n := by dsimp [r]; omega
  have hpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hB : 0 ≤ B := by unfold B errorBudget; positivity
  have hw := weighted_window_of_prefix (coeff χ k) (fun t => Real.log (t:ℝ))
    hlr (Real.log_nonneg (by exact_mod_cast hl)) (by
      intro t ht s hs hts
      exact Real.log_le_log (by exact_mod_cast (show 0<t by have := ht.1; omega))
        (by exact_mod_cast hts)) B (H k hk hk' χ)
  have identical : twist (primes n) id (primeWeight k) χ =
      ∑ p ∈ Icc l r, Real.log (p:ℝ) • coeff χ k p := by
    unfold twist primes
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : p.Prime
    · simp [h, coeff, primeWeight, Complex.real_smul, mul_left_comm]
    · simp [h, coeff]
  rw [identical]
  calc
    _ ≤ 2*Real.log r * B := hw
    _ ≤ 2*Real.log n * B := by
      have hlog := Real.log_le_log (show 0 < (r:ℝ) by exact_mod_cast (by omega : 0 < r))
        (show (r:ℝ) ≤ (n:ℝ) by exact_mod_cast hr)
      exact mul_le_mul_of_nonneg_right (by linarith) hB
    _ = _ := by unfold B; field_simp

abbrev PrefixAt (n : ℕ) := PrefixThrough n (2 * order n)
abbrev TwistedAt (n : ℕ) := TwistedThrough n (2 * order n)

theorem twisted_of_prefix {n : ℕ} (hn : 100 ≤ n) (H : PrefixAt n) : TwistedAt n :=
  twisted_through_of_prefix hn H

theorem sector_moments_of_twisted {n : ℕ} (hn : 100 ≤ n) (ht : TwistedAt n)
    (a : Fin 30) (hne : (MomentRepair.sector (primes n) label a).Nonempty)
    (k : ℕ) (hk : 0 < k) (hk' : k ≤ 2*order n) :
    |∑ p ∈ MomentRepair.sector (primes n) label a,
      Real.log (p:ℝ) * (Polynomial.Chebyshev.U ℝ k).eval (x p)| ≤ errorBudget n :=
  sector_moments_through hn ht a hne k hk hk'

end TwistInput

open scoped BigOperators
open Finset ChebyshevFeatures

namespace HeckeFourth

private theorem recurrence (j : ℕ) (z : ℝ) :
    value (j+2) z = 2*z*value (j+1) z - value j z := by
  simp [value, Nat.cast_add]

private theorem product_difference (i j : ℕ) (z : ℝ) :
    value (i+1) z * value (j+1) z - value i z * value j z = value (i+j+2) z := by
  induction i generalizing j with
  | zero =>
    simp only [Nat.zero_add, recurrence]
    simp [value]
  | succ i ih =>
    calc
      _ = value (i+1) z * value (j+2) z - value i z * value (j+1) z := by
        rw [show i+1+1 = i+2 by omega, recurrence i z, recurrence j z]
        ring
      _ = _ := by
        have h := ih (j+1)
        convert h using 1
        congr 1
        omega

private theorem square_sum (i : ℕ) (z : ℝ) :
    value i z ^ 2 = ∑ r ∈ range (i+1), value (2*r) z := by
  induction i with
  | zero => simp [value]
  | succ i ih =>
    rw [sum_range_succ, ← ih]
    have h := product_difference i i z
    rw [show i+i+2 = 2*(i+1) by omega] at h
    nlinarith only [h]

/-- A bound for fourth moments without any pointwise bound on the real arguments. -/
theorem feature_fourth_bound {ι : Type*} (P : Finset ι) (w x : ι → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (m : ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (hm : ∀ k : ℕ, 0 < k → k ≤ 4*m →
      |∑ p ∈ P, w p * (Polynomial.Chebyshev.U ℝ k).eval (x p)| ≤ ε) :
    (∑ p ∈ P, w p * ‖feature m (x p)‖^4) ≤
      ((m:ℝ)+1)^3*(∑ p ∈ P, w p) + 2*((m:ℝ)+1)^5*ε := by
  classical
  let W := ∑ p ∈ P, w p
  let M : ℝ := (m:ℝ)+1
  have hw0 : 0 ≤ W := Finset.sum_nonneg hw
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have one (i : Fin (m+1)) :
      (∑ p ∈ P, w p * value i.val (x p)^4) ≤ M*W + 2*M^3*ε := by
    let R := Fin (i.val+1)
    let G (r s : R) := ∑ p ∈ P, w p * value (2*r.val) (x p) * value (2*s.val) (x p)
    have hsum (z : ℝ) : value i.val z ^ 2 = ∑ r : R, value (2*r.val) z := by
      exact (square_sum i.val z).trans
        (Fin.sum_univ_eq_sum_range (fun r => value (2*r) z) (i.val+1)).symm
    have hentry (r s : R) : G r s ≤ (if r=s then W else 0) + 2*M*ε := by
      have b := ProductMoments.gram_entry_bound P w x (2*m) ε he
        (fun k hk hk' => hm k hk (by omega)) (2*r.val) (2*s.val)
        (by have hr := r.isLt; have hi := i.isLt; omega)
        (by have hs := s.isLt; have hi := i.isLt; omega)
      have eq : 2*r.val = 2*s.val ↔ r = s := by
        rw [Fin.ext_iff]; omega
      change |G r s - (if 2*r.val = 2*s.val then W else 0)| ≤ ((2*m:ℕ)+1:ℝ)*ε at b
      simp only [eq] at b
      have ub := (abs_le.mp b).2
      push_cast at ub
      dsimp [M]
      nlinarith only [he, ub]
    have hexp : (∑ p ∈ P, w p * value i.val (x p)^4) = ∑ r : R, ∑ s : R, G r s := by
      calc
        _ = ∑ p ∈ P, ∑ r : R, ∑ s : R, w p * value (2*r.val) (x p) * value (2*s.val) (x p) := by
          apply sum_congr rfl
          intro p _
          rw [show value i.val (x p)^4 = (value i.val (x p)^2)^2 by ring, hsum, pow_two]
          simp only [sum_mul, mul_sum, mul_assoc]
          simp_rw [mul_comm (value _ (x p)) (value _ (x p))]
        _ = ∑ r : R, ∑ p ∈ P, ∑ s : R, w p * value (2*r.val) (x p) * value (2*s.val) (x p) :=
          Finset.sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro r _
          exact Finset.sum_comm
    rw [hexp]
    have hiM : (i.val:ℝ) + 1 ≤ M := by
      dsimp [M]; exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)
    calc
      _ ≤ ∑ r : R, ∑ s : R, ((if r=s then W else 0) + 2*M*ε) :=
        Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun s _ => hentry r s))
      _ = ((i.val:ℝ)+1)*W + ((i.val:ℝ)+1)^2*(2*M*ε) := by
        simp [sum_add_distrib, R]
        ring
      _ ≤ M*W + 2*M^3*ε := by
        have hs := pow_le_pow_left₀ (show 0 ≤ (i.val:ℝ)+1 by positivity) hiM 2
        have hq := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*M*ε by positivity)
        nlinarith only [hq, mul_le_mul_of_nonneg_right hiM hw0]
  calc
    _ ≤ ∑ p ∈ P, ∑ i : Fin (m+1), M*(w p * value i.val (x p)^4) := by
      apply sum_le_sum
      intro p hp
      have hc := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (m+1))))
          (f := fun i => value i.val (x p)^2)
      simp only [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
        ← pow_mul] at hc
      have hn : ‖feature m (x p)‖^2 = ∑ i : Fin (m+1), value i.val (x p)^2 := by
        simp [EuclideanSpace.real_norm_sq_eq, feature_apply]
      rw [show ‖feature m (x p)‖^4 = (‖feature m (x p)‖^2)^2 by ring, hn]
      calc
        _ ≤ w p * (M * ∑ i : Fin (m+1), value i.val (x p)^4) :=
          mul_le_mul_of_nonneg_left hc (hw p hp)
        _ = _ := by simp only [mul_sum]; apply sum_congr rfl; intro; intros; ring
    _ = ∑ i : Fin (m+1), M * ∑ p ∈ P, w p * value i.val (x p)^4 := by
      rw [Finset.sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ _i : Fin (m+1), M * (M*W + 2*M^3*ε) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (one i) hM)
    _ = _ := by simp [M, W]; ring

end HeckeFourth

open scoped BigOperators InnerProductSpace

namespace MomentRepair

variable {ι α E : Type*} [DecidableEq ι] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Restore a sector after discarding its forbidden points and its oversized feature vectors. -/
theorem repair_clipped (F B : Finset ι) (hBF : B ⊆ F) (u : ι → E) (w : ι → ℝ)
    (L M : ℝ) (hL : 0 < L) (hM : 0 < M) (hw : ∀ i ∈ F, 0 ≤ w i)
    (hframe : ∀ v : E, L * ‖v‖^2 ≤ ∑ i ∈ F, w i * ⟪u i,v⟫_ℝ^2)
    (hbudget : M^2 * (∑ i ∈ B, w i) + (∑ i ∈ F, w i * ‖u i‖^4)/M^2 ≤ L/2) :
    ∃ g : ι → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 2) ∧ (∀ i ∉ F, g i = 0) ∧
      (∀ i ∈ B, g i = 0) ∧
      ∑ i ∈ F, (g i * w i) • u i = ∑ i ∈ F, w i • u i := by
  classical
  let keep (i : ι) := i ∉ B ∧ ‖u i‖ ≤ M
  let S := F.filter keep
  let T := F.filter (fun i => ¬keep i)
  have hs : S ⊆ F := Finset.filter_subset _ _
  have ht : T ⊆ F := Finset.filter_subset _ _
  let c (i : ι) : ℝ := (if i ∈ B then w i else 0)*M^2 + w i * ‖u i‖^4/M^2
  have hc (i : ι) (hi : i ∈ F) : 0 ≤ c i := by
    have := hw i hi
    dsimp [c]
    split_ifs <;> positivity
  have hsum : (∑ i ∈ T, c i) ≤ L/2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ht (fun i hi _ => hc i hi)).trans ?_
    have hfilter : F.filter (fun i => i ∈ B) = B := by
      ext i
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨hBF h,h⟩⟩
    simp only [c, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      ← Finset.sum_filter, hfilter]
    linarith only [hbudget]
  have controls (i : ι) (hi : i ∈ T) :
      w i * ‖u i‖^2 ≤ c i ∧ M * (w i * ‖u i‖) ≤ c i := by
    have hwi := hw i (ht hi)
    have hr := norm_nonneg (u i)
    by_cases small : ‖u i‖ ≤ M
    · have hb : i ∈ B := by
        by_contra hb
        exact (Finset.mem_filter.mp hi).2 ⟨hb,small⟩
      have h1 := mul_self_le_mul_self hr small
      have h2 := mul_le_mul_of_nonneg_left small hM.le
      have htail : 0 ≤ w i * ‖u i‖^4 / M^2 := by positivity
      simp only [c, hb, ite_true]
      constructor
      · nlinarith only [htail, mul_le_mul_of_nonneg_left h1 hwi]
      · nlinarith only [htail, mul_le_mul_of_nonneg_left h2 hwi]
    · have large : M ≤ ‖u i‖ := le_of_lt (lt_of_not_ge small)
      have h1 : ‖u i‖^2 ≤ ‖u i‖^4 / M^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
        have h := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hM.le large)
          (sq_nonneg ‖u i‖)
        nlinarith only [h]
      have h2 := mul_le_mul_of_nonneg_right large hr
      have hbase : 0 ≤ (if i ∈ B then w i else 0) * M^2 := by split_ifs <;> positivity
      have hbig := mul_le_mul_of_nonneg_left h1 hwi
      rw [← mul_div_assoc] at hbig
      dsimp only [c]
      constructor
      · linarith only [hbase, hbig]
      · nlinarith only [hbase, hbig, mul_le_mul_of_nonneg_left h2 hwi]
  have frameS (v : E) : L/2 * ‖v‖^2 ≤ ∑ i ∈ S, w i * ⟪u i,v⟫_ℝ^2 := by
    have hT : (∑ i ∈ T, w i * ⟪u i,v⟫_ℝ^2) ≤ (∑ i ∈ T, c i)*‖v‖^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have habs := abs_real_inner_le_norm (u i) v
      have hsq : ⟪u i,v⟫_ℝ^2 ≤ ‖u i‖^2 * ‖v‖^2 := by
        have hh := mul_self_le_mul_self (abs_nonneg _) habs
        nlinarith only [hh, sq_abs ⟪u i,v⟫_ℝ]
      have hwi := hw i (ht hi)
      nlinarith only [mul_le_mul_of_nonneg_left hsq hwi,
        mul_le_mul_of_nonneg_right (controls i hi).1 (sq_nonneg ‖v‖)]
    have h : L * ‖v‖^2 ≤ (∑ i ∈ S, w i * ⟪u i,v⟫_ℝ^2) + ∑ i ∈ T, w i * ⟪u i,v⟫_ℝ^2 :=
      (hframe v).trans_eq (Finset.sum_filter_add_sum_filter_not F keep _).symm
    nlinarith only [hT, h, mul_le_mul_of_nonneg_right hsum (sq_nonneg ‖v‖)]
  have momentT : M * ‖∑ i ∈ T, w i • u i‖ ≤ L/2 := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hM.le).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i hi => ?_)).trans hsum
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i (ht hi))]
    exact (controls i hi).2
  obtain ⟨g, gb, gz, ge⟩ := repair S u w (∑ i ∈ T, w i • u i)
    (L/2) M (by linarith) hM.le frameS (fun i hi => (Finset.mem_filter.mp hi).2.2) momentT
  refine ⟨g, gb, fun i hi => gz i (fun h => hi (hs h)), ?_, ?_⟩
  · intro i hi
    exact gz i (fun h => (Finset.mem_filter.mp h).2.1 hi)
  · have restrict : (∑ i ∈ S, (g i * w i) • u i) = ∑ i ∈ F, (g i * w i) • u i := by
      exact Finset.sum_subset hs (fun i _ hi => by simp [gz i hi])
    exact restrict.symm.trans (ge.trans (Finset.sum_filter_add_sum_filter_not F keep _))

/-- Use the fourth moment separately on each residue class and assemble one global weight. -/
theorem repair_clipped_partition_varying (P : Finset ι) (label : ι → α) (partner : ι → ι)
    (u : ι → E) (w : ι → ℝ) (L M : α → ℝ)
    (hL : ∀ a, (sector P label a).Nonempty → 0 < L a)
    (hM : ∀ a, (sector P label a).Nonempty → 0 < M a)
    (hw : ∀ i ∈ P, 0 ≤ w i)
    (hframe : ∀ a, (sector P label a).Nonempty → ∀ v : E,
      L a * ‖v‖ ^ 2 ≤ ∑ i ∈ sector P label a, w i * ⟪u i, v⟫_ℝ ^ 2)
    (hbudget : ∀ a, (sector P label a).Nonempty →
      (M a)^2 * (∑ i ∈ paired P partner (sector P label a), w i) +
        (∑ i ∈ sector P label a, w i * ‖u i‖^4)/(M a)^2 ≤ L a/2) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 2) ∧ (∀ i ∉ P, h i = 0) ∧
      (∀ i ∈ P, h i * h (partner i) = 0) ∧ ∀ a,
        (∑ i ∈ sector P label a, (h i * w i) • u i) =
          ∑ i ∈ sector P label a, w i • u i := by
  classical
  let F := sector P label
  have sub (a : α) : F a ⊆ P := Finset.filter_subset _ _
  have each (a : α) : ∃ g : ι → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 2) ∧
      (∀ i ∉ F a, g i = 0) ∧ (∀ i ∈ paired P partner (F a), g i = 0) ∧
      ∑ i ∈ F a, (g i * w i) • u i = ∑ i ∈ F a, w i • u i := by
    by_cases hn : (F a).Nonempty
    · exact repair_clipped (F a) (paired P partner (F a)) (Finset.filter_subset _ _)
        u w (L a) (M a) (hL a hn) (hM a hn) (fun i hi => hw i (sub a hi))
        (hframe a hn) (hbudget a hn)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      exact ⟨fun _ => 0, fun _ => ⟨le_rfl, by norm_num⟩, fun _ _ => rfl,
        fun _ _ => rfl, by simp [he]⟩
  choose g gb gout gpair gsum using each
  refine ⟨fun i => g (label i) i, fun i => gb _ _, ?_, ?_, ?_⟩
  · intro i hi
    exact gout _ _ (fun h => hi (sub _ h))
  · intro i hi
    by_cases hp : partner i ∈ P
    · have hF : i ∈ F (label i) := Finset.mem_filter.mpr ⟨hi,rfl⟩
      have hz := gpair (label i) i (Finset.mem_filter.mpr ⟨hF,hp⟩)
      simp [hz]
    · have hz := gout (label (partner i)) (partner i) (fun h => hp (sub _ h))
      simp [hz]
  · intro a
    refine (Finset.sum_congr rfl ?_).trans (gsum a)
    intro i hi
    have he : label i = a := (Finset.mem_filter.mp hi).2
    simp [he]

theorem repair_clipped_partition (P : Finset ι) (label : ι → α) (partner : ι → ι)
    (u : ι → E) (w : ι → ℝ) (L M : ℝ) (hL : 0 < L) (hM : 0 < M)
    (hw : ∀ i ∈ P, 0 ≤ w i)
    (hframe : ∀ a, (sector P label a).Nonempty → ∀ v : E,
      L * ‖v‖ ^ 2 ≤ ∑ i ∈ sector P label a, w i * ⟪u i, v⟫_ℝ ^ 2)
    (hbudget : ∀ a, (sector P label a).Nonempty →
      M^2 * (∑ i ∈ paired P partner (sector P label a), w i) +
        (∑ i ∈ sector P label a, w i * ‖u i‖^4)/M^2 ≤ L/2) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ 2) ∧ (∀ i ∉ P, h i = 0) ∧
      (∀ i ∈ P, h i * h (partner i) = 0) ∧ ∀ a,
        (∑ i ∈ sector P label a, (h i * w i) • u i) =
          ∑ i ∈ sector P label a, w i • u i :=
  repair_clipped_partition_varying P label partner u w (fun _ => L) (fun _ => M)
    (fun _ _ => hL) (fun _ _ => hM) hw hframe hbudget

end MomentRepair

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

open Filter Finset
open scoped BigOperators

namespace ThornerRange

/-- An unweighted prime number theorem for growing symmetric powers and the eight
Dirichlet characters modulo thirty. -/
def ThornerEstimate : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, ∀ j : ℕ, 0 < j → (j:ℝ)^8 ≤ 16^8 * Real.log t →
    ∀ χ : DirichletCharacter ℂ 30, ‖∑ p ∈ range t, TwistInput.coeff χ j p‖ ≤
      (t:ℝ)/(Real.log t)^2

theorem prefix_of_estimate (H : ThornerEstimate) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n → TwistInput.PrefixThrough n (4*FrozenHecke.order n) := by
  obtain ⟨T, hT⟩ := H
  let z (n : ℕ) := (Real.log (n:ℝ))^(1/8:ℝ)
  have hzInf : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/8:ℝ))).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hzInf.eventually_ge_atTop 16)
  refine ⟨max 9 (max (3*T) N), ?_⟩
  intro n hn _ j hj hjm χ t ht
  obtain ⟨htlo,hthi⟩ := mem_Icc.mp ht
  have ht3 : 3 ≤ t := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : (t:ℝ) ≤ n := by exact_mod_cast (show t ≤ n by omega)
  have hnt : (n:ℝ) ≤ 3*t := by exact_mod_cast (show n ≤ 3*t by omega)
  have ht3' : 3 ≤ (t:ℝ) := by exact_mod_cast ht3
  have hlt : 0 < Real.log (t:ℝ) := Real.log_pos (by linarith)
  have hln : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hnlog : Real.log (n:ℝ) ≤ 2*Real.log (t:ℝ) := by
    have hsq : (n:ℝ) ≤ (t:ℝ)^2 := by
      nlinarith only [hnt, mul_le_mul_of_nonneg_right ht3' (show 0 ≤ (t:ℝ) by positivity)]
    simpa [Real.log_pow] using Real.log_le_log hn0 hsq
  have hz16 : 16 ≤ z n := hN n (by omega)
  have hz0 : 0 ≤ z n := by linarith
  have hz8 : z n ^ 8 = Real.log (n:ℝ) := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hln.le]
    norm_num
  have hdegree : (FrozenHecke.degree n:ℝ) ≤ z n := Nat.floor_le hz0
  have hjz : (j:ℝ) ≤ 8 * z n := by
    change j ≤ 4*(2*FrozenHecke.degree n) at hjm
    have hj' : (j:ℝ) ≤ 4*(2*(FrozenHecke.degree n:ℝ)) := by exact_mod_cast hjm
    linarith
  have hj8 : (j:ℝ)^8 ≤ 16^8 * Real.log (t:ℝ) := by
    have hb := pow_le_pow_left₀ (show 0 ≤ (j:ℝ) by positivity) hjz 8
    rw [mul_pow, hz8] at hb
    nlinarith only [hb, hnlog, hlt]
  have base := hT t (by omega) j hj hj8 χ
  have horder : (FrozenHecke.order n:ℝ)+1 ≤ 3*z n := by
    simp only [FrozenHecke.order, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hratio : 512*((FrozenHecke.order n:ℝ)+1)^2 ≤ Real.log (n:ℝ) := by
    have hsquare := pow_le_pow_left₀ (show 0 ≤ (FrozenHecke.order n:ℝ)+1 by positivity) horder 2
    have hz6 : 4608 ≤ z n ^ 6 :=
      (by norm_num : (4608:ℝ) ≤ 16^6).trans (pow_le_pow_left₀ (by norm_num) hz16 6)
    rw [← hz8]
    nlinarith only [hsquare, mul_le_mul_of_nonneg_right hz6 (sq_nonneg (z n))]
  have hden : (64*((FrozenHecke.order n:ℝ)+1)^2)*(2*Real.log (n:ℝ)) ≤
      (Real.log (t:ℝ))^2 := by
    have hsquare := pow_le_pow_left₀ hln.le hnlog 2
    nlinarith only [hsquare, mul_le_mul_of_nonneg_right hratio hln.le]
  refine base.trans ?_
  rw [FrozenHecke.errorBudget, div_div]
  exact (div_le_div_of_nonneg_right hs (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left hn0.le (by positivity) hden)

end ThornerRange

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
