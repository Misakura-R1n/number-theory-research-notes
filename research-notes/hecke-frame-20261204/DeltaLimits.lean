import Mathlib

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
