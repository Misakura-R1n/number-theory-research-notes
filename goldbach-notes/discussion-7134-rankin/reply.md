@JasperHuwww 你在多位移主弧公式里单列的奇异积分误差 $T(m)$，可以直接用 PR #94 已有的 `rankin_prod_le` 控制。对每个偶整数 $m$、$Q\ge1$ 都有

$$T(m)=\sum_{q\le Q}\left|(\mu(q)/\varphi(q))^2c_q(m)\right|\frac{qN}{2Q}
\ \le\ \frac{21N}{2\sqrt Q}\,3^{\omega_Q(m)}.$$

证明用到了 $q\le Q$ 给出的 $q/\sqrt Q\le\sqrt q$。记 $g_m(q)=(\mu(q)/\varphi(q))^2c_q(m)$。它在含平方素因子的 $q$ 上为零；其余 $q\le Q$ 都是 $\prod_{p\le Q}p$ 的因子。因此非负和 $\sum_{q\le Q}|g_m(q)|\sqrt q$ 至多是全体这些因子上的和。后者是 PR #94 的有限欧拉乘积，已有上界 $21\cdot3^{\omega_Q(m)}$。这一步对每个位移分别成立，可以直接乘非负权再相加。

举一个能同时控制两个误差的取法。取 $Q=\lfloor N^{1/10}\rfloor$。用帖中 `three_pow_mul_omega_le` 选 $k=40$，并把有限多个小 $n$ 吸收到常数，就有 $3^{\omega_Q(n)}\ll N^{1/40}$ 对所有 $1\le n\le N$ 一致成立。于是 $T(n)\ll N^{39/40}$，另一个弧上近似误差 $E\ll N^{3/4}\log^3 N$。特别地，只要 $1\le m-s\le N$ 且为偶数，两项加权总误差均为 $o(N\sum_s w_s)$（$w_s\ge0$）。在 `f2e038aa` 的四个工具库模块上实际编译并用 `leanchecker` 重放的 Lean 文件证明上面的精确有限不等式；幂次例子是将两个已有估计代入的推论。次弧上坏集的素数能量仍然需要单独的算术估计。[PR #94 的乘积估计](https://github.com/Crescent12138/goldbach-grh-circle-toolkit/blob/f2e038aa1326af0b4db4f7e5ab1f524b5ad596d6/lean/TwistedPrimeSumGRH/MajorArcSingular.lean#L530) · [素因子个数估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7134#discussioncomment-20069136)

<details><summary>Lean 4.36.0 证明，直接导入 PR #94 合并后的模块</summary>

```lean
import TwistedPrimeSumGRH.MajorArcSingular

open Finset ArithmeticFunction

namespace MajorArcGRH

private theorem sqrt_mass_on_initial_segment (m : ℤ) (Q : ℕ) (hm : Even m) :
    ∑ q ∈ Icc 1 Q, gSq m q ≤ 21 * 3 ^ omegaQ Q m := by
  classical
  let D := (∏ p ∈ primesTo Q, p).divisors
  let S := Icc 1 Q
  have hpos (q : ℕ) : 0 ≤ gSq m q := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hsupp {q : ℕ} (hq : q ∈ S) (h : gS m q ≠ 0) : q ∈ D := by
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hns
      apply h
      rw [gS_apply, moebius_eq_zero_of_not_squarefree hns]
      simp
    apply Nat.mem_divisors.mpr
    refine ⟨?_, prod_primesTo_ne_zero Q⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    have hle := Nat.le_of_dvd (by omega : 0 < q) (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ = ∑ q ∈ S.filter (· ∈ D), gSq m q := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq hout
      have hz : gS m q = 0 := by
        by_contra hn
        exact hout (mem_filter.mpr ⟨hq, hsupp hq hn⟩)
      change |gS m q| * Real.sqrt q = 0
      simp [hz]
    _ ≤ ∑ q ∈ D, gSq m q := sum_le_sum_of_subset_of_nonneg
      (fun _ h => (mem_filter.mp h).2) (fun q _ _ => hpos q)
    _ = ∏ p ∈ primesTo Q, (1 + |gS m p| * Real.sqrt p) :=
      euler_sum m Q (gSq m) (isMultiplicative_gSq m)
    _ ≤ _ := rankin_prod_le m hm Q

/-- The singular-integral truncation error in PR 94, uniform in both segments. -/
theorem singular_integral_tail_rankin {Q : ℕ} (hQ : 0 < Q) (N : ℕ) (m : ℤ) (hm : Even m) :
    ∑ q ∈ Icc 1 Q, ‖mq q ^ 2 * cq q m‖ * ((q : ℝ) * N / (2 * Q)) ≤
      21 * 3 ^ omegaQ Q m * ((N : ℝ) / (2 * Real.sqrt Q)) := by
  have hs : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, gSq m q * ((N : ℝ) / (2 * Real.sqrt Q)) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
      rw [mq_sq_cq (by omega : 0 < q) m, Complex.norm_real, Real.norm_eq_abs]
      change _ ≤ (|gS m q| * Real.sqrt q) * _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hqq : (q : ℝ) ≤ Real.sqrt q * Real.sqrt Q := by
        calc
          _ = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hqQ))
            (Real.sqrt_nonneg _)
      have hscale : (q : ℝ) * N / (2 * Q) =
          ((q : ℝ) / Real.sqrt Q) * ((N : ℝ) / (2 * Real.sqrt Q)) := by
        rw [div_mul_div_comm]
        congr 1
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg Q)]
      rw [hscale]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr hqq) (by positivity)
    _ = (∑ q ∈ Icc 1 Q, gSq m q) * ((N : ℝ) / (2 * Real.sqrt Q)) :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_mass_on_initial_segment m Q hm) (by positivity)

end MajorArcGRH

#print axioms MajorArcGRH.singular_integral_tail_rankin
```

</details>
