我给 C 桶的 $d=9$ 模型补了两段可直接移植的 Lean 证明。有一处符号会改变 $q=3$ 主弧的最坏剩余类，建议先改这里，再核算积分预算。

**在 $-1/2$ 处。** 对实际的 $P(z)=z^2((z-1/5)/(4/5))^9$，令 $c=40353607/536870912$。有

$$P(-1/2)=(1/4)(-7/8)^9=-c,\qquad c\simeq0.07516445.$$

对 $a=1,2$，乘相位 $v=e(-Na/3)$ 后，每个 $a$ 的中心实部在 $3\mid N$ 时是 $-c$，在 $3\nmid N$ 时是 $+c/2$。例如 $6\mid N$ 就取到 $-c$，所以你贴出的统一下界 $-376/10000$ 在中心已经失效。保留 $N\bmod 3$ 分支可以在后两类回收正贡献。计算总预算时还要乘外层的 $1/4$、对两个 $a$ 求和，并处理积分权重。

附件里的 `third_arc_perturbation` 直接保留相位。在 $\lvert z+1/2\rvert\le0.034$、$\lvert v\rvert\le1$ 时，
$$\operatorname{Re}(vP(z))\ge -c\operatorname{Re}v-1.654\,|z+1/2|.$$

**在 $1$ 附近。** 若 $|u|\le2$、$0\le1-\operatorname{Re}z\le0.0028u^2$、$|\operatorname{Im}z|\le0.014|u|$，则
$$\operatorname{Re}P(z)\ge1-0.058u^2.$$
这保住了原文件中 $1-0.062u^2$ 的接口。`window_constants` 也验过把 $L-2$ 的下界从 69 放宽到 68 后所需的两个含 $\pi$ 常数。证明直接展开 $(1+w)^2(4+5w)^9/4^9$，用非负整系数的 Horner 递推核验余项，所有小数都是精确有理数。

这份文件覆盖上述局部估计；迁入你们的文件后还需重算 $q=3$ 及其余主弧的总预算。复核环境为 Lean 4.36.0，只需 `import Mathlib`，五条导出结论的公理清单都是 `[propext, Classical.choice, Quot.sound]`。[上游十二次版本的使用位置](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/595d7f5cf833664c7409216448cb086ade6e5e0d/lean/Conjectures/Goldbach/LinnikTwelveWeightedLowerGrh.lean#L22948)

<details><summary>完整 Lean 文件 ElevenPowerLocal.lean</summary>

```lean
import Mathlib

/-! Local estimates for the degree-eleven, d = 9 model in discussion 7207. -/
namespace ElevenPowerLocal

noncomputable def P (z : ℂ) : ℂ := z^2 * ((z - 1/5) / (4/5))^9

private def horner {R : Type*} [Semiring R] : List ℕ → R → R
  | [], _ => 0
  | n :: ns, z => (n : R) + z * horner ns z

private theorem horner_bound (ns : List ℕ) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖horner ns z‖ ≤ horner ns r := by
  induction ns with
  | nil => simp [horner]
  | cons n ns ih =>
    simp only [horner]
    calc
      _ ≤ ‖(n : ℂ)‖ + ‖z * horner ns z‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_natCast]
        exact add_le_add le_rfl (mul_le_mul hz ih (norm_nonneg _) ((norm_nonneg z).trans hz))

-- Coefficients of (1+w)^2 (4+5w)^9 starting at degree two.
private def nearOne : List ℕ :=
  [20905984, 75448320, 181401600, 305088000, 366240000,
   313800000, 188062500, 75078125, 17968750, 1953125]

-- Coefficients of (1+2w)^2 (7+10w)^9 starting at degree one.
private def nearHalf : List ℕ :=
  [680246518, 5201497588, 23816863560, 72565903200, 154489944000,
   234529680000, 253898400000, 192108000000, 96760000000, 29200000000, 4000000000]

theorem near_one_remainder {w : ℂ} (hw : ‖w‖ ≤ 32/1000) :
    ‖P (1+w) - 1 - (53/4)*w‖ ≤ 90 * ‖w‖^2 := by
  have he : P (1+w) - 1 - (53/4)*w = w^2 * horner nearOne w / 262144 := by
    simp only [P, nearOne, horner]
    push_cast
    ring
  have hc := (horner_bound nearOne hw).trans
    (show horner nearOne (32/1000 : ℝ) ≤ 90 * 262144 by norm_num [nearOne, horner])
  rw [he, norm_div, norm_mul, norm_pow]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ ‖w‖^2 * (90*262144) / 262144 := by gcongr
    _ = _ := by ring

theorem near_one_real {z : ℂ} {u : ℝ} (hu : |u| ≤ 2) (hx0 : 0 ≤ 1-z.re)
    (hx : 1-z.re ≤ (28/10000)*u^2) (hy : |z.im| ≤ (14/1000)*|u|) :
    1 - (58/1000)*u^2 ≤ (P z).re := by
  let w := z - 1
  have hwr : w.re = -(1-z.re) := by simp [w]
  have hwi : w.im = z.im := by simp [w]
  have hu2 : u^2 ≤ 4 := by nlinarith [abs_le.mp hu |>.1, abs_le.mp hu |>.2]
  have hx2 := pow_le_pow_left₀ hx0 hx 2
  have hy2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [mul_pow, sq_abs, sq_abs] at hy2
  have hs : ‖w‖^2 ≤ (23/100000)*u^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hwr, hwi]
    nlinarith [mul_le_mul_of_nonneg_right hu2 (sq_nonneg u)]
  have hw : ‖w‖ ≤ 32/1000 := by nlinarith [norm_nonneg w]
  have he := near_one_remainder hw
  rw [show 1+w = z by dsimp [w]; ring] at he
  have hr := (abs_le.mp (Complex.abs_re_le_norm (P z - 1 - (53/4)*w))).1
  have hreal : (P z - 1 - (53/4)*w).re = (P z).re - 1 - (53/4)*w.re := by
    norm_num [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im]
  rw [hreal, hwr] at hr
  linarith

theorem neg_half_value : P (-(1/2 : ℂ)) = -(40353607/536870912 : ℂ) := by
  norm_num [P]

theorem near_neg_half {z : ℂ} (hz : ‖z - (-(1/2 : ℂ))‖ ≤ 34/1000) :
    ‖P z - P (-(1/2 : ℂ))‖ ≤ (1654/1000) * ‖z - (-(1/2 : ℂ))‖ := by
  let w : ℂ := -(z - (-(1/2 : ℂ)))
  have hw : ‖w‖ = ‖z - (-(1/2 : ℂ))‖ := norm_neg _
  have hid : P z - P (-(1/2 : ℂ)) = -(w * horner nearHalf w / 536870912) := by
    rw [show z = -(1/2 : ℂ) - w by dsimp [w]; ring] at ⊢
    simp only [P, nearHalf, horner]
    push_cast
    ring
  have hc := (horner_bound nearHalf (hw.le.trans hz)).trans
    (show horner nearHalf (34/1000 : ℝ) ≤ (1654/1000)*536870912 by norm_num [nearHalf, horner])
  rw [hid, norm_neg, norm_div, norm_mul]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ ‖w‖ * ((1654/1000)*536870912) / 536870912 := by gcongr
    _ = _ := by rw [hw]; ring

theorem phase_at_neg_half (v : ℂ) :
    (v * P (-(1/2 : ℂ))).re = -(40353607/536870912 : ℝ)*v.re := by
  rw [neg_half_value]
  norm_num [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

theorem third_arc_perturbation {v z : ℂ} (hv : ‖v‖ ≤ 1)
    (hz : ‖z - (-(1/2 : ℂ))‖ ≤ 34/1000) :
    -(40353607/536870912 : ℝ) * v.re - (1654/1000) * ‖z - (-(1/2 : ℂ))‖ ≤
      (v * P z).re := by
  let err := v * (P z - P (-(1/2 : ℂ)))
  have he : v * P z = v * P (-(1/2 : ℂ)) + err := by dsimp [err]; ring
  have hb : ‖err‖ ≤ (1654/1000) * ‖z - (-(1/2 : ℂ))‖ := by
    dsimp [err]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans
      (by simpa only [one_mul] using near_neg_half hz)
  rw [he, Complex.add_re, phase_at_neg_half]
  linarith [(abs_le.mp (Complex.abs_re_le_norm err)).1]

theorem window_constants :
    2*Real.pi^2*((7/12 : ℝ)*(101/800)^2/68) ≤ 28/10000 ∧
    2*Real.pi*((7/6 : ℝ)*(101/800)/68) ≤ 14/1000 := by
  have hp : Real.pi ≤ 3.1416 := Real.pi_lt_d6.le.trans (by norm_num)
  have hp2 := pow_le_pow_left₀ Real.pi_pos.le hp 2
  constructor <;> linarith

end ElevenPowerLocal

#print axioms ElevenPowerLocal.near_one_real
#print axioms ElevenPowerLocal.near_neg_half
#print axioms ElevenPowerLocal.phase_at_neg_half
#print axioms ElevenPowerLocal.third_arc_perturbation
#print axioms ElevenPowerLocal.window_constants
```

</details>