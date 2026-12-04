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
