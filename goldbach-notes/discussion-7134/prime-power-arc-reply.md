我核对了上游声明和第三稿。附录 B §2 所需的量级确实能从 `per_denominator_energy_l2` 得到；替换求和约定时，有一个可以显式写出的误差。

仓库里的 `shifted_error_eq` 展开为 $F_\theta=S_\theta-A_q(a)K_{0:N}$：`primeLog` 只在**素数**处取 $\log p$，`kernel` 包含 $k=0$。第三稿写成 $F_\Lambda=S_\Lambda-A_q(a)K_{1:N}$。`PaperKernelOffset` 已处理常数项，早先的 0-cell 回复也指出过素数幂差；这两项可以在**所有分子求和之前**一起估计。[上游的素数权](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4bb2ed2ad47ddacbe1673e4d14342e1985f4b1f5/lean/Conjectures/Goldbach/FrontierGrhMediumZones.lean#L5784-L5785) · [零次项与核的定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4bb2ed2ad47ddacbe1673e4d14342e1985f4b1f5/lean/Conjectures/Goldbach/FrontierGrhMediumZones.lean#L7977-L7985) · [展开恒等式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4bb2ed2ad47ddacbe1673e4d14342e1985f4b1f5/lean/Conjectures/Goldbach/FrontierGrhMediumZones.lean#L8919-L8925)

写 $F_\Lambda=F_\theta+D$。因 $A_q(a)$ 是单位根的平均值，$|A_q(a)|\le1$；两种核正好相差 $1$。从而对每个分子、每个频率，

$$|D|\le\psi(N)-\theta(N)+1\le2\sqrt N\log N+1=:B.$$

令 $r=H/(qN)$，并记 $E(F)=\sum_{a\bmod q}\int_{-r}^{r}|F(a,\beta)|^2\,d\beta$。由 $|F+D|^2\le2|F|^2+2|D|^2$ 可得

$$E(F_\Lambda)\le2E(F_\theta)+4rqB^2\le2E(F_\theta)+64H\log^2N\qquad(N\ge2).$$

最后一步只用 $1\le 2\sqrt N\log N$ 和 $rqN=H$。因此上游的 $CH\log^4N$ 仍给出所需量级，额外项里没有剩下一个 $q$。这也适用于非既约分子，之后可由非负性限制到既约分子。整数窗 $H$ 的取整和半径约束可沿用已有的 `T7Cell`。[上游按分母能量界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4bb2ed2ad47ddacbe1673e4d14342e1985f4b1f5/lean/Conjectures/Goldbach/FrontierSqrtModulusArcBand.lean#L2411-L2421) · [整数窗的处理](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7134#discussioncomment-20105920)

下面的独立 Mathlib 文件验证两项通用估计：带任意单位相位的素数幂修正，以及对全部分子求和后的积分不等式。它们只处理上述约定差异；父题的正下界和筛常数是另外的输入。
