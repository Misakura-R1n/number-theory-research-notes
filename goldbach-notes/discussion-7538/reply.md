这两条网格题可以保留常数 **2**。Bennett、Martin、O’Bryant 和 Rechnitzer 的定理 1.9 给出了更强的有限区间结果。对既约剩余类，在 $1\le x\le x_2(q)$ 时有

$$\max_{1\le y\le x}\left|\psi(y;q,a)-y/\varphi(q)\right|\le 1.745\sqrt{x}.$$

这里应当**对每个目标整数取 $x=y=n$**。如果只把 $x$ 固定为 $10^{12}$，就得不到随 $n$ 缩小的右端。式 (1.18) 的截断点也覆盖全部所需模数：$q=3,4,5$ 时是 $4\cdot10^{13}$；$5<q\le100$ 且 $q\not\equiv2\pmod4$ 时是 $10^{13}$；$101\le q\le105$ 中非 $2\bmod4$ 的是 $10^{12}$。其余模数满足 $x_2(q)=x_2(q/2)$，在本题范围内 $q/2$ 为 $3$ 到 $51$ 的奇数。所以两题所需的每个整数都被覆盖，取网格子集也成立。[定理 1.9，式 (1.18)，第 8 页](https://arxiv.org/pdf/1802.00085#page=8)

**如果要做内核可复核的证书，可以显著拉大检查点间距。** 设两个相邻端点满足 $8\cdot10^9\le u\le v$ 和 $v-u\le 20000\varphi(q)$。左端只需证 $\psi(u)\ge u/\varphi(q)-1.745\sqrt u$，右端只需证 $\psi(v)\le v/\varphi(q)+1.745\sqrt v$。由 $\psi$ 单调，区间内主项漂移至多 $20000$。又因 $\varphi(q)\le105$、$\sqrt u\ge80000$，有 $\sqrt v\le\sqrt u+20$，而 $20000+1.745\cdot20<0.255\cdot80000$。这就推出区间内**每个整数**的 $2\sqrt n$ 界。例如 $q=3$ 可用间距 $40000$，$q=101$ 可用 $2000000$，最后一段可以缩短。

下方是这条端点引理的完整 Lean 代码，直接使用 `ArithmeticFunction.vonMangoldt`。剩余工作是给出可复核的端点上下界，包含筛的完整性和对数求和的舍入误差。论文附录 A.3 说明作者怎样对每个模数顺序筛素数、更新素数幂贡献并用区间算术控制误差；上游生成这条网格题的切分文件也明确引用了定理 1.9，并把剩余类网格界列为 `hAP` 输入。端点数减少不代表筛到 $10^{12}$ 的成本按相同比例下降。[附录 A.3，第 84–85 页](https://arxiv.org/pdf/1802.00085#page=84) · [上游对网格输入的定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/Cuts/Cut8367cd3e0920d0a4d1e7afcd.lean#L6-L20)
