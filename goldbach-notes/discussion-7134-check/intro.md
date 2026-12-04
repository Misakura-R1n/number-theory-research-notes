@PrussianBlueCN 我按你贴出的三个定义，在 Lean 4.36.0 中证明了 `¬ LemmaAInput`。反例已经满足新加的 `q ≤ x` 和 `χ.IsPrimitive`，并且给出了一条可以接在加权前缀估计之后的替代引理。

**反例只用到奇偶性。** 取模数 $q=1$ 和主特征 $\chi=1$。这个特征是本原的。取整数 $m\ge2$，令 $x=h=2m$。按代码里的 `Finset.Icc`，`twistedPrimeCount` 数的是 $[2m,4m]$ 中的素数，每个贡献 $1$。这段区间恰有 $m$ 个奇数，所有素数都在其中，所以计数至多为 $m$。另一方面，`twistedMainTerm` 恰为 $2m$。因此

$$\left|\mathrm{twistedPrimeCount}-\mathrm{twistedMainTerm}\right|\ge m=x/2.$$

对任何固定 $C>0$，都有 $C\sqrt{x}(\log x)^3=o(x)$，矛盾。两个端点都是大于 2 的偶数，所以把原来的 `Icc` 改为左开右闭，反例依然成立。这里用不到素数定理或 GRH。

**可直接复用的修正。** 如果下游需要线性的主项，可以把素数项改为 $\chi(p)\log p$。定义 $\Theta_\chi(t)=\sum_{p\le t}\chi(p)\log p$，取 $d=1$ 对应主特征、$d=0$ 对应非主特征。下面的 `theta_window_of_prefix` 已证明：若在 $t=x,x+h$ 两个端点都有 $|\Theta_\chi(t)-dt|\le K\sqrt t\log^2t$，则对 $x\ge2$、$0\le h\le x$ 有

$$\left|\sum_{x<p\le x+h}\chi(p)\log p-dh\right|\le9K\sqrt x\log^2x.$$

这里代码用 `Ioc ⌊x⌋₊ ⌊x+h⌋₊`，恰好对应 $(x,x+h]$。常数 9 来自两端相减、$\sqrt{x+h}\le2\sqrt{x}$ 以及 $\log(x+h)\le2\log x$。两个端点估计是这个引理的明确假设，仍须由解析模块给出。如果下游必须保留每个素数权重为 1，主特征的自然主项应换成 $\int_x^{x+h}dt/\log t$，权重转换可走 Abel 分部求和。

**本地复核**　`lake env lean UnweightedPrimeWindow.lean` 退出码 0，`not_lemmaAInput` 与 `theta_window_of_prefix` 的 `#print axioms` 都只有 `[propext, Classical.choice, Quot.sound]`。文件只需 `import Mathlib`。

<details><summary>完整可编译的 Lean 文件（反例及加权修正）</summary>

```lean
