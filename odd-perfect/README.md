# 本原非亏数的根基界与奇完全数的分歧源

## Zelinsky 分量界

对本原非亏数 $N$，写 $R=\operatorname{rad}(N)$，$m(N)=\min_{p\mid N}p^{v_p(N)+1}$。Zelinsky 猜测 $m(N)<2R$，并讨论已知满足 $m(N)>R$ 的例子是否唯一。独立得到的第二例是

$$N=3^{31}5^{21}17^{12}257^6 117163^2 148727^2.$$

它的 $m(N)/R=13727168569/9746823945$，约为 1.40837。Lean 证书给出素因子、约数和以及每个单素数删除后的严格亏性，验证这是唯一性附问的反例。该 $R$ 已收录在 OEIS A350777。[第二例及分类](component/八素因子与第二例.md) · [Lean 证明](component/SecondExample.lean) · [Zelinsky 论文](https://cs.uwaterloo.ca/journals/JIS/VOL29/Zelinsky/zel14.html)

固定奇平方自由支撑的充要判据及单秩有限性有 Lean 证明。至多八个不同素因子时的全高度分类和更高秩 $R\le10^{26}$ 的有限枚举使用精确整数计算。任何原 $2R$ 猜想的反例必须是奇数，有至少九个不同素因子且 $R>10^{26}$。当 $\varphi(R)$ 至多有一个奇素因子时，进一步排除 $R\le10^{110}$。[固定支撑](component/固定支撑判定.md) · [高秩证书](component/high-rank-height/height-certificate.json) · [光滑欧拉函数的两种枚举](smooth-totients/SmoothTotients.md)

`component` 保留初期筛选、逐支撑记录、末端分解、独立重算、有限高度日志和 Lean 局部定理。先读[早期推导](component/核验记录.md)，再读其中的[八素因子与最终边界](component/八素因子与第二例.md)。[平方根计数界](component/反例根基的平方根计数界.md) 给出另一项必要条件。原分量猜想仍开放。

## 奇完全数的分歧源

对特殊源 $p$，阶为 $\ell$ 的分圆因子等于 $\ell q^e$，且 $e$ 为正偶数。由此得到精确的 $\ell$ 进赋值传递律、素数幂沿边严格下降等必要条件。有限筛排除所有 $p\le10^7$ 的 1,293,192 个可选 $(p,\ell)$。对任意大 $\ell$ 的统一计数仍开放。[推导及引用](ramified-sources/RamifiedSources.md) · [有限筛日志](ramified-sources/sieve-10M.txt)

## 复算入口

* 从[证书数据附件](https://github.com/Misakura-R1n/number-theory-research-notes/releases/download/research-2026-12-05/odd-perfect-certificate-tables.zip)解压到当前目录，得到 `component` 下各分支的原始因子表、区间行、分块复核和独立证书。各目录 README 给出先后顺序与有限范围。构建 C/C++ 程序使用支持 128 位无符号整数的 GCC 或兼容编译器，并沿用命令中的输出名。PARI/GP 从 PATH 中调用 `gp`。计算脚本按需使用 SymPy、NumPy、requests、python-flint，以及标准库。
* `component/source-tails/check.py` 从其记录的固定提交下载 OEIS 和 eLhmr 输入。源目录中的 `source-audit.json` 含原始下载 URL 和 SHA-256；其它 OEIS b-file 见相应审计脚本和[核查说明](component/source-tails/核查说明.md)。
* 在 Lean 4.36.0、Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 的已缓存 Lake 工程中复查。设置 `LEAN_PROJECT` 指向该工程，在 `component` 中运行 `python verify-second-example.py`。要逐模块比对固定支撑归约的题目原文，将 `GOLDBACH_ROOT` 设为含对应题库 JSON 及 `lean` 工程的官方仓库根目录，运行 `python kernel_replay.py`。原始结果和公理列在 `SecondExample.kernel.json`、`kernel-replay.json`、`LocalFinite.kernel.json`。
