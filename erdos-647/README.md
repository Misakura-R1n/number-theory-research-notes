# Erdős 第 647 题研究记录

本题要找一个整数 $n>24$，使每个 $1\le j\le n$ 都满足 $\tau(n-j)\le j+2$，其中 $\tau(0)=0$。下文给出已检查的区间、证书和仍未解决的存在性问题。

## 连续区间

本次检查区间为 $10^{22}<n\le10^{22}+10^{19}$。下端取自 veljjanoski 报告的连续数值搜索终点。Mian 和 Siddique 报告的 Lean 连续排除范围到 $10^9$。两个计算有不同的核验范围。[GPU 搜索](https://github.com/veljjanoski/erdos647#results) · [Lean 区间证书](https://arxiv.org/abs/2608.17880)

1. `P647Reduction.lean` 将冻结命题改写为偏移约数界。若 $d\mid n-j$ 且 $d^2<n-j$，则每个 $d$ 的约数在 $n-j$ 中给出一小一大两个不同的约数。因此 $\tau(n-j)\ge2\tau(d)$。
2. `P647Wheel.lean` 用上述不等式和有限个直接检查证明 $n>24$ 且满足原条件时 $360360\mid n$。在模 $116396280=360360\cdot17\cdot19$ 的 323 个可能余类中，282 个有固定偏移和因子证书，留下 41 个。公开研究同样得到这 41 类。[Hughes 的同余归约](https://github.com/scottdhughes/erdos647-proof-chain)
3. 令 $J=\{1,2,3,4,5,6,8,9,10,12,18,20,24\}$。每个 $j\in J$ 都整除 $360360$ 并满足 $4\tau(j)>j+2$。对 $23\le p\le65521$ 的素数，若 $p\mid n-j$，则 $pj\mid n-j$ 且 $(pj)^2<n-j$。于是 $\tau(n-j)\ge 2\tau(pj)=4\tau(j)$，可排除该整数。
4. `continuous.py` 在完整区间内逐类枚举 3,522,449,342,880 个参数。有 175,720 个整数通过上述小素数筛。`continuous-audit/points-1e19.jsonl` 为每个留下的整数列出一个违反约数界的偏移及可重放的约数证据。`continuous-audit/verify_campaign.py` 核对区间端点、余类、参数覆盖、候选身份和逐点证据。`continuous-independent/` 中另有 C++ 实现，可对照 GPU 余项。

`P647Interval.lean` 单独证明了 $10^{22}<n\le10^{22}+10^9$ 时原条件恒失败。这个结论涵盖区间内的全部整数。它通过 `necessary_modulus` 缩至 2,775 个可能的倍数，并用 `test_sound` 消去每个倍数。`interval_certificate.py` 可再生成证明。较大的 $10^{19}$ 宽区间目前依靠数值枚举和逐点证书。

`formal-window/FormalWindow.lean` 中的 `P647FormalWindow.excluded_interval` 证明 $10^{22}\le n\le10^{22}+10^{12}$ 时原条件恒失败。它在 41 个剩余类中用短整除证书覆盖 352,272 项，包含端点外少量额外位置。Lean 4.36 的 `#print axioms` 仅列出 `propext`、`Classical.choice`、`Quot.sound`。

## 扩至 $1.01\times10^{22}$ 的完整数值检查

首段及随后九段无缝覆盖 $10^{22}<n\le 10^{22}+10^{20}$。在 41 个余类中共有 35,224,493,428,826 个参数。小素数筛留下 1,754,182 个不同整数。每个数都有一个 $j\le100$ 使 $n-j$ 至少有 $j+3$ 个不同正约数，复核器逐个验证了它们的整除性。结果见 `continuous-audit/audit-1e20.json`，额外九段的区间端点、余项及 SHA-256 见 `continuous-fast/windows/summary.json`。首段的独立全宽 CPU 回放见 `continuous-independent/end-to-end.json`。

这批数据还给出了下一步选取候选的依据。对 $j\in J$，从 $n-j$ 中移除素因数不超过 19 的部分 $s$，写成 $n-j=sv$。由于 $j\mid s$，有 $4\tau(s)\ge4\tau(j)>j+2$。要满足这一项，$v$ 只能是 1、素数或素数的平方，同时要满足 $\tau(s)\tau(v)\le j+2$。全区间仅四个整数满足全部这十三个偏移条件。它们在 $j=7$ 或 $j=11$ 违反原题。四个数的前 24 项已完整分解，所有素因子都用递归的素性判据复核，见 `continuous-audit/hard-tuples.json`。

新增九段另用独立 CPU 程序覆盖全部 31,702,044,085,946 个参数。它用更强的已证必要条件筛出 102,044 个余项，并对每个余项给出足够多个相异正约数。另有 1,476,418 个通过 GPU 小素数筛的数在增强条件下已有排除证书。复算汇总见 `continuous-independent/extended/standalone-verified.json`。

## 找整数见证

`affine.py`、`tuple_study.py`、`profile_gpu.py` 和 `zero-family/` 检查多组等差数列。候选 $1648937572125388838092800$ 的前 14 项均符合界限，在 $j=15$ 处有 64 个约数，允许的上限为 17。素数递归证书和完整分解见 `zero-family/best-prefix-certificate.json`。这些定向样本与上述连续区间分开计数。

`P647Tail.lean` 证明 $\tau(m)^5\le147700800m$。例如 $0<n\le10^{24}$ 时只需检查 $j<2715666$，更大的偏移自动符合界限。

`P647Template.lean` 对任意固定窗口和素数筛界构造等差数列，并把 $n-j$ 分为已知小素幂部分和其余互素因子。`profile_prefix_check.py` 已用整数筛核对四十一个模板从 1 到 $2^{21}$ 的已知部分。`P647LocalTail.lean` 控制更大的偏移。找到整题见证还需在同一个整数上控制所有余因子的约数个数。

[原题](https://www.erdosproblems.com/647) · [冻结命题来源](https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/647.lean#L37)

[下载完整数据和逐文件哈希，复核区间证书](DATA.md)
