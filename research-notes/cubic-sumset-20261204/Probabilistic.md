# 固定基数随机子集的三次八阶矩

固定整系数三次多项式 \(P\) 和 \(\varepsilon>0\)。令 \(M\ge2\)，从 \([M]=\{1,\ldots,M\}\) 的全部 \(Z\) 元子集中等概率选取 \(A\)。记 \(e(u)=\exp(2\pi iu)\)，\(K_A(t)=\sum_{n\in A}e(tP(n))\)，所有函数范数取在单位区间上。

**结论。** 设 \(0<Z<M\)，记
\[
m=\min(Z,M-Z),\qquad
U=M^{\varepsilon/4}(M^{7/8}+Z)^{1/4}\frac Zm .
\]
对每个 \(\lambda\ge1\)，有一个只依赖 \(P,\varepsilon\) 的常数 \(C_{P,\varepsilon}\)，使
\[
\Pr\left\{\|K_A\|_8^8>
C_{P,\varepsilon}\lambda^4M^\varepsilon
(M^{7/8}Z^4+Z^5)\right\}\le e^{-\lambda U}.
\]
取 \(\lambda=1\) 即得冻结命题右端的量级。每个固定 \(Z\) 的失败子集数至多为 \(\binom MZ e^{-U}\)，而 \(U\ge M^{7/32+\varepsilon/4}\)。\(Z=0,M\) 时，分别由空和与下述全区间估计得到结论，失败数均为零。

**全区间项。** 写 \(S=K_A-(Z/M)K_{[M]}\)。Hughes–Wooley 定理 4.1 的估计 (4.2) 取系数 \(1_{[M]}\) 给出 \(\|K_{[M]}\|_8^8\le H_{P,\varepsilon}M^{5+\varepsilon}\)。因此
\[
\|(Z/M)K_{[M]}\|_8^8\le H_{P,\varepsilon}M^\varepsilon Z^8/M^3
\le H_{P,\varepsilon}M^\varepsilon Z^5 .
\]
[Hughes 与 Wooley, *Discrete Restriction for \((x,x^3)\) and Related Topics*, 定理 4.1，期刊原文](https://doi.org/10.1093/imrn/rnab113)

**随机项。** \(S\) 等于一个均匀 \(m\) 元样本的中心化指数和，或其负值，后者对应从补集抽样。固定 \(t\)，有限总体中每个相位的实部、虚部都落在 \([-1,1]\)。Hoeffding 定理 4 将无放回抽样的指数矩控制在有放回抽样的指数矩之下。结合定理 2 对实部、虚部各自取双侧界，得到
\[
\Pr\{|S(t)|\ge v\}\le 4\exp(-v^2/(4m))\qquad(v>0).
\]
[Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, 定理 2 及第 6 节定理 4](https://doi.org/10.1080/01621459.1963.10500830)

对整数 \(k\ge4\)，单位区间上 \(\|S\|_8\le\|S\|_{2k}\)。积分上述尾界并交换积分与有限样本平均，得到
\[
\mathbb E\|S\|_8^{2k}\le\int_0^1\mathbb E|S(t)|^{2k}dt
\le 4(4m)^k k! \le 4(4mk)^k .
\]
由 Markov 不等式，
\(\Pr\{\|S\|_8\ge4\sqrt{mk}\}\le 4^{1-k}\le e^{-k}\)。
取 \(k=\lceil4+\lambda U\rceil\)。由于 \(\lambda U\ge1\)，有
\(\lambda U\le k\le6\lambda U\)。故在概率至少 \(1-e^{-\lambda U}\) 的事件上，
\[
\|S\|_8^8\le 4^8 6^4\lambda^4(mU)^4
=4^8 6^4\lambda^4 M^\varepsilon Z^4(M^{7/8}+Z).
\]
利用 \((a+b)^8\le2^7(a^8+b^8)\) 合并两个估计即得结论。特别地，可取 \(C_{P,\varepsilon}=2^7\max(1,H_{P,\varepsilon}+4^8 6^4)\)。

直接取 \(k=4\) 还给出平均八阶矩
\[
\mathbb E\|K_A\|_8^8\le2^7\bigl(H_{P,\varepsilon}M^\varepsilon Z^8/M^3+
4^5\cdot 4!\,m^4\bigr).
\]

**量词。** 若从一个均匀随机排列同时取各长度前缀，对 \(Z\) 求并界，整条链中出现失败前缀的概率至多为 \((M-1)e^{-\lambda M^{7/32+\varepsilon/4}}\)。原题要求每个确定的 \(A\) 都满足同一上界。固定 \(Z\) 的样本点概率为 \(\binom MZ^{-1}\)，而上述失败比例在一些中间密度范围仍可高于该值，因而无法凭此排除单个例外。
