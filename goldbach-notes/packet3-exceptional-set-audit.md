# #7 的 GRH 例外集积分

设 $e(u)=\exp(2\pi i u)$，$L=2n$，$H=2^L=4^n$，$\ell=\log(2N)$，$P_0=\ell^{10}$。在圆周上取
$$
S_{b,N}(\alpha)=\sum_{bN<p\le N}\log p\,e(p\alpha),\qquad b\in\{0,(\log N)^{-2}\},
z_j(\alpha)=\frac1L\sum_{\substack{1\le\nu\le L\\\nu\equiv j\pmod2}}e(2^\nu\alpha).
$$
取 $Tt=4t\bmod1$、$F(t)=(e(2t),e(t))/2$。令 $\mathcal M_T$ 为不变概率测度集合，$h_\mu$ 为自然对数计的测度熵。本文中的连续体是
$$
K_\rho=\left\{\int F\,d\mu:\mu\in\mathcal M_T,\quad h_\mu\ge h_0=\log4-2\rho\right\}.
$$
这与按 $L$ 计的真实压力凸体相符：热力学变分原理把归一化压强写成 $\sup_\mu(h_\mu-\log4+\int v\cdot F\,d\mu)$，其凸共轭在 $z$ 处为 $\log4-\max_{\int F\,d\mu=z}h_\mu$。这里用到不变测度熵的上半连续性和仿射性。以 $n$ 计的允许率是 $2\rho$。这个定义允许检验采样程序所拟合的凸体与数学命题的对应。

**结论。** 设 $\tfrac12\log2<\rho<\log2$，$H\le N/4$，$\log H/\log\log(2N)\to\infty$。假设 Dirichlet GRH。令 $E_L=\{\alpha:(z_0(\alpha),z_1(\alpha))\notin K_\rho\}$。令 $\mathfrak m_0$ 为删去分母 $q\le P_0$ 的既约有理点附近弧后的集合，允许两种半径 $b_0(q)=P_0/(qN)$ 或 $b_0(q)=P_0/N$。两者均有
$$
\int_{E_L\cap\mathfrak m_0}|S_{b,N}(\alpha)|^2\,d\alpha=o(N)\qquad \bigl(b=0\ \text{或}\ b=(\log N)^{-2}\bigr).
$$
这包含项目采用的 $\rho=0.5001\log2$ 和每个固定 $0<\eta<1$ 的 $H\asymp N^\eta$。取 $L$ 为允许指数上限以内最大的偶数只减小偏移预算。下文给出明确的对数损耗，以支持更一般的 $H$。此结论针对区域外的积分，区域内的逐点多项式不等式仍是另一项输入。[任务 #7](https://github.com/Crescent12138/goldbach-grh-circle-toolkit/issues/7) · [既有 Fejér–Gallagher 方案](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7071) · [已合并的算术与内双圆盘证书 #85](https://github.com/Crescent12138/goldbach-grh-circle-toolkit/pull/85)

## 一、覆盖精确凸体的补集

令 $C=\{\int Fd\mu:\mu\in\mathcal M_T\}$。任意非零实方向的势 $f=v\cdot F$ 都是只有频率 $\pm1,\pm2$ 的实解析多项式，且无法写成 $c+u\circ T-u$。确实积分给 $c=0$；在 $4^j$ 和 $2\cdot4^j$ 的傅里叶轨上，对 $j\ge1$ 有 $\widehat u(4^j)=\widehat u(1)$ 和 $\widehat u(2\cdot4^j)=\widehat u(2)$。Riemann–Lebesgue 引理迫使二者为零，再取频率 $1,2$ 即迫使 $f=0$。由 Gao–Shen 的 Main Theorem，每个这样的 $f$ 的最大化测度的熵为零。因而 $C$ 的每个边界支持面仅有零熵测度能实现；若 $C$ 非满维，某个非零方向会在所有测度上达最大值，与 Lebesgue 测度熵 $\log4$ 矛盾。[Gao–Shen，Main Theorem](https://arxiv.org/pdf/2206.05467#page=1)

如果 $h_\mu>h_0$，则 $z=\int Fd\mu$ 位于 $\operatorname{int}C$，同时位于 $\operatorname{int}K_\rho$。取 $B(z,r)\subset C$，将该球内每个均值对应的一份不变测度以比例 $s$ 与 $\mu$ 混合。只要 $(1-s)h_\mu>h_0$，所得均值便填满 $B(z,sr)\subset K_\rho$。对 Lebesgue 测度得到 $0\in\operatorname{int}K_\rho$。故存在与 $N,L$ 无关的 $\delta>0$，使
$$E_L\subset\{\max(|z_0|,|z_1|)\ge\delta\}.$$
报告中两轴上的六个点也给出此结论。若只处理 #85 两个候选在 $\lvert P\rvert\le1.005B$ 失效且 $B\ge0$ 的点，已认证内双圆盘允许直接使用 $\delta=7/40$；仅凭这个内区证书尚不能把所有失效点都划入 $E_L$。

写 $t=2\alpha\bmod1$，则 $z=(1/n)\sum_{r=0}^{n-1}F(T^rt)$。固定前 $n$ 个四进制数字时，改变尾部使这个向量最多变化 $O(1/n)$，因为 $F$ 是 Lipschitz 函数而 $\sum_{r<n}4^{r-n}<1/3$。和 $E_L$ 相交的 $t$ 坐标的 $n$ 位筒数至多为 $\exp(nh_0+o(n))$。反设存在 $\epsilon>0$、某子序列和至少 $\exp(n(h_0+\epsilon))$ 个坏筒。每筒选一个体外向量，把这些代表按边长 $n^{-1/4}$ 的四维格分箱，仅有多项式多个箱子。因此可找到 $\exp(n(h_0+\epsilon/2))$ 个不同的词，其体外均值均趋向同一点 $z_*\in\overline{K_\rho^c}$（传子序列）。将这些词按等概率独立连接，再把字块起点在 $n$ 种相位间均匀随机化，得到平稳四进制过程。它的每位熵为 $\log(\#\text{词})/n$：已知相位时各整块独立，而隐去相位至多改变 $\log n$ 的总熵。其 $F$ 均值与代表均值的平均相差 $O(1/n)$。取平稳测度的弱极限，熵上半连续给出 $h\ge h_0+\epsilon/2$。四进制编码到圆周是至多二对一，保持熵；也可利用平稳过程的 $m$ 字熵除以 $m$ 的下确界检验上半连续性。故 $z_*\in\operatorname{int}K_\rho$，矛盾。

回到 $\alpha$ 坐标，每个筒给出两个长度 $1/(2H)$ 的区间。再各分为固定个数的长度至多 $1/(100H)$ 的区间，可取覆盖数
$$K\le H^{1-\rho/\log2+o(1)}.$$
这里覆盖的是实际接触体外的区间。一个任意可测集只给总体积上界并不足以导出此结论。

## 二、GRH 短区间平方均值及硬截断

写 $M=\lfloor bN\rfloor$。先对 $S_{\Lambda,b}=\sum_{M<m\le N}\Lambda(m)e(m\alpha)$ 工作。对任意 $\chi\bmod q$、$q\le N$，记 $a_\chi(m)=\chi(m)\Lambda(m)-\mathbf1_{\chi=\chi_0}$（$M<m\le N$），区间外取零，$U_\chi(x,t)=\sum_{x<m\le x+t}a_\chi(m)$。我们使用
$$
\int_{\mathbb R}|U_\chi(x,t)|^2dx\ll N(t+1)\ell^4\quad(0\le t\le N/2). \tag{1}
$$
Suzuki 的式 (19) 定义主区间方差 $J(N,t)$，引理 4 在 GRHR 下给出 $J(N,t)\ll Nt\log^2(2qN)$，$1\le t\le N/2$。他的修正项按实零点 $\beta>1/2$ 定义；在 Dirichlet GRH 下仅主特征的极点留下，相应离散修正就是每项减 $1$。若从本原特征出发，删去模数额外素因子的全部素数幂造成每个区间 $O(\log(2q)\log(2N))$ 的误差。对完全落在支撑内的 $x\in[M,N-t]$，由非负性可直接用上面的 $J(N,t)$；本原化误差也满足 (1)。支撑的两个端段 $x\in[M-t,M]\cup[N-t,N]$ 各长 $t$，截短和是两个前缀和的差（前缀端点取在 $[M,N]$）。用 GRH 点态界 $\psi(y,\chi)-\mathbf1_{\chi=\chi_0}y\ll\sqrt{y+1}\log^2(2qN)$ 压住截短和，合计 $O(Nt\ell^4)$。$0\le t<1$ 时每个短窗至多含一项，直接积分即足。这里保留四个对数以允许固定 $N$ 的硬截断，Suzuki 对右端段另有关于上端点的平均式。[Suzuki，引理 4 及式 (17)–(19)](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2014-07.pdf#page=7) · [Ethan Simpson Lee, *The prime number theorem for primes in arithmetic progressions at large values*](https://arxiv.org/abs/2301.13457)

取 $Q=\lfloor\sqrt H/\ell^4\rfloor$、$R=\lceil\sqrt H\,\ell^4\rceil$。宽弧半径记为 $b_q=1/(qR)$，$q\le Q$，各弧因 $2Q<R$ 而不交。对于约化分子 $a$，由单位群上的特征展开，
$$
 S_{\Lambda,b}(a/q+\beta)=\frac{\mu(q)}{\varphi(q)}D_{b,N}(\beta)
  +\frac1{\varphi(q)}\sum_{\chi\bmod q}\chi(a)\tau(\bar\chi)
       \sum_m a_\chi(m)e(m\beta)
  +O(\ell^2),\qquad D_{b,N}(\beta)=\sum_{M<m\le N}e(m\beta).
$$
末项只来自 $(m,q)>1$ 的素数幂，按 $p\mid q$ 逐个求和即得。Gauss 和满足 $\sum_\chi|\tau(\bar\chi)|^2=\varphi(q)^2$，含非本原特征，因为这是模 $q$ 的单位群对 $e(x/q)$ 的 Parseval 式。Gallagher 引理配合 (1)，取 $t=(2b_q)^{-1}=qR/2$。计入取整后 $QR\le H+\sqrt H/\ell^4\le2H$，故 $1\le t\le H\le N/4<N/2$；后文 Fejér 核所需的 $0\le t\le H$ 也在 (1) 的范围。于是得到 $\int_{-b_q}^{b_q}|\sum a_\chi(m)e(m\beta)|^2d\beta\ll Nb_q\ell^4$。对 $a$ 求平方和时正交性给 $1/\varphi(q)$ 的因子。因此记 $\mathrm{Err}_{q,a}=S_{\Lambda,b}-\mu(q)D_{b,N}/\varphi(q)$，
$$
 \sum_{q\le Q}\sum_a^*\int_{-b_q}^{b_q}|\mathrm{Err}_{q,a}|^2d\beta
 \ll N\ell^4\sum_{q\le Q} b_q\varphi(q)
 \ll N\ell^4 Q/R\ll N/\ell^4. \tag{2}
$$

## 三、宽弧内的小分母与中分母主项

当 $q\le\sqrt{P_0}$，在 $\mathfrak m_0$ 内有 $|\beta|\ge P_0/(qN)$。对两个 $b$，连续整数区间几何和都满足 $|D_{b,N}(\beta)|\ll\min(N-M,1/\|\beta\|)$，主项的总平方积分至多
$$
 \frac{CN}{P_0}\sum_{q\le\sqrt{P_0}}\frac{q}{\varphi(q)}
 \ll N/\sqrt{P_0}. \tag{3}
$$
这包含分母 $1$ 的零频两侧，且对半径 $P_0/N$ 也适用。

当 $\sqrt{P_0}<q\le Q$，仅需考虑平方自由 $q$，写 $q=d$ 或 $2d$，$d$ 为奇数。对任意实数 $\beta$ 和两种奇偶指标 $j$，
$$
 \sum_{a\bmod q}^* |z_j(a/q+\beta)|^4\ll \frac{q}{(\log(2q))^2}. \tag{4}
$$
证明时令 $b=\lfloor\log_2d\rfloor-2$，按连续 $b$ 个指数分块（末块可短）。每个块内先剥去起始二幂因子，它在奇模 $d$ 下可逆。完成分子至全部剩余类后，正交性要求两对块内二幂的和模 $d$ 相等。两边均小于 $d$，故为整等式。二进表示唯一性使有序四元组数至多 $2b^2$。筛选指数奇偶及相位 $e(2^\nu\beta)$ 不增此界。用四次范数的三角不等式合并 $\lceil L/b\rceil$ 块并除以 $L$ 即得 (4)，因为 $q\le\sqrt H$ 故 $b\le L$。对 $q=2d$，以 $a2^{-1}\bmod d$ 对应分子；所有实际频率为偶数，故坐标完全相同，$\beta$ 不变。

由第一节的 $\delta$，每个 $\beta$ 上使 $a/q+\beta\in E_L$ 的约化分子至多 $C\delta^{-4}q/\log^2(2q)$。在整条宽弧上直接积分，由正交性 $\int_{\mathbb T}|D_{b,N}|^2=N-M\le N$，给出
$$
 \ll_\delta N\sum_{q>\sqrt{P_0}}\frac{q}{\varphi(q)^2\log^2(2q)}
 \ll_\delta N/\log P_0. \tag{5}
$$
最后一步由 $\sum_{q\le X}q/\varphi(q)^2\ll\log(2X)$ 分部求和。该部分和界可将 $(q/\varphi(q))^2$ 写成 $\prod_{p\mid q}(1+\delta_p)$ 展开，$\delta_p=(1-1/p)^{-2}-1=O(1/p)$，且 $\prod_p(1+\delta_p/p)<\infty$；(3) 的平均欧拉函数界同理。对 $\beta$ 的一致性使得中分母估计无需把全部例外点移到有理中心。

## 四、宽小弧中的每个覆盖区间

任何宽弧外的 $\alpha$ 都有 Dirichlet 逼近 $\alpha=a/q+\beta$，$Q<q\le R$、$|\beta|\le1/(qR)$，从而 $H|\beta|\le1$。设 $K_H$ 为积分为一的 Fejér 核。其有限傅里叶系数给出
$$
 M_H(\alpha)=\int_{\mathbb T}|S_{\Lambda,b}(\gamma)|^2K_H(\alpha-\gamma)d\gamma
 =\frac1H\int_{\mathbb R}\left|\sum_{x<m\le x+H,\ M<m\le N}\Lambda(m)e(m\alpha)\right|^2dx.
$$
对 (1) 的短窗施以 Abel 求和。带 $e(m\beta)$ 后的 $L^2(dx)$ 范数至多
$$
 \|U_\chi(\cdot,H)\|_2+2\pi|\beta|\int_0^H\|U_\chi(\cdot,t)\|_2dt
 \ll (NH)^{1/2}\ell^2.
$$
在此处 $a$ 固定，不能使用对分子求和时的正交增益。Cauchy–Schwarz 与 $\sum|\tau|^2=\varphi(q)^2$ 给 **$\varphi(q)$** 倍的方差损耗。主特征的长度项每窗至多 $(H+1)/\varphi(q)$。非单位的素数幂每窗总重至多 $O(\ell^2)$。因此
$$
 M_H(\alpha)\ll N\left(\frac{H}{\varphi(q)^2}+\varphi(q)\ell^4+\ell^4/H\right)
 \ll N\sqrt H\,\ell^8, \tag{6}
$$
其中使用 $\varphi(q)\ge\sqrt{q/2}$ 及 $Q<q\le R$。

对第一节的每个网格区间，若其与 $E_L$ 的宽小弧部分相交，则从该交集中选中心 $\alpha_I$，保证 (6) 可用。区间内到该点的距离至多 $1/(100H)$，从 Fejér 核的正弦公式得 $\mathbf1_I\le C K_H(\,\cdot-\alpha_I)/H$。求和得宽小弧的贡献 $\ll NK H^{-1/2}\ell^8$。

由 (2)–(6)、$|u+v|^2\le2(|u|^2+|v|^2)$，最后用 Parseval 去掉高次素数幂，
$$
 \frac1N\int_{E_L\cap\mathfrak m_0}|S_{b,N}|^2
 \ll_\delta \ell^{-4}+P_0^{-1/2}+(\log P_0)^{-1}
     +H^{\,1/2-\rho/\log2+o(1)}\ell^8+N^{-1/2}\ell^2 .
$$
素数幂项使用 $\sum_{p^k\le N,k\ge2}(\log p)^2\ll\sqrt N\ell^2$。所有项在所列条件下趋零。若采用固定多对数 $H$，可挑选任意 $1/2<c_0<\rho/\log2$，要求 $P_0< Q$ 最终成立且 $H^{c_0-1/2}/\ell^8\to\infty$。在临界率 $c=1/2$，上式不给衰减。

两组候选系数以及交换坐标后的剩余类均用同一例外集结论。若把 $L$ 取成奇数，删去最后一项并重新归一化只引入 $O(1/L)$ 的坐标变化，第一节的坏筒反证允许这一变化。此处以偶数 $L$ 陈述即足以服务六幂任务。

