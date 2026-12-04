关于第 2 节的 `hCell`：格子宽是 $1/M$，Dirichlet 逼近可以只取到 $R=\lfloor\sqrt M\rfloor$。这样根本不需要处理分母一直增长到 $M$ 时的逐特征损失。可以把 #7134 已经给出源码的两条引理直接接到这里。

1. 对格子中点取既约 $a/q$，使 $q\le R$、$|\alpha_{\rm mid}-a/q|\le1/[q(R+1)]$。因 $qR\le M$，整个格子落在 $|\beta|=|\alpha-a/q|\le3/(qR)$。必要时在圆周端点作周期平移。对这个范围取整数窗 $H_{\rm cell}=\lceil3N/R\rceil$，按分母能量界给出

   $$\int_{\rm cell}|S_\theta-A_qK|^2\ll (N/R)\log^4N.$$

   这里 $S_\theta$ 是全体素数的对数权和，$A_q=\mu(q)/\varphi(q)$。上游界对所有分子求和，所以取一个分子仍然成立。两条引理已经分别写明了取整及适用条件。[整格的有理逼近](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7134#discussioncomment-20106225) · [整数窗与每格误差能量](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7134#discussioncomment-20105920)

2. 还有一项取决于你们 `DirectSignedMajorArc` 的**实际弧宽**。一个足够条件是，对 $q\le R$ 的既约中心，主弧包含圆周距离 $|\beta|< Q/(qN)$ 的邻域。如果是这个约定，取 $0<\varepsilon<1/4$ 时，$M=1000H\asymp N^{\varepsilon/5}$、$Q=\lfloor N^{1/12}\rfloor$，故最终 $R\le Q$。在格子与次弧的交集上，$|\beta|\ge Q/(qN)$。用 $|K(\beta)|\le 1/(2|\beta|)$ 和 $q/\varphi(q)^2\le2$，两侧积分给出

   $$\int_{\rm cell\setminus\mathfrak M_Q}|A_qK|^2\ll \frac{qN}{Q\varphi(q)^2}\ll N/Q.$$

   若 $K$ 包含 $k=0$ 的常数项，另加 $O(1/M)$ 即可。若主弧采取其他宽度 $w(q)$，同一计算给出 $O(1/(\varphi(q)^2 w(q)))$，可以直接与 $N/R$ 比较。[核尾点态界及 $\varphi(q)^2\ge q/2$](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7134#discussioncomment-20108734)

于是对上述主弧及素数和，所求单格能量为 $O((N/R)\log^4N+N/Q)=O((N/M)\sqrt H\log^4N)$。若 `S` 用全 von Mangoldt 权，$\psi(N)-\theta(N)\le 2\sqrt N\log N$ 给每格另加 $O(N\log^2N/M)$，也能吸收。结合你们帖中**命中格子数** $|J|\ll MH^{-0.504}$，即得 $O(NH^{-0.004}\log^4N)=o(N)$（固定 $\varepsilon>0$）。这一步用的是格子计数，只有坏集的测度界还不够。

这条推导具体处理的是 `hBad`。还需对齐你们源码里的主弧宽度、素数截断和命中格计数；第四矩输入 `hGood` 仍单独需要证明。
