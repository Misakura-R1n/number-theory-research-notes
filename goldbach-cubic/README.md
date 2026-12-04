# 稀疏三次指数和的八阶矩

取整系数三次多项式 $P$，集合 $A\subseteq\{1,\dots,M\}$，记 $Z=|A|$。研究台任务 `L-goldbach-blue-cubic-eighth-sparse-saving` 要对稀疏支撑上的八阶矩给出带 $M^{7/8}$ 的节省。这里保存了七次研究提交合并后的 [Lean 源码](BlueCubicEighthSparseSaving.lean)。对一般支撑，总八阶矩的目标估计仍然开放。

| 可以复用的结果 | Lean 声明或命名空间 |
|---|---|
| 将八阶矩化为四项和的碰撞数，以支撑差集、近重合的二项和以及子集和关系约束计数 | `SparseDifferenceSet`、`SparseResidual`、`SparseNearPairs`、`SparseDistinct` |
| 固定支撑大小的抽样恒等式，并将余项估计化归到逐顶点剥离 | `SparseSampleBound`、`SparsePeel.vertex_peel`、`BlueCubicSparse.bound_of_light_vertex` |
| 当 $Z\le M^{5/8}$、$Q\le M^{11/8}$ 时，控制分母至 $Q$ 的有理网格附近宽度 $2/M^3$ 的加权积分 | `SparseFarey.rational_arc_bound` |
| 在每个素数网格独立平移时给出弧积分上界；分母至少为 $M$，其和至多为 $M^2$，并须与首项系数互素 | `SparsePrimeGrid.prime_arcs` |
| 控制四项和表示数较大的尾部、平移差值的纤维以及具有小线性亏量的碰撞 | `BlueRichTail`、`SparseShiftFiber`、`BlueRichArithmetic.reduced_mass_target` |

最后一个定理可单独使用。以源码中的 `shortReducedRows P A Q` 选取行。当 $QZ\le M^{7/8}$ 时，这些行的质量至多为 $C_{P,\varepsilon}M^\varepsilon(M^{7/8}Z^4+Z^5)$。剩余行的质量仍需估计。有理网格和尾部结论也各有自己的适用范围，精确量词在定理声明中。

复核环境为 Lean 4.36.0，依赖是研究台的三个社区模块。可在下列固定版本的项目 `lean/` 目录中编译文件。

```sh
lake build Conjectures.Cuts.Task03400ed3c3aedc6b6eaf1e6b Conjectures.Cuts.Task3fe8f4b6a312c7250b2be3b3 Conjectures.Cuts.Taskfce4f897e7865b76996c44a5
lake env lean /path/to/goldbach-cubic/BlueCubicEighthSparseSaving.lean
```

有限计数部分改编自 guino-yang 的 Apache-2.0 证明。傅里叶恒等式取自社区模块，仿射关系估计取自 p60src，平移相关估计取自 zsc907。源码开头列出模块名，并注明 Hughes 和 Wooley 的离散限制估计与支撑和集论证。[研究台固定版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/eb511f0fb08cf7fa94cbb4716fbb654aa4a4dd9b/lean) · [讨论 5542](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5542) · [Apache-2.0](../licenses/Apache-2.0.txt)

本次发布前，已将所附源码在锁定工程中用 Lean 4.36.0 重新编译，进程以代码 0 结束。[七次研究记录与各步来源](research-log.md)
