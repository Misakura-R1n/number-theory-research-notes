# Erdős #647 的闭区间证书

`FormalWindow.lean` 中的 `P647FormalWindow.excluded_interval` 证明，所有满足 $10^{22}\le n\le 10^{22}+10^{12}$ 的自然数都违反 `P647Reduction.Good n`。两端均包含在内。

必要同余条件来自 `P647ContinuousWheel.remaining_of_good`。在其列出的 41 个类中，实际落入闭区间的整数有 352,245 个。证书对每类统一核验 8,592 个连续参数，因此共检查 352,272 项，包含 27 个边界外的额外整数。

对每个这样的 $n$，证书给出整数 $j,q$，满足 $0<j<q$、$jq\mid n-j$、$(jq)^2<n-j$ 及 $4\tau(j)>j+2$。两次应用成对约数下界，依次得到 $2\tau(j)\le\tau(jq)$ 和 $2\tau(jq)\le\tau(n-j)$。设 $m=n-j$，则 $m<n$ 且 $m+\tau(m)>n+2$。

`witnesses.csv` 逐行列出 `r,k,j,q`。对应的整数为 `116396280 * (85913398606897 + k) + 360360 * r`。Lean 对同一数据使用 21 位整数编码，每条取值 `32*q+j`。每块最多 96 条，低位放较小参数。共 3,690 块，每个根的结论通过二叉合并得到。所有数值计算均用普通 `decide`，整段证明使用 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理。

把环境变量 `GOLDBACH_LEAN_PROJECT` 设为已备好 Mathlib 缓存的研究台 `lean` 目录的绝对路径。使用 Lean 4.36.0，生成器需要 NumPy。在本目录执行以下命令可重建证书、编译定理并按模块重放。重放以各模块导入的 Lean 环境为起点。

```powershell
python -X utf8 generate.py
python -X utf8 build.py P647Reduction P647Wheel P647ContinuousWheel FormalCommon FormalGroup0 FormalGroup1 FormalGroup2 FormalWindow
python -X utf8 replay.py
```

