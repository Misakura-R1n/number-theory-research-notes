# 数论与组合问题研究笔记

这里保存 2026 年 12 月 4–5 日的手稿、Lean 源码、搜索程序以及支持相应结论的有限证书。下表列出每项结果的量词。正文中的核验日期和任务状态是研究当时的记录。

| 题目 | 结果与阅读入口 |
| --- | --- |
| 蓝队三次指数和的八阶矩 | 对任意支集得到依赖和集大小的上界。它覆盖固定倍增条件和全部小支集。均匀随机的定基数支集另有尾界，中间密度的任意确定支集仍有缺口。[和集证明](cubic-sumset-20261204/和集分支.md) · [随机支集](cubic-sumset-20261204/Probabilistic.md) |
| Hecke 矩 | 论文中的扭曲素数和估计给出纸面论证。Lean 将所需估计保留为显式假设，核验了从该估计到完整目标的归约。入口为 `HeckeDelta.frozen_from_twisted_prime_bound`。[纸面证明及文献](hecke-moment-shadow-20261204/证明与核查.md) · [合并定本](hecke-frame-20261204/RedTeamAHeckeMomentShadow.lean) · [历史核验记录](hecke-frame-20261204/kernel.json) |
| Erdős 9 | 对给定周期用整数权重排除同余覆盖，记录涵盖 19 个周期。素性判定使用 SymPy。[周期及复算方法](erdos9-double-cover/有限周期.md) |
| Erdős 91 | 相邻规模最优不同距离数相等时，删除一个点得到多个不相似的最优构形。Lean 结论覆盖无穷多规模；“所有充分大规模”仍取决于跳点。[删除判据](erdos91-20261204/证明说明.md) · [跳点分析](erdos91-20261204/JumpExchange.md) · [Lean 定本](erdos91-20261204/Erdos91Verified.lean) |
| Erdős 132 | 对文中列出的分圆母构形检索过候选反例，范围和剩余情形见表。[筛查记录](erdos-refute-20261204/审查结果.md) |
| Erdős 273 | 183 个剩余类覆盖全部整数，唯一重复的模数为 4。对满足原题互异条件的任意覆盖，另有至少 91 项的障碍。固定奇侧后还有新素因子门槛。目录提供具体剩余类、替换方法及独立整数核验器。[显式构造](erdos-refute-20261204/仅模四重复的覆盖.md) · [项数下界](erdos-refute-20261204/全异覆盖的项数下界.md) · [数位替换](erdos-refute-20261204/CoordinateTransfer273.md) · [局部交换及证书](erdos-refute-20261204/class-exchange/batch/README.md) |
| Erdős 366 | 对指定平方自由核的范围，通过二次域下降及无条件 Thue 求解排除所有高度。另一路对角三次曲线核查有独立的有限核范围。[核范围、PARI/GP 命令和原始统计](erdos-366-20261204/README.md) |
| Erdős 500 的 19 点情形 | 405 个指定父图在两种独立实现中均无法扩展到目标。这里的目录代号 `p519` 指这组子问题。两条新增边的审计与其输入图保存在同一专题。[一条新增边](../erdos-500/p519/single-extra/README.md) · [两条新增边](../erdos-500/p519/two-extra-audit/README.md) |
| Erdős 719 | 对最大团装填的饱和剩余给出结构引理，并记录有限阶枚举的条件及输出。[结构引理与归约](erdos719-screen/SaturatedCore.md) |
| Erdős 963 | 任意正起点的 40 项等差数列中，32 元子集必含一个具有互异子集和的六元组。整数区间 1 至 40 中，避免这种六元组的最大大小为 24。另有指定基底及格直积的结果。[仿射窗口](erdos963-directed/仿射窗口核查.md) · [基底排除](erdos963-directed/核查.md) · [格直积](erdos963-lattice/直积核验.md) |
| Farey 反射筛 | 在文中证明适用的范围内，最大的失败偶数为 19,094,700,032。超过上限后半素数项可能非零，渐近统一估计仍待证明。[范围和核验](farey-reserve-20261204/核查.md) |
| 二次素数筛 | 对程序所定义的计数比，逐点检查至 20,000,000。最大比值为 28/135，在 450 处达到。大范围上界仍待证明。[C++20 源码](quadratic527d/range_check.cpp) · [保存的输出](quadratic527d/bounds-20000000.txt) |
| Harman 筛的递归尾项 | 采用三组网格独立运行公开的整数下界程序；两组给出的节省量超过目标 0.032，另一组低于目标。[网格参数与输出](quadratic-sieve-frontier/README.md) |
| 17 块单位方块装箱 | 对每个分母 64 至 7785 构造精确的格点探针反例。另有近墙收费证书障碍与近邻命题的等价归约。[分母及收费结果](two-board-constructive/findings.md) · [近邻等价](two-board-constructive/close-pair-equivalence.md) |
| 无三点共线 | 研究半转对称例、三重周期提升以及四条平移抛物线的横移三点组权重。[有限例](two-board-constructive/halfturn-k4.json) · [三重提升](two-board-constructive/threefold-lift.md) · [四条抛物线](two-board-constructive/parabola96-notes.md) |

对方块装箱等切题作量词核对时，还保留了 33 个题号对应的恢复记录，含 Lean 生成器和原始输出。[恢复方法与数据](two-board-constructive/statement-recovery/README.md)

### Lean 重放

三个合并文件的 SHA-256 与各自目录中 `kernel.json` 的原核验记录对应。Hecke 合并源码来自提交 `bfa5e3a8490c2f7fd898ad1648fb1a15751b33ea`，同目录还有按引理拆分的源码。三次指数和使用三个已公开的社区模块，Hecke 使用两个。重放程序从下列固定版本的正式仓库取得这些模块，并按核验记录中的摘要校验每一份。上游研究仓库采用 Apache 2.0，许可证副本随本目录提供。[上游固定版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/386e03601011a29075b0ce6c1f08ea328a96c121) · [许可证](LICENSE-upstream-Apache-2.0.txt)

安装 Elan 和 Python，在上游的 `lean/` 目录运行 `lake exe cache get`，保留锁定的 Lean 4.36.0 和 Mathlib。回到本目录执行以下命令，把 `/path/to/goldbach-proofs/lean` 换成该目录的位置。每次重放在独立临时目录编译，并对合并模块运行 `leanchecker`。

```sh
python replay_lean.py cubic /path/to/goldbach-proofs/lean
python replay_lean.py hecke /path/to/goldbach-proofs/lean
python replay_lean.py erdos91 /path/to/goldbach-proofs/lean
```

### 计算证书与数据

- Erdős 963 的压缩包内有保存的 DRAT 证明、六份六元组表及仿射窗口证书。将八个文件解压到 `erdos963-directed/` 内，然后按该目录手稿末尾的命令核对。DRAT 回放需要 Python-SAT 和 `drat-trim`，可通过环境变量 `DRAT_TRIM` 指定可执行文件。压缩包 SHA-256 为 `a07f4fb7575db35551a57cab1b5be901577642e52e54d0b2b9b495cb7802e236`。[下载证书](https://github.com/Misakura-R1n/number-theory-research-notes/releases/download/research-2026-12-05/erdos963-certificates.zip)
- 在 `two-board-constructive/` 运行 `python prepare_inputs.py` 可以按固定提交获取三个上游输入，核对 SHA-256 并重建 `sample_charge.cpp` 所读的数表。几何挑战中的点位、锚点和先前公开的 17 块下界应归于所引用的原作者。[Square Packing Atlas](https://github.com/evand/square-packing/tree/77047ca5522ad8e895b76c508f9f76f5a96949b2) · [R071 原始证书](https://github.com/Guzhou0806/n17-square-packing/tree/8c11f6962506940c5de67a9fa73b3d1e2e151196/certificates/R071-C029)
- Erdős 273 的文本和 JSON 保留搜索中的候选、失败记录和正控，`candidate`、`search` 等文件名表示生成阶段。定论所用的具体文件及命令以相应手稿为准。例如在该题目录运行 `python check_private273.py private-no2-nine.txt --ban 2` 可复核 181 项奇侧覆盖。26 份批次元数据中的输入路径已改为本专题内的相对路径。[复核方法](erdos-refute-20261204/仅模四重复的覆盖.md)
- 编译 `quadratic527d/range_check.cpp` 需要 C++20。在其目录执行 `g++ -std=c++20 -O3 range_check.cpp -o range_check` 和 `./range_check 20000000` 可重现报告。三个后续二次素数候选仅留有题面，见[候选目录](quadratic-finite-dec5/README.md)。
- `cut-local/` 保存按题面措辞匹配的切题前提索引。该匹配仅用于定位研究资料。在该目录运行 `python read_local_cuts.py /path/to/goldbach-proofs` 可用指定检出版本和归档词表重建；仓库版本会影响结果。[索引数据](cut-local/open-premises.json)

各专题保留原始论文、讨论、正控及已知构造的署名链接。Erdős 题号沿用 Erdős Problems 的公开编号。部分说明同时指明平台冻结题面、普通数学叙述和论文定理之间的差别。[Erdős Problems](https://www.erdosproblems.com/) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
