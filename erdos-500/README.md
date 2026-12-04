# Erdős 第 500 题 · 无四面体三图

从 n 个顶点的三元组中选边，要求每四个顶点都至少缺一条边。以 ex(n) 表示最多能选的边数，以 T(n) 表示平衡循环三部构造的边数。第 500 题问两者能否对所有 n 相等。本档案公开有限阶精确值、若干适用于任意点数的上界，以及对潜在反例的搜索和排除证据。一般命题仍然开放。[Erdős Problems 题面](https://www.erdosproblems.com/500)

## 有限阶精确值

| n | 14 | 15 | 16 | 17 | 18 |
| --- | ---: | ---: | ---: | ---: | ---: |
| ex(n) | 220 | 275 | 335 | 405 | 486 |
| 已分类的非同构极值图数 | 286 | 8 | 958 | — | 16 |

14 点上界从 3 点起逐阶生成父图，通过 11,142 份不可满足证书和 64,730 个置换见证覆盖全部扩张。17 点上界另有 958 份终层证书。求和删点界从 17 点推出 18 点上界。18 点等号分类先以整数证书证明必有一对顶点的共度为 11，再从 958 个 16 点极值图枚举两点扩张。[14 至 18 点证明、算法及文献](erdos500-17/14-18-结果.md) · [15 点分类](erdos500-17/regular15/classification-zh.md) · [18 点的整数证书说明](erdos500-19/triangle15/十八点极值必有共度十一.md) · [18 点分类与再扩张](erdos500-19/fixed-extremal-18/18点极值图与19点扩张.md)

## 19 点与其他有限排除

19 点已有 573 边构造。一个 574 边候选删去最小度点后只能剩 484 或 485 条边。这里给出 2,028 个指定的 17 点 405 边核心及其扩张检验、七部模板、已知极值图附近的改边搜索、共度与自同构群限制。全体 19 点图的上界尚未由这些搜索决定。主报告逐项列出每次排除的假设、轨道数、正对照及剩余范围。[19 点研究总表与证明](erdos500-19/19点反例搜索.md) · [双删链接法](erdos500-19/direct19/十九点双删链接.md) · [长素数循环](erdos500-19/十九点长素数循环.md)

## 任意点数的结构定理

- 一致替换允许各部独立选择内部边，跨部边的取舍仅由部标号多重集决定。若各部的内部边数满足各自的 T 上界，至多五部的替换仍满足总 T 上界。结论可沿树归纳。四部检查含 48,600 个算术区域，五部证书在 640 个模板轨道上覆盖 18,662,400 个整数区域。[四部证明](erdos500-19/四部替换定理.md) · [五部证明与证书](erdos500-19/five-cone-proof.md)
- 对不含诱导有向四环的完全多部定向，文中给出 Fon-der-Flaass 补三图的有限上界及等号条件，并研究单条跨部弧缺失和更一般的缺弧判据。[完全多部上界](erdos500-19/full-multipartite-proof.md) · [等号条件](erdos500-19/multipartite-equality-audit.md) · [单条缺弧](erdos500-19/one-arc-multipartite-proof.md) · [缺弧判据](erdos500-19/missing-arc-criterion.md)
- 对 n ≥ 17 的平衡三部定向，允许任意跨部点对缺弧仍满足 T 上界。其他报告推导克隆点与四环的关系、任意宽度及正则零一矩阵的交替矩形不等式，以及素数长度单循环的限制。[平衡三部定向](erdos500-19/平衡三部图任意缺边.md) · [克隆与四环](erdos500-19/clone-four-cycle-proof.md) · [任意宽度矩形](erdos500-19/rectangle-arbitrary-width.md) · [正则矩形](erdos500-19/rectangle-regular-proof.md) · [固定点与单循环](erdos500-19/固定点与单循环.md)

## 复算和证据类型

从本目录进入 `erdos500-19` 即可单独核验五部定理的两项有限计算。核验器重新构造模板并对证书执行整数多项式检查。完整论文还用到四部定理及所引用的完全多部上界。

```powershell
cd erdos500-19
python -X utf8 verify_five_template_orbits.py
python -X utf8 verify_five_cone_cover.py --all
```

其余复算的版本、编译命令和输入均见各报告。较大目录及证书存放在 GitHub Release。在全新签出的仓库中，下载所需的 `500-` 开头的附件到同一目录。下面的命令从 `erdos-500` 运行，默认恢复全部附件，追加特定文件名可单独恢复。某些附件还原为原始相对位置的 ZIP，再按对应证明说明解压。小规模见证、源码和报告可直接在仓库中阅读。[逐包下载与用途](DATA.md) · [下载研究数据](https://github.com/Misakura-R1n/number-theory-research-notes/releases/tag/research-2026-12-05) · [附件 SHA-256、字节数与目标位置](assets.json)

```powershell
python -X utf8 restore_assets.py ../downloads
```

公开包中的 DRAT-trim Windows 检查器由附带的 MIT 许可 C 源码重新构建。Windows MinGW 可在 `erdos500-14/cert-chain-3-14` 目录运行 `gcc -O2 -s -Dgetc_unlocked=getc drat-trim.c -o drat-trim.exe`。Unix 可运行 `cc -O2 drat-trim.c -o drat-trim`。历史运行清单可能记录旧可执行文件或旧 ZIP 的哈希，下载完整性以本目录的 `assets.json` 为准。图目录、DRAT 证明和整数证书保有各自的校验方法。[固定版本源码与许可证](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/drat-trim.c)

Lean 文件涉及已形式化的删点恒等式、构造下界与算术引理。有限分类和其他穷举结果由随附的枚举器和证书检查器支持。研究台没有对本档案给出整题通过回执。本档案不主张发表优先权。构造及方法的主要背景见各篇参考文献。[Frohmader，More Constructions for Turán’s (3,4)-Conjecture](https://pi.math.cornell.edu/~froh/turanconj.pdf) · [Razborov，On the Fon-der-Flaass interpretation of extremal examples for Turán’s (3,4)-problem](https://arxiv.org/abs/1008.4707)
