# Erdős 850：三组相邻整数的素因子集合

问题要求找到正整数 $x<y$，使 $x+i$ 和 $y+i$ 在 $i=0,1,2$ 处分别具有相同的素因子集合。现有计算得到两个必要条件：$y-x\ge 2\,022\,005\,730$，以及 $x>100\,000$。第一个结论由两套 Pell 枚举和有限整数优化得到；第二个结论由一次覆盖全部小起点的枚举得到。全称问题仍开放。[原题](https://www.erdosproblems.com/850)

## 差值界与证明

[推导](radical-triples.md)从三对位置的奇根基互素出发。对每两位置，奇根基乘积不超过百万的支撑均可通过 Pell 方程在任意高度完成检查。另外至少两个位置各含一个大于 97 的素因子。满足全部必要条件的最小允许根基乘积是 $997\cdot1005\cdot1009$，其两倍给出差值界。[独立实现](small-gap/双位置独立复核.md) · [结果摘要](small-gap/radical_lower_bound.json)

[幂邻项的分类](fourth/PowerObstruction.md)给出第一或第三个位置受幂约束时的排除及广义 Makowski 对的有限实验。Makowski 的原例匹配两个位置。原文列明推广计算的参数范围和来源。

## 小起点枚举

$x=1$ 时第一位置的素因子集合为空，迫使 $y=1$。对 $2\le x\le100000$，程序先应用幂、光滑数和双位置排除，剩余的 $x$ 选用一对位置，列举允许支撑的全部 Pell 解，再精确检查三个位置。第二起点 $y$ 没有预设上界。六份 `small-start-*.json` 覆盖首尾相连的六段，均无见证；其中有一个更大的起点匹配了选定的两个位置，检查第三位置后排除。这项最后的固定起点枚举尚缺第二套独立实现的复核。

在本目录执行 `python bounded_start.py 2 10000` 复算首段。其余区间为 10001–20000、20001–40000、40001–60000、60001–80000、80001–100000。程序输出每种排除的计数和对 Pell 检查行的摘要。

## 数据与复算

1. 运行 `python fetch_inputs.py`，按 SHA-256 验证 Mulder、Sterner 和 van Woerden 的光滑相邻数数据及 Najman 的偶中心表。然后运行 `python test_twins.py` 和 `python test_gap_two.py`。[Zenodo 数据](https://zenodo.org/records/18234089) · [Najman 原始表](https://web.math.pmf.unizg.hr/~fnajman/evensort.txt)
2. 安装 Python 包 SymPy。双位置的百万界与十万界可在 `small-gap` 中按[说明](small-gap/双位置独立复核.md)逐项对照。基本解、支持清单和索引按原相对路径从[完整 Pell 表](https://github.com/Misakura-R1n/number-theory-research-notes/releases/download/research-2026-12-05/erdos-850-pell-tables.zip)解压到当前目录。紧凑复核包另见[百万界压缩包](small-gap/two-position-million-audit.zip)。
