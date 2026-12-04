# 14 个顶点的四面体禁形问题

对简单无向三元超图，14 个顶点且不含四面体时，最多有 220 条边。这里的四面体指同一组四个顶点上的四个三元组都是边。本包保存从 3 个顶点到 14 个顶点的有限计算证明。

## 在 Windows 重放

解压整个 ZIP，在解压目录执行以下命令。原始完整重放使用 64 位 Python 3.13.17，程序只导入 Python 标准库。

```powershell
Set-Location cert-chain-3-14
python replay.py --checker ./drat-trim.exe --output reproduced.json
```

成功时，程序最后输出 `verified 11142 cases and 64730 witnesses` 并返回退出码 0。用所附 Windows 检查器复核时，`reproduced.json` 的内容应与同目录的 `manifest.json` 相同。Linux 或其他 Unix 系统可在该目录用 `cc -O2 drat-trim.c -o drat-trim` 编译检查器，将命令中的参数改为 `--checker ./drat-trim`。自行编译会改变报告中 Windows 可执行文件对应的校验值。

若需快速检查路径和工具能否工作，可在同一目录运行

```powershell
python replay.py --lo 4 --hi 7 --checker ./drat-trim.exe
```

这一小段包含 15 个证书和 993 个置换见证。完整计算还会验证一个 220 边构造，对其 1,001 个四点集逐一排除四面体。

## 文件

- 顶层 `level-3.txt` 至 `level-13.txt` 依次保存删去最小度顶点后各阶可能用到的代表图。三元组按顶点的字典序编号，十六进制整数的第 i 位表示第 i 个三元组是否为边。
- `cert-chain-3-14/to-*.zip` 共 158 个分片，覆盖 3→12 的所有层及 13 点的 175、176 边分支。内部每个 `witnesses.json` 记录缺失的配对、目标图、置换及相应 CNF 和 DRAT 的 SHA-256。
- `cert-12-13/parents-*.zip` 共 100 个分片，覆盖全部 4,974 个 12 点父图向 174 边的 13 点图扩张的情形。
- `cert-13-14/` 含 138 个 13 点父图的最终反证、原始 CNF、逐图记录及验证日志。其中 `manifest.json` 将图掩码映射到各证明文件前缀。
- `cert-chain-3-14/replay.py` 从图的数据重新构造每个 CNF，调用 DRAT 检查器，并逐个三元组验证置换给出的同构。数学归纳和基数约束的说明见同目录 `README.md`。既有完整重放的报告与明细分别在 `manifest.json` 和 `replay.log`。
- `SHA256SUMS` 列出除它本身之外的每个归档成员的 SHA-256。`verify_files.py` 能在解压后校验这些文件。归档根目录另保存产生证明的脚本和本地原生搜索程序。证书重放通过 `replay.py` 即可进行。

## 来源

各阶图目录、置换见证、证明文件和重放脚本由本地有限枚举及核验生成。此前的 13 点极值结果见 Jing Zou 的学位论文。本包从 3 点起自行重建各层。关于三类构造和相关构造族，可参见 Andrew Frohmader 的论文。[Jing Zou，Computational techniques in Turan problems](https://repository.rit.edu/theses/651/) · [Andrew Frohmader，More Constructions for Turán’s (3,4)-Conjecture](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v15i1r137)

不可满足证书使用 PySAT 提供的 CaDiCaL 1.5.3 生成。部分枚举使用 MiniCard，部分扩张见证由随附的 `link_search.cpp` 产生。[PySAT 项目](https://pysathq.github.io/) · [CaDiCaL 项目](https://github.com/arminbiere/cadical)

DRAT-trim 源文件署名 Marijn Heule、Nathan Wetzler，并含 MIT 许可证。所附 `drat-trim.c` 与下列提交中的原文件按字节相同，SHA-256 为 `d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee`。[所用 DRAT-trim 固定版本源码](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/drat-trim.c)
