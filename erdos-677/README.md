# Erdős 677：不交等长区间的最小公倍数

设前后两个整数块为 $(n,n+k]$ 和 $(m,m+k]$，其中 $m\ge n+k$。若两个块有相同的最小公倍数，计算与区间估计给出 $m>50000k$。任取前块元素 $x$ 和后块元素 $y$，把 $y/x$ 写成既约分数 $b/a$，则 $b/a<3$ 且 $a+b\ge12$。证明使用 $a(m+j)-b(n+i)$ 对公共最小公倍数中素数幂的约束。[推导、渐近式和复算命令](clip/slope-obstruction.md) · [原题](https://www.erdosproblems.com/677)

长度五时，用两个块的中心 $x,y$ 表示，枚举连分数基附近的本原方向，再对每个方向精确求公因子尺度。对 $x/\gcd(x,y)\le10^{1000}$ 的 61,106 个候选方向，所有还原的解都重叠。这个界允许任意公因子尺度。运行 `python clip/five_directions.py 1000` 可重算此项。

长度三、四的结论已有发表，附录给出 Thue 方程、整点资料和 PARI/GP 脚本的独立核对。三个 `rect-*.txt` 文件保留起点和长度有界的早期搜索。一般长度尚未解决。[长度一至四](intervals-through-four.md) · [Danesh 与 Bianchetti 的论文](https://doi.org/10.14445/22315373/IJMTT-V72I9P101)
