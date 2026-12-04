from pathlib import Path
from zipfile import ZipFile,ZIP_DEFLATED
import json,hashlib
P=Path(__file__).resolve().parent
record=json.loads((P/'SecondExample.kernel.json').read_text())
assert record['kernel_exit']==0 and record['source_sha256']==hashlib.sha256((P/'SecondExample.lean').read_bytes()).hexdigest()
readme="""# Zelinsky 根基界的第二个例子

N=3^31·5^21·17^12·257^6·117163^2·148727^2 是本原非亏数，最小分量为 117163³，等于 1608316251049747，大于 R=1141967133868035。这给出了论文中唯一性附问的反例。研究台的原界为 2R。

## 复算

在已有 Lean 4.36.0 和匹配 Mathlib 的 Lake 工程中，将 SecondExample.lean 置于工程目录，运行 lake env lean SecondExample.lean。第二例的独立内核重放结果及源码 SHA-256 在 SecondExample.kernel.json。

python two-smallest.py 只使用 Python 标准库。程序精确检查一直到上述 N，仅发现两个满足 min p^(v_p(n)+1)≥rad(n) 的本原非亏数。第一个是 4164647056479。two-smallest.json 是完整输出。

## 枚举为何封闭

偶数部分由 Even.lean 的 even_component 处理。对于奇数，记根基为 R，素因子数为 k。若每个分量至少为 R，相乘即 R^k≤nR。于是对给定 n 的上界可以限制每个 k 的根基。1 及素数幂均不能成为奇本原非亏的例子。十个最小奇素数的积已超过本检查在 k=10 时的根基上界，更高的秩也不再可能。

对候选支撑，有 D=R−2φ(R)>0。将最小素数 s 删除后必须严格亏。把丰度除以 R/φ(R)，各欧拉因子为 1−x_i，且普通坐标 x_i≤1/R，被删除坐标 x_i≤s/R。由于 ∏(1−x_i)≥1−Σx_i，可得 D<k+s−1。最后一个素数大于 D；若任何真前缀已有欧拉丰度大于 2，扩展到全支撑后的正差至少等于最后一个素数。奇根基不会等于偶数 2φ，因此所有真前缀均严格在 2 以下。

对前缀设 A=∏p、F=2∏(p−1)、g=F−A，尾部长 t。尾长至少 2 时，下一素数 p 满足 gp>F。所有尾素数均不小于 p，故须有 A·p^t>F·(p−1)^t；由 Bernoulli 不等式得 gp<tF。根基上界 X 还要求 A·p^t≤X。尾长为 1 时，末素数 q 由 gq=F−D 决定。程序枚举这些必要条件内的全部素数与正奇差，留下四个支撑。

对每个支撑，取各指数至少为 1 且下一次幂≥R 的最低指数向量。四个最低向量均非亏，故更大的向量都含非亏真因子。逐一核对这些最低向量的全部单素数删除，恰有两个通过。

参考来源为 Zelinsky，Must a Primitive Non-Deficient Number Always Have a Small Component?，JIS 29 (2026)，猜想 1 后（https://arxiv.org/html/2005.12115v5）。该根基已见 OEIS A350777（https://oeis.org/A350777）。
"""
files=['SecondExample.lean','SecondExample.kernel.json','two-smallest.py','two-smallest.json','Even.lean']
with ZipFile(P/'第二例-核验材料.zip','w',compression=ZIP_DEFLATED) as z:
    for name in files:z.write(P/name,name)
    z.writestr('说明.md',readme)
with ZipFile(P/'第二例-核验材料.zip') as z:
    assert z.testzip() is None
    assert all(z.read(name)==(P/name).read_bytes() for name in files)
