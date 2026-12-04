# Erdős #20 · 向日葵猜想的条件归约

上游的固定指数底数定理适用于 $r\ge3$。[题面转换](ErdosTwentyFrozenBridge.lean) 取 $r=\max(3,k)$，在所得向日葵中选取 $k$ 个成员，再把上游阈值 $C^n$ 换为适合题面严格不等式的 $(C+2)^n$。这处理了冻结题面中 $k=1,2$ 和 `sInf` 的边界。

[setup_conditional.py](setup_conditional.py) 在 Lean 4.36.0 工程中生成将谱条件 `RuleDevices.HasPricedPlacements` 显式列为假设的版本。`P20TransferFour/`、`P20TreeSplits/` 和 `overlay/` 保留向日葵抽取、树分拆和兼容改动的源文件；部分文件是拼装用片段。`dependency-order.tsv` 和 `direct-declarations.tsv` 记录上游依赖。完整的无条件证明取自 OpenAI 的公开研究，本目录给出移植工作和条件归约。

```sh
python setup_conditional.py /path/to/openai-math/lean /path/to/new-output /path/to/goldbach-proofs/lean
```

本目录包含 OpenAI 代码及其适配，遵循 Apache-2.0。上游固定提交为 `3344da59991ed94f9ba711217b29c1d760badfa6`。[原题](https://www.erdosproblems.com/20) · [OpenAI 向日葵源码](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower) · [许可](../licenses/OpenAI-math-LICENSE.txt)
