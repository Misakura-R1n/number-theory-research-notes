# 从切题前提恢复正式命题

研究方块装箱切题时，为了确定约束、严格不等号和量词，先逐项读取上游 Lean 前提，再将表达式展开并规范化绑定变量。这里保存两次提取使用的 Lean 文件、输出及与研究台题号的对应关系。它们生成命题的文本表示。

第一批在 `loc.json` 中记录 16 项，扩大范围后在 `allloc.json` 中记录 291 项。每一项保存原文件、前提编号及 Lean 表达式。两个生成器的输出分别为 `raw.txt` 和 `allraw.txt`。`direct.json` 保存直接匹配；`reconstructed.json` 提供 33 个题号的恢复记录。可在有 Mathlib 的锁定 Lean 4.36.0 项目中使用 `lake env lean /path/to/Complete.lean` 重新显示扩大范围的前提。

原始命题和声明来自上游题库，其 Apache 2.0 许可证副本在本归档内。[上游题库](https://github.com/CGandGameEngineLearner/goldbach-proofs) · [许可证](../../LICENSE-upstream-Apache-2.0.txt)

最后的方块装箱表收录 33 条冻结命题；无三点共线表收录 43 条。发布整理逐条对公式正文计算 SHA-256，分别与表中 `statement_sha256` 及 `sha` 字段比对，76 条全部相符。`no-three-in-line/raw.txt` 保留了中间提取器的错误输出，以便区分未通过的打印尝试及最终匹配结果。[方块装箱定本](square-exact-all33.json) · [无三点共线定本](no-three-in-line/all-43-frozen.json)
