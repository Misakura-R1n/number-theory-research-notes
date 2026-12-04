# Erdős #174 · 有限欧氏 Ramsey 构型的分类

分类定理和原始形式化由 OpenAI 给出。本次工作把 `classification_nonempty` 所依赖的 28 个模块移植到研究台锁定的 Lean 4.36.0 和 Mathlib，再把有限指标族的结论移到有限子集题面。空集、单点集、单色及零维宿主需要分别处理。[port](port) 收录五个单独保存的兼容性移植文件，保留上游模块名。在上游 Lean 源码树中，它们位于 `OAI/Combinatorics/EuclideanRamsey/`。[原始源码和作者署名](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/EuclideanRamsey) · [Apache-2.0](../licenses/OpenAI-math-LICENSE.txt)

本账号的保密提交在生产核验器的题面检查阶段收到 `REJECTED (statement)`。同一证明用维护者提出的修复在本地重放时通过，内核复核了 1,048 个常量。原提交保留在研究台的保密渠道。公开 issue 提供提交编号、原诊断和本地重放结果。[诊断和复核请求](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7674#issuecomment-7400608054)

研究台后来公开了 **hydrogenluis** 的已核验实现。该实现有独立的作者和核验记录，读者可直接查看完整源码。[研究台公开的完整证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1b01c37af6a6c97b287818deb3c84d539581164e/lean/Conjectures/Erdos/P174.lean)
