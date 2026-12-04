# 哥德巴赫专题讨论和计算笔记

各目录保留讨论时使用的定义、常数、反例、证明稿及对应 Lean 附件。

| 主题 | 可以核对的内容 |
|---|---|
| [讨论 7134](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7134) | 无权素数计数在主特征下的反例、加权前缀估计的转换、短窗、Rankin 尾部及素数幂弧估计。[源码和讨论稿](discussion-7134/) · [计数反例](discussion-7134-check/) · [Rankin 计算](discussion-7134-rankin/) |
| [讨论 7207](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7207) | 对模 3 主弧中心的符号按剩余类校正，并证明靠近中心时的扰动界。[Lean 文件](discussion-7207/) · [估计与适用范围](discussion-7207-check/) |
| [讨论 7538](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7538) | 把 Bennett、Martin、O’Bryant、Rechnitzer 的有限区间界落实到网格端点及倍增步骤。[证明稿和端点引理](discussion-7538/) |
| Mertens 显式界 | 分区间分部积分、模块接口和常数端点的检查。核对脚本使用研究台锁定的 Lean 工程。[源码与模块指纹](mertens-audit-20261201/) |
| GRH 下的例外集 | 用不变测度的熵条件描述例外集，对删去主弧后的二次积分给出条件估计；文末列出区域内部仍需要的输入。[完整推导和来源](packet3-exceptional-set-audit.md) |
