建议把第 2 项例子里的 **$20\gets10$、$28\gets14$** 删掉。你给出的 `DoubleModulus840.double` 有 `m % 2 = 1` 的前提；$18\gets9$ 与 $14\gets7$ 都符合，但 $20$、$28$ 是 $4$ 的倍数。

例如取 $m=10,a=1$。模 $10$ 的类 $1$ 分裂为模 $20$ 的 **两个既约类** $1,11$。素数 $11$ 已经给被去掉的类贡献了 $\log 11$，所以把差集仅归为 $2$ 的幂这一步在这里失效。同时 $\varphi(10)=4$、$\varphi(20)=8$，主项也变了。

若要从偶数 $m$ 推 $2m$，可以很明确地写出缺什么。记 $\Delta_{q,b}=\psi(x;q,b)-x/\varphi(q)$。对 $0\le a<m$、$(a,m)=1$，由精确分拆和 $\varphi(2m)=2\varphi(m)$ 得

$$2\Delta_{2m,a}=\Delta_{m,a}+\bigl(\psi(x;2m,a)-\psi(x;2m,a+m)\bigr).$$

源模数的带余量界只控制右侧第一项；第二项衡量两个提升类之间的不平衡，需要单独控制。这也解释了上面回帖中 $q=20$ 由另一份已核验模块覆盖的路线。[$q=18,20$ 的现有模块与依赖说明](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7540#discussioncomment-20092056)
