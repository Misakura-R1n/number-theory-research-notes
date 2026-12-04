# 勒让德平方窗中的两个权模型

四个 Lean 模块把两个逐窗问题中的局部论证独立形式化。精确除数模型给出条件构造：若可用的粗糙合数足以同窗匹配全部素数，就能将素数的权转移到这些合数，保持各小除数的总量。主弧模型给出必要条件：一旦有指定的非负权，含素数的中央窗对应的缓冲窗内必须有足够多素数，数量满足显式对数下界。两个问题均还缺逐窗估计。[定义、结论与边界](核验结果.md)

## 复算

使用 Lean 4.36.0 和 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。将环境变量 `LEAN_PROJECT` 设为具备这些依赖及缓存的 Lake 工程。然后在本目录执行：

```sh
python check.py -o DivisorModel.olean DivisorModel.lean
python check.py -o ResidueMass.olean ResidueMass.lean
python check.py -o SquareWindowWeights.olean SquareWindowWeights.lean
python check.py -o MajorArcObstruction.olean MajorArcObstruction.lean
python check.py --kernel -v DivisorModel
python check.py --kernel -v ResidueMass
python check.py --kernel -v SquareWindowWeights
python check.py --kernel -v MajorArcObstruction
```
