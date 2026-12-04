# Harman 筛切换区间的三组网格复算

上游程序对 Harman F5 范围内的递归单素因子尾项使用向外舍入的整数计算。这里保存以三组网格参数运行该程序的原始输出。程序中的目标为 0.032。这些记录只涉及该程序计算的数值下界。

| α 网格 | β 网格 | 尾项 β 网格 | 节省量下界 | 达到目标 |
| ---: | ---: | ---: | ---: | --- |
| 1200 | 300 | 160 | [0.032303187971](result-1200-300-160.txt) | 是 |
| 1200 | 600 | 320 | [0.033470105579](result-1200-600-320.txt) | 是 |
| 800 | 300 | 640 | [0.031923069884](result-800-300-640.txt) | 否 |

从给定提交下载 `certify_harman_recursive_tail.cpp`，用支持 `__int128_t` 的 GCC 或 Clang 编译。上游 LF 格式源码的 SHA-256 为 `308695d2f99b56646e925110296afa87f33f05f39fe5a2305052e26d26acef89`。本次整理逐行核对了实验所用源码与此定本。[上游源码](https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/scripts/certify_harman_recursive_tail.cpp)

```sh
g++ -O3 -std=c++17 certify_harman_recursive_tail.cpp -o certify-exact
./certify-exact 1200 300 160
./certify-exact 1200 600 320
./certify-exact 800 300 640
```
