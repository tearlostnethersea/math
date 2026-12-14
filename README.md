# math · 数学证明与核验

这里收录六个问题的证明或反例。图论部分的主定理已用 Lean 4 形式化。超越数与丢番图逼近部分给出以外部命题为前提的数学推导。各篇均有 AI 辅助，未经过同行评议。

## 图论

[Written on the Wall II](GraphTheory/README.md) 的两道题都涉及全支配数，即让图中每个顶点都至少有一个邻点落在所选集合内，最少需要选多少个顶点。

| 问题 | 结论 | 验证材料 |
|---|---|---|
| [242 · 树的全支配数下界](GraphTheory/242.md) | 证明原猜想，给出以直径表示的加强式 | [Lean 定理](GraphTheory/Lean/Wall/Results.lean) · [实验数据](GraphTheory/check242.txt) |
| [302 · 连通图的全支配数上界](GraphTheory/302.md) | 构造 22 点反例，实际全支配数为 8，原上界为 7。另证修正上界 | [Lean 反例](GraphTheory/Lean/Wall/C302.lean) · [实例数据](GraphTheory/check302.txt) |

[形式化范围](GraphTheory/Lean/README.md)列出主定理、定义和复核步骤。无穷反例族、最优性下界和取等例族见各篇文字证明。

## 超越数与丢番图逼近

| 问题 | 推导的结论 | 外部前提 |
|---|---|---|
| [无理指数幂的线性无关性](Transcendence/01-无理指数与最优密度.md) | 给出每个前缀的精确秩及最优统一密度下界 | 复 Schanuel 命题 |
| [费马型方程](Transcendence/02-费马型方程的两解上界.md) | 固定无理实指数，忽略加数顺序后，正整数本原解至多两组，并刻画取等条件 | 复 Schanuel 命题 |
| [Lambert W 函数](Transcendence/03-Lambert常数.md) | 证明一族特殊值及相关指数值联合代数无关 | 复 Schanuel 命题 |
| [多频正弦级数](Transcendence/05-多频正弦级数.md) | 由频率的有理秩与权重确定收敛临界指数 | 曲线周期域上的子空间定理 |

[外部前提及题源](Transcendence/README.md)列出所用陈述及适用范围。这里的 Lean 文件仅核验费马型方程证明中的部分代数恒等式。

## 复核

安装 elan 后，在仓库根目录运行以下命令。首次运行需联网下载 Lean 和 Mathlib 依赖。

```sh
lean +leanprover/lean4:v4.36.0 Transcendence/Checks.lean
cd GraphTheory/Lean
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Diam Mathlib.Data.Fintype.Pigeonhole
bash verify.sh
```

图论部分另附 [Python 实验](GraphTheory/README.md#如何复核) 和 [Lean 核验记录](GraphTheory/Lean/verification.txt)。
