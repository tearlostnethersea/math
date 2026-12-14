# Lean 证明与复核方法

## 结论

[Results.lean](Wall/Results.lean) 是定理入口。[完整运行记录](verification.txt)包括核心定义、类型、依赖公理与 Nanoda 的复验输出。两个原题见 [UHD 题库第 242、302 项](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)及[题面原始数据](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)。

| Lean 名称 | 内容 |
|---|---|
| `Wall.result242` | 对任意至少两点的有限树，同时给出直径加强式与原猜想。平均值已乘以顶点数消去分母。 |
| `Wall.result302` | 存在 22 点连通简单图，三个量分别为 8、1、6，且原上界严格小于全支配数。 |
| `Wall.C302.refutation` | 否定原命题的等价全称形式，见 [C302.lean](Wall/C302.lean)。 |
| `Wall.repair302` | 对任意至少两点的有限连通简单图，若计入距离零，全支配数至多是最小偶距计数的两倍。 |

检查题意时可从 [Common.lean](Wall/Common.lean) 的全支配集定义开始。`gammaT` 取所有全支配集大小的下确界，`attained` 证明连通非平凡图能取得最小值。242 使用 Mathlib 的 `IsTree`、`diam`、`eccent` 与诱导子图的 `ConnectedComponent`。在有限连通图上所有离心率均有限。302 用原图中两两相邻且与指定点互不相邻的其他顶点表示补图开邻域中的独立集，取其最大大小，再数达到最大值的顶点。对偶距离排除自身的读法，原上界再降低 1，反例仍成立。

## 复跑

使用 elan 和项目内的 `lean-toolchain`。在本目录运行下列命令。本地依赖已就绪时可直接执行最后一行。初次获取依赖需要联网和数 GB 可用空间。

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Diam Mathlib.Data.Fintype.Pigeonhole
bash verify.sh
```

- 版本固定为 Lean 4.36.0 和 Mathlib v4.36.0。Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，其他依赖由 `lake-manifest.json` 锁定。
- 脚本编译证明，用 [VerifyTypes.lean](VerifyTypes.lean) 输出核心定义及公理，逐模块调用 `leanchecker`，然后把目标的传递依赖导出给外部检查器 `nanoda_bin`。一次性并行重放整个命名空间在本机曾触发检查器崩溃，故脚本分模块串行重放。
- 独立检查只允许 `propext`、`Classical.choice`、`Quot.sound`。没有使用 `sorry`、`admit`、`native_decide` 或额外公理。有限计算使用内核归约。Nanoda 输出中定理末尾的下划线来自 [打印配置](nanoda.json) 隐藏证明项，完整证明已传给检查器。
- 在程序日志中核对各定理的公理列表、脚本退出码 0 和末行 `Checked ... declarations with no errors`。脚本不联网发布内容。若本地工具链没有附带 Nanoda，可单独执行 `lake build Wall` 和 `lake env lean VerifyTypes.lean` 检查 Lean 结果，此时尚未完成独立复验。

## 形式化范围

机器检查直接覆盖两道猜想的判定。第 302 题的一般参数反例与最佳常数下界见 [302.md](../302.md)，第 242 题的取等族见 [242.md](../242.md)。这些扩展的纸笔论证未纳入 Lean。形式验证不证明成果的优先权，也不能代替对原题符号和定义的人工核对。
