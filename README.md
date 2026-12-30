# 数学证明与反例

**简体中文** · [English](README.en.md)

本仓库收录五道图论猜想的证明与反例，以及四篇关于超越数和丢番图逼近的条件性研究笔记。图论主定理有 Lean 4 证明。各篇均在 AI 辅助下完成，尚未经过同行评议。

## Written on the Wall II · 图的支配数

### [第 384b 题](GraphTheory/384b.md) · 二重支配数与局部三角形数

在 $n>2$ 阶有限简单连通图中，设各顶点参与的三角形数共有 $t$ 种不同取值。证明存在大小至多为 $\lfloor n-t/2\rfloor$ 的顶点集，使每个集合外顶点至少有两个邻点在集合内。[英文证明](GraphTheory/WOWII-384b/WOWII-384b.md) · [PDF](GraphTheory/WOWII-384b/WOWII-384b.pdf) · [LaTeX](GraphTheory/WOWII-384b/WOWII-384b.tex) · [Lean 定理](GraphTheory/WOWII-384b/Exact384b.lean) · [核验日志](GraphTheory/WOWII-384b/Exact384b-log.txt) · [复核报告](GraphTheory/WOWII-384b/Review384b.md)

### 全支配数

如果图中每个顶点都至少有一个邻点属于集合 $D$，就称 $D$ 为全支配集。这个要求也适用于 $D$ 中的顶点。全支配数是全支配集的最小大小。

### [第 302 题](GraphTheory/302.md) · 两个反例

两个图的全支配数都比猜想给出的上界大 1。两份英文证明各自独立，均从原题定义和完整构造开始。

| 图 | 全支配数 | 猜想上界 | 英文证明 | Lean 4 |
|---|---:|---:|---|---|
| 22 个顶点，60 条边 | 8 | 6 + 1 = 7 | [PDF](GraphTheory/WOWII-302/WOWII-302.pdf) · [在线阅读](GraphTheory/WOWII-302/WOWII-302.md) | [源码](GraphTheory/WOWII-302/Exact302.lean) · [记录](GraphTheory/WOWII-302/Exact302-log.txt) |
| 18 个顶点，40 条边 | 7 | 5 + 1 = 6 | [PDF](GraphTheory/WOWII-302/separate-18/WOWII-302-18.pdf) · [在线阅读](GraphTheory/WOWII-302/separate-18/Separate18.md) | [源码](GraphTheory/WOWII-302/separate-18/Separate18.lean) · [记录](GraphTheory/WOWII-302/separate-18/Separate18-log.txt) |

上界的两项分别是最小偶距离顶点数和补图中达到最大局部独立数的顶点数。计入距离零时，前者记为 $m$。对至少两个顶点的有限简单连通图，修正上界 $\gamma_t(G)\le 2m$ 成立。这里不主张 18 是反例的最小阶。

### [第 242 题](GraphTheory/242.md) · 树的下界

对至少两个顶点的有限树，证明将原式中的平均离心率替换成直径后，不等式仍然成立。[Lean 主定理](GraphTheory/Lean/Wall/Results.lean)同时给出了原式与加强式。该题已有更早的提交，此处收录的证明不主张优先权。

[图论题面、证明范围与复核步骤](GraphTheory/README.md) · [UHD 原题目录](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)


### [第 232 题](GraphTheory/232.md) · 半径与外周点集偏心率

证明 \(2\gamma_t(G)\ge r+e\)，并推广到任意三点距离不等式，给出无穷取等族。[英文证明](GraphTheory/WOWII-232/WOWII-232.md) · [Lean](GraphTheory/WOWII-232/Wow232.lean) · [核验日志](GraphTheory/WOWII-232/Wow232.verification.txt)

### [第 325 题](GraphTheory/325.md) · 全支配集的极小性

证明原猜想；在补图有边且满足原条件时，每个按包含极小的全支配集恰有两个顶点。[英文证明](GraphTheory/WOWII-325/WOWII-325.md) · [Lean](GraphTheory/WOWII-325/Wow325.lean) · [核验日志](GraphTheory/WOWII-325/Wow325.verification.txt)

两题均尚未向题库提交，不主张首创。

## 超越数与丢番图逼近

下列推导依赖各篇列出的外部命题。前 3 篇使用复 Schanuel 命题，第 05 篇使用曲线周期域上的子空间定理。详见[外部前提与题源](Transcendence/README.md)。

| 研究笔记 | 条件性结论 |
|---|---|
| [01 · 无理指数幂](Transcendence/01-无理指数与最优密度.md) | 给出每个有限前缀的精确秩和线性无关子集的密度下界。 |
| [02 · 费马型方程](Transcendence/02-费马型方程的两解上界.md) | 固定无理实指数后，忽略加数顺序，正整数本原解至多两组。 |
| [03 · Lambert W 函数](Transcendence/03-Lambert常数.md) | 讨论一族 Lambert W 函数值与相关指数值的联合代数无关性。 |
| [05 · 多频正弦级数](Transcendence/05-多频正弦级数.md) | 由频率的有理秩和权重确定收敛临界指数。 |

[Checks.lean](Transcendence/Checks.lean) 仅核验第 02 篇的部分多项式恒等式。四篇笔记的完整证明均未形式化。安装 elan 后可在仓库根目录运行以下命令。

```sh
lean +leanprover/lean4:v4.36.0 Transcendence/Checks.lean
```


## 开放问题阶段性研究（未解决）

- [朗道第四问题](NumberTheory/Landau-Fourth/README.md)：筛权极限、公共因子与频带判据；尚未证明素值无穷。
- [Erdős 第 734 题](Combinatorics/Erdos-734/README.md)：已验证块重数轮廓证书；原问题未解决。
