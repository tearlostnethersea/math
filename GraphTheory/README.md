# Written on the Wall II · 图的支配数

**简体中文** · [English](README.en.md) · [仓库首页](../README.md)

题号取自 Ermelinda DeLaVina 维护的 [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)。第 232、242、302 和 325 题涉及全支配数 $\gamma_t(G)$，即与每个顶点的开邻域都有交集的顶点集的最小大小。

[UHD 题面数据](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) · [定义表](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json)

## [第 384b 题](384b.md) · 二重支配数与局部三角形数

在 $n>2$ 阶有限简单连通图中，设各顶点参与的三角形数共有 $t$ 种不同取值。证明存在大小至多为 $\lfloor n-t/2\rfloor$ 的顶点集，使每个集合外顶点至少有两个邻点在集合内。[英文证明](WOWII-384b/WOWII-384b.md) · [PDF](WOWII-384b/WOWII-384b.pdf) · [LaTeX](WOWII-384b/WOWII-384b.tex) · [Lean 定理](WOWII-384b/Exact384b.lean) · [核验日志](WOWII-384b/Exact384b-log.txt) · [复核报告](WOWII-384b/Review384b.md)

## 第 302 题 · 连通图的两个反例

对阶大于 2 的有限简单连通图，猜想提出 $\gamma_t(G)\le m(G)+f(\overline G)$。

- $m(G)$ 是所有顶点的偶距离计数的最小值。对每个顶点，统计与它距离为偶数的顶点，包括它自身。
- $\lambda_H(v)=\alpha(H[N_H(v)])$ 是图 $H$ 中顶点 $v$ 的开邻域所诱导子图的独立数。$f(H)$ 是 $\lambda_H$ 取得最大值的顶点个数。猜想在补图 $\overline G$ 上计算这一项。

| 图 | $\gamma_t$ | $m$ | $\lambda_{\max}(\overline G)$ | $f$ | 比较 | 英文证明 |
|---|---:|---:|---:|---:|---|---|
| 22 点，60 边 | 8 | 6 | 9 | 1 | $8>7$ | [PDF](WOWII-302/WOWII-302.pdf) · [正文](WOWII-302/WOWII-302.md) · [LaTeX](WOWII-302/WOWII-302.tex) |
| 18 点，40 边 | 7 | 5 | 7 | 1 | $7>6$ | [PDF](WOWII-302/separate-18/WOWII-302-18.pdf) · [正文](WOWII-302/separate-18/Separate18.md) · [LaTeX](WOWII-302/separate-18/WOWII-302-18.tex) |

**证明思路。** 全支配集必须与每个开邻域相交。22 点图中有八个两两不交的开邻域。18 点图保留三组结构，再给团中的 $a$ 接一片叶子。叶子的开邻域只有 $a$，与另外六个开邻域都不相交。两图都给出了达到相应下界的全支配集。若排除距离零，两个猜想上界各再减 1。

[中文证明](302.md)给出差距无界的反例族和修正上界。对至少两个顶点的有限简单连通图，计入距离零时有 $\gamma_t(G)\le 2m(G)$。一般参数族及最佳常数的下界由文字证明给出。这里不主张 18 点图是最小反例。

## 第 242 题 · 树的全支配数下界

设 $T$ 是至少两个顶点的有限树，$S$ 为全体度二顶点，$c$ 为闭邻域诱导子图 $T[N[S]]$ 的连通分量数，空图取 0。[中文证明](242.md)得到

$$
2\gamma_t(T)\ge \operatorname{diam}(T)+c\ge \operatorname{ecc}_{\mathrm{avg}}(T)+c.
$$

第二个不等式来自每个顶点的离心率都不超过直径。第 242 题已有更早提交，这里不主张优先权。文中的无穷取等例族未形式化。


## [第 232 题](232.md) · 半径与外周点集偏心率

证明 \(2\gamma_t(G)\ge r+e\)，并推广到任意三点距离不等式，给出无穷取等族。[英文证明](WOWII-232/WOWII-232.md) · [Lean](WOWII-232/Wow232.lean) · [核验日志](WOWII-232/Wow232.verification.txt)

## [第 325 题](325.md) · 全支配集的极小性

证明原猜想；在补图有边且满足原条件时，每个按包含极小的全支配集恰有两个顶点。[英文证明](WOWII-325/WOWII-325.md) · [Lean](WOWII-325/Wow325.lean) · [核验日志](WOWII-325/Wow325.verification.txt)

两题均尚未向题库提交，不主张首创。

## 如何复核

本项目使用 Lean 4.36.0 和 Mathlib v4.36.0。安装 elan 后，从本目录运行以下命令。首次使用时可先在 `Lean` 目录运行 `lake exe cache get` 下载 Mathlib 缓存。

```sh
cd Lean
lake build Wall
lake env lean VerifyTypes.lean
lake env lean ../WOWII-302/Exact302.lean
lake env lean ../WOWII-302/separate-18/Separate18.lean
lake env python3 ../WOWII-384b/Lean/Recheck/verify.py
```

| 证明入口 | 形式化范围 | 复验记录 |
|---|---|---|
| [Review017](WOWII-384b/Lean/Recheck/Expanded017.lean) | 第 384b 题的向下取整上界和支配集存在性 | [Lean](WOWII-384b/Lean/Recheck/compile.log) · [Nanoda](WOWII-384b/Lean/Recheck/nanoda.log) |
| [Wall.Results](Lean/Wall/Results.lean) | 第 242 题原式与直径加强式、22 点反例、修正上界 | [主项目](Lean/verification.txt) |
| [Review302](WOWII-302/Exact302.lean) | 22 点图的精确数值、补图定义的等价转换、原全称命题的否定 | [22 点图](WOWII-302/Exact302-log.txt) |
| [Separate18](WOWII-302/separate-18/Separate18.lean) | 单独定义的 18 点图的精确数值和严格不等式 | [18 点图](WOWII-302/separate-18/Separate18-log.txt) |

第 384b 题的脚本使用 Python 3 编译 118 个 Lean 模块，并通过 `leanexport` 和 `nanoda_bin` 独立核验五个目标。各份日志另含内核重放和 Nanoda 独立检查的结果。列出的主要定理只依赖 `propext`、`Classical.choice`、`Quot.sound`，未依赖 `sorryAx`。主项目的 [verify.sh](Lean/verify.sh) 不包含第 302 题的两个独立文件及第 384b 题的复核脚本，详见 [Lean 说明](Lean/README.md)。

[22 点边表与历史计算](check302.txt) · [第 242 题历史计算](check242.txt)。上述证明均不依赖这些计算。各篇均在 AI 辅助下完成，尚未经过同行评议。
