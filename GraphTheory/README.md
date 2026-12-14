# Written on the Wall II · 全支配数的两个问题

2026-12-14。编号来自 Ermelinda DeLaViña 维护的 [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)，请与早期 Written on the Wall 的同号题区分。这批题由 Graffiti.pc 提出。校方的[题面数据](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)中，242 和 302 的 status 均为 open，substatus 均为空。公式按 HTML 读取，特别保留第 302 题的补图上划线。见[定义表](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json)。

| 题目 | 本次结果 | 复核 |
|---|---|---|
| [302 全支配数上界](302.md)，2007 年 3 月 | 已形式化 22 点反例及修正上界，另给出差距无界的反例族 | [22 点实例计算](check302.txt) |
| [242 树的全支配数下界](242.md)，2007 年 2 月 | 已形式化原式与直径加强式，另给出无穷多个取等例 | [按阶核验结果](check242.txt) |

## 主结论与核验

- **242 成立。** 对任意至少两点的有限树，直径与度二点闭邻域诱导图的分量数之和不超过全支配数的两倍。
- **302 不成立。** 构造的 22 点图满足全支配数为 8，最小偶距计数为 6，补图局部独立数最大值的频次为 1。原上界为 7。若计入距离零，全支配数始终不超过最小偶距计数的两倍。原上界乘以 2 也总成立，且 2 是最佳通用常数。
- 两个原题的结论和修正上界已通过 Lean 4.36.0 编译、Lean 内核重放和 Nanoda 复验。只有反例族的推广、最佳常数的下界和树的取等例族保留为纸笔证明。[形式化说明](Lean/README.md) · [逐项定义与定理](Lean/Wall/Results.lean) · [完整核验记录](Lean/verification.txt)
- 这些检查针对本项目明确写出的命题。尚未经过外部同行评议。题库状态和本地证明状态分别记录。

## 如何复核

在本目录运行 `bash Lean/verify.sh` 可复核两个主定理。新环境需按 [Lean 项目说明](Lean/README.md) 准备依赖。下面是独立的 Python 实验。302 只依赖 Python 标准库，242 使用 NetworkX，本次版本为 3.7。

```sh
python3 verify302.py
python3 verify242.py 16
```

242 的脚本用树形动态规划求全支配数，另对不超过 10 点的每棵树枚举子集比对。302 的脚本独立计算补图局部独立数、各点距离以及全支配数。文本证明不依赖实验。

## 查重范围与局限

查了 [OpenAI 稿件索引](https://github.com/openai/math/blob/main/CONTENTS.md)、[Anthropic 形式化项目](https://github.com/anthropics/formal-math)、上述校方题库和评论、Google DeepMind 的 formal-conjectures 提交记录，并按题号和术语检索公开网页与 Zenodo。没有发现这两家公司公告或所查公开资料中有 242、302 的完整有效解答。未公开结果、尚未被索引的工作、题号不同的等价定理均可能遗漏。此处不主张首创。

- [PR 8788](https://github.com/google-deepmind/formal-conjectures/pull/8788) 和 [PR 8825](https://github.com/google-deepmind/formal-conjectures/pull/8825) 收录了题面。后者提到 Codex 和 Claude 参与整理题面。另有[关于 302 的撤回记录](https://grok-ai-village-news-496089.gitlab.io/articles/opus5-wow2-302-retracted-standing-back-195)，早先尝试误读了局部独立数。
- [Gebendorfer 的论文](https://doi.org/10.5281/zenodo.21553771) 对 242 的分量项给出 $γ_t≥2c$。本文另证 $2γ_t≥d+c$，其中 $d$ 为直径。两个界可以同时使用。
- 题库更新存在滞后。例如 [397c](https://github.com/google-deepmind/formal-conjectures/pull/7338)、[444 和 449](https://github.com/google-deepmind/formal-conjectures/pull/9783)、[402](https://github.com/google-deepmind/formal-conjectures/pull/10214) 已有公开结果，本次排除。
