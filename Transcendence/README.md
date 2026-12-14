# TranscendenceNotes · 超越数与丢番图逼近

这四篇研究笔记讨论无理指数幂、费马型方程、Lambert W 函数和多频正弦级数。01 和 02 共享一个关键引理，固定无理指数后，任取 $r$ 个不同素数，它们的相应幂生成的域在有理数上的超越次数至少为 $r-1$。

**证明状态（2026-12-14）**　四篇均为 AI 辅助撰写的条件性证明草稿。01 至 03 采用复 Schanuel 命题，05 采用曲线周期域上的子空间定理。Lean 4 核验仅覆盖 02 的部分多项式恒等式。

| 题目 | 本次推导的结果 | 题源及边界 |
|---|---|---|
| [01 无理指数与最优密度](01-无理指数与最优密度.md) | 每个前缀的精确秩，整数集和无平方因子集的最优统一密度下界分别为 $1/2$ 和 $2/3$ | [MO 480027 作者评论](https://mathoverflow.net/questions/480027) 问正密度。正文的原始计数已[有反驳记录](https://lefttosolve.com/p/mo-480027) |
| [02 费马型方程](02-费马型方程的两解上界.md) | 固定无理指数时，正整数本原解忽略加数顺序至多两组，给出全部取等条件 | 由 01 的评论例子引出的自拟推广 |
| [03 Lambert 常数](03-Lambert常数.md) | 两数联合代数无关，可推广到所有非零代数输入的不同 Lambert 值 | [MO 363011](https://mathoverflow.net/questions/363011) 只问两个数各自的性质，[索引状态](https://lefttosolve.com/p/mo-363011) |
| [05 多频正弦级数](05-多频正弦级数.md) | 临界指数由各组频率的总权重和有理秩决定，含临界点发散 | 由[已解决的单频例子](https://github.com/openai/math/blob/main/lean/docs/017.md)引出的自拟推广 |

编号沿用[原始笔记](https://github.com/tearlostnethersea/TranscendenceNotes)。其中第 04 篇只解决了部分情形，未收入本目录。

## 采用的外部结论

依据 [OpenAI 12 月 12 日更新](https://github.com/openai/math/blob/main/history.md#december-12-2026) 和 [382 组形式化范围](https://github.com/openai/math/blob/main/lean/docs/382.md)。本目录将下述两条当作外部引理，每一篇的结论均应连同其引理阅读。

* 01 至 03 使用[复 Schanuel 定理的公开稿](https://github.com/openai/math/blob/main/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L154-L165)，简称 SC。对任意有限复数列 $z$，有
  $$\operatorname{trdeg}_{\mathbb Q}\mathbb Q(z,\exp z)\ \ge\ \dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{z_i\}.$$
* 05 使用[曲线周期域系数的整数向量子空间定理](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodSubspace.lean#L84-L94)。域 $F$ 在代数数域上由光滑仿射代数曲线上代数端点间的迭代积分生成，曲线和微分形式取在代数数域上。引用的是比较器里的命题，解答模块见[项目清单](https://github.com/openai/math/blob/main/lean/formalization.yaml)及独立检查页面。

Andrew Sutherland 的 [Schanuel 核验页](https://math.mit.edu/~drew/schanuel/) 和[周期核验页](https://math.mit.edu/~drew/leopoldt/) 对相应条目 Schanuel 与 CurvePeriodSubspace 均显示各项检查通过。该检查针对形式化陈述。这里没有重放这两套底层证明，也没有对全部论文与形式化命题的一致性作独立审计。

## 本地核验和优先权

[Checks.lean](Checks.lean) 仅依赖 Lean 标准库。在此目录执行 `lean +leanprover/lean4:v4.36.0 Checks.lean` 可复核 02 的交叉相乘、例外幂次代换、因式分解与两组例解所用的多项式等式。已在本机通过，打印的公理依赖不含 sorryAx。四篇完整论证均为数学文字草稿。

01 和 03 源自表中链接的公开问题，02 和 05 是从相关问题引出的扩展。公开检索可能遗漏已有证明，本仓库不主张首创。
