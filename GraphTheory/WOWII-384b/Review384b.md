# WOW II 第 384b 题严格复核记录

复核日期为 2026-12-22（北京时间）。[完整证明](../384b.md)已包含复核后的修正。以下行号对应本目录中的修正版。

**结论。** 未发现导致主定理失效的漏洞。原稿的一条边数不等式缺少边界条件，存在空集反例，修正版第 16–20 行已补正。补上条件后，所有实际使用该不等式的情形都成立。原题的一般结论、修正后的引理和该边界反例均通过 Lean 与 Nanoda 核验。

## 1. 核对命题

[UHD 目录数据](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) 的 384b 条目给出 $n>2$ 的连通图及 $\lfloor n-|T|/2\rfloor$。逐项对照了 Google DeepMind 的[题面](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b.lean)、[支配定义](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean)与[三角形定义](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean)。UHD 数据标注 open / pendingreview。公开 Lean 题面的证明处仍为 `sorry`，本地证明没有将它用作前提。此处不作首创性判断。

新增 [Review017.bound](Lean/Recheck/Expanded017.lean#L7) 直接断言存在 $D\subseteq V$，对每个 $v\notin D$ 都有 $|D\cap N(v)|\ge2$，且
$$
|D|\le\left\lfloor |V|-\frac{1}{2}
\left|\left\{\#\{K\in\mathcal K_3(G):v\in K\}:v\in V\right\}\right|\right\rfloor .
$$
这里 $\mathcal K_3(G)$ 是所有三点团的集合。结论直接使用有限集、邻接、三点团和实数向下取整，取值 0 也会进入像集。证明用全体顶点是支配集来保证候选集非空，再用自然数下确界取到最小见证，排除了下确界作用于空集的疑问。参数中没有最小度、图的阶数上界、计数互异性或归约假设。

另外检查了 [DefinitionsBridge017](Lean/Complete/DefinitionsBridge017.lean) 中的定义等价和 [FloorBridge017](Lean/Complete/FloorBridge017.lean) 中的取整等价。自然数形式用 $\gamma_2+(t+1)\mathbin{\mathrm{div}}2\le n$，不会因自然数减法截断而削弱原式。

## 2. 有反例的辅助表述

修正版第 16–20 行补足了原稿的一处条件。原稿说，若 $D$ 中至多 $s$ 个点在 $D$ 内度数大于 1，则 $e(D)\le |D|-s+\binom{s}{2}$。括号内的“取这 $s$ 个点”隐含 $s\le |D|$。若把 $s$ 当作任意上界，取任意图中的 $D=\varnothing$、$s=1$，前提成立，结论变成 $0\le-1$。

**修正。** 取 $0\le s\le |D|$。把所有内部度数超过 1 的点补足成 $s$ 元子集 $S\subseteq D$。不完全在 $S$ 内的边都能由 $D\setminus S$ 的端点计数，每个这样的点最多承担一条边，故 $e(D)\le e(S)+|D|-s$。后文可取实际特殊点集的大小；对 $A\setminus U$ 或 $A\setminus W$ 等诱导子图也可取剩下特殊点的实际数目。文中只使用“至多两点”来推出森林时，不必真的补满两点。空集没有圈。

[edge_cap](Lean/Recheck/Expanded017.lean#L37) 和 [empty_edge_counterexample](Lean/Recheck/Expanded017.lean#L51) 都用整数作减法。主证明原有的 [edge_bound_from_high_subset](Lean/Complete/PartIIEnd017.lean#L10) 已直接要求 $S\subseteq D$，且使用无减法的加法形式，所以不受文字遗漏影响。

## 3. 逐段检查

| 原稿 | 复核要点与结论 | 对应 Lean 证据 |
|---|---|---|
| 24–32 | 三角核保留每个三点团。恢复边只会增加外部邻点。对正分量多要求的 1 足以覆盖原图可能出现的 0。无三角形时另用连通性。 | [三角核](Lean/Complete/Audit017.lean)、[分量合并](Lean/Complete/Global017.lean#L39) |
| 36–60 | 未参加的二度点留在两侧之外。第 42 行中未固定点不可能邻接已参加的二度点。式 (2) 只用于独立集，排除重复邻点对及第三对。 | [固定与补全](Lean/Complete/Audit017Placement.lean#L73)、[邻点对分类](Lean/Complete/Audit017Placement.lean#L350) |
| 64–106 | 固定 $a$ 后，$B$ 中只有在 $B$ 内有配对点的三度点可能因加入一点而失败。$j=1$ 时对 $X$ 单独计数。最大值取等时，两配对点取值重复，或树中出现孤点。 | [单阻碍](Lean/Complete/PartII017.lean#L221)、[偶数集严格多数](Lean/Complete/PartIIComplete017.lean#L11) |
| 108–132 | $m=0,1$ 分别检查。$m\ge2$ 时可用取值从 3 开始，至多两个特殊点仍不足。 | [两个不相邻二度点](Lean/Complete/Nonadjacent017.lean#L10) |
| 134–176 | 极值按三个目标依次选取，不能只要求局部最优。核对了 $d=0$ 的三点路径以及 $h=3$ 的端点。 | [极值与交换](Lean/Complete/Unique017.lean#L70)、[零缺口边界](Lean/Complete/SmallPath017.lean#L8) |
| 178–223 | 允许两个阻点共用中心。两邻点对若相交，交换交点；若不交，必须区分 $U$ 是否全特殊。另核对 $h=4$ 时最后一次交换不再删 $w$。 | [相交](Lean/Complete/OverlapComplete017.lean)、[不相交](Lean/Complete/DisjointComplete017.lean)、[终局](Lean/Complete/WHClose017.lean#L10) |
| 225–289 | 在 $h=3$ 和 $h\ge4$ 分开处理单阻点。紧中心、例外叶子、$U$ 外特殊点以及 $p\in C$ 的取等分支都有独立控制。 | [小阶](Lean/Complete/H3Unique017.lean#L54)、[$U$ 外至多一个特殊点](Lean/Complete/OutsideOne017.lean#L9)、[最后交换](Lean/Complete/MateSwap017.lean#L10) |

### 三个容易漏读的步骤

- **第 150 行。** 交换 $y,z$ 时，原阻点没有一个以 $y$ 为内部邻点，故全部保留。移出 $y$ 减一条内部边，移入 $z$ 加一条。新点 $z$ 成为阻点，所以第三目标严格改善。这一步需要“$y$ 的唯一内部邻点不是阻点”。
- **第 204–213 行。** 第 206–209 行仍在 $U\subseteq X$ 条件下，否则不能直接使用 $(B\setminus\{u\})\cup U$。若四个点全特殊，在无可换点见 $U$ 时，两个不交的邻点对会分别迫使两个不同中心都取 4。若某可换点见 $U$ 两端，则这个点和 $W$ 所迫使的中心都取 4。故只有见一端的情形可能保留四个特殊点，此时 $h\ge6$，$e(A)\le h+1$。详见 [ear_fullU_budget](Lean/Complete/EarBudget017.lean#L11) 和 [ear_disjoint_budget](Lean/Complete/EarBudget017.lean#L93)。
- **第 240、271–275 行。** 紧中心 $t$ 在 $A$ 中只见 $z$，边 $tz$ 的三角形只能借助 $z$ 的另一个 $B$ 邻点 $c$。所有挂在 $t$ 的叶子均须见 $z$，故只有这一片。第 271 行在 $e(A)=h-1$ 之外还用到第 251 行的无圈条件，才能断定 $A$ 是树。普通端点的叶边不能计入另一端的邻域。

## 4. 验收与复跑

从空的本地编译目录重编 [清单](Lean/Complete/module-order.txt) 中的 117 个模块和本次新增的一个模块。复用现有 Lean 4.36.0 和 mathlib 构建。118 个模块全部通过，编译日志中的提示为未使用变量等风格警告。随后导出自然数主定理、向下取整题面、展开后的存在性定理、修正引理和边界反例这五个目标的传递依赖，交由 Nanoda 独立检查，**13,242 条声明，零错误**。允许的公理仅有 `propext`、`Classical.choice`、`Quot.sound`。未用有限图扫描验证一般定理。

- [编译日志及各源码摘要](Lean/Recheck/compile.log)
- [Nanoda 日志及展开后的目标](Lean/Recheck/nanoda.log)
- [复跑脚本](Lean/Recheck/verify.py)

在仓库根目录执行下列命令，需要 Python 3 及带有 `leanexport` 和 `nanoda_bin` 的 Lean 4.36.0。脚本会重写本目录下的两个复核日志。

```sh
cd GraphTheory/Lean
lake exe cache get
lake env python3 ../WOWII-384b/Lean/Recheck/verify.py
```

**覆盖范围。** Lean 证明了原题的一般命题。部分局部结论使用更强的形式，例如第二部分直接证明在任意满足条件的偶数点集中存在严格多数可删点。Nanoda 复核的是指定五个目标所依赖的声明。Markdown 每一句与形式化过程的对应仍由文字审读判断。
