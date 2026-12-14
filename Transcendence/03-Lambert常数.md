# 从两个 Lambert 常数到所有代数输入

[MathOverflow 363011](https://mathoverflow.net/questions/363011) 问 $\Omega=W_0(1)$ 时 $i^{i\Omega}$ 和 $2^\Omega$ 的算术性质。以下以 [SC](README.md) 为引理，第一式取主值。

## 结论

$\pi,\log 2,\Omega,e^{-\pi\Omega/2},2^\Omega$ 联合代数无关。特别地，题中两数都超越，因为 $\log i=i\pi/2$ 时 $i^{i\Omega}=e^{-\pi\Omega/2}$。

还可同时处理不同分支。取互异非零复数 $w_1,\ldots,w_s$，满足 $w_j e^{w_j}=a_j\in\overline{\mathbb Q}^{\times}$，允许 $a_j$ 重复。取互异素数 $p_1,\ldots,p_r$。则下列整个族在 $\overline{\mathbb Q}$ 上代数无关：
$$\pi,\quad\log p_i,\quad w_j,\quad e^{-\pi w_j/2},\quad p_i^{w_j}\qquad(1\le i\le r,\ 1\le j\le s).$$
这里 $p_i^{w_j}$ 使用实对数。要求 $w_j$ 的值互异，以免把重合分支的同一个值重复计算。

## 证明

令 $L=(i\pi,\log p_1,\ldots,\log p_r)$。由虚部和唯一分解，$L$ 在有理数上线性无关。从 $w_j$ 中选出尽可能多的元素 $u_1,\ldots,u_k$，使其与 $L$ 合起来仍有理线性无关。SC 给出 $L,u_1,\ldots,u_k$ 代数无关，因为每个指数值都已经代数地依赖于所列数，特别地 $e^{u_\ell}=a_{j_\ell}/u_\ell$。

若还有一个未入选的 $w$，清分母写为
$$Nw=\sum_i b_i L_i+\sum_\ell m_\ell u_\ell,\qquad N>0,\quad b_i,m_\ell\in\mathbb Z.$$
指数化并代入 $e^w=a/w$ 即得
$$w^N=C\prod_\ell u_\ell^{m_\ell},\qquad C\in\overline{\mathbb Q}^{\times}.$$
左边的 $w$ 是非零线性形式。由前述代数无关性，这是独立变量上的有理函数恒等式。清除负指数后用唯一分解，线性形式 $w$ 必为某个 $u_\ell$ 的常数倍。比较该变量的次数又给出 $m_\ell=N$，故回到线性形式可见 $w=u_\ell$，与互异矛盾。若 $k=0$，非零线性形式的正次幂也不可能是常数。故全部 $w_j$ 已入选。

最后向 $L,w_j$ 添加所有 $-\pi w_j/2$ 和 $w_j\log p_i$。整个参数表有理线性无关，因为各项都是前述代数无关变量中不同的单项式乘非零代数系数。再次应用 SC。新参数本身均在旧参数生成的域的代数扩张中，所以每一个新增的指数值都必须贡献一个超越次数。这就证明了联合代数无关性。
