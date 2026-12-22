# Written on the Wall II, Conjecture 384b — Local triangle counts and 2-domination

**tearlostnethersea**

[Chinese version](../384b.md) · [Lean theorem](Lean/Recheck/Expanded017.lean) · [Verification instructions](../README.en.md#verification) · [PDF](WOWII-384b.pdf) · [LaTeX](WOWII-384b.tex) · [Exact Lean source](Exact384b.lean) · [Verification log](Exact384b-log.txt)

**Theorem.** Let $G$ be a finite simple connected graph of order $n>2$. Write $\tau(v)$ for the number of triangles containing $v$, and put $T(G)=\{\tau(v):v\in V(G)\}$. Then

$$
\gamma_2(G)\le\left\lfloor n-\frac{|T(G)|}{2}\right\rfloor .
$$

Here $\gamma_2(G)$ is the minimum size of a set $D$ such that every vertex outside $D$ has at least two neighbors in $D$. This is an English translation of the revised proof. The theorem has been [verified in Lean](Lean/Recheck/Expanded017.lean). The [review report in Chinese](Review384b.md) describes the correspondence between the formal proof and the written argument. The proof uses neither an upper bound on the order of the graph nor enumeration of graphs.

**Outline.** We work with complements of 2-dominating sets. After discarding edges that lie in no triangle, we cover the vertices of degree at least three by two sets, each of which can be removed on its own. When the sets have equal size, local exchanges force the large triangle counts to occur at too few vertices to accommodate all the distinct values required. The most involved case is that of a single vertex of degree two. We fix its two neighbors on the same side of a partition and call them the centers.

**Notation.** We use fresh notation for the partitions in each part. Write $N(x)$ for the neighborhood of $x$, $d_D(x)=|N(x)\cap D|$, and $e(D)$ for the number of edges induced by $D$. Thus $\tau(x)=e(N(x))$. We say that $x$ *sees* $y$ if they are adjacent. A statement about the only neighbors of a vertex in a specified set refers to that set alone. A set $S$ is **removable** if each $x\in S$ has at least two neighbors outside $S$. We call these its external neighbors. Let $M$ denote the maximum size of a removable set. Since $M(G)=n-\gamma_2(G)$, it suffices to prove $2M(G)\ge |T(G)|$.

We use two elementary counting observations throughout.

1. If $m$ vertices have distinct triangle counts, all at least 2, then after excluding any $k<m$ of them, the largest remaining count is at least $m+1-k$.
2. Let $0\le s\le |D|$ be an integer. Suppose at most $s$ vertices have degree greater than 1 in the subgraph induced by $D$. Choose $S\subseteq D$ containing all these vertices and enlarge it if necessary so that $|S|=s$. Each edge of the induced subgraph that does not lie entirely in $S$ has an endpoint in $D\setminus S$, and each such endpoint accounts for at most one edge. Hence

$$
e(D)\le e(S)+|D|-s\le \binom{s}{2}+|D|-s.
$$

Every cycle lies in $S$. In particular, the induced subgraph is a forest if $s\le2$ and has at most one cycle if $s\le3$.

## I. Reduction to graphs in which every edge lies in a triangle

Delete every edge that lies in no triangle. This preserves every $\tau(v)$, and any removable set remains removable when we restore the edges. If $G$ is triangle-free, connectedness and $n>2$ give a vertex of degree at least 2. Removing that vertex suffices since $T(G)=\{0\}$. Otherwise, it suffices to prove that each nontrivial component $H$ of the graph after deletion satisfies

$$
2M(H)\ge |T(H)|+1. \tag{1}
$$

Indeed, we can take the union of removable sets in different components. The only value in $T(G)$ that might be absent from the union of their count sets is 0. Suppose, for a contradiction, that some component $H$ violates (1).

Every edge of $H$ lies in a triangle. Let $L$ be the set of vertices of degree two, put $R=V(H)\setminus L$, and write $r=|R|$. Every vertex in $L$ has count 1. Every vertex in $R$ has degree at least 3 and count at least 2. We call the latter vertices *high vertices*. If $R$ is empty, $H$ is a triangle and satisfies (1).

Take a maximum cut of $H[R]$. At each vertex at least half of its incident edges in $H[R]$ cross the cut, since otherwise moving that vertex would increase the cut. Counting also the neighbors in $L$, we see that either side is removable. Thus $2M(H)\ge r$. If $L$ is empty, failure of (1) requires $r$ even, $M=r/2$, and all counts distinct. Part II excludes this case.

### Extending a partial partition

Suppose $L$ is nonempty. Choose an independent set of degree-two vertices to participate in the partition. Let $F$ consist of the remaining degree-two vertices, which are external to both sides. Fix the participating vertices and all their high neighbors on the two sides, placing each participating vertex opposite all its high neighbors. Denote the high vertices on the two sides by $A$ and $B$. Place the remaining high vertices so as to minimize

$$
e(B\cup F)-\tfrac32 |B|.
$$

No free high vertex is adjacent to a participating degree-two vertex. Moving one free vertex into or out of $B$ shows that each free vertex in $A$ has at least two neighbors in $B\cup F$, whereas each free vertex in $B$ has at most one neighbor in $B\cup F$ and hence at least two in $A$. It remains to check the fixed vertices.

In particular, suppose a high vertex $x$ fixed in $B$ has just one external neighbor, a participating degree-two vertex $w$. Then every other neighbor of $x$ must be a high vertex fixed in $B$. Indeed, suppose $x$ has a free neighbor $y$ in $B$. In a triangle containing $xy$, the third vertex cannot be $w$, since all high neighbors of $w$ are fixed. The third vertex must therefore be on the same side as $x$. It must belong to $B$, since each participating degree-two vertex is opposite its high neighbors. This gives $y$ at least two neighbors in $B$, a contradiction. Moreover, $x$ belongs to a triangle other than the one containing $w$, so there must be at least two other high vertices fixed in $B$.

Now let just one degree-two vertex participate. Fix its high neighbors in $B$ and put the vertex itself on the other side. At most two high vertices are fixed in $B$, so both sides are removable. Thus $2M\ge r+1$. Since $|T(H)|+1\le r+2$, failure of (1) forces

$$
r=2h+1,\qquad M=h+1,\qquad |T(H)|=r+1.
$$

In particular, the counts on $R$ are pairwise distinct and at least 2. If we can make two degree-two vertices participate and both sides removable, then $2M\ge r+2$, a contradiction.

### Positions of the degree-two vertices

For any independent set $P\subseteq L$, include $P$ in the removable set and leave all of $N(P)$ outside it. Add the larger side of a maximum cut on $R\setminus N(P)$. The union is removable, since the remaining high vertices have no neighbors in $P$. Thus $2M\ge 2|P|+r-|N(P)\cap R|$, giving

$$
2|P|-|N(P)\cap R|\le 1. \tag{2}
$$

- Suppose two adjacent degree-two vertices $w,u$ form a triangle with a high vertex $a$. Inequality (2) excludes a second such pair. If there is another degree-two vertex $w'$, neither of its two high neighbors can be $a$, by (2) with $P=\{w,w'\}$. Fix $a$ in $A$ and $w$ on the opposite side, leaving $u$ out of the partition. Put $w'$ on the side of $A$ and its neighbors in $B$. The vertex $a$ has $w,u$ as external neighbors, and only two high vertices are fixed in $B$. This gives the forbidden partition. Thus only the adjacent pair remains, a case treated in Part II.
- Suppose the degree-two vertices are pairwise nonadjacent. By (2), no two of them have the same neighbor pair. If two pairs are disjoint, write them as $\{a,b\},\{c,d\}$. If the four vertices contain no triangle, fix all four in $B$ and both degree-two vertices on the opposite side. The extension above works. If there is a triangle, we may label it $a,b,c$. Fix $a,b$ in $A$ and $c,d$ in $B$, each degree-two vertex opposite its neighbors. Both $a$ and $b$ have the corresponding degree-two vertex and $c$ as external neighbors. Again only two high vertices are fixed in $B$, so the extension works.
- Thus the distinct neighbor pairs intersect pairwise. Any three pairs would have union of size at most four, violating (2). If there are exactly two pairs $\{a,b\},\{a,c\}$, fix all three high vertices in $B$ and put the corresponding degree-two vertices $w_1,w_2$ on the opposite side. The vertex $a$ already has two external neighbors. At least one of $b,c$ must fail the external-neighbor condition. By the observation about fixed vertices, we may assume $N(b)=\{a,c,w_1\}$ and $abc$ is a triangle. Part III treats this case.
- The only remaining possibility is a single degree-two vertex. We treat it in Part IV.

## II. Even order with no degree-two vertices, or two adjacent degree-two vertices

If $w,u$ are adjacent degree-two vertices, let $a$ be the third vertex of their triangle and put $J=R\setminus\{a\}$, with $|J|=2h$. If there are no degree-two vertices, put $J=R$, write $|J|=2h$, and introduce an auxiliary isolated vertex $a$. In either case $h\ge2$, since each vertex of $J$ has degree at least 3 and all its neighbors lie in $J\cup\{a\}$. The counts on $J$ are distinct and at least 2. A removable set of size $h+1$ in $J$ gives a contradiction, since in the case of the adjacent pair we can also add $w$.

Choose $B\subseteq J$ minimizing $e(B\cup\{a\})-\tfrac32|B|$, and set $A=J\setminus B$. Single-vertex moves give

$$
d_{B\cup\{a\}}(x)\ge2\ (x\in A),\qquad
d_{B\cup\{a\}}(y)\le1\ (y\in B).
$$

Thus both $A$ and $B$ are removable. In the case of the adjacent pair, we can add $w$ to either set. Hence $|A|=|B|=h$. In the exchanges below we always leave $a$ outside the removable set. It suffices to remove $h+1$ vertices of $A\cup B$, adding $w$ afterward when applicable.

Let $X=\{x\in A:d_{A\cup\{a\}}(x)\ge2\}$. Call the vertices of $A\setminus X$ *ordinary*. The edges in $B$ form a matching. Each endpoint of a matching edge is the *mate* of the other. Let $j$ be the number of degree-three vertices in $B$ that have a mate in $B$. Every $x\in X$ must see one of these vertices. Otherwise add $x$ to $B$. It has two external neighbors in $A\cup\{a\}$. Unmatched vertices in $B$ and matched vertices of degree at least 4 each had at least three external neighbors and lose at most one. Matched vertices of degree three lose none. Thus $B\cup\{x\}$ is removable, a contradiction.

Since the counts are distinct and at least 2, we have $j\le2$. Two degree-three vertices cannot be adjacent. If there are two, one has count 3, so it and all its neighbors form a four-clique. An adjacent degree-three vertex would then also have count 3.

No matched vertex sees $a$. If the matching has $m$ edges, the nonadjacency of degree-three vertices gives $m\ge j$. At most $h-2m$ unmatched vertices can see $a$, so $e(B\cup\{a\})\le m+h-2m\le h-j$. An ordinary vertex has count at most $2h-j$. Indeed, it has at most one neighbor in $A\cup\{a\}$. Edges within its neighborhood either lie in $B\cup\{a\}$ or join that additional neighbor to $B$. For every vertex of $B$ we have $\tau\le e(A)+h$.

### At most one matched vertex of degree three

If $j=0$, then $X$ is empty and $e(A)\le h$. All counts on $A\cup B$ are at most $2h$, too few possibilities for $2h$ distinct counts starting at 2.

If $j=1$, write $b$ for the matched degree-three vertex, $p$ for its mate, and $U=N(b)\cap A$. Then $X\subseteq U$ and $|U|=2$, so $e(A)\le h-1$. All vertices in $B$ and all ordinary vertices have counts at most $2h-1$. Yet some vertex of $(A\cup B)\setminus X$ must have count at least $2h+1-|X|$. Thus $X=U$. Every ordinary vertex now misses $b$ and the matching edge $bp$, so its count is at most $2h-3$.

Consequently some $c\in B$ has count $2h-1$. Equality requires $e(A)=h-1$, so $A$ induces a tree. It also requires that $c$ and its unique neighbor $d$ in $B\cup\{a\}$ both see all of $A$. If $d\in B$, then $c,d$ have equal counts. If $d=a$, then $B$ contains at least the three vertices $b,p,c$, so $A$ has an ordinary vertex. This vertex sees $a$ and therefore has no neighbor in $A$, contradicting the connectedness of the tree.

### Two matched vertices of degree three

Let $j=2$. Write $b,f$ for the degree-three vertices of counts 2 and 3, respectively, and $p,q$ for their respective mates in $B$. Set $U=N(b)\cap A$ and $W=N(f)\cap A$. Then $X\subseteq K=U\cup W$ and $h\ge4$. The two vertices of $W$ are adjacent and both see $q$. If $U$ spans an edge, exactly one endpoint sees $p$. Otherwise both see $p$.

**Restricting adjacency to $W$.** Let $c\in B\setminus\{b,p,f,q\}$ with $d_{B\cup\{a\}}(c)=1$. Suppose $c$ sees $v\in W$. Try the set $(A\setminus\{v\})\cup\{f,c\}$. Both new vertices have $v$ and their respective unique neighbors in $B\cup\{a\}$ outside the set. The other vertex of $W$ has $v,q$. If any remaining vertex fails, it must be some $z\notin W$ with exactly two neighbors in $B\cup\{a\}$, one of them $c$. Every vertex of $A$ has degree at least 4, so $z\in X$. It must lie in $U$, and its two neighbors in $B\cup\{a\}$ are $b,c$. In particular $z$ misses $p$, so the other vertex of $U$ sees both $p$ and $z$. Now take $(A\setminus\{z\})\cup\{b,c\}$. The other vertex of $U$ has $p,z$, the vertices of $W$ retain $f,q$, and vertices outside $K$ lose at most one of at least three external neighbors. This is a contradiction.

Hence every such $c$ avoids $W$ and has count at most $(h-3)+(h-2)=2h-5$. Indeed, at most two vertices have degree at least 2 within $A\setminus W$, which therefore induces a forest. The bound holds even when the unique neighbor of $c$ in $B\cup\{a\}$ is $a$.

**Bounding the size of $X$ and the number of edges in $A$.** If $U,W$ meet only at $v$, try $(A\setminus\{v\})\cup\{b,f\}$. Only the other vertex of $U$ can fail. It must miss $v$ and have exactly two neighbors in $B\cup\{a\}$, so it belongs to $X$. Thus $|X|\le3$, and $X$ cannot span a triangle. If $U=W$, the same exchange succeeds immediately.

Suppose $U,W$ are disjoint and $W\subseteq X$. Try $(B\setminus\{f\})\cup W$. Each new vertex gains $f$ to compensate for losing the other. The vertex $q$ gains $f$ and retains at least one neighbor in $A$, and $b$ is unaffected. By the restriction just proved and the degree lower bound of 4 for vertices other than $b,f$ in $J$, only $p$ can fail. It must have degree 4, with neighbors $b$, both vertices of $W$, and one vertex $z$ of $U$. For either $v\in W$, consider $(A\setminus\{v\})\cup\{f,p\}$. Every vertex except possibly $z$ has two external neighbors, so $z$ must miss $v$. Thus $\tau(p)=2$, from $bz$ and the edge within $W$, duplicating the count of $b$.

We have proved $|X|\le3$ and $e(A)\le h$. If $h=4$ and $X$ spans a triangle, the pairs are disjoint and $U\subseteq X$. Now $B$ consists of $b,p,f,q$. Take $(B\setminus\{b\})\cup U$. The vertex $q$ retains both vertices of $W$, $p$ gains $b$ and retains at least one neighbor in $A$, $f$ loses nothing, and both new vertices meet the condition. Hence $e(A)\le h-1$ when $h=4$.

**Comparing the largest counts.** Some vertex of $(A\cup B)\setminus X$ must have count at least $2h+1-|X|$.

- Counts in $B$ are at most $\max\{e(A)+2,2h-5\}$, since the mates of $p,q$ each see just two vertices of $A$. This maximum is strictly less than $2h+1-|X|$, using $e(A)\le h-1$ when $h=4$.
- If $|X|\le2$, the bound $2h-2$ for ordinary vertices suffices. If $|X|=3$, no ordinary vertex sees both $b,f$, since then $|K|\le3$ and a vertex in the intersection would lie outside $X$. Thus an ordinary vertex sees at most $h-1$ vertices of $B$ and misses at least one edge of $B\cup\{a\}$, giving count at most $(h-1)+(h-3)=2h-4$.

This contradicts the required large count and rules out both cases of Part II.

## III. Two nonadjacent vertices of degree two

In the notation of Part I, $\tau(b)=2$. Put $F=\{a,b,c\}$ and $J=R\setminus F$, with $|J|=2m$ and $m=h-1$. If $m=0$, then $b,c$ both have count 2, a contradiction. Assume $m\ge1$.

It suffices to find $m+1$ removable vertices in $J$, since we can add both $w_1,w_2$, bringing the total to $m+3=h+2$. Choose $B\subseteq J$ minimizing

$$
e(B\cup F)-\tfrac32 |B|,
$$

and set $A=J\setminus B$. Single-vertex moves give

$$
d_{B\cup F}(x)\ge2\quad(x\in A),\qquad
d_{B\cup F}(y)\le1\quad(y\in B).
$$

Thus $A,B$ are both removable. Our assumption forces $|A|=|B|=m$.

Let $X=\{x\in A:d_{A\cup F}(x)\ge2\}$. Every $x\in X$ must see a degree-three vertex in $B$ with a mate in $B$, since otherwise $B\cup\{x\}$ is removable. The counts on $J$ are distinct and at least 3, so there is at most one such degree-three vertex. It has exactly two neighbors in $A$. Hence $|X|\le2$. Every cycle in $H[A]$ would lie entirely in $X$, so $e(A)\le m-1$.

- Each $y\in B$ has at most one neighbor outside $A$, giving $\tau(y)\le e(A)+m\le2m-1$.
- Each $x\in A\setminus X$ has at most one neighbor outside $B$, giving $\tau(x)\le e(B)+m\le\lfloor m/2\rfloor+m\le2m-1$.

For $m\ge2$, the range $3,\ldots,2m-1$ contains only $2m-3$ values. Even with at most two more from $X$, we cannot obtain the $2m$ distinct counts required on $J$. If $m=1$, the only vertex of $B$ lies in at most one triangle, again a contradiction.

## IV. A single vertex of degree two

Suppose $w$ is the unique vertex of degree two in $H$, with neighbors $a,b$. The other $2h+1$ vertices have distinct counts, all at least 2. Every edge lies in a triangle. By Part I, $M=h+1$.

First, $h\ge3$. The case $r=1$ leaves no room for both $a,b$. When $r=3$, the largest count is at most 3, whereas we need at least 4. When $r=5$, the largest count is at least 6, so after deleting $w$ some vertex still lies in at least five triangles. It must see all four other vertices, which span at least five edges. Thus $H[R]$ is either the complete graph on five vertices or that graph with a single edge missing. In the former case every count is 6. In the latter case three counts are 5 and two are 3. Increasing just the counts of $a,b$ by 1 cannot make all five counts distinct.

### 1. Choosing the partition

Among subsets $B\supseteq\{a,b\}$ of $R=V(H)\setminus\{w\}$, first minimize $e(B)-|B|$ and then maximize $|B|$ among the minimizers. Put $A=R\setminus B$ and $C=B\setminus\{a,b\}$. Call $a,b$ the *centers*. Single-vertex moves give

$$
d_B(x)\ge2\quad(x\in A),\qquad d_B(c)\le1\quad(c\in C).
$$

For example, if $x\in A$ has exactly one neighbor in $B$, adding it to $B$ preserves the first objective and improves the second. Each center has at least one neighbor in $A$, since otherwise its only triangle would be the one containing $w$. Thus $A\cup\{w\}$ and $B$ are both removable, giving $|A|=h$ and $|C|=h-1$. In $H[B]$ the component containing $ab$ consists of that edge and any leaves attached to its endpoints. The other components are isolated vertices or isolated edges. Write $d=h-e(B)$, the number of these other components.

A **blocker** is a vertex of $C$ of degree three in $H$ with a neighbor in $B$. Let $j$ count the blockers. Subject to the first two objectives, choose the partition to maximize $j$. Here the *mate* of a vertex of $C$ is its unique neighbor in $B$, when one exists. It can be a center. Each blocker has exactly two neighbors in $A$. We have $j\le2$, and two degree-three vertices cannot be adjacent, since the one of count 3 would force the other to belong to the same four-clique.

**Exchange observation.** Suppose $y\in C$ has degree at least 4 and has a mate that is not a blocker. Then $y$ cannot see a degree-three vertex $z\in A$ with $d_B(z)=2$. Indeed, if $y,z$ were adjacent, put $B'=(B\setminus\{y\})\cup\{z\}$. Removing $y$ deletes exactly one internal edge. Of the two original neighbors of $z$ in $B$, exactly one, namely $y$, has been removed. Adding $z$ therefore restores exactly one internal edge. The first two objectives are unchanged. Since $y$ has degree at least 4 and its only internal neighbor is not a blocker, all the original blockers remain blockers. Now $z$ is a further blocker, contradicting the maximality of $j$.

Call a vertex in $A$ *special* if it has at least two neighbors in $A$. Write $X$ for the set of special vertices and call the remaining vertices of $A$ *ordinary*. Call a center *tight* if it has just one neighbor in $A$, and let $l$ count the tight centers. Each special vertex must see a blocker or a tight center, since otherwise it can be added to $B$. We obtain

$$
|X|\le 2j+l,\quad
\tau(x)\le e(B)+h+1=2h+1-d\quad(x\text{ ordinary}),\quad
\tau(c)\le e(A)+h\quad(c\in C).
$$

We use *leaf* for a vertex of $C$ attached to a center, referring only to the structure of $H[B]$. For an ordinary vertex the two terms in the upper bound count edges induced by its neighbors in $B$ and shared neighbors in $B$ with its sole neighbor in $A$, if any. A tight center has count at most $1+1+(h-1)=h+1$. Since the counts on $R$ are distinct and at least 2, after excluding $k<2h+1$ exceptional vertices we still need a count of at least $2h+2-k$.

### 2. Excluding $d=0$

Every vertex in $C$ now sees exactly one center and has no neighbor in $C$. Every vertex of $A$ also sees at least one center. Otherwise taking just that vertex and the two centers as the new $B$ would strictly decrease the first objective.

Put $Y=\{x\in A:d_{A\cup\{a,b\}}(x)\ge2\}$. Each vertex of $A\setminus Y$ is isolated in $H[A]$ and sees only one center. Its count is at most the number of leaves attached to that center, hence at most $h-1$.

Take two vertices $x,y\in Y$. If they are nonadjacent, or if they are adjacent and both have degree at least 3 within $A\cup\{a,b\}$, try removing $C\cup\{w,x,y\}$. Both $x,y$ meet the condition. The only possible obstruction is a blocker whose two neighbors in $A$ are precisely $x,y$. In particular, every nonadjacent pair in $Y$ must arise from the same blocker of count 2, so there is at most one such pair. If $|Y|\ge4$, each vertex of $Y$ has at least two neighbors in $Y$ and at least one center as a neighbor. Every pair would then require a blocker, a contradiction.

Suppose $|Y|=3$. The same argument excludes a triangle, so $Y$ induces a path on three vertices. The endpoints account for a blocker of count 2. The $h-3$ counts on $A\setminus Y$ must therefore lie in $3,\ldots,h-1$. If $h\ge4$, one center must carry all $h-1$ leaves. The count 3 is also taken by a vertex of $A\setminus Y$. Each endpoint must see just one center, since otherwise that endpoint and the middle vertex would require a second blocker. Both endpoints see the center carrying the blocker of count 2. The other center can see at most the middle vertex in $A$, so its count is at most 2, a contradiction.

Still assuming $|Y|=3$, let $h=3$. Write $u$ for the blocker of count 2 and suppose it is attached to $a$. The other leaf $v$ must see both endpoints. Indeed, if it misses one, that endpoint cannot see both centers, since the pair consisting of the endpoint and the middle vertex would then require $v$ as a blocker. Its only neighbors would be the middle vertex, $a$, and $u$, giving count at most 2. Thus $v$ sees both endpoints and cannot be a blocker of count 3, since the endpoints are nonadjacent. Both endpoints therefore see only $a$ among the centers. If $v$ is also attached to $a$, then $b$ has count at most 2. Otherwise the only possible neighbors of $b$ are the middle vertex, $a,w,v$, giving count at most 3. The only possible neighbors of $v$ are the three path vertices and $b$, also giving count at most 3. This contradicts distinctness since $u$ already has count 2.

Finally, if $|Y|\le2$, the range of counts on $A\setminus Y$ forces $|Y|=2$ and all leaves to be attached to one center. All neighbors of the other center in $A$ belong to $Y$, so its count is at most $1+1+2=4$. Also $e(A)\le1$, giving counts at most $h+1$ on $C$. After excluding the center carrying the leaves and the two vertices of $Y$, no vertex attains the required $2h-1$.

### 3. Excluding $j=0$ with $d\ge1$

We have $|X|\le l\le2$, so $A$ induces a forest and the counts on $C$ are at most $2h-1$. After excluding $X$ and the centers that are not tight, we need a count of at least $2h+l-|X|$. Ordinary vertices have counts at most $2h$. Thus $|X|=l$, and some ordinary vertex and its unique neighbor in $A$ must both see all of $B$. This is impossible if there is a tight center. Otherwise both vertices are ordinary and have equal counts, also impossible.

### 4. Exchanges with two blockers

Assume $d\ge1$ and $j=2$. Write $u,f$ for the blockers of counts 2 and 3, respectively, $p,q$ for their respective mates in $B$, and $U,W$ for their respective neighbor pairs in $A$. We allow $p=q$, in which case the common mate must be a center. The pair $W$ spans an edge and both vertices see $q$. If $U$ spans an edge, exactly one endpoint sees $p$. Otherwise both see $p$. Every vertex of $A$ and every vertex of $C$ other than the blockers has degree at least 4. Also $h\ge4$, since otherwise $C$ would consist of the two blockers alone, giving $d=0$.

Call $c\in C\setminus\{u,f,p,q\}$ *exchangeable* if $d_B(c)=1$. Suppose a tight center $t$ has $k$ leaves and unique neighbor $v$ in $A$. Every leaf of $t$ sees $v$, since its edge to $t$ lies in a triangle. Thus $\tau(t)\le k+2$, so $k\ge2$. In particular a vertex $z\in A$ with $d_B(z)=2$ cannot see both an exchangeable vertex $c$ and a tight center.

**Exchangeable vertices avoid $W$ and, if $U$ spans an edge, also avoid $U$.** We prove the second assertion first. Suppose $U$ spans an edge and an exchangeable vertex $c$ sees the endpoint $x$ that misses $p$. Replace $x$ in $A$ by $u,c$. Here and below, exchanges on $A$ keep $w$ in the removable set unless we state otherwise. The other endpoint of $U$ has $x,p$ as external neighbors. The remaining vertices lose at most $c$. A vertex that fails would have to be special with just two neighbors in $B$, and hence see $f$ or a tight center. In the first case it retains $f,q$. The second case was just excluded. Thus $c$ misses $x$. If $c$ sees the other endpoint, perform the same exchange at that endpoint. Now $x$ loses only $u$ and gains the other endpoint. This too is impossible.

If $c$ sees $v\in W$, replace $v$ by $f,c$. The other vertex of $W$ has $v,q$ as external neighbors. Any other vertex that fails must have precisely $u,c$ as its neighbors in $B$. It then misses $p$, so $U$ spans an edge, contrary to the preceding paragraph.

**There are no tight centers.** Suppose $t$ is tight. The blocker $f$ cannot be a leaf of $t$, since $q$ sees both vertices of $W$. Nor can $u$ be a leaf of $t$, since then $U$ would span an edge and every other leaf of $t$ would have to see an endpoint of $U$. Thus $t$ has two exchangeable leaves $c_1,c_2$. Replace its unique neighbor $v$ in $A$ by these leaves.

Any remaining $z$ with $d_B(z)=2$ that sees a chosen leaf is special. It cannot see a tight center. Its one other neighbor in $B$ cannot accommodate both $f,q$ or both $u,p$, and when $U$ spans an edge the leaves avoid $U$ altogether. Now suppose $z$ loses both leaves and $d_B(z)=3$. It misses $t$, so its three neighbors in $B$ span no edge. If $z$ is ordinary, $\tau(z)\le3$, impossible. If $z$ is special, its third neighbor in $B$ cannot be $f$ (it would also need $q$), $u$ (it would also need $p$ or an edge within $U$), or another tight center (its edge to that center could lie in no triangle). The exchange therefore succeeds, a contradiction.

### 5. Counting with two blockers

We now have $X\subseteq U\cup W$. Every exchangeable vertex has count at most $(h-3)+(h-2)=2h-5$, since it avoids $W$ and at most two vertices have degree greater than 1 in $A\setminus W$, which therefore induces a forest. Vertices of $C$ isolated in $H[B]$ have count at most $e(A)$. Each of $p,q$ that belongs to $C$ has count at most $e(A)+2$.

#### 5.1. The pairs intersect

For a common vertex $v$, replace $v$ in $A$ by $u,f$. The only vertex that can fail is the other vertex $z$ of $U$, and it must lie outside $W$. Thus $U=W$ is impossible. The vertex $z$ must miss $v$ and have only $u,p$ as neighbors in $B$. Hence $z\in X$, and $A$ induces a forest, giving $e(A)\le h-1$. Also $\tau(z)\le e(A)+1$. Apart from the edge $up$, the vertex $p$ contributes at most $d_A(z)$ edges to the neighborhood of $z$, and $u$ contributes none.

Excluding the two centers and $X\setminus\{z\}$ still leaves a required count of at least $2h-|X|+1\ge2h-2$. None of the preceding bounds reaches this value. An ordinary vertex outside $W$ also falls short, since it misses both blockers and two edges. If $W$ contains an ordinary vertex, the required count is at least $2h-1$. The vertex of $W$ other than $v$, if ordinary, misses $u$ and the edge $up$, giving at most $2h-2$.

If $v$ is ordinary, its unique neighbor in $A$ misses $u$. For $v$ to attain $2h-1$ we must therefore have $d=1$, and both vertices must see all of $B$ except possibly $u$. Hence there are no exchangeable vertices. With $d=1$, the only additional vertex in $C$ besides the two blockers is an isolated vertex or the mate of one blocker. Thus $h=4$. The only possible neighbors of $z$ in $A$ are the two vertices other than $z,v$, and it must see both. They are nonadjacent, since otherwise the vertex outside $U\cup W$ would also belong to $X$. Consequently $\tau(z)\le1+2=3$, a contradiction.

#### 5.2. The pairs are disjoint

**If both vertices of $W$ are special**, try $(B\setminus\{f\})\cup W$. Each new vertex gains $f$. The vertex $q$ also gains $f$ and retains at least one previous external neighbor. Exchangeable vertices avoid $W$, and isolated vertices of $H[B]$ have degree at least 4 in $H$. If $p\in C$ fails, its neighbors are precisely $u$, both vertices of $W$, and a vertex $z$ of $U$. For either $v\in W$, replace $v$ in $A$ by $f,p$. Only $z$ can fail, so $z$ misses both vertices of $W$. This gives $\tau(p)=2$, a contradiction. Thus some center $t$ other than $q$ has exactly $W$ as its set of neighbors in $A$. It has no leaves, since exchangeable vertices avoid $W$ and $u$ also misses $W$. Hence $\tau(t)\le4$. Its count must be 4, and the other center must see all of $W$.

**If both vertices of $U$ are special**, similarly try $(B\setminus\{u\})\cup U$. The vertex $q$ retains both vertices of $W$, and $p$ gains $u$. First suppose no exchangeable vertex sees either endpoint of $U$. Then a center other than $p$ must have precisely $U$ as its set of neighbors in $A$ and have no leaves. Its count must be 4, so $U$ spans an edge and the other center also sees both endpoints.

Still assuming $U\subseteq X$, suppose an exchangeable vertex $c$ sees a vertex of $U$. Then $U$ spans no edge. Replace an endpoint seen by $c$ in $A$ by $u,c$. Only the other endpoint can fail.

- If some $c$ sees just one endpoint, the other endpoint $z$ sees only $u,p$ in $B$, giving $\tau(z)\le e(A)+1$. Here $h\ge6$, since $c$ has at least three neighbors in $A$ and avoids both $W$ and $z$. Since $|X|\le4$ and the edge within $U$ is missing, $e(A)\le h+1$.
- Otherwise every exchangeable vertex meeting $U$ sees both endpoints. Applying the exchange at either endpoint forces each endpoint to have precisely $u,p,c$ as its neighbors in $B$. Thus there is only one such $c$. It has at least three neighbors in $A$, so $h\ge5$. No center other than $p$ can obstruct $(B\setminus\{u\})\cup U$, since such a center would have to see a vertex of $U$. Therefore $c$ must obstruct it and have exactly three neighbors in $A$. The third neighbor $z$ outside $U$ is not in $W$, so it is ordinary. We have $\tau(c)\le1+3=4$, forcing equality. Hence the two vertices of $W$ cannot both be special. Also $e(A)\le h-1$, since there are at most three special vertices and $U$ spans no edge. Choose $x\in U$ missing $z$. We have $\tau(x)\le e(A)+2$, because neither $u$ nor $c$ sees any neighbor of $x$ in $A$.

**Counting the exceptions.** Whenever both vertices of a pair are special, we have shown that a center or a vertex of that pair has count strictly below $2h-2$. The vertices thus identified for the two pairs are distinct, since a center of count 4 cannot have each of two disjoint pairs as its entire set of neighbors in $A$. Start with the two centers and $X$ as possible exceptions, and remove one exception for each pair that is entirely special. At most four exceptions remain. It suffices to show that every other count is strictly below $2h-2$.

**Vertices of $C$.** If $|X|=4$, then $X=U\cup W$ and both pairs are entirely special. If no exchangeable vertex meets $U$, each pair forces a center of count 4. These centers cannot coincide since their neighbor sets in $A$ would have to be two disjoint nonempty sets. They cannot be different either, by distinctness of the counts. If an exchangeable vertex sees both endpoints of $U$, its count 4 duplicates that of the center forced by $W$. Thus $|X|=4$ is possible only in the case of an exchangeable vertex seeing just one endpoint of $U$. Here $h\ge6$ and $e(A)\le h+1$, so $e(A)+2\le h+3<2h-2$. If $|X|\le3$ and $h\ge5$, then $e(A)\le h$, again giving $e(A)+2<2h-2$.

Suppose $h=4$. There is no exchangeable vertex, since it would have to avoid $W$ and have at least three neighbors in $A$. Besides the blockers there is just one vertex in $C$. If it is isolated in $H[B]$, its count is at most $e(A)\le4$. If it is $p$ or $q$, attaining 6 requires $e(A)=4$. Thus three special vertices span a triangle, and one pair is entirely special.

- If $U\subseteq X$, then $U$ spans an edge and both centers see both its endpoints. Hence $p$ must belong to $C$, and $\tau(p)\le e(A)+1$ since $p$ sees only one endpoint of $U$.
- If $W\subseteq X$, the center whose neighbors in $A$ are precisely $W$ misses $U$. Thus the ordinary vertex of $U$ can see in $B$ only $u,p$ and one more vertex, namely $q$ if $p$ is a center and the other center otherwise. Its degree is at least 4, so it sees all three. The only edge among them is $up$. If its unique neighbor in $A$ is the other vertex of $U$, that neighbor misses $p$. If it is in $W$, it misses $u$. Either way the count is at most $1+2=3$, a contradiction.

**Ordinary vertices.** Outside both pairs, an ordinary vertex misses both blockers and two edges. In either pair it misses at least the other blocker and one edge. Equality at $2h-2$ requires $d=1$. It also requires that the ordinary vertex and its unique neighbor in $A$ both see every vertex of $B$ except the other blocker. Thus these two vertices form the same pair. They cannot form $U$, since adjacent endpoints of $U$ cannot both see $p$. They therefore form $W$. Exchangeable vertices avoid $W$, so there are none and $h=4$ as in Section 5.1.

If both vertices of $W$ are ordinary, their counts coincide. Let $v$ be the special one. If both vertices of $U$ are ordinary, excluding the two centers and $v$ leaves a required count of $2h-1$, already impossible. If both are special, the center whose neighbors in $A$ are precisely $U$ misses $W$, also impossible. Thus $U$ has exactly one special vertex, which must see $v$ and the other vertex of $U$.

Now $e(A)=3$. The third vertex of $C$ cannot be isolated in $H[B]$, since its count would be at most 3. If it is $p$, it sees both vertices of $W$ and exactly one of $U$. The argument at the start of this section replacing either vertex of $W$ by $f,p$ gives $\tau(p)=2$. Thus the third vertex is $q$. Let $y$ be the ordinary vertex of $U$. If $y$ misses $q$, its only possible neighbors are $u$, the two centers, and the other vertex of $U$, giving count at most $2+2=4$. The neighbors of $q$ would be $f$, both vertices of $W$, and one vertex of $U$, also giving count at most $2+2=4$. Since 2 and 3 are taken, this is impossible. Hence $y$ sees $q$. Now remove

$$
(A\setminus\{v\})\cup\{a,b,f\}.
$$

Both centers have $w,v$ outside the set. The vertex $f$ and the other vertex of $W$ each have $v,q$. The vertex $y$ has $u,q$, and the special vertex of $U$ has $u,v$. The set has size $h+2$, a contradiction.

### 6. One blocker when $h=3$

Suppose $j=1$ and $d\ge1$. Write $f$ for the blocker, $p$ for its neighbor in $B$, and $U$ for its neighbor pair in $A$.

When $h=3$, there is just one vertex in $C$ besides $f$. Suppose first that it is $p$. Then $p$ has degree at least 4 and sees all of $A$. If $e(A)\le2$, there is at most one special vertex. The centers have counts at most $1+2+3=6$, ordinary vertices have counts at most 6, and $p$ has count at most 4. Excluding one vertex leaves no count reaching the required 7. If $A$ spans a triangle, $f$ has count 3 and $p$ has count 5. The vertex $z\in A\setminus U$ must see a tight center, say $a$. The count $\tau(a)$ can only be 2, so $b$ also sees $z$. To distinguish the counts of the two vertices in $U$, the center $b$ must see exactly one of them. Then $z$ also has count 5, a contradiction.

Otherwise $p$ is a center. The other vertex $i$ of $C$ is isolated in $H[B]$ and must see all of $A$, so $\tau(i)=e(A)\ge2$. If $A$ spans a triangle, then $f$ has count 2 and a tight center must see the vertex of $A\setminus U$. This center cannot be $p$, so its count is at most 2, a contradiction.

If $A$ induces a path, then $i$ has count 2, $f$ has count 3, and $U$ spans an edge. Write the path as $x-z-y$ with $x,z\in U$, and let $t$ be the other center. The vertex $y$ has degree at least 4, so it must see $z,i,p,t$. Thus $z$ must see $t$, since otherwise $y$ also has count 3. Now $y$ has count 4. If $x$ misses $t$, then $t$ also has count 4. If $x$ sees $t$, then $x,t$ both have count 6. Both alternatives are impossible.

### 7. Structure with one blocker when $h\ge4$

In the one-blocker case call $c\in C\setminus\{f,p\}$ *exchangeable* if $d_B(c)=1$. If a tight center $t$ has $k$ leaves and unique neighbor $z$ in $A$, then all its leaves see $z$ and

$$
\tau(t)=1+k+\mathbf 1_{\{z\text{ sees the other center}\}}.
$$

**Exchanging a vertex of $U$.** If an exchangeable vertex $c$ sees $x\in U$, replace $x$ in $A$ by $f,c$. Apart from the other endpoint of $U$, only a vertex $z$ with exactly two neighbors in $B$, one of them $c$, can fail. By the exchange observation in Section 1, such a vertex $z$ must be special. Its other neighbor in $B$ must therefore be a tight center $t$. The third vertex of a triangle containing $tz$ cannot lie in $A$, since $t$ sees only $z$ there. It cannot be $w$ either, so it must be the other neighbor $c$ of $z$ in $B$. Thus $c$ is attached to $t$. Every leaf of $t$ sees $z$, and $d_B(z)=2$, so $c$ is the only leaf of $t$. Consequently $\tau(t)=2$ and $\tau(f)=3$.

Call such a vertex $c$ an *exceptional leaf*. It satisfies $\tau(c)\le e(A)+1$. Also $\tau(z)\le e(A)+1$, since apart from $tc$ the vertex $c$ contributes at most $d_A(z)$ edges to the neighborhood of $z$.

- If $U$ spans an edge, all exchangeable vertices except possibly an exceptional leaf avoid $U$. Indeed, when $\tau(f)=3$, the other endpoint has $x,p$ as external neighbors. When $\tau(f)=2$, first take $x$ to be the endpoint missing $p$. The other endpoint then has $x,p$ as external neighbors, so no exchangeable vertex can see $x$. On exchanging the other endpoint, the vertex left behind gains a neighbor and loses only $f$.
- If $U$ spans no edge, then $\tau(f)=2$ and both endpoints see $p$. If an exchangeable vertex sees just one endpoint, the other endpoint must see only $f,p$ in $B$. If an exchangeable vertex $c$ sees both, then both have precisely $f,p,c$ as neighbors in $B$, so no other exchangeable vertex meets $U$.

**At most one special vertex lies outside $U$.** Otherwise both centers are tight, with distinct unique neighbors in $A$, both outside $U$. The centers have different numbers of leaves, each at least one, since each center with $k$ leaves has count $1+k$. For any tight center $t$ with at least two leaves, take two of them, $c_1,c_2$, and replace its unique neighbor in $A$ by these two vertices. Both are exchangeable.

Outside $U$, the argument above rules out failure after losing just one neighbor, since neither leaf is the sole leaf of its center. A vertex of $U$ seeing one of the leaves also sees $f$. If its only neighbors in $B$ are $f,c_i$, then it misses $p$, so $U$ spans an edge. This contradicts the restriction on exchangeable vertices meeting $U$.

Suppose a vertex fails after losing both leaves. It must have a third neighbor in $B$. If it saw only the two leaves there, the exchange observation would make it special, yet it would see neither a blocker nor a center. If it lies in $U$, the third neighbor is $f$ and it misses $p$, again impossible. If it is the unique neighbor in $A$ of the other tight center, the third neighbor is that center, but their edge would lie in no triangle. Thus it is ordinary and its three neighbors in $B$ span no edge. Since every incident edge belongs to a triangle, the vertex must have a neighbor in $A$ that sees all three. Its count is therefore 3.

If $\tau(f)=3$, this is already a contradiction. If $\tau(f)=2$, each center has at least two leaves because its count is $1+k$. The exchanges at the two centers must be obstructed by the same ordinary vertex of count 3, but it cannot see four leaves. This is a contradiction.

We conclude that $s=|X|\le3$ and $e(A)\le h$. If $U$ spans no edge, then $e(A)\le h-1$. An exchangeable vertex avoiding $U$ has count at most $2h-5$, since $A\setminus U$ induces a forest.

### 8. Comparing the largest counts with one blocker

After excluding the centers that are not tight and the vertices of $X$, we still need a count of at least

$$
D=2h-s+l\ge2h-2.
$$

Tight centers, isolated vertices of $H[B]$, and exceptional leaves have counts at most $h+1<D$. If $p\in C$, then $\tau(p)\le e(A)+2\le h+2$.

#### 8.1. The pair $U$ spans no edge and an exchangeable vertex meets $U$

Suppose an exchangeable vertex sees just one endpoint. The other endpoint $z$ sees only $f,p$ in $B$. It is special, since it cannot have degree three and be adjacent to the degree-three vertex $f$. We have $\tau(z)\le e(A)+1$. All exchangeable vertices miss $z$, so their counts are at most $2h-3$. We can now remove $z$ from the list of exceptions, raising the required count to at least $D+1\ge2h-1$. An ordinary vertex outside $U$ misses $f$ and the edge $fp$, so its count is at most $2h-2$. If an ordinary vertex lies in $U$, then $s\le1+l$, raising the required count to at least $2h$. Yet this vertex cannot share $f$ with a neighbor in $A$, so its count is at most $2h-1$.

Now suppose $c$ sees both endpoints of $U$. Their neighbors in $B$ are precisely $f,p,c$. If both endpoints are special, try $(B\setminus\{f\})\cup U$. The vertex $p$ gains $f$ and retains at least one external neighbor. Centers other than $p$ and exchangeable vertices other than $c$ avoid $U$. A degree-three vertex isolated in $H[B]$ cannot see both endpoints of $U$, since then its count would be at most 2, already taken by $f$. Thus only $c$ can obstruct the exchange. We must have $d_A(c)=3$ and $\tau(c)\le2+3=5$. For either endpoint $x\in U$,

$$
\tau(x)\le e(A)+2+1\le h+2,
$$

since $f$ sees none of the neighbors of $x$ in $A$, $c$ sees at most one of them, and $p$ sees at most $d_A(x)$ of them. If $h=4$, both endpoints being special would force both remaining vertices of $A$ to see both endpoints, giving $|X|=4$. Thus $h\ge5$. We can remove $x$ from the list of exceptions, raising the required count to at least $2h-1$, while ordinary vertices have counts at most $2h-2$.

If at most one endpoint is special, then $D\ge2h-1$. Ordinary endpoints have count at most $2+2=4$, and the other ordinary vertices have counts at most $2h-2$. Only $c$ can reach $2h-1$, and this requires $e(A)=h-1$ and $c$ adjacent to all of $A$. If neither endpoint is special, then $D\ge2h$, which is impossible. If one endpoint $x$ is special, then $A$ induces a forest with $h-1$ edges, hence a tree. The other endpoint is ordinary, so it is a leaf of this tree and is not adjacent to $x$. Its incident edge in the tree cannot be counted in the neighborhood of $x$. Hence

$$
\tau(x)\le 2+e(A)-1+d_A(x)\le2h-2.
$$

Indeed, $p,c$ each contribute at most $d_A(x)$ edges, and the neighbors of $x$ in $A$ span at most $e(A)-d_A(x)-1$ edges. Removing $x$ from the list of exceptions raises the required count to at least $2h$, whereas even $c$ has count at most $2h-1$, a contradiction.

#### 8.2. The remaining cases

All exchangeable vertices now avoid $U$ except possibly the exceptional leaf described in Section 7.

**Ordinary vertices in $U$.** Suppose $x\in U$ is ordinary. Then $s\le1+l$, so the required count is at least $2h-1$. If there is a tight center, $x$ cannot share it with a neighbor in $A$. If $x$ misses the center, it also misses at least the edge $ab$, giving count at most $2h-2$. If $x$ sees the center, then $s\le l$, raising the required count to at least $2h$, again impossible.

Suppose there is no tight center. Reaching $2h-1$ requires $d\le2$. If $d=1$, every exchangeable vertex misses $x$, and even one such vertex costs both an edge and a common neighbor in the bound for $\tau(x)$. If $d=2$, then $x$ and its neighbor in $A$ must both see all of $B$. Thus in either case there are no exchangeable vertices. The set $C$ consists of $f$, possibly $p$, and isolated vertices of $H[B]$. Hence $d=h-2$, forcing $h=4,d=2$. We must also have $s=1$, both endpoints of $U$ see all of $B$, and $\tau(f)=3$.

If $p\in C$, neither center has leaves. Each center has count at most $1+e(A)+h\le2h$, so apart from the unique special vertex no vertex can attain the required $2h+1$. If $p$ is a center, then $C$ has two isolated vertices of $H[B]$, both with counts at most $e(A)\le3$. Together with $f$, this gives three vertices with only the values 2 and 3 available. Both alternatives are impossible.

**Ordinary vertices outside $U$.** Such a vertex has count at most $2h-2$, since it misses $f$ and the edge $fp$. To attain $D$, we must have $s=2+l$, $d=1$, and both the vertex and its unique neighbor in $A$ must see all of $B$ except possibly $f$. Thus $l=0$. Try $(B\setminus\{f\})\cup U$. The vertex $p$ gains $f$, exchangeable vertices avoid $U$, and both centers retain the ordinary vertex. If a vertex isolated in $H[B]$ fails, it must have degree three and see both endpoints of $U$ as well as the ordinary vertex and its neighbor in $A$. Hence that neighbor belongs to $U$. Since it sees all of $B$ other than possibly $f$, there can be no exchangeable vertex. But then $d=h-2\ge2$, a contradiction.

**The mate of the blocker.** Only $p\in C$ can still attain $D$. This requires $h=4,e(A)=4,s=3,l=1$. The three special vertices span a triangle, $p$ sees all of $A$, and $\tau(f)=3$. The unique neighbor $z$ of the tight center $t$ in $A$ lies outside $U$. Since $C$ contains only one vertex besides $f,p$, the center $t$ has at most one leaf. Its count is at most 3, hence exactly 2. Any exchangeable vertex meeting $U$ must be an exceptional leaf, which would require $z$ to see only $t$ and that leaf in $B$, contradicting its adjacency to $p$. If the third vertex of $C$ is isolated in $H[B]$, it has degree at least 4, since 2 and 3 are already taken.

Thus for $(B\setminus\{f\})\cup U$ only the other center can fail. Its neighbors in $A$ must be precisely $U$. It has no leaves and shares no neighbor in $A$ with $t$, so its count is $1+1=2$, a contradiction. This exhausts the cases.

## V. Conclusion

Every possible violation of (1) listed in Part I has led to a contradiction. Thus (1) holds for every nontrivial component. Combining the removable sets in the original graph gives

$$
2(n-\gamma_2(G))=2M(G)\ge |T(G)|.
$$

Since $\gamma_2(G)$ is an integer, the stated floor bound follows. The proof uses only local exchanges, extremal choices over finite sets, and counting. $\square$

### Statement and sources

The original manuscript was researched on December 20, 2026, and reviewed on December 22, 2026 (Beijing time). See the [Written on the Wall II catalogue at UHD](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/), its [data entry for 384b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json), and [Google DeepMind's formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b.lean#L32-L45). At the time of review, the UHD entry was marked **open / pendingreview**. The relative link to the accompanying image `E_touch_384b.jpg` returned HTTP 404, so its contents could not be checked. The public Lean statement ended in a placeholder proof (`sorry`). The manuscript made no claim of priority and had not been submitted for review at that time.

The proof and its formalization were developed with AI assistance. The [local Lean proof of the floor bound](Lean/Complete/ExactWOW384b.lean) does not import the public conjecture as an assumption. The [expanded statement](Lean/Recheck/Expanded017.lean) gives the existence of a suitable set directly. The [build log](Lean/Recheck/compile.log) and [independent Nanoda verification log](Lean/Recheck/nanoda.log) accompany the proof.
