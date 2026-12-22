# A counterexample to Conjecture 302 of *Written on the Wall II*

**tearlostnethersea**

### Statement and notation

[Conjecture 302 of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/), announced on March 1, 2007, asserts that every finite simple connected graph $G$ with $|V(G)|>2$ satisfies

$$
\gamma_t(G)\le m(G)+f(\overline G).
$$

Here $N_H(v)$ is the open neighborhood of $v$ in a graph $H$. A total dominating set $D\subseteq V(G)$ meets $N_G(v)$ for every vertex $v$, including every member of $D$. The minimum cardinality of such a set is $\gamma_t(G)$. With $d_G$ denoting shortest-path distance, put

$$
e(v)=|\{w\in V(G):d_G(v,w)\text{ is even}\}|,\qquad m(G)=\min_{v\in V(G)}e(v).
$$

Thus $e(v)$ includes $v$ itself. In the complement $\overline G$, distinct vertices are adjacent exactly when they are nonadjacent in $G$. Let $\alpha(H)$ be the maximum size of a set of pairwise nonadjacent vertices in $H$, and let $H[S]$ denote the subgraph induced by $S$. Define

$$
\lambda_H(v)=\alpha(H[N_H(v)]),\qquad
f(H)=\bigl|\{v\in V(H):\lambda_H(v)=\max_{w\in V(H)}\lambda_H(w)\}\bigr|.
$$

### Counterexample

Let $I=\{1,2,3,4\}$. Form a clique $C=\{a\}\cup\{b_i,c_i:i\in I\}$. Add a vertex $x$ and distinct new vertices $u_i,y_i,z_i$ for each $i\in I$. Add exactly the following edges for each $i\in I$:

$$
xu_i,\quad u_i a,\quad u_i y_i,\quad y_i z_i,\quad y_i b_i,\quad z_i c_i.
$$

The resulting simple graph has $9+1+12=22$ vertices and $\binom{9}{2}+4\cdot6=60$ edges. It is connected because each $u_i,y_i,z_i$ has a neighbor in $C$ and $x$ is adjacent to $u_1$.

**Total domination.** Every total dominating set meets all eight open neighborhoods

$$
N_G(y_i)=\{u_i,z_i,b_i\},\qquad N_G(z_i)=\{y_i,c_i\}\qquad(i\in I).
$$

They are pairwise disjoint, so $\gamma_t(G)\ge8$. Conversely, take $D=\{y_1,y_2,y_3,y_4,u_1,b_2,b_3,b_4\}$. Each $y_i$ dominates $u_i$ and $z_i$. The vertex $u_1$ dominates $x$ and $y_1$, and $b_i$ dominates $y_i$ for $i=2,3,4$. Since $D$ contains three vertices of $C$, every vertex of $C$ has a neighbor in $D$. Thus $\gamma_t(G)=8$.

**Even distances.** The successive distance layers from $x$, starting at distance zero, are

$$
\{x\},\qquad \{u_i:i\in I\},\qquad \{a\}\cup\{y_i:i\in I\},\qquad \{b_i,c_i,z_i:i\in I\}.
$$

Indeed, the neighbors of the $u_i$ other than $x$ form exactly the third set, and every remaining vertex is adjacent to $a$ or some $y_i$. Thus $e(x)=1+5=6$. Each $u_i,y_i,z_i$ has just one neighbor in $C$, so the other eight clique vertices are at distance two. From $a$, all $y_j,z_j$ are at distance two. From $b_i$, all $u_j,z_j$ are at distance two, and from $c_i$, all $u_j,y_j$ are at distance two, in each case via $C$. Hence $e(v)\ge9$ for $v\ne x$, proving $m(G)=6$.

**Frequency in the complement.** An independent set in $\overline G[N_{\overline G}(v)]$ is precisely a clique in $G$ disjoint from $\{v\}\cup N_G(v)$. Every vertex outside $C$ has degree at most four, so a clique meeting $V(G)\setminus C$ has at most five vertices. Thus $C$ is the unique maximum clique. The vertex $x$ is the only vertex whose closed neighborhood is disjoint from $C$. Consequently $\lambda_{\overline G}(x)=9$ and every other vertex has smaller local independence number in $\overline G$. Hence $f(\overline G)=1$.

**Conclusion.** The proposed bound fails, since

$$
\gamma_t(G)=8>7=6+1=m(G)+f(\overline G).
$$

If distance zero is excluded, the right-hand side decreases to $5+1=6$, so the same graph still refutes the conjecture. $\square$
