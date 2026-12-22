# A separate 18-vertex counterexample to Conjecture 302

**tearlostnethersea**

For [Written on the Wall II, Conjecture 302](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/), the proposed inequality for a simple connected graph $H$ of order greater than two is $\gamma_t(H)\le m(H)+f(\overline H)$. Here $\gamma_t$ is the minimum size of a vertex set meeting every open neighborhood, $m$ is the minimum number of vertices at even distance from a vertex (including distance zero), and $f$ counts the vertices attaining the maximum independence number of an induced open neighborhood.

**Construction.** Let $I=\{1,2,3\}$. Make $C=\{a,b_1,b_2,b_3,c_1,c_2,c_3\}$ a clique. Add distinct vertices $x,t$ and $u_i,y_i,z_i$ for $i\in I$. Add the edge $at$ and, for each $i\in I$, exactly the six edges

$$
xu_i,\quad u_i a,\quad u_i y_i,\quad y_i z_i,\quad y_i b_i,\quad z_i c_i.
$$

There are no further edges. Each vertex outside $C$ except $x$ has exactly one neighbor in $C$, and $x$ is adjacent to $u_1$. Thus $H$ is simple and connected, with $7+2+9=18$ vertices and $\binom72+1+3\cdot6=40$ edges.

**Total domination.** The following seven open neighborhoods are pairwise disjoint:

$$
N_H(t)=\{a\},\quad N_H(y_i)=\{u_i,z_i,b_i\},\quad N_H(z_i)=\{y_i,c_i\}\quad(i\in I).
$$

Any total dominating set must meet all seven. The set $D=\{a,u_1,b_2,b_3,y_1,y_2,y_3\}$ does suffice. The leaf $t$ is dominated by $a$, both $x$ and $y_1$ by $u_1$, and $y_2,y_3$ by $b_2,b_3$, respectively. Each $y_i$ dominates $u_i$ and $z_i$. Every clique vertex has a neighbor among $a,b_2,b_3$. Thus $\gamma_t(H)=7$.

**Even distances.** The neighbors of $x$ are the three $u_i$. Their neighbors other than $x$ form the second layer $\{a,y_1,y_2,y_3\}$. All remaining vertices are at distance three, including $t$ via $a$. Hence $x$ has five vertices at even distance. Each vertex outside $C$ other than $x$ has six clique vertices at distance two. For $a$, the six vertices $y_j,z_j$ are at distance two. For $b_i$ take the six vertices $u_j,z_j$, and for $c_i$ take $u_j,y_j$, always with $j\in I$. These paths go through the respective clique neighbors. Thus $m(H)=5$.

**Complement.** Independent sets in the open neighborhood of $v$ in $\overline H$ are cliques of $H$ avoiding $v$ and its neighbors. All vertices outside $C$ have degree at most three in $H$, so any clique containing one of them has at most four vertices. The unique maximum clique is $C$, of size seven. Only $x$ has its closed neighborhood disjoint from $C$. Thus the maximum local independence number in $\overline H$ is seven and $f(\overline H)=1$.

Consequently $\gamma_t(H)=7>6=5+1=m(H)+f(\overline H)$. No minimality claim is made. $\square$
