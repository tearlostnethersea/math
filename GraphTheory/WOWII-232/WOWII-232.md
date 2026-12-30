# A proof of Conjecture 232 of *Written on the Wall II*

**tearlostnethersea** · [Chinese proof](../232.md) · [Lean source](Wow232.lean) · [Verification log](Wow232.verification.txt)

Let \(G\) be a finite connected simple graph of order at least two, \(r\) its radius, and \(B\) the set of vertices of maximum eccentricity. Put \(e=\max_{x\in V(G)}d(x,B)\). The conjecture asserts \(2\gamma_t(G)\ge r+e\), where a total dominating set meets every open neighborhood, including those of its own members. The [UHD catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) marked the conjecture open when checked on 30 December 2026. No priority claim is made.

**Stronger theorem.** For every total dominating set \(D\) and any three vertices \(a,b,c\) (repetitions allowed), put \(\delta=\min(d(a,b),d(b,c),d(c,a))\). There is a vertex \(z\) such that \(d(z,w)+\delta\le 2|D|\) for every vertex \(w\).

**Proof.** The subgraph induced by \(D\) has no isolated vertex, so its number \(s\) of components is at most \(\lfloor |D|/2\rfloor\). Assign each vertex outside \(D\) a neighbor in \(D\), and assign each member of \(D\) to itself. The assigned vertices of adjacent vertices of \(G\) are at distance at most three. Hence the auxiliary graph joining components of \(G[D]\) at distance at most three is connected. Along a spanning tree of this auxiliary graph add at most two internal vertices for each edge. The resulting connected dominating set \(S\supseteq D\) has \(h=|S|\le |D|+2(s-1)\le2|D|-2\).

Take a spanning tree of \(G[S]\), and choose representatives \(a',b',c'\in S\) of the three vertices at distance at most one. The minimal subtree connecting them is a tripod, possibly with zero-length arms. Let \(z\) be its median and \(A,B,C\) its arm lengths. The sum of any two arms is at least \(\delta-2\), by the triangle inequality and the fact that tree distances dominate graph distances. There are \(h-1-A-B-C\) edges outside the tripod. The tree path from \(z\) to any \(u\in S\) uses at most one arm and these outside edges, so
\[
d_G(z,u)\le \max(A,B,C)+h-1-A-B-C\le h+1-\delta.
\]
Since \(S\) dominates \(G\), every vertex is within one edge of \(S\). Thus \(d_G(z,w)+\delta\le h+2\le 2|D|\), as desired.

Choose \(a,b\) to be diameter endpoints and \(c\) to maximize \(d(c,B)\). Both endpoints belong to \(B\), so their distances to \(c\) are at least \(e\), and their mutual distance is at least \(e\). Taking a minimum total dominating set gives \(r+e\le 2\gamma_t(G)\).

**Sharpness.** For each integer \(k\ge1\), join three paths of edge lengths \(4k+1,4k+1,2\) at one endpoint. The radius is \(4k+1\); the eccentricity of the peripheral set is \(4k+3\). Select the common endpoint and its neighbor on the short arm, and on each long arm select the vertices at distances \(4j-1,4j\) for \(1\le j\le k\). These \(4k+2\) vertices form a total dominating set attaining the inequality. The equality family is established in prose.

**Formal verification.** The source uses Lean 4.36.0 and Mathlib, with the radius and eccentricity expressed by witness conditions. The theorem `Wow232.wow232` and its stronger distance lemma were checked without `sorryAx`. No external submission or peer review is claimed.
