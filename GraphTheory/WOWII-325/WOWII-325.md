# A proof of Conjecture 325 of *Written on the Wall II*

**tearlostnethersea** · [Chinese proof](../325.md) · [Lean source](Wow325.lean) · [Verification log](Wow325.verification.txt)

Let \(G\) be a finite connected simple graph with at least two vertices. Write \(S\) for its degree-two vertices, \(H=G[N[S]]\) for the induced graph on their closed neighborhood, and \(c\) for the number of connected components of \(H\). A total dominating set meets every open neighborhood. Conjecture 325 states that if the minimum neighborhood size of an edge in the complement is at most \(1+c\), every inclusion-minimal total dominating set has minimum cardinality. The neighborhood of a complement edge \(xy\) is \(N_{\bar G}(x)\cup N_{\bar G}(y)\), including its endpoints. The [UHD catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) marked the conjecture open on 30 December 2026; no priority claim is made.

**Proof.** If the complement has no edges, \(G\) is complete and the claim is immediate. Otherwise fix a witnessing edge \(xy\) of the complement. Put
\[
A=N_G(x)\cap N_G(y),\qquad U=V(G)\setminus(A\cup\{x,y\}).
\]
The edge neighborhood in the complement is the disjoint union of \(\{x,y\}\) and \(U\). Thus \(|U|\le c-1\) and \(c\ge1\). Every component of \(H\) contains a degree-two vertex and both its neighbors, and so has at least three vertices.

Since \(|U|<c\), some component \(C\) of \(H\) avoids \(U\). Choose a degree-two vertex \(s\in C\). If \(s\in A\), both \(x,y\) are its neighbors and belong to \(C\). If \(s=x\) or \(s=y\), its two neighbors belong to \(A\cap C\) because \(xy\notin E(G)\). Hence \(C\) contains an endpoint and a common neighbor. Every common neighbor in \(H\) is adjacent to that endpoint, and every endpoint in \(H\) is adjacent to that common neighbor. All the other components lie entirely in \(U\), giving \(3(c-1)\le |U|\le c-1\). Consequently \(c=1\), \(U=\varnothing\), and a degree-two vertex exists. In particular the two nonadjacent vertices \(x,y\) are adjacent to every other vertex.

Let \(D\) be an inclusion-minimal total dominating set. If \(x\in D\), some \(a\in A\cap D\) dominates \(x\), and \(\{x,a\}\) already totally dominates \(G\); minimality forces equality. The case \(y\in D\) is identical. If \(D\subseteq A\), no vertex of \(A\) has degree two: its neighbors would be exactly \(x,y\), neither in \(D\). Thus at least one of \(x,y\) has degree two, implying \(|A|=2\). A total dominating set in a nonempty loopless graph has at least two vertices. In every case \(D\) has exactly two vertices. This proves the claim.

The hypothesis that a degree-two vertex exists is essential if one only assumes two nonadjacent vertices adjacent to all others. Join an independent pair to two disjoint edges: the four edge endpoints form a minimal total dominating set, while one endpoint of the independent pair and one edge endpoint give a smaller one.

**Formal verification.** The Lean theorem `Wow325.wow325` derives the minimum-cardinality property from a witnessing complement edge and the stated inequality, using connected components of the induced subgraph. It was checked in Lean 4.36.0 without `sorryAx`. The complete-graph boundary is proved in prose.
