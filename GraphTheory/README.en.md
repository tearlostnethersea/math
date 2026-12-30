# Written on the Wall II · Domination in graphs

[简体中文](README.md) · **English** · [Repository home](../README.en.md)

The numbering follows [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/), maintained by Ermelinda DeLaVina. Conjectures 232, 242, 302 and 325 concern the total domination number $\gamma_t(G)$, the minimum size of a vertex set meeting every open neighborhood.

[UHD conjecture data](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) · [Definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json)

## [Conjecture 384b](WOWII-384b/WOWII-384b.md) · 2-domination and triangle counts

For a connected simple graph with $n>2$ vertices, let $t$ count the distinct numbers of triangles incident to a vertex. There is a set of at most $\lfloor n-t/2\rfloor$ vertices such that every vertex outside it has at least two neighbors in the set. [English proof](WOWII-384b/WOWII-384b.md) · [Chinese proof](384b.md) · [PDF](WOWII-384b/WOWII-384b.pdf) · [LaTeX](WOWII-384b/WOWII-384b.tex) · [Lean theorem](WOWII-384b/Exact384b.lean) · [Verification log](WOWII-384b/Exact384b-log.txt) · [Verification notes in Chinese](WOWII-384b/Review384b.md)

## Conjecture 302 · Two connected counterexamples

For a finite simple connected graph of order greater than two, the proposed inequality is $\gamma_t(G)\le m(G)+f(\overline G)$.

- For each vertex, count the vertices at even distance from it, including the vertex itself. The minimum of these counts is $m(G)$.
- The local independence number $\lambda_H(v)=\alpha(H[N_H(v)])$ is the independence number of the subgraph induced by the open neighborhood of $v$ in $H$. The frequency $f(H)$ counts the vertices at which $\lambda_H$ attains its maximum. The conjecture uses the complement $\overline G$ for this term.

| Graph | $\gamma_t$ | $m$ | $\lambda_{\max}(\overline G)$ | $f$ | Comparison | English proof |
|---|---:|---:|---:|---:|---|---|
| 22 vertices, 60 edges | 8 | 6 | 9 | 1 | $8>7$ | [PDF](WOWII-302/WOWII-302.pdf) · [Text](WOWII-302/WOWII-302.md) · [LaTeX](WOWII-302/WOWII-302.tex) |
| 18 vertices, 40 edges | 7 | 5 | 7 | 1 | $7>6$ | [PDF](WOWII-302/separate-18/WOWII-302-18.pdf) · [Text](WOWII-302/separate-18/Separate18.md) · [LaTeX](WOWII-302/separate-18/WOWII-302-18.tex) |

**Proof idea.** A total dominating set must meet every open neighborhood. The 22-vertex graph has eight pairwise disjoint open neighborhoods. The smaller graph uses three groups of vertices and adds a leaf at the clique vertex $a$. The leaf’s neighborhood consists of $a$ alone and is disjoint from the six neighborhoods supplied by the three groups. In each case an explicit total dominating set attains the resulting lower bound. Excluding distance zero decreases each proposed upper bound by one.

The [general argument in Chinese](302.md) gives a family with an unbounded additive gap. Counting distance zero, the replacement bound $\gamma_t(G)\le 2m(G)$ holds for every finite simple connected graph with at least two vertices. The family and the lower bound on the optimal constant are proved in prose. No minimality claim is made for the 18-vertex graph.

## Conjecture 242 · A lower bound for trees

Let $T$ be a finite tree on at least two vertices. Let $S$ be the set of degree-two vertices and let $c$ count the connected components of the subgraph $T[N[S]]$ induced by their closed neighborhood. Set $c=0$ if $S$ is empty. The [proof in Chinese](242.md) gives

$$
2\gamma_t(T)\ge \operatorname{diam}(T)+c\ge \operatorname{ecc}_{\mathrm{avg}}(T)+c.
$$

The second inequality follows because every eccentricity is at most the diameter. An earlier submission exists for Conjecture 242. No priority is claimed here. The infinite family of equality cases in the note has not been formalized.


## [Conjecture 232](WOWII-232/WOWII-232.md) · Radius and peripheral-set eccentricity

A structural proof of the lower bound \(2\gamma_t(G)\ge r+e\), with a stronger three-point inequality and an infinite equality family. [Chinese proof](232.md) · [Lean](WOWII-232/Wow232.lean) · [Log](WOWII-232/Wow232.verification.txt)

## [Conjecture 325](WOWII-325/WOWII-325.md) · Total domination

The conjecture's complement-edge condition forces every inclusion-minimal total dominating set to have two vertices when the complement has an edge. [Chinese proof](325.md) · [Lean](WOWII-325/Wow325.lean) · [Log](WOWII-325/Wow325.verification.txt)

Both proofs are unpublished, with no priority claim.

## Verification

The project uses Lean 4.36.0 and Mathlib v4.36.0. With elan installed, run the following commands from this directory. On a fresh checkout, you can run `lake exe cache get` in `Lean` before the build to download the Mathlib cache.

```sh
cd Lean
lake build Wall
lake env lean VerifyTypes.lean
lake env lean ../WOWII-302/Exact302.lean
lake env lean ../WOWII-302/separate-18/Separate18.lean
lake env python3 ../WOWII-384b/Lean/Recheck/verify.py
```

| Entry point | Formalized statements | Verification log |
|---|---|---|
| [Review017](WOWII-384b/Lean/Recheck/Expanded017.lean) | Conjecture 384b, including the floor bound and a dominating set witness | [Lean](WOWII-384b/Lean/Recheck/compile.log) · [Nanoda](WOWII-384b/Lean/Recheck/nanoda.log) |
| [Wall.Results](Lean/Wall/Results.lean) | Conjecture 242 and its diameter strengthening, the 22-vertex counterexample and the replacement bound | [Main project](Lean/verification.txt) |
| [Review302](WOWII-302/Exact302.lean) | Exact values for the 22-vertex graph, equivalence of the complement formulations and the negation of the universal conjecture | [22 vertices](WOWII-302/Exact302-log.txt) |
| [Separate18](WOWII-302/separate-18/Separate18.lean) | Exact values and the strict inequality for a separately defined 18-vertex graph | [18 vertices](WOWII-302/separate-18/Separate18-log.txt) |

For 384b the Python script compiles 118 Lean modules and sends five targets to Nanoda. It requires Python 3, `leanexport` and `nanoda_bin`. The commands above check the Lean declarations. The logs also record kernel replay and independent checks by Nanoda. The listed main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, with no dependency on `sorryAx`. The main [verification script](Lean/verify.sh) does not run the separate checks for 302 or 384b. See the [Lean project notes in Chinese](Lean/README.md) for details.

The [22-vertex edge list and historical calculations](check302.txt) and [earlier computations for Conjecture 242](check242.txt) are supplementary. The proofs are independent of these computations. The notes were written with AI assistance and have not undergone peer review.
