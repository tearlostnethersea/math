# Mathematical proofs and counterexamples

[简体中文](README.md) · **English**

This repository covers five graph theory conjectures and four conditional arguments in transcendence theory and Diophantine approximation. The main graph theory results have Lean 4 proofs. The notes were written with AI assistance and have not undergone peer review.

## Written on the Wall II · Domination in graphs

### [Conjecture 384b](GraphTheory/WOWII-384b/WOWII-384b.md) · 2-domination and triangle counts

For a connected simple graph with $n>2$ vertices, let $t$ count the distinct numbers of triangles incident to a vertex. There is a set of at most $\lfloor n-t/2\rfloor$ vertices such that every vertex outside it has at least two neighbors in the set. [English proof](GraphTheory/WOWII-384b/WOWII-384b.md) · [Chinese proof](GraphTheory/384b.md) · [PDF](GraphTheory/WOWII-384b/WOWII-384b.pdf) · [LaTeX](GraphTheory/WOWII-384b/WOWII-384b.tex) · [Lean theorem](GraphTheory/WOWII-384b/Exact384b.lean) · [Verification log](GraphTheory/WOWII-384b/Exact384b-log.txt) · [Verification notes in Chinese](GraphTheory/WOWII-384b/Review384b.md)

### Total domination

A total dominating set is a set of vertices such that every vertex has a neighbor in the set, including each member of the set itself. The total domination number is the minimum size of such a set.

### [Conjecture 302](GraphTheory/302.md) · Two counterexamples

In both graphs the total domination number exceeds the proposed upper bound by one. Each English proof includes the definitions, the full construction and a direct proof of the stated values.

| Graph | Total domination number | Proposed bound | English proof | Lean 4 |
|---|---:|---:|---|---|
| 22 vertices, 60 edges | 8 | 6 + 1 = 7 | [PDF](GraphTheory/WOWII-302/WOWII-302.pdf) · [Read online](GraphTheory/WOWII-302/WOWII-302.md) | [Source](GraphTheory/WOWII-302/Exact302.lean) · [Log](GraphTheory/WOWII-302/Exact302-log.txt) |
| 18 vertices, 40 edges | 7 | 5 + 1 = 6 | [PDF](GraphTheory/WOWII-302/separate-18/WOWII-302-18.pdf) · [Read online](GraphTheory/WOWII-302/separate-18/Separate18.md) | [Source](GraphTheory/WOWII-302/separate-18/Separate18.lean) · [Log](GraphTheory/WOWII-302/separate-18/Separate18-log.txt) |

The proposed bound adds the minimum even-distance count $m$ to the number of vertices attaining maximum local independence in the complement. Counting distance zero, the replacement bound $\gamma_t(G)\le 2m$ holds for every finite simple connected graph with at least two vertices. No claim is made that 18 is the smallest possible order.

### [Conjecture 242](GraphTheory/242.md) · A lower bound for trees

For every finite tree with at least two vertices, the inequality remains valid when the diameter replaces the average eccentricity. The [Lean theorem](GraphTheory/Lean/Wall/Results.lean) establishes both versions. An earlier submission exists for this conjecture. No priority is claimed here.

[Graph theory results and verification guide](GraphTheory/README.en.md) · [Original UHD catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)


### [Conjecture 232](GraphTheory/WOWII-232/WOWII-232.md) · Radius and peripheral-set eccentricity

A structural proof of the lower bound \(2\gamma_t(G)\ge r+e\), with a stronger three-point inequality and an infinite equality family. [Chinese proof](GraphTheory/232.md) · [Lean](GraphTheory/WOWII-232/Wow232.lean) · [Log](GraphTheory/WOWII-232/Wow232.verification.txt)

### [Conjecture 325](GraphTheory/WOWII-325/WOWII-325.md) · Total domination

The conjecture's complement-edge condition forces every inclusion-minimal total dominating set to have two vertices when the complement has an edge. [Chinese proof](GraphTheory/325.md) · [Lean](GraphTheory/WOWII-325/Wow325.lean) · [Log](GraphTheory/WOWII-325/Wow325.verification.txt)

Both proofs are unpublished, with no priority claim.

## Transcendence and Diophantine approximation

The following notes are conditional on the external statements listed in the [assumptions and references](Transcendence/README.md). Notes 01–03 use the complex form of Schanuel’s conjecture. Note 05 uses a subspace theorem over a field of curve periods. The full notes are in Chinese.

| Note | Conditional result |
|---|---|
| [01 · Powers with an irrational exponent](Transcendence/01-无理指数与最优密度.md) | The exact rank of each initial segment and density bounds for linearly independent subsets. |
| [02 · A Fermat-type equation](Transcendence/02-费马型方程的两解上界.md) | For each fixed irrational real exponent, there are at most two primitive positive integer solutions up to interchanging the summands. |
| [03 · The Lambert W function](Transcendence/03-Lambert常数.md) | Joint algebraic independence of a family of Lambert W values and related exponentials. |
| [05 · A sine series with several frequencies](Transcendence/05-多频正弦级数.md) | A convergence threshold determined by the rational ranks and weights of the frequencies. |

[Checks.lean](Transcendence/Checks.lean) verifies selected polynomial identities in Note 02. None of the four arguments has been fully formalized. With elan installed, run the following command from the repository root.

```sh
lean +leanprover/lean4:v4.36.0 Transcendence/Checks.lean
```


## Open-problem research notes (not solutions)

- [Landau's fourth problem](NumberTheory/Landau-Fourth/README.md): sieve limits, collision and frequency-band criteria; the prime-value infinitude question remains open.
- [Erdős problem 734](Combinatorics/Erdos-734/README.md): verified profile certificate only; the original problem is not solved.
