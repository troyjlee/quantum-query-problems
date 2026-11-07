# Graph collision: correspondence with the paper

This document maps the `GraphCollision` library target to Cornelissen, Gilani, Kintali, Le Gall,
Patro and Zhou, *Breaking the quantum barriers for Graph Collision* [CGKLPZ26]
(arXiv:2611.05356v1). The formalization is in progress. This first part covers:

- Section 2: the problem, Definition 2.1, Lemma 2.2, and the combinatorial part of Lemma 2.3;
- the start of Section 6: the point–line incidence graph `G_q` and the parameter conditions (6.1).

The rectangular adversary bound, Lemma 2.10, is general and belongs in the library. It is on the
library branch `rect-adversary` and is not yet used here. The adversary matrix of Section 6,
Theorem 6.1, Theorem 1.2 and the upper bound (Theorem 1.1) are later milestones; there are no
endpoints yet.

Each row is classed as one of:

- **As in the paper:** same statement, same argument.
- **Explicit constant:** the paper's `O(·)` or "sufficiently large" is a number.
- **Change of statement:** the statement differs from the paper's; the difference is explained.
- **Change of proof:** the statement follows the paper, the argument does not.

Unqualified Lean names are in `QuantumQueryProblems.GraphCollision` (Section 2, modules
[`Basic`](../../QuantumQueryProblems/GraphCollision/Basic.lean) and
[`Reductions`](../../QuantumQueryProblems/GraphCollision/Reductions.lean)) or
`QuantumQueryProblems.GraphCollision.Lower` (Section 6, modules
[`Lower/Incidence`](../../QuantumQueryProblems/GraphCollision/Lower/Incidence.lean) and
[`Lower/Parameters`](../../QuantumQueryProblems/GraphCollision/Lower/Parameters.lean)).

Contents: [the model](#the-model), [the correspondence](#the-correspondence),
[changes of statement](#changes-of-statement), [constants](#constants), [checks](#checks).

## The model

- The graph `G : SimpleGraph V` on a finite vertex type `V` is known, with decidable adjacency.
  The input `x : V → Bool` marks the vertices; only the marks are queried.
- `HasCollision G x`: some edge has both endpoints marked (a **positive** input).
  `graphCollision G x = decide (HasCollision G x)` is the function whose query complexity the
  paper bounds. On `V = Fin n` it is a total function on `Fin n → Bool`, as the library's
  `boundedErrorQQuery` expects.
- `marked x` is the marked set `M`; `commonNeighbors G u v = N(u) ∩ N(v)`, so
  `commonNeighbors G u u = N(u)`.

## The correspondence

| [CGKLPZ26] | Lean | Class |
| --- | --- | --- |
| §2, the problem | `HasCollision`, `graphCollision`, `graphCollision_eq_true_iff` | As in the paper |
| §2, negative inputs: the marked set is independent | `not_hasCollision_iff` (`G.IsIndepSet (marked x)`) | As in the paper |
| §2, edge deletion keeps labels and marks | `HasCollision.mono`, `hasCollision_sup` | As in the paper |
| Definition 2.1, marked volume `vol(G, S, x)` | `markedVol G S x` (a natural number) | As in the paper |
| Lemma 2.2, `vol(G, S, x) = ∑_u \|N(u) ∩ S ∩ M\|` | `markedVol_eq_sum_card` | As in the paper |
| Lemma 2.2, additivity over an edge partition | `markedVol_eq_sum_of_partition` | Change of statement (the partition is a family of graphs; see below) |
| Lemma 2.3, the bipartite double cover | `doubleCover`, `hasCollision_doubleCover_iff`, `degree_doubleCover`, `doubleCover_adj_snd_ne`, `card_doubleCover_vertices` | Change of statement (combinatorial part only; see below) |
| §6, the Levi graph `G_q` of points and nonvertical lines | `Incident`, `IncVertex`, `incGraph`, `incGraph_adj_inl_inr`, `incGraph_not_adj_inl`, `incGraph_not_adj_inr` | Change of statement (any finite field; see below) |
| §6, `2q²` vertices, degree `q`, `q³` edges | `card_incVertex`, `degree_incGraph`, `card_edgeFinset_incGraph` | As in the paper |
| §6, two points determine at most one line | `card_commonNeighbors_inl_le_one`; vertical pairs: `commonNeighbors_inl_eq_empty` | As in the paper |
| §6, two lines meet in at most one point | `card_commonNeighbors_inr_le_one` | As in the paper |
| §6.1, `r = ln q/(8q)`, `p = r(1 − r)^{−(q−1)}`, `k = ⌈1/(q p²)⌉` | `gcR`, `gcP`, `gcK`; `gcP_mul_pow` (`p (1 − r)^{q−1} = r`) | As in the paper |
| (6.1), "for sufficiently large `q`" | `ParamCond q`, `paramCond_of_le` (every `q ≥ 2^20`) | Explicit constant |
| §6.1, `1 ≤ k q p² ≤ 2` | `ParamCond.one_le_gcK_mul`, `ParamCond.gcK_mul_le_two`; `ParamCond.p_pos`, `ParamCond.one_le_gcK` | As in the paper |

## Changes of statement

- **Lemma 2.2's partition.** The paper partitions `E(G)` into the edge sets of `G₁, …, G_t`. Here
  the parts are graphs `Hs i` on the same vertex type, pairwise `Disjoint` (no common edge), with
  `⨆ i, Hs i = G`. This is the same condition, and it keeps the vertex labels, as the paper
  requires.
- **Lemma 2.3, combinatorial part only.** The double cover of `G` is `V × Bool`, with
  `(u, b) ~ (v, c)` iff `b ≠ c` and `u ~ v`, and the copied marks are `x ∘ Prod.fst`. A marked
  edge exists in the cover exactly when it exists in `G`. The cover is bipartite, preserves
  degrees and has `2n` vertices. The paper's query-cost claim ("one original query per query to
  the copied input") is not proved here. It needs a value-oracle simulation of index relabelling;
  the library has only the XOR version (`xorQQueryOn_le_of_padRead`). The paper uses Lemma 2.3
  only in the improved algorithm, so the claim belongs to the upper-bound track.
- **The field.** The paper takes `F_q` for a prime power `q`. Here `F` is any finite field and
  `q = Fintype.card F`; Theorem 1.2 will use `GaloisField 2 k`.
- **The logarithm.** The paper's preliminaries take logarithms to base two, but its
  `r = ln q/(8q)` is the natural logarithm, which Section 6 uses. Here `ln` is `Real.log`.

## Constants

**The threshold `2^20` in (6.1)** is explicit, and `paramCond_of_le` proves it for every natural
`q ≥ 2^20` (not only prime powers). The proof:

- **Range of `r`:** `ln q ≥ 20 ln 2`, and `ln q < q`, so `0 < r ≤ 1/8`.
- **`4r ≤ p`:** equivalently `(1 − r)^{q−1} ≤ 1/4`. This holds since
  `(1 − r)^{q−1} ≤ e^{−r(q−1)}` and `r(q − 1) ≥ ln q/9 ≥ ln 4`.
- **`p < 1/4` and `q p² ≤ 1`:** `1 − r ≥ e^{−2r}` gives `(1 − r)^{q−1} ≥ e^{−ln q/4} = q^{−1/4}`,
  so `p ≤ r q^{1/4}`; then `q^{1/4} = e^{ln q/4} ≥ ln q/4 + 1` bounds `ln q` by a power of `q`.
- **`1 ≤ q p`:** `p ≥ r` gives `q p ≥ ln q/8 > 1`.

The binding condition is `4r ≤ p`. The sufficient condition `((q − 1)/q) ln q ≥ 8 ln 4` fails at
`q = 2^16` and holds from `2^17`. The later milestones may need a larger threshold for their own
estimates; Theorem 6.1's threshold will be the maximum.

## Checks

- [`Test/GraphCollisionAxioms.lean`](../../QuantumQueryProblems/Test/GraphCollisionAxioms.lean):
  every declaration of the four modules depends only on `propext`, `Classical.choice` and
  `Quot.sound`, with pins on the results above.
- [`Test/GraphCollisionExamples.lean`](../../QuantumQueryProblems/Test/GraphCollisionExamples.lean):
  the definitions on tiny graphs:
  - no edge; one edge; a path; a triangle; isolated vertices;
  - the double cover of an edge;
  - `commonNeighbors G u u` has `deg u` elements;
  - `G_2` over the two-element field;
  - (6.1) at `q = 2^20`.

Both are compiled by the default build and run directly with `lake env lean --trust=0`.
