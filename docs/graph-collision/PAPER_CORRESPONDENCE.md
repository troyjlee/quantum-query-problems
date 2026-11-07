# Graph collision: correspondence with the paper

This document maps the `GraphCollision` library target to Cornelissen, Gilani, Kintali, Le Gall,
Patro and Zhou, *Breaking the quantum barriers for Graph Collision* [CGKLPZ26]
(arXiv:2611.05356v1). The formalization is in progress. It covers so far:

- Section 2: the problem, Definition 2.1, Lemma 2.2, and the combinatorial part of Lemma 2.3;
- the start of Section 6: the point–line incidence graph `G_q` and the parameter conditions (6.1);
- Section 6.1: the input distributions, the bases of Lemma 6.2, the planting map and Lemma 6.3,
  the adversary matrix `Γ` and its numerator, Lemma 6.4.

The rectangular adversary bound, Lemma 2.10, is general and belongs in the library, where it is
merged (`QuantumQueryComplexity.Quantum.LowerBound.Rect`). This repository does not use it yet.
The denominator (Section 6.2), Theorem 6.1, Theorem 1.2 and the upper bound (Theorem 1.1) are later
milestones; there are no endpoints yet.

Each row is classed as one of:

- **As in the paper:** same statement, same argument.
- **Explicit constant:** the paper's `O(·)` or "sufficiently large" is a number.
- **Change of statement:** the statement differs from the paper's; the difference is explained.
- **Change of proof:** the statement follows the paper, the argument does not.

Unqualified Lean names are in `QuantumQueryProblems.GraphCollision` (Section 2, modules
[`Basic`](../../QuantumQueryProblems/GraphCollision/Basic.lean) and
[`Reductions`](../../QuantumQueryProblems/GraphCollision/Reductions.lean)) or
`QuantumQueryProblems.GraphCollision.Lower` (Section 6, modules
[`Lower/Incidence`](../../QuantumQueryProblems/GraphCollision/Lower/Incidence.lean),
[`Lower/Parameters`](../../QuantumQueryProblems/GraphCollision/Lower/Parameters.lean),
[`Lower/Distributions`](../../QuantumQueryProblems/GraphCollision/Lower/Distributions.lean),
[`Lower/Basis`](../../QuantumQueryProblems/GraphCollision/Lower/Basis.lean),
[`Lower/Planting`](../../QuantumQueryProblems/GraphCollision/Lower/Planting.lean) and
[`Lower/Adversary`](../../QuantumQueryProblems/GraphCollision/Lower/Adversary.lean)).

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
- On `G_q`, an input is `x : IncVertex F → Bool`: `x (Sum.inl u)` is the bit of the point `u`,
  `x (Sum.inr h)` that of the line `h`. Distributions are explicit mass functions on all inputs
  (`negMass`, `posMass`), not sampling procedures.
- Matrices are real and indexed by finite types: columns of `Γ` by the negative inputs
  (`NegSupp F`), rows by `Σ e : IncEdge F, PosSupp e`, the disjoint union over incident pairs of
  the inputs whose only marked edge is `e`. The bases are indexed by `NegIdx F` and `PosIdx e`.
  Norms are `L²` operator norms.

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
| §6, `\|N(u)\| = q`, `q` points on a line, `q³` incident pairs | `card_linesThrough`, `card_pointsOn`, `card_incEdge` | As in the paper |
| §6.1, the negative distribution `µ⁻` | `negMass`, `sum_negMass`, `negMass_nonneg`, `negMass_pos_iff` (support = negative inputs) | Change of statement (general `r`, `p`; see below) |
| §6.1, the positive distributions `µ_{aℓ}` | `posMass`, `sum_posMass`, `posMass_nonneg`, `posMass_pos_iff` (support = `IsUniqueEdge e`), `IsUniqueEdge.hasCollision`, `IsUniqueEdge.eq` (disjoint supports) | Change of statement (general `r`, `p`) |
| §6.1, planting `aℓ` | `plant`, `isUniqueEdge_plant` | As in the paper |
| §6.1, `ξ_u`, `η_h` and the bases `φ⁻_{S,T}`, `φ^{aℓ}_{S,T}` | `xi`, `eta`, `NegIdx`, `phiNeg`, `PosIdx`, `phiPos` | As in the paper |
| Lemma 6.2, orthonormality | `phiNeg_orthonormal`, `phiPos_orthonormal` | As in the paper |
| Lemma 6.2, completeness | `card_negIdx`, `card_posIdx` | Change of statement (as equal cardinalities; see below) |
| §6.1, the changes of basis `U⁻`, `U⁺` | `Uneg`, `UposBlock`, `Upos` (block diagonal); `Uneg_transpose_mul`, `Uneg_mul_transpose`, `Upos_transpose_mul`, `Upos_mul_transpose`; `sum_negMass_mul_sq` (weighted norm = Euclidean norm of coordinates) | As in the paper |
| §6.1, `z_F` and (6.2) | `zF`, `sum_zF_sq`, `sum_zF_mul_eta` | As in the paper |
| (6.3), `\|N(a) ∖ N(S)\| ≥ q − \|S\|` | `card_sdiff_lineNbhd` | As in the paper |
| §6.1, the planting map `B^{aℓ}` | `plantB` | As in the paper |
| Lemma 6.3, `(B^{aℓ})*` acts by planting | `plantB_transpose_apply` | Change of statement (on coordinates, under the balance identity; see below) |
| Lemma 6.3, the query projections | `negProj`, `posProjBlock`, `posProj`, `Preserved`; `posProjBlock_mul_plantB`, `plantB_mul_negProj_line` | As in the paper |
| §6.1, the corrections `C`, `D` and (6.4), `Γ̃ = (B + C) D`, `Γ = U⁺ Γ̃ (U⁻)ᵀ` | `corrC`, `weightD`, `stackRows`, `tildeGamma`, `adversaryGamma` | Change of statement (rows as a disjoint union; see below) |
| §6.1, rows positive, columns negative | `posRead`, `negRead`, `graphCollision_posRead`, `graphCollision_negRead`, `posRead_injective` | As in the paper |
| §6.1, `C e∅ = 0`, `D e∅ = e∅`, `‖D‖ ≤ 1`, `‖Γ‖ = ‖Γ̃‖` | `corrC_mulVec_single_empty`, `weightD_mulVec_single_empty`, `tildeGamma_mulVec_single_empty`, `norm_weightD_le_one`, `norm_adversaryGamma` | As in the paper |
| Lemma 6.4, `‖Γ‖ = Ω(q √(log q))` | `sqrt_le_norm_tildeGamma`, `sqrt_le_norm_adversaryGamma` (`√(q³ r r̄) ≤ ‖Γ̃‖ = ‖Γ‖`) | Change of statement (before the parameters; see below) |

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
- **General parameters in Section 6.1.** The distributions, bases, `B`, `C`, `D` and `Γ` take any
  real `r`, `p` and natural `k`. Lemma 6.2 and the orthogonality of `U±` assume `r, p ∈ (0, 1)`.
  Lemma 6.3 and Lemma 6.4 also assume the balance identity `p (1 − r)^{q−1} = r`, which is all
  they use of the paper's choice of `p`; the weight lemmas assume `k ≥ 1`. The paper's values
  satisfy every hypothesis (`ParamCond`, `gcP_mul_pow`), and Theorem 6.1 will instantiate them.
- **Lemma 6.2, completeness.** The paper says the bases span the functions on the supports. Here
  completeness is the equality of the number of basis indices with the size of the support (both
  are counts of independent sets); with orthonormality it gives `U±ᵀ U± = U± U±ᵀ = 1`.
- **Lemma 6.3 on coordinates.** For every coefficient vector `c` of a function
  `g = ∑_j c_j φ^{aℓ}_j` on positive inputs, the function with negative-basis coordinates
  `(B^{aℓ})ᵀ c` is `x ↦ (r r̄)^{−1/2} g(plant_{aℓ}(x))` on every negative input with `x_a = 1`, and
  `0` when `x_a = 0`. This is the paper's identity of maps, stated through the bases.
- **The rows of `Γ`.** They are indexed by the disjoint union over incident pairs `e` of the
  supports of `µ_e`, so `U⁺` is literally block diagonal and the positive space is an orthogonal
  direct sum over planted edges, as in the paper. The supports are pairwise disjoint
  (`IsUniqueEdge.eq`) and `posRead_injective` shows the rows are distinct inputs, so they are the
  paper's positive inputs.
- **Lemma 6.4 before the parameters.** The bound is `√(q³ r (1 − r)) ≤ ‖Γ̃‖ = ‖Γ‖`, for any
  parameters satisfying the balance identity. With `r = ln q/(8q)` it is the paper's
  `Ω(q √(log q))`; that step comes with Theorem 6.1. The bound on `‖Γ̃‖` reads one column and
  needs only `r < 1`, `0 < p` and the balance identity; the equality `‖Γ̃‖ = ‖Γ‖` uses the
  orthogonality of the bases and so all of `0 < r, p < 1`.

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
  every declaration of the eight modules depends only on `propext`, `Classical.choice` and
  `Quot.sound`, with pins on the results above.
- [`Test/GraphCollisionExamples.lean`](../../QuantumQueryProblems/Test/GraphCollisionExamples.lean):
  the definitions on tiny graphs:
  - no edge; one edge; a path; a triangle; isolated vertices;
  - the double cover of an edge;
  - `commonNeighbors G u u` has `deg u` elements;
  - `G_2` over the two-element field;
  - over the two-element field: neighbourhoods, the `8` incident pairs, a unique marked edge,
    planting, and the completeness counts of Lemma 6.2 (`47` negative inputs and basis indices;
    `8` inputs with unique marked edge `aℓ` and basis indices);
  - (6.1) at `q = 2^20`.

Both are compiled by the default build and run directly with `lake env lean --trust=0`.
