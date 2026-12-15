# Graph collision: correspondence with the paper

For the separate five-eighths upper bound, see the [proof guide](FIVE_EIGHTHS.md).

This document maps the `GraphCollision` library target to Cornelissen, Gilani, Kintali, Le Gall,
Patro and Zhou, *Breaking the quantum barriers for Graph Collision* [CGKLPZ26]
(arXiv:2611.05356v1). Both bounds are complete: the lower bound (Theorems 6.1 and 1.2) and the
upper bound (Theorem 1.1), assembled from the three collision tests of Section 2 (Lemmas 2.7–2.9),
the marked-neighbourhood sampling and degree reduction of Section 4.1 (Lemmas 4.1–4.2), the
least-squares lemmas of Section 3 (Lemmas 3.2–3.3), the partition of Appendix C (Lemmas C.1–C.2),
and Section 4.2 (Lemmas 4.3–4.8, the low-degree algorithm). The formalization covers:

- Section 2: the problem, Definition 2.1, Lemma 2.2, and Lemma 2.3 (the double cover here, its
  query cost through the library's `Realizes.reindex`);
- the start of Section 6: the point–line incidence graph `G_q` and the parameter conditions (6.1);
- Section 6.1: the input distributions, the bases of Lemma 6.2, the planting map and Lemma 6.3,
  the adversary matrix `Γ` and its numerator, Lemma 6.4;
- Section 6.2: Lemma 6.5 (the local query projections), Lemma 6.6 with an explicit constant, the
  weight identity, and (6.5)–(6.6), which reduce the denominator to the term `‖E_v D‖`; Lemma 6.8
  (the cancellation identities (6.8)–(6.9)); Lemma 6.9 case by case, with the explicit constant
  `25`; the column weight and the uniform bound `‖E_v D‖ ≤ 10`; and the resulting bound on the
  denominator for the parameters (6.1);
- the proof of Theorem 6.1: explicit estimates for the parameters, the adversary ratio, Lemma 2.10
  applied to graph collision on `G_q`, and **Theorem 6.1** (`q √(ln q)/5000` queries for every
  finite field with `q ≥ 2^20` elements);
- its last paragraph: isolated-vertex padding, the power-of-two fields, and **Theorem 1.2**
  (`√(n ln n)/30000` queries on a graph on `Fin n`, for every `n ≥ 2^41`);
- for the upper bound, Section 2 and Appendix B: the collision tests with explicit query budgets,
  **Lemma 2.7** (a cover of small marked volume), **Lemma 2.8** (the bipartite test, through the
  list walk and the library's approximate quantum-walk search, Lemma 2.6) and **Lemma 2.9** (few
  marked vertices in a cover);
- for the upper bound, Section 4.1: **Lemma 4.1** (marked-neighbourhood sampling, Algorithm 5)
  and **Lemma 4.2** (degree reduction, Algorithm 6), with query budgets that hold on every
  execution;
- for the upper bound, the query-free parts of Section 3 (Parts 1–2), Section 4.2 (Part 1) and
  Appendix C: **Lemma C.2** (the exact partition into pieces of comparable degrees, Algorithm 13),
  **Lemma C.1** (marked counts in a piece), **Lemma 3.3** (comparison with the marked set),
  **Lemma 3.2** (thresholding) and **Lemma 4.3** (separate thresholds), with explicit constants;
- for the upper bound, Section 4.2 Parts 3–4: **Lemma 4.5** (extraction of dense regions,
  Algorithm 7, with the coefficient bounds (4.2)) and **Lemma 4.6** (simultaneous estimates of the
  common-neighbour sums, Algorithm 8), with query budgets that hold on every execution, and the
  sharp form of its budget (4.3);
- for the upper bound, Section 4.2 Part 2 (pp. 24–25): **Lemma 4.4** (marked-neighbourhood
  sampling on both sides); and the total volume reduction subroutine (pp. 28–29): **Lemma 4.7**
  (piece reduction, Algorithm 9), with a budget that holds on every execution and no timeout;
- for the upper bound, the end of Section 4.2 (pp. 29–31): **Lemma 4.8** (iterated volume
  reduction, Algorithm 10), the low-degree algorithm with `lowDegBudget`
  (`⌈10³² min(√(nd), T) (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉`) on every execution;
- Section 4.3 (p. 31): **Theorem 1.1** (`⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉` value
  queries for error `ε`, for every known graph on a finite vertex type with `n` vertices), with the
  query-complexity corollaries in both oracle models and error `n^{-a}` for high probability.

The rectangular adversary bound, Lemma 2.10, and weighted counting, Lemma 6.7, are general and
belong in the library, where both are merged
(`QuantumQueryComplexity.Quantum.LowerBound.Rect` and
`QuantumQueryComplexity.Quantum.LowerBound.WeightedCounting`) and pinned here. So far this
repository uses Lemma 2.10 (`queryMask_eq_rectDOn`, `le_of_computes_rect`) and weighted counting
(`sum_sq_stackRows_mulVec_le`). The endpoints are restated in full in
[`Test/GraphCollisionEndpoints.lean`](../../QuantumQueryProblems/Test/GraphCollisionEndpoints.lean).

Each row is classed as one of:

- **As in the paper:** same statement, same argument.
- **Explicit constant:** the paper's `O(·)` or "sufficiently large" is a number.
- **Change of statement:** the statement differs from the paper's; the difference is explained.
- **Change of proof:** the statement follows the paper, the argument does not.

Unqualified Lean names are in `QuantumQueryProblems.GraphCollision` (Section 2, modules
[`Basic`](../../QuantumQueryProblems/GraphCollision/Basic.lean),
[`Reductions`](../../QuantumQueryProblems/GraphCollision/Reductions.lean) and
[`Padding`](../../QuantumQueryProblems/GraphCollision/Padding.lean)) or
`QuantumQueryProblems.GraphCollision.Lower` (Section 6, modules
[`Lower/Incidence`](../../QuantumQueryProblems/GraphCollision/Lower/Incidence.lean),
[`Lower/Parameters`](../../QuantumQueryProblems/GraphCollision/Lower/Parameters.lean),
[`Lower/Distributions`](../../QuantumQueryProblems/GraphCollision/Lower/Distributions.lean),
[`Lower/Basis`](../../QuantumQueryProblems/GraphCollision/Lower/Basis.lean),
[`Lower/Planting`](../../QuantumQueryProblems/GraphCollision/Lower/Planting.lean),
[`Lower/Adversary`](../../QuantumQueryProblems/GraphCollision/Lower/Adversary.lean),
[`Lower/QueryProjections`](../../QuantumQueryProblems/GraphCollision/Lower/QueryProjections.lean),
[`Lower/IndexCount`](../../QuantumQueryProblems/GraphCollision/Lower/IndexCount.lean),
[`Lower/Cancellation`](../../QuantumQueryProblems/GraphCollision/Lower/Cancellation.lean),
[`Lower/QueryCases`](../../QuantumQueryProblems/GraphCollision/Lower/QueryCases.lean),
[`Lower/QueryCount`](../../QuantumQueryProblems/GraphCollision/Lower/QueryCount.lean),
[`Lower/QueryBound`](../../QuantumQueryProblems/GraphCollision/Lower/QueryBound.lean),
[`Lower/Estimates`](../../QuantumQueryProblems/GraphCollision/Lower/Estimates.lean),
[`Lower/Main`](../../QuantumQueryProblems/GraphCollision/Lower/Main.lean) and
[`Lower/Padded`](../../QuantumQueryProblems/GraphCollision/Lower/Padded.lean)) or
`QuantumQueryProblems.GraphCollision.Upper` (the upper bound, modules
[`Upper/ListWalk`](../../QuantumQueryProblems/GraphCollision/Upper/ListWalk.lean),
[`Upper/BipartiteTest`](../../QuantumQueryProblems/GraphCollision/Upper/BipartiteTest.lean),
[`Upper/CoverTest`](../../QuantumQueryProblems/GraphCollision/Upper/CoverTest.lean),
[`Upper/FewMarked`](../../QuantumQueryProblems/GraphCollision/Upper/FewMarked.lean),
[`Upper/MarkedSampling`](../../QuantumQueryProblems/GraphCollision/Upper/MarkedSampling.lean),
[`Upper/DegreeReduction`](../../QuantumQueryProblems/GraphCollision/Upper/DegreeReduction.lean),
[`Upper/Partition`](../../QuantumQueryProblems/GraphCollision/Upper/Partition.lean),
[`Upper/LeastSquares`](../../QuantumQueryProblems/GraphCollision/Upper/LeastSquares.lean),
[`Upper/Extraction`](../../QuantumQueryProblems/GraphCollision/Upper/Extraction.lean),
[`Upper/Estimation`](../../QuantumQueryProblems/GraphCollision/Upper/Estimation.lean) and
[`Upper/PieceReduction`](../../QuantumQueryProblems/GraphCollision/Upper/PieceReduction.lean),
[`Upper/VolumeReduction`](../../QuantumQueryProblems/GraphCollision/Upper/VolumeReduction.lean) and
[`Upper/Main`](../../QuantumQueryProblems/GraphCollision/Upper/Main.lean)).

Contents: [the model](#the-model), [the correspondence](#the-correspondence),
[changes of statement](#changes-of-statement), [changes of proof](#changes-of-proof),
[constants](#constants), [checks](#checks).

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
- Queries: `Q₂` is the library's bounded-error query complexity with its native value oracle,
  `boundedErrorQQuery` (error `1/3`); an algorithm `A` on a finite workspace `W` computes
  `graphCollision G` in `t` queries when `ComputesWithErrorOn A t id (graphCollision G) (1/3)`.
  The Boolean XOR oracle (`XorComputesWithErrorOn`, `xorQQueryOn`) is reached through the library's
  simulation, two value queries per XOR query, so its constants are half as large. The endpoints
  hold for every finite workspace, every algorithm and every query count; the graph is fixed first.

## The correspondence

| [CGKLPZ26] | Lean | Class |
| --- | --- | --- |
| §2, the problem | `HasCollision`, `graphCollision`, `graphCollision_eq_true_iff` | As in the paper |
| §2, negative inputs: the marked set is independent | `not_hasCollision_iff` (`G.IsIndepSet (marked x)`) | As in the paper |
| §2, edge deletion keeps labels and marks | `HasCollision.mono`, `hasCollision_sup` | As in the paper |
| Definition 2.1, marked volume `vol(G, S, x)` | `markedVol G S x` (a natural number) | As in the paper |
| Lemma 2.2, `vol(G, S, x) = ∑_u \|N(u) ∩ S ∩ M\|` | `markedVol_eq_sum_card` | As in the paper |
| Lemma 2.2, additivity over an edge partition | `markedVol_eq_sum_of_partition` | Change of statement (the partition is a family of graphs; see below) |
| Lemma 2.3, the bipartite double cover | `doubleCover`, `hasCollision_doubleCover_iff`, `degree_doubleCover`, `doubleCover_adj_snd_ne`, `card_doubleCover_vertices` | Change of statement (split in two; see below) |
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
| Lemma 6.5, line queries: `I − z zᵀ` on two coordinates, `z = (√r̄, −√r)` | `lineCoef`, `negProj_line_apply`, `posProjBlock_line_apply` | Change of statement (entry formulas; see below) |
| Lemma 6.5 and (6.7), point queries: `m mᵀ` on each block, `m = √p z_F ⊕ √p̄` | `pointCoef`, `negProj_point_apply`, `posProjBlock_point_apply` | Change of statement (entry formulas; see below) |
| Lemma 6.5, the fixed bits of `µ_{aℓ}` | `posProjBlock_planted_point`, `posProjBlock_planted_line` (identity), `posProjBlock_point_on_line`, `posProjBlock_line_through` (zero) | As in the paper |
| §6.2, the number of indices `N = diag(\|S\| + \|T\|)` | `indexCount` | As in the paper |
| Lemma 6.6, `‖Π⁻_v N − N Π⁻_v‖ = O(√p (1 + q r))` | `norm_negProj_commutator_le` (`≤ 2 √p (1 + q r)` when `r ≤ p`); `sum_zF_sq_mul_card_sub_one_sq` (the binomial second moment), `le_of_balance` (`r ≤ p`) | Explicit constant |
| §6.2, the weight identity `Π D − D Π = −(1/k) D (Π N − N Π) D` | `commutator_weightD` (for every matrix `P`) | As in the paper |
| (6.5), `‖Γ ∘ Δ_v‖ = ‖Π⁺_v Γ̃ − Γ̃ Π⁻_v‖` | `queryMask` (the library's `rectDOn posRead negRead v` by `rfl`, `queryMask_eq_rectDOn`), `norm_hadamard_queryMask` | As in the paper |
| §6.2, the two contributions, `E_v = Π⁺_v (B + C) − (B + C) Π⁻_v` | `queryErr`, `posProj_mul_tildeGamma_sub` | As in the paper |
| (6.6), `‖Γ ∘ Δ_v‖/‖Γ‖ ≤ ‖E_v D‖/‖Γ‖ + O(√p (1 + q r)/k)` | `norm_hadamard_queryMask_le`, `norm_hadamard_queryMask_le_count` | Change of statement (multiplied by `‖Γ‖`; see below) |
| Lemma 6.7, weighted counting | the library's `weighted_counting`; for the stacked blocks of the planted pairs `sum_sq_stackRows_mulVec_le`, and for local blocks of fixed point set `sum_sq_stackRows_mulVec_le_keyed` (`pointRows`) | As in the paper |
| §6.1, the two terms of `B` | `plantSub`, `plantPt`, `plantB_eq_add` | As in the paper |
| Lemma 6.5, the vectors `z` and `m` as maps from block bases | `lineLift` (`I − Π⁻_h = Z_h Z_hᵀ + diag(1[h ∈ N(S)])`, `one_sub_negProj_line`), `pointLift` (`Π⁻_u = M_u M_uᵀ`, `negProj_point_eq`); `norm_lineLift_le`, `norm_pointLift_le` | Change of statement (matrix products; see below) |
| (6.8), `g z = √p (z_H − r̄^{\|H\|/2} e_∅) + ϵ_∅ e_∅` | `contractNonempty`, `contractEmpty`, `emptyCoef`, `plantedRest`, `plantSub_add_corrC_mul_lineLift`; `norm_contractNonempty_le` (`≤ √p`) | Change of statement (matrix products; see below) |
| Lemma 6.8, the query to `ℓ`, `g (I − Π⁻_ℓ) = (g z) z*` | `plantSub_add_corrC_mul_one_sub_negProj_line` | Change of statement (matrix products; see below) |
| (6.9), `g Π⁻_u = √p (g z) ⊗ \|z_{F_u}⟩ m*` | `rowShift`, `plantSub_add_corrC_mul_negProj_point`; `norm_rowShift_le` | Change of statement (matrix products; see below) |
| §6.1 and the proof of Lemma 6.9, the cancellation; `ϵ_∅ ≤ √p r c ≤ √p r s` | `emptyCoef_eq_zero` (`c = 0`), `emptyCoef_nonneg`, `emptyCoef_le`, `card_linesThrough_inter_lineNbhd_le` (`c ≤ \|S\|`) | As in the paper |
| Proof of Lemma 6.9, the cases by queried vertex, with the zero contributions | `errBlock`, `queryErr_eq_stackRows`; `errBlock_planted_point`, `errBlock_point_on_line`, `errBlock_point_off_line`, `errBlock_point_off_line_row_eq_zero`, `errBlock_planted_line`, `errBlock_line_through`, `errBlock_line_off` | As in the paper |
| Proof of Lemma 6.9, the types of contributions | `errPtPlanted`, `errPtRemoval`, `errPtEmpty`, `errPtNonempty`, `errPtOff`, `errLnPlanted`, `errLnNonempty`, `errLnEmpty`, `errLnThrough`; `queryErr_point_eq`, `queryErr_line_eq` | As in the paper |
| Proof of Lemma 6.9, the endpoint contractions | `card_corrC_planted_point_le`, `norm_errPtPlanted_le`, `errPtPlanted_weighted`; `card_plantPt_planted_line_le`, `norm_errLnPlanted_le`, `errLnPlanted_weighted`; `norm_one_sub_negProj_le` | As in the paper |
| Proof of Lemma 6.9, contributions from point indices | point removal (`norm_plantPt_mul_negProj_le`, `plantPt_mul_negProj_support`, `card_removal_le`, `errPtRemoval_weighted`); the empty part of (6.8) for a point query (`norm_pointRows_errPtEmpty_le`, `errPtEmpty_support`, `card_onLine_edges`, `errPtEmpty_weighted`) and for the line query (`norm_pointRows_errLnEmpty_le`, `errLnEmpty_support`, `card_plantedLine_edges`, `errLnEmpty_weighted`) | Explicit constant |
| Proof of Lemma 6.9, contributions from line indices | the nonempty part of (6.8) for the line query (`norm_errLnNonempty_local_le`, `errLnNonempty_support`, `card_plantedLine_through_le`, `errLnNonempty_weighted`) and for a point query (`norm_errPtNonempty_local_le`, `errPtNonempty_support`, `card_onLine_through_le`, `errPtNonempty_weighted`); line removal (`norm_corrC_mul_negProj_line_le`, `corrC_mul_negProj_line_support`, `card_lineThrough_le`, `errLnThrough_weighted`); the correction for a point off `ℓ` (`norm_errPtOff_local_le`, `errPtOff_support`, `card_offLine_le`, `errPtOff_weighted`) | Explicit constant |
| Lemma 6.9, `‖E_v f‖² = O(1) ∑ (1 + q p² (\|S\| + \|T\|))² \|f_{S,T}\|²` | `queryErr_point_weighted`, `queryErr_line_weighted`, `queryErr_weighted_le` (constant `25`, when `r ≤ p` and `q p ≥ 1`) | Explicit constant |
| §6.2, applying the column weight, `‖E_v D‖ = O(1)` | `weight_mul_le_two` (`d_{S,T} (1 + c(\|S\| + \|T\|)) ≤ 2` when `k c ≤ 2`), `norm_queryErr_mul_weightD_le` (`≤ 10`) | Explicit constant |
| §6.2 for the parameters (6.1) | `ParamCond.norm_queryErr_mul_weightD_le` (`‖E_v D‖ ≤ 10`), `ParamCond.norm_hadamard_queryMask_le_ten` (`‖Γ ∘ Δ_v‖ ≤ 10 + ‖Γ‖ · 2 √p (1 + q r) / k`) | Explicit constant |
| §6.1, `p = q^{−7/8+o(1)}` | `ParamCond.gcP_le_rpow` (`p ≤ r q^{1/7}`); `ParamCond.gcR_le` (`r ≤ 1/16`), `ParamCond.log_pos`, `ParamCond.cast_mul_gcR` (`q r = ln q/8`) | Change of statement (a one-sided bound; see below) |
| Proof of Theorem 6.1, `√p (1 + q r)/k ≤ q p^{5/2} (1 + q r) = O(1/(q √(log q)))` | `ParamCond.one_div_gcK_le` (`1/k ≤ q p²`), `ParamCond.denominator_le_rpow`, `cube_mul_le_exp`, `ParamCond.denominator_le` (`2 √p (1 + q r)/k ≤ 100/(q √(ln q))`) | Explicit constant |
| Lemma 6.4 for the parameters, `‖Γ‖ = Ω(q √(log q))` | `ParamCond.div_three_le_sqrt`, `ParamCond.div_three_le_norm` (`‖Γ‖ ≥ q √(ln q)/3`) | Explicit constant |
| Proof of Theorem 6.1, `max_v ‖Γ ∘ Δ_v‖/‖Γ‖ = O(1/(q √(log q)))` | `ParamCond.norm_hadamard_queryMask_le_ratio` (`‖Γ ∘ Δ_v‖ ≤ ‖Γ‖ · 130/(q √(ln q))`) | Explicit constant |
| Proof of Theorem 6.1, Lemma 2.10 applied | `ParamCond.le_of_computes` (the library's `le_of_computes_rect` with rows `posRead`, columns `negRead`, the total function `graphCollision (incGraph F)`) | As in the paper |
| Theorem 6.1, `Q₂(gc_{G_q}) = Ω(q √(log q))` for sufficiently large `q` | `theorem_6_1`, `theorem_6_1_boundedErrorQQuery` (`q √(ln q)/5000`, `q ≥ 2^20`); `theorem_6_1_xor`, `theorem_6_1_xorQQuery` (XOR oracle, `q √(ln q)/10000`) | Explicit constant |
| Proof of Theorem 6.1, adding isolated vertices and fixing their bits to zero | `padInput`, `padInput_apply`, `padInput_of_forall_ne`, `degree_map_apply`, `degree_map_of_forall_ne`, `hasCollision_map_iff`, `graphCollision_map_padInput`, `rectDOn_padInput_apply`, `rectDOn_padInput_of_forall_ne`, `theorem_6_1_map`; the paper's argument in the XOR model: `xorQQueryOn_le_map` | Change of proof (see below) |
| Proof of Theorem 6.1, a power of two `q` with `2q² ≤ n < 8q²` | `gcExp` (`⌊log₄(n/2)⌋`), `two_mul_four_pow_gcExp_le`, `lt_eight_mul_four_pow_gcExp`, `twenty_le_gcExp`; `hardField` (`GaloisField 2 m`), `card_hardField`; `finEmb`, `hardGraph`, `hardGraph_eq_map`, `degree_hardGraph`, `card_filter_degree_hardGraph`; `sqrt_mul_log_le` (`√(n ln n) ≤ 6 q √(ln q)`) | As in the paper |
| Theorem 6.1 ("consequently") and Theorem 1.2, an `n`-vertex graph with `Q₂(gc_G) = Ω(√(n log n))` | `theorem_1_2`, `theorem_1_2_boundedErrorQQuery` (`√(n ln n)/30000`, every `n ≥ 2^41`, the graph `hardGraph n`); `theorem_1_2_xor`, `theorem_1_2_xorQQuery` (XOR oracle, `/60000`); `theorem_1_2_exists` (the graph chosen before the algorithm) | Explicit constant |
| Algorithm 12, the walk on ordered lists of `s` marked vertices of `B`, refreshing a uniform entry | `ListConf`, `listP`, `ListGood`, `listπ`; `exists_listWalk` (the library's `ApproxWalkOK` on all configurations, gap `1/s`, setup, update and check lengths) | Change of proof (the refreshed position is recorded; see below) |
| Algorithm 12, the check "search `A` for a marked neighbor of some list entry" | `listPartner`, `listMarked` (the first `B`-partner), `hasCollision_of_listMarked`, `listMarked_iff_of_good`; `checkLevels`, `checkLen` | Change of proof (first partner; the check's workspace in the query index; see below) |
| Proof of Lemma 2.8, the accepting mass `1 − (1 − 1/r)^s ≥ s/(r + s) ≥ s/(3r̂)` | `listπ_marked_ge` | As in the paper |
| Lemma 2.8, `Õ(√a + √b + (a² b k)^{1/6})` | `exists_bipartiteTest`, `bipartiteBudget` (`⌈10¹² (√a + √b + (a² b k)^{1/6}) (1 + ln(a + b + 1)) (1 + ln(1/ε))⌉`) | Explicit constant |
| Lemma 2.7, `Õ(√\|U\| + √b)` | `exists_coverTest`, `coverBudget` (`⌈10⁶ (√\|U\| + √b) (1 + ln(n + 1))² (1 + ln(1/ε))⌉`) | Explicit constant |
| Lemma 2.9, `Õ(√n (1 + k)^{1/6})` | `exists_fewMarkedTest`, `fewMarkedBudget` (`⌈10¹³ √n (1 + k)^{1/6} (1 + ln(n + 1)) (1 + ln(1/ε))⌉`) | Explicit constant |
| Algorithm 5, deleting the edges at `N_G(Z)` | `isolate` (every edge with an endpoint in `D` deleted), `markedNbrs`, `NbrBounded` | Change of statement |
| Lemma 4.1, `Õ(√n + √(a r)/θ)` on a good estimate | `exists_sampleNbr`, `sampleNbrBudget` (`⌈10⁵ (√n + √(a R)/θ) (1 + ln(n + 1)) (1 + ln(1/ε))⌉`, `R` a declared bound on `r`) | Change of statement |
| Proof of Lemma 4.2, counting in two ways | `highDegree`, `card_highDegree_marked_le` | As in the paper |
| Lemma 4.2, `Õ(n^{3/4}/d^{1/4})` | `exists_capDegrees`, `capDegreesBudget` (`⌈10¹⁴ n^{3/4}/d^{1/4} (1 + ln(n + 1))³ (1 + ln(1/ε))⌉`) | Change of statement |
| Appendix C, a piece with sides `A`, `B` and degree bounds `d_A`, `d_B` | `edgeGraph` (the graph of an edge list), `pieceSide` (the vertices of a side with positive degree), `IsPiece` (degrees in `[d/γ, d]`, `d` attained) | Change of statement |
| Lemma C.2 and Algorithm 13, `j = O((log n)³)` pieces, `γ = 32 (log n)²` | `exists_partition`, `partCount` (`4 (⌊log₂ n⌋ + 1)³`), `partGamma` (`8 (⌊log₂ n⌋ + 1)²`) | Explicit constant |
| Lemma C.1, marked counts in a piece | `piece_bounds` (`m ≤ a d_A ≤ γ m`; `\|M ∩ pieceSide F A\| ≤ a · min(1, γℓ/m)`) | Change of statement |
| Section 3 Part 2, `ℓ_u(S)`, `ψ_z`, `e_v`, and `∑_u ℓ_u(S) ℓ_u(T) = ∑_{v ∈ S, w ∈ T} c_vw` | `nbrCount`, `psi`, `sumErr`, `sqErr`, `sum_nbrCount_mul` | As in the paper |
| Proof of Lemma 3.3, completing the square | `psi_eq` | Change of proof |
| Lemma 3.3 | `sqErr_le_of_psi_le` | As in the paper |
| Lemma 3.2 | `thresholding` (`lowSet`; `G[P]` is `isolate G (V \ P)`) | As in the paper |
| Section 4.2 Part 1, the constrained minimizer `S` | `Feasible`, `IsPsiMin`, `psiMin`, `psiMin_spec` | Change of statement |
| Lemma 4.3 | `separate_thresholds` (`thresholdSet`) | Change of statement |
| Section 4.2 Part 3, `c_{u,R}`, the large columns, dense regions | `coefSum`, `largeCols`, `IsDense`, `IsLongestDense` | As in the paper |
| Algorithm 7, steps 1–7 (the deletions) | `extractSet`, `betweenEdges`, `extractStep`, `extractEdges`, `extractOut` (rows of `A` in the order `A.toList`), `extractThr` (`T = s_A θ_A d_A/(1 + ln n)`) | Change of statement |
| Proof of Lemma 4.5, "every prefix of sum greater than `δ` fails the inequality", and its survival under later deletions | `SparseRow`, `SparseRow.mono` | Change of statement |
| (4.2) | `RowSplit`, `rowSplit_of_sparseRow` (`v_A = 2 s_A θ_A d_A`) | Change of statement |
| Lemma 4.5 and Algorithm 7, step 8 (the test, (4.1)) | `exists_extract`, `extractBudget` (`⌈10²² √m (s_A^{-1/2} + √(d_A/δ) + s_A^{-1/3} (θ_B/θ_A)^{1/6}) (1 + ln(n + 1))⁵ (1 + ln(1/ε))⌉`) | Change of statement |
| Lemma 4.6 and Algorithm 8, `\|f_u − z_u\| = O(δ)`, (4.3) | `exists_estimateSums` (`26 δ`, a finite outcome type with an estimate map), `estimateBudget` (`⌈10⁵ (√a + √(a R v/δ²)) (1 + ln(n + 1)) (1 + ln(1/ε))⌉`, `R` a declared bound on `\|A ∩ M\|`) | Change of statement |
| (4.3) as used in Lemmas 4.7–4.8, `Õ(√a + √(a\|M ∩ A\|) v/δ²)` | `exists_estimateSums_sharp`, `sharpEstimateBudget` (`⌈10⁵ (√a + √(a R)·v/δ²) (1 + ln(n + 1)) (1 + ln(1/ε))⌉`) | Change of statement |
| Lemma 4.4 | `exists_sampleSides` (declared count bounds `R_A`, `R_B`; error `ε/2` per side) | Change of statement |
| Lemma 4.8 and Algorithm 10, `Õ(min(√(nd), max(n^{13/22} d^{3/22}, n^{1/2} d^{1/3})))` | `exists_lowDegree` (`IsPromiseLaw`, sides disjoint, no `d ≤ n` or `ε ≤ 1` hypothesis), `lowDegBudget` (`⌈10³² min(√(nd), T) (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉`) | Change of statement |
| Lemma 4.7 and Algorithm 9 | `exists_reduceVolume` (`Option (Finset (Sym2 V))`: `none` = **Yes**, `some E'` the retained edge list, `E' ⊆ E(G)`), `reduceBudget` (the seven calls), `reduceCover` (`b_out = 104 p δ (d_A b/τ_A² + d_B a/τ_B²)`) | Change of statement |
| Lemma 2.3, one original query per query to the copied input | the library's `Realizes.reindex`, applied with `Prod.fst` to the double cover in the proof of Theorem 1.1 | As in the paper |
| Proof of Theorem 1.1, `d = n^{7/17}`: Lemma 4.2, then Lemma 4.8 on the double cover of the residual graph | `upperBudget`; the private construction in `Upper/Main` (degree reduction with error `ε/2`, the sanitized residual graph, the low-degree algorithm with error `ε/2`) | Change of proof (the sanitized residual graph; see below) |
| Theorem 1.1, `Q(gc_G) = Õ(n^{11/17})` for every known `n`-vertex graph | `exists_upper` (the outcome law), `theorem_1_1` (an algorithm on a finite workspace with error `ε` in `upperBudget n ε = ⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉` value queries); `theorem_1_1_boundedErrorQQuery`, `theorem_1_1_real` (`Q₂ ≤ 3·10³⁹ n^{11/17} (1 + ln(n + 1))²⁰`, every `n`); `theorem_1_1_xor`, `theorem_1_1_xorQQuery` (XOR oracle, twice the budget) | Change of statement (any finite vertex type, every `n`; see below) |
| Theorem 1.1, "with high probability" | `theorem_1_1_high_probability`, `highProbBudget` (error `n^{-a}` with `⌈10³⁹ (a + 1) n^{11/17} (1 + ln(n + 1))²¹⌉` queries) | Change of proof (through the error parameter; see below) |

## Changes of statement

- **Lemma 2.2's partition.** The paper partitions `E(G)` into the edge sets of `G₁, …, G_t`. Here
  the parts are graphs `Hs i` on the same vertex type, pairwise `Disjoint` (no common edge), with
  `⨆ i, Hs i = G`. This is the same condition, and it keeps the vertex labels, as the paper
  requires.
- **Lemma 2.3, in two parts.** The double cover of `G` is `V × Bool`, with
  `(u, b) ~ (v, c)` iff `b ≠ c` and `u ~ v`, and the copied marks are `x ∘ Prod.fst`. A marked
  edge exists in the cover exactly when it exists in `G`. The cover is bipartite, preserves
  degrees and has `2n` vertices. The paper's query-cost claim ("one original query per query to
  the copied input") is the library's `Realizes.reindex`, stated for any index map `φ : κ → ι`
  in the value oracle: an outcome law realized with `q` queries on inputs indexed by `κ` is
  realized with `q` queries on `x : ι → σ`, read as `x ∘ φ`. The collision tests use it for
  copied labels, and the proof of Theorem 1.1 applies it with `φ = Prod.fst` to run the
  low-degree algorithm on the double cover.
- **The collision tests.** The paper's tests have fixed query limits and "accept every positive
  input and reject negative inputs satisfying" a bound, with error probabilities assigned by the
  caller. Here each test is one algorithm, chosen before the input, with a budget in closed form
  (`Realizes`), and a one-sided promise law (`IsPromiseLaw`) with error `ε` for every `ε > 0`.
  Positive inputs are accepted whatever their marked counts. In Lemma 2.8 the sides `A` and `B`
  need not be disjoint: every edge joins them.
- **Residual graphs (Algorithms 5–6).** The paper's routines return the graph with some edges
  deleted, or **Yes**. Every graph they produce is `G` with all edges at some vertex set deleted,
  so here they return `Option (Finset V)`: `none` reports a collision (**Yes**), and `some D`
  returns `isolate G D`. Isolation keeps the vertex labels and composes by union. Outputs are
  known classical data, usable directly by a later call.
- **Lemma 4.1: a declared count bound.** The paper bounds the cost "conditional on a good count
  estimate", and its callers add a global cutoff. Here the caller declares a bound `R` on
  `r = |M ∩ S|`, and an estimate above `2R` deletes nothing. A good estimate is at most `2r`, so
  nothing changes on a good execution when `r ≤ R`, and the budget, in terms of `R`, holds on
  every execution. Both callers have such a bound (Algorithm 6's invariant, and the count bound of
  Lemma 4.4). The guarantees: a reported collision is always real; on a positive input a collision
  is reported or survives, except with probability `ε`, whatever `R` is; and if `r ≤ R`, then
  except with probability `ε` a collision is reported or every vertex has at most `θ` marked
  neighbours in `S`, on any input.
- **Lemma 4.2: no cutoff, and the degree bound on every execution.** Algorithm 6 aborts with
  **No** when a global budget is exceeded. Here every call has a fixed budget (each round passes
  its invariant bound as the declared count bound), so the stated budget holds on every execution
  and no cutoff is needed. Every residual graph the routine can return has maximum degree at most
  `d`, on every input, not only on good negative executions: the final step isolates all
  remaining high-degree vertices. On a positive input a collision is reported or survives, and on
  a negative input a collision is reported with probability at most `ε`. Only `d ≥ 1` is assumed
  (for `d ≥ n` no query is needed), and the paper's "marked volume at most `nd`" follows from the
  degree bound.
- **Pieces as exact edge lists (Appendix C).** A piece is a list `E` of edges with graph
  `edgeGraph E` on the full vertex type; the partition of Lemma C.2 is `j` nonempty, pairwise
  disjoint edge lists whose union is exactly the edge set (so marked volume is additive over the
  pieces, `markedVol_eq_sum_of_partition`). The sides `A`, `B` must be disjoint, and every edge joins
  them. The recorded degree bounds are the attained maxima on each side ("record `F` and its maximum
  degree on each side"), and `IsPiece` says every vertex of positive degree on a side has degree in
  `[d/γ, d]`.
- **Lemma C.1 on the sides of positive degree.** The side sizes are `a = |pieceSide F A|`, the
  vertices of `A` with positive degree in the piece, and the count bounds are on
  `M ∩ pieceSide F A`: a marked vertex of `A` isolated in the piece is not counted (the bound on
  `|M ∩ A|` would be false for it). The degree conclusions are stated as `m ≤ a d_A ≤ γ m`; with
  `p = min(1, γℓ/m)` the counts are `|M ∩ pieceSide F A| ≤ a p`. The edge list must have no loops
  (its graph drops them, its count would not). The count bounds concern the side labels fixed when
  the piece is created and the marks, so they stay valid after later edge deletions; nothing is
  claimed about degrees after deletions.
- **The constrained minimizer (Section 4.2).** `psiMin G A B k_A k_B z` is a fixed choice of a
  minimizer of `ψ_z` over the sets `S ⊆ A ∪ B` with `|S ∩ A| ≤ k_A`, `|S ∩ B| ≤ k_B`: a function of
  the known graph, the sides, the bounds and the estimates only, never of the marks.
  `psiMin_spec` proves it is a minimizer when `k_A, k_B ≥ 0`.
- **Lemma 4.3 with weaker hypotheses.** The estimation errors need `|e_v| ≤ η` only on `A ∪ B`
  (other vertices are isolated), and the paper's edge count `m` is not used. There are no
  hypotheses `p, η ≥ 0`: they follow from the count and error hypotheses when a side is nonempty,
  and the conclusions are trivial otherwise.
- **Algorithm 7 as known-data surgery plus one test.** The deletions use only the known graph: for
  each row `u ∈ A` (in the order `A.toList`) the region `R` is a longest dense set of maximum sum,
  which is the paper's longest dense initial segment of the large columns sorted decreasingly (for
  some tie-breaking); the empty set is always dense, so "if none exist" is `R = ∅`, which is skipped.
  Graphs are edge lists with `edgeGraph`. The only random part is the test of the recorded graphs:
  it accepts, except with probability `ε`, every input on which `G` has a collision and the retained
  graph has none ("detected or survives"), and rejects every negative input with at most `θ_B` marked
  neighbours in `B` at every vertex. Its budget depends only on the known graph, so it holds on every
  execution.
- **(4.3): the U5 budget and the sharp budget.** The rendered (4.3) reads
  `Õ(√a + √(a|M ∩ A|)·v/δ²)`: the radical ends before `v` (pp. 27–29). `estimateBudget` (U5) has
  `√(a R v/δ²)`, taken from a garbled text extraction. That bound is valid (since `v ≤ δ²`, it is
  larger than the sharp one) but too weak downstream: with the parameters (4.4) it breaks Lemma 4.8
  for `n^{1/4} ≲ d ≲ n^{9/16}`, which contains Theorem 1.1's `d = n^{7/17}`. The audited
  `exists_estimateSums` is unchanged; `exists_estimateSums_sharp` is the same program with the
  sharp budget `sharpEstimateBudget`, and Lemma 4.7 uses it.
- **Lemma 4.4 with declared counts.** The paper derives `|M ∩ A| ≤ γℓ/d_A` from the degrees inside
  the lemma. Here the caller declares `R_A`, `R_B` (Lemma 4.1's form); for a piece they come from
  `piece_bounds` (Lemma C.1) on the original active side sets, before any deletion, and deletions
  change neither those sets nor their marked counts. A reported collision is always real; on a
  positive input a collision is reported or survives, except with probability `ε`; and within the
  count bounds, except with probability `ε`, a collision is reported or both sides have bounded
  marked neighbourhoods in the residual graph.
- **Lemma 4.7: no timeout, and the output.** The paper returns **Yes** when a global budget is
  exceeded, because its cost bound holds only on good negative executions within the count bounds.
  Here every call has a fixed budget on every execution (declared counts in Lemmas 4.1 and 4.6,
  known data in Lemma 4.5, a declared volume bound in Lemma 2.7), so `reduceBudget`, the sum of the
  seven calls, holds on every execution, and acceptance on positive inputs needs no count bound. The
  output is `none` (**Yes**) or the retained edge list `E'` (the paper's `G[P]`), with `E' ⊆ E(G)` on
  every outcome of positive probability (used for disjointness across pieces in Lemma 4.8). On every
  positive input a collision is reported or survives in `edgeGraph E'`, except with probability `ε`;
  on a negative input within the count bounds `|A ∩ M| ≤ a p`, `|B ∩ M| ≤ b p`, except with
  probability `ε`, the routine returns some `E'` of marked volume at most
  `a τ_A + b τ_B + 4 √(26 a b p δ)` (Lemma 4.3 with `η = 26 δ`, the paper's `O(√(a b p δ))`). The
  hypotheses are Algorithm 9's input conditions, with `s_A, s_B > 0`, `d_A, d_B ≥ 1` and `p ≥ 0`; no
  `p ≤ 1` is needed.
- **Lemma 4.8: a worst-case budget, no timeout, no `d ≤ n`.** The algorithm is one
  bounded-error decision whose budget `lowDegBudget n d ε` holds on every execution: every call has
  a fixed budget, the number of rounds is fixed from known data, and every round is padded, also on
  executions where the marked-volume invariant fails. There is no hypothesis `d ≤ n` (the algorithm
  uses `min(d, n)`; the budget is monotone in `d`) and none on `ε` (`ε ≥ 1` is trivial); an
  edgeless graph, in particular `d = 0`, has the constant answer **No**. U7 applies it to the
  bipartite double cover.
- **Ambient size `n` in two local budgets.** The sampling terms carry `√n` (Lemma 4.1 on the whole
  vertex type) instead of `√(a + b)`, and the outside-cover test is padded to a cover of size `n`
  (`coverBudget n n …`) instead of `|V \ P|`: a chosen weaker local budget, with no reindexing to the
  piece's vertex type. In Lemma 4.8 every piece cost is compared with `t ≥ √n`, which absorbs both.
- **Lemma 4.5's invariant over all sets.** The paper's "every prefix of sum greater than `δ` fails
  the inequality" is stated for all sets of large columns (`SparseRow`): equivalent, since a top-`i`
  set dominates every set of size `i`, and visibly preserved by every later edge deletion
  (`SparseRow.mono`), including extraction on the opposite side.
- **(4.2) as a deterministic lemma.** `rowSplit_of_sparseRow` derives the coefficient bounds from a
  sparse row, `deg u ≤ d_A` and at most `θ_A` marked neighbours in `A` at every vertex (the output
  form `NbrBounded` of Lemma 4.1), on every input; the paper's proof never uses negativity. The
  threshold is `T = s_A θ_A d_A/(1 + ln n)` (the paper's `/(2 log n)`), so that `∑_{i ≤ n} 1/i ≤
  1 + ln n` keeps `v_A = 2 s_A θ_A d_A` exactly. Only `s_A > 0` is assumed (the paper has `s_A ≥ 1`).
- **Lemma 4.6: a declared count bound and a finite outcome.** As in Lemma 4.1, the caller declares
  a bound `R` on `r = |A ∩ M|`, and an estimate above `2R` returns `z = 0`; a good estimate is at most
  `2r ≤ 2R`, so nothing changes on a good execution, and the budget holds on every execution. The
  caller has such a bound (`R = a p`, Lemma C.1). The algorithm has a finite outcome type and an
  estimate map, both fixed before the input; the accuracy `|z_u − f_u| ≤ 26 δ` holds for every row
  `u ∈ A` simultaneously, where `f_u = ∑_{w ∈ A ∩ M} c_uw`, on every input whose rows all satisfy
  (4.2); there is no negativity hypothesis.
- **The field.** The paper takes `F_q` for a prime power `q`. Here `F` is any finite field and
  `q = Fintype.card F`; Theorem 1.2 uses `GaloisField 2 m`.
- **The logarithm.** The paper's preliminaries take logarithms to base two, but its
  `r = ln q/(8q)` is the natural logarithm, which Section 6 uses. Here `ln` is `Real.log`.
- **General parameters in Section 6.1.** The distributions, bases, `B`, `C`, `D` and `Γ` take any
  real `r`, `p` and natural `k`. Lemma 6.2 and the orthogonality of `U±` assume `r, p ∈ (0, 1)`.
  Lemma 6.3 and Lemma 6.4 also assume the balance identity `p (1 − r)^{q−1} = r`, which is all
  they use of the paper's choice of `p`; the weight lemmas assume `k ≥ 1`. The paper's values
  satisfy every hypothesis (`ParamCond`, `gcP_mul_pow`), and Theorem 6.1 instantiates them.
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
  `Ω(q √(log q))`: `ParamCond.div_three_le_norm` gives `‖Γ‖ ≥ q √(ln q)/3`. The bound on `‖Γ̃‖` reads one column and
  needs only `r < 1`, `0 < p` and the balance identity; the equality `‖Γ̃‖ = ‖Γ‖` uses the
  orthogonality of the bases and so all of `0 < r, p < 1`.
- **Lemma 6.5 as entry formulas.** Each query projection is stated entry by entry, as
  `[i and j in the same block] · (block entry)`, where the block of an index is given by an
  explicit base: `(S, T ∖ {h})` for a line query `h`, `(S ∖ {u}, T ∖ N(u))` for a point query `u`.
  So the paper's local blocks are exhaustive and pairwise orthogonal by construction. For a line
  `h ∈ N(S)` the column of `(S, T)` is zero. On the positive space of `(a, ℓ)` the point formula
  deletes the lines of `N(a)` from `F` (`pointCoef r p (linesThrough a)`), and the six cases (the
  point `a`, the other points on `ℓ`, the points off `ℓ`; the line `ℓ`, the other lines through
  `a`, the lines not through `a`) are exhaustive.
- **Lemma 6.6.** The hypothesis is `r ≤ p` instead of the paper's parameters; the balance identity
  gives it (`le_of_balance`). Lemma 6.5 and (6.5)–(6.6) assume only `r, p ∈ (0, 1)`, and `k ≥ 1`
  where `D⁻¹` appears.
- **(6.6) multiplied by `‖Γ‖`.** The paper divides by `‖Γ‖`, positive by Lemma 6.4. Here the bound
  is `‖Γ ∘ Δ_v‖ ≤ ‖E_v D‖ + ‖Γ‖ ‖Π⁻_v N − N Π⁻_v‖ / k`, which needs no positivity and no bound on
  `‖B + C‖` (it uses `(B + C) D = Γ̃`, `‖Γ̃‖ = ‖Γ‖` and `‖D‖ ≤ 1`). With Lemma 6.6 it becomes
  `‖Γ ∘ Δ_v‖ ≤ ‖E_v D‖ + ‖Γ‖ · 2 √p (1 + q r) / k`.

- **Lemma 6.8 as matrix products.** The paper's vectors and tensor products become maps from the
  bases of the local query blocks: `Z_h` (`lineLift`) sends a base `(S', T')` with
  `h ∉ N(S') ∪ T'` to `z` on the pair `(S', T')`, `(S', T' ∪ {h})`; `M_u` (`pointLift`) sends a base
  `(S', T')` with `u ∉ S'`, `T' ∩ N(u) = ∅` to `m` on its block; `rowShift` groups the output line
  indices in `F_u`. Each has orthonormal or zero columns, so norm at most `1`. The paper's `g z` is
  `g Z_ℓ` with `g = B_sub + C`, and (6.8)–(6.9) are exact identities between matrices on all of the
  index spaces.
- **Lemma 6.9 by named contributions.** The proof's types of contributions are stacked matrices
  (`errPt…`, `errLn…`), and each type is bounded through a local norm, a support statement and an
  incidence count, combined by weighted counting. The two empty parts are bounded on the local
  blocks of fixed point set `S`, since their local norm depends on `S` through `ϵ_∅`; every source
  read by such a block has at least `|S| ≥ c` points. The paper combines the types with "a constant
  number of types … costs only a constant factor"; here that factor is Cauchy–Schwarz over the
  five (points) or four (lines) contributions.
- **The upper bound on `p`.** The paper states `p = q^{−7/8+o(1)}` and uses it in the proof of
  Theorem 6.1. Only an upper bound is needed, and here it is explicit: `p ≤ r q^{1/7}`, that is
  `p ≤ (ln q/8) q^{−6/7}`, under (6.1). It follows from `ln(1 − r) ≥ −r/(1 − r) ≥ −(8/7) r`. (The
  lower bound `p ≥ 4r` is part of (6.1).)
- **The ratio multiplied by `‖Γ‖`.** The paper bounds `max_v ‖Γ ∘ Δ_v‖/‖Γ‖`; here
  `‖Γ ∘ Δ_v‖ ≤ ‖Γ‖ · 130/(q √(ln q))` for every `v`, whose right side is the constant `c` of
  Lemma 2.10.
- **The endpoints.** Theorem 6.1 is stated for every finite field `F` with `|F| ≥ 2^20`, for every
  finite workspace, every algorithm and every query count, and as a bound on `Q₂`. Theorem 1.2
  names its graph: `hardGraph n` depends only on `n`; `theorem_1_2_exists` is the paper's form
  ("there is an `n`-vertex graph"). For `n < 8` the definition gives the empty graph, which the
  theorems never use.
- **Theorem 1.1.** The graph is any known simple graph on any finite vertex type with decidable
  equality, not only `Fin n` (the `Fin n` form is restated in the endpoint checks), and one constant
  works for every `n`: the paper's "for bounded `n`, query all input bits" is not needed (with no
  edge, in particular for `n ≤ 1`, the constant answer **No** is exact and costs nothing). The
  statements are an outcome law realized by one algorithm chosen before the input
  (`exists_upper`, the form of every earlier subroutine) and an algorithm on a finite workspace
  with two-sided error `ε` on every input (`theorem_1_1`), for every `ε > 0`; the bounded-error
  statements are bounds on `Q₂` (`≤ upperBudget n (1/3)`, and `≤ 3·10³⁹ n^{11/17} (1 + ln(n + 1))²⁰`
  for every `n`). The XOR forms cost the library's factor `2`
  (`two_mul_mem_xorQueryCounts_of_std`).

## Changes of proof

- **Padding on the adversary matrix.** The paper adds isolated vertices to `G_q` and observes that
  "restricting their input bits to zero recovers the original problem", a simulation of an
  algorithm for the padded graph by one for `G_q`. The library proves that simulation only for the
  XOR oracle (`xorQQueryOn_le_of_padRead`); used for the value oracle it would cost a factor `4`
  (two conversions between the models). Here the adversary matrix is padded instead: its rows and
  columns are read through `padInput e`, which reads `x v` at `e v` and `false` at the added
  vertices. The disagreement mask at `e v` is the original one, and at an added vertex it is zero,
  so the bound `c` of Lemma 2.10 is unchanged (`theorem_6_1_map`), in both oracle models. The
  paper's simulation is also proved, for the XOR oracle (`xorQQueryOn_le_map`).
- **The list walk records the refreshed position.** The paper's walk refreshes an unrecorded
  uniform entry, and its update erases the refresh index from the old and new lists. On lists of
  marked vertices, the only lists the paper's walk visits, this is correct. The library's
  approximate walk search asks for the update on **every** configuration (`ApproxWalkOK`),
  because its compiled walk applies the update to states that are not combinations of rows;
  there the erasure fails on lists with unmarked entries (when the refreshed list equals the old
  one, the index is uniform only over the positions holding marked vertices). Here a
  configuration is a list, a position `j` and a scratch label; the chain picks a new position
  `j'`, refreshes the entry `j + j'` and keeps `j'`. Nothing is left to erase, so the update is one
  clean coherent preparation on every configuration. On lists of marked vertices the stationary
  distribution, the gap `1/s`, the accepting mass and the costs are the paper's, and the gap `1/s`
  holds on all configurations.
- **The marked set uses the first partner.** On a list with unmarked entries, "an entry with a
  marked neighbour in `A`" certifies no collision. Here a configuration is marked when some
  marked `a ∈ A` has a marked first `B`-neighbour in the list. Every marked configuration
  certifies a collision, so nothing is marked on a negative input; on lists of marked vertices it
  is the paper's check.
- **The check's workspace is the query index.** The walk contract compares the check with the
  phase flip on every vector with blank query registers, whatever the configuration holds, so the
  check cannot use scratch inside the configuration. The walk runs on copied labels `V × E`,
  charged by `Realizes.reindex`, and an index `(v, e)` queries `x v`: `E` holds the check's clock,
  dilution bit and partner slot. The AND of the two marks is computed in the answer register with
  four queries. The search is a clock-randomized, diluted Grover base (good mass at least `1/4`),
  raised by Grover's π/3 recursion to precision `η`; on a configuration without a good candidate
  the check is exactly the identity. The error bound on superpositions uses that every step is
  controlled on the configuration.

- **Algorithm 5's search is a count.** The neighbourhood `N_G(Z)` is searched by the counting
  estimate of Lemma 2.4 (`exists_count`), which reports a collision when the estimate is nonzero.
  The estimate is surely `0` when `N_G(Z)` has no marked vertex, and the samples are surely
  marked (`exists_sample` gives their exact conditional law), so a report is always real.
- **Algorithm 6's error accounting.** Each of the `T` sampling rounds gets error `ε/(2T)` and the
  final few-marked test `ε/2`. The invariant `|M ∩ H_i| ≤ n/2^i` holds on every input after a
  successful round, by counting in two ways; it is the final test's negative promise
  (`n/2^T ≤ 4k`). A false report on a negative input needs a failed round or a test error, and a
  lost collision on a positive input needs a failed round or a test error.
- **Lemma 4.5's sparse rows.** After a row extracts `R`, every column of `R` becomes `0` (all edges
  from `R` to `N(u)` are deleted) and the others can only decrease; a dense set of new large columns
  would make `R ∪ Q` a longer dense set, since `√(T|R|) + √(T|Q|) ≥ √(T(|R| + |Q|))`. If a row is
  skipped, `c_{u,R}` is the top-`|R|` sum, which bounds every dense set. No bipartiteness is needed
  here; it enters only the cost, through `R ∩ N(u) = ∅` (a recorded graph has exactly `c_{u,R}`
  edges).
- **Lemma 4.5's test.** The recorded graphs are tested by the bipartite test with error `1/3` and
  marked bound `k = min(⌊θ_B⌋, |N(u)|)`, combined by the library's promise OR (Lemma 2.5). The cap by
  `|N(u)|` keeps every child budget polynomial in `n`, which bounds the logarithm of the total cost
  in Lemma 2.5's budget.
- **Lemma 4.6's medians.** One call to the sampler gives all `(2j + 1) h` samples, split into
  `2j + 1` batches of `h = ⌈24 r̂ v/δ²⌉ + 1`. Conditional on the count transcript and on sampling
  success the samples are independent and uniform (the sampler's product law). For one row and one
  batch, Chebyshev (the part outside `E_u`, variance at most `δ²/12`), the count normalization (at
  most `√v/2 ≤ δ/2`, using `|r̂ − r| ≤ √r/2`) and Markov (the part on `E_u`, mean at most `2δ`, below
  `24δ` with probability `11/12`) give accuracy `25.5 δ` with probability `5/6`. The median of the
  batches fails with probability at most `(2/3)^j/3 ≤ ε/(3n)`, `j = ⌈ln(n/ε)/ln(3/2)⌉`, row by row;
  rows need not be independent, and a union bound over the rows gives the simultaneous bound.
- **Algorithm 9 as a program.** Sampling on both sides (total error `2ε/7`), extraction for the
  rows of `A` and then of `B` (each test with error `ε/7`, its budget padded from the current edge
  count to `m`), the two sharp estimations (each `ε/7`), the threshold set of the glued estimates,
  and the cover test of the edges with an endpoint outside `P` (`ε/7`), as one adaptive program
  (`Prog`) over its data. The error accounting is generic over the data: on positive inputs the
  extraction tests detect the loss of the last collision, and a collision of the final graph lies in
  `G[P]` or in the outside edges, where the cover test's positive promise applies (no volume bound
  is needed); on negative inputs the six error allowances add to `ε`, and `separate_thresholds`
  gives both the retained bound and the cover test's negative promise. The glued estimate is `z_A`
  on `A` and `z_B` elsewhere; in a bipartite graph `∑_{w ∈ M} c_uw = ∑_{w ∈ A ∩ M} c_uw` for `u ∈ A`,
  which turns the side estimates into `|e_v| ≤ 26 δ` on `A ∪ B`.
- **Algorithm 10 as a program.** With `t = 64 L³ T`: if `t ≥ √(nd)`, one cover test (cover `A`,
  bound `nd`, which every negative input satisfies). Otherwise `⌊log₂ n⌋ + 1` rounds; round `r` has
  the declared bound `ℓ_r = nd/2^r` and runs only while `ℓ_r > t²`. A running round partitions the
  current edge list, first intersected with `E(G)` so that it is always bipartite (Lemma C.2), and
  makes one call per piece: the cover test (cover `A`, bound `⌊t²⌋`) on a piece with at most `t²`
  edges, which it then discards, and Algorithm 9 with the parameters (4.4) on the `pieceSide`s of
  every other piece; the next list is the union of the retained lists. A final cover test with bound
  `⌊t²⌋` decides. Every call is padded to one budget and has error `ε/N`, `N = (⌊log₂ n⌋ + 1) ·
  partCount n + 1` (a bound on the calls of any execution). The error accounting is generic over the
  round data. Positive inputs: a collision lies in one piece, whose call reports it or keeps it in
  the retained list. Negative inputs: the invariant `vol ≤ max(ℓ_r, t²)` gives the count bounds of
  `piece_bounds` and the cover tests' negative promises; each piece retains at most `ℓ_r/(4j)`
  (Lemma 4.7 with the parameters (4.4)), the retained lists are disjoint, and the next volume is at
  most `ℓ_r/4`; after `⌊log₂ n⌋ + 1` rounds `ℓ ≤ t²`. The preconditions `v_A, v_B ≤ δ²` and the cost of
  every piece are real inequalities in `n, d, a, b, m, d_A, d_B, j` that hold for every piece of a
  running round, without the invariant.
- **Algorithm 13 with degree classes `[2^c, 2^{c+1})`.** The paper groups by `(d/2, d]`; here a
  vertex of positive degree has class `⌊log₂ deg⌋ < L = ⌊log₂ n⌋ + 1`. A pair of classes with the
  most edges has at least `m/L²` of them; trimming removes, on each side, at most
  `(m/2^c) · 2^{c+1}/γ = 2m/γ` edges (a class-`c` side has at most `m/2^c` vertices), so a piece
  keeps at least `m/L² − 4m/γ = m/(2L²)` edges. Trimming is peeling (`pt_trim`): repeatedly delete
  all edges at a vertex whose positive degree is below the threshold; trimmed edges stay in the graph
  for later pieces. The number of pieces is bounded in `ℕ`, without logarithms: with `N = 2L²`,
  a piece leaves at most `(N − 1)/N` of the edges, so after `j` pieces
  `N^{j−1} ≤ (N − 1)^{j−1} m₀`; Bernoulli's inequality `2 (N − 1)^N ≤ N^N` halves the edge count
  every `N` pieces, and `m₀ < 4^L` gives `j − 1 < 2L · N = 4L³`.
- **Completing the square.** The paper derives Lemma 3.3 by expanding `ψ_z(S) − ψ_z(M)`; here the
  identity `ψ_z(S) = ∑_u (ℓ_u(S) − ℓ_u(M))² − 2 ∑_{v ∈ S} e_v − ∑_u ℓ_u(M)²` (`psi_eq`) is proved
  once and used for Lemmas 3.3 and 4.3.
- **Lemma 4.3's comparison set.** The minimizer `S` is compared with the feasible
  `(S ∩ A) ∪ (M ∩ B)`, which has the same counts as `S` on `B` and exact counts on `A`; this bounds
  the error on `A` by `2η (|S ∩ B| + |M ∩ B|) ≤ 4 b p η`, and symmetrically on `B`.
- **The sanitized residual graph.** The paper runs the low-degree algorithm on the residual graph
  `isolate G D` left by degree reduction, whose degrees are at most `d` on the outcomes of positive
  probability. Here the second call must be defined on every outcome, so it runs on
  `isolate G (D ∪ highDegree (isolate G D) d)`, which has every degree at most `d` for every `D`
  and equals `isolate G D` on the support of degree reduction (there `highDegree (isolate G D) d`
  is empty). It is a subgraph of `G`, so it has no collision on a negative input. Each stage has
  error `ε/2` (the paper uses `1/6` each, for total error `1/3`); the second stage on outcome
  **Yes** is the constant answer **Yes**.
- **High probability through `ε`.** The paper amplifies to error `1/3` and repeats `O(log n)` times
  with a majority vote. Here every subroutine already costs `1 + ln(1/ε)`, so Theorem 1.1 is
  specialized to `ε = n^{-a}`: `1 + ln(n^a) ≤ (a + 1)(1 + ln(n + 1))` gives `highProbBudget`.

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
`q = 2^16` and holds from `2^17`. Theorem 6.1 needs no larger threshold (below).

**Lemma 6.6's constant `2`** comes from the paper's argument: on a point block, `Π⁻_u = m mᵀ` with
`‖m‖ = 1`, and the commutator of `m mᵀ` with the shifted diagonal `N − c` is `m wᵀ − w mᵀ`, of norm at
most `2 ‖w‖`, where `‖w‖² = p E[(j − 1)²] = p (1 − |F| r + |F|(|F| − 1) r²) ≤ p (1 + q r)²`
(`j ∼ Bin(|F|, r)`, `|F| ≤ q`). On a line block the commutator has norm `√(r r̄) ≤ √p`.

**Lemma 6.9's constant `25` and `‖E_v D‖ ≤ 10`.** With `s = |S|`, `t = |T|`, the local norms and
counts give, for a source `(S, T)`, the squared weights:

| contribution | local norm | count | squared weight |
|---|---|---|---|
| endpoint at the planted point | `1` (partial matching) | `1` | `1` |
| point removal | `√(p p̄)` | `s` | `p s` |
| empty part, point query | `√p · √p r c ≤ p r s` | `q(q − 1)` | `q² p² r² s²` |
| nonempty part, point query | `√p · √p` | `q t` | `q p² t` |
| correction, point off `ℓ` | `2 √(2 p r)` | `q t` | `8 q p r t` |
| endpoint at the planted line | `√p̄ ≤ 1` (partial matching) | `1` | `1` |
| nonempty part, line query | `√p` | `t` | `p t` |
| empty part, line query | `√p r c ≤ √p r s` | `q` | `q p r² s²` |
| line removal | `√r` | `t` | `r t` |

The correction's `2 √(2pr)`: on each block, `Π⁺_u C − C Π⁻_u` is the difference of two rank-one maps
whose vectors differ in the line `h` through `u` and `a` (if it exists and is not yet covered);
each of the two terms has norm at most `√p · √(2(1 − √r̄)) ≤ √p √(2r)`. Cauchy–Schwarz over the
contributions costs `5` for a point query and `4` for a line query. With `x = q p² s`, `y = q p² t`,
the hypotheses `r ≤ p` and `q p ≥ 1` give `p s ≤ x`, `q² p² r² s² ≤ x²`, `8 q p r t ≤ 8y`,
`q p r² s² ≤ x²`, `p t ≤ y`, `r t ≤ y`, so the weights are at most `5 (1 + x + x² + 9y)` and
`4 (1 + 2y + x²)`, both at most `25 (1 + x + y)²`. The column weight `d_{S,T} = k/(k + s + t)`
satisfies `d_{S,T} (1 + q p² (s + t)) ≤ 2` when `k q p² ≤ 2`, so `‖E_v D‖ ≤ 2 √25 = 10`. Under
(6.1), `k = ⌈1/(q p²)⌉` gives `k q p² ≤ 2`. Neither constant depends on `q` or on `v`; the
parameters (6.1) enter only through `r ≤ p`, `q p ≥ 1` and `k q p² ≤ 2` (and the balance
identity in `ϵ_∅`).

**Theorem 6.1: `1/5000` for `q ≥ 2^20`.** Write `L = ln q`. Under (6.1):

- `‖Γ‖ ≥ √(q³ r r̄) ≥ q √L/3`, since `q r = L/8` and `r̄ ≥ 15/16`.
- `δ = 2 √p (1 + q r)/k ≤ 2 q p^{5/2} (1 + q r)`, since `1/k ≤ q p²`. With `p ≤ r q^{1/7}`,
  `(δ q √L)² ≤ L⁶ (8 + L)²/(524288 q^{2/7})`, and `L³ (8 + L) ≤ 72000 e^{L/7}` for every `L ≥ 0`
  (from `e^y ≥ y³/6 + y⁴/24`). As `72000² ≤ 524288 · 10⁴`, `δ ≤ 100/(q √L)`. This holds for every
  `q` with (6.1), so the threshold stays `2^20`.
- `‖Γ ∘ Δ_v‖ ≤ 10 + ‖Γ‖ δ ≤ ‖Γ‖ (30 + 100)/(q √L)`.
- Lemma 2.10 (the library's sharp Boolean form, factor `1/36`) gives
  `t ≥ (1/36) · q √L/130 = q √L/4680 ≥ q √L/5000`.

In numerical samples with `q` between `2^20` and `2^400`, the largest observed value of
`δ q √L` is about `7.3`. Substituting the proved lower bound `√(q³ r (1 − r))` for `‖Γ‖`
gives an upper estimate for `(10 + ‖Γ‖ δ) q √L/‖Γ‖` whose largest sampled value is about `36`.
These samples do not compute the operator norm of `Γ`.

**Theorem 1.2: `1/30000` for `n ≥ 2^41`.** For `m = ⌊log₄(n/2)⌋`, `q = 2^m` satisfies
`2q² ≤ n < 8q²`. If `n ≥ 2^41` then `m ≥ 20`, so `q ≥ 2^20`, and `q⁴ ≥ n`. Hence
`n ln n ≤ 8q² · 4 ln q = 32 q² ln q`, so `√(n ln n) ≤ 6 q √(ln q)` and `5000 · 6 = 30000`.

**The collision tests.** For `0 < ε < 1`, each test is the median of `2j + 1` independent base
tests, `j = ⌈ln(1/ε)/ln(3/2)⌉` (`Realizes.median`), with base error at most `1/6`; then
`2j + 1 ≤ 5 (1 + ln(1/ε))`. For `ε ≥ 1` the test outputs a constant and makes no queries.
- Lemma 2.8: counting with error `1/10`, then three walk runs at walk error `1/60` (base error at
  most `1/10 + (7/20)³` on positive inputs and `1/10 + 3/60` on negative ones). The base test is
  bounded by `2·10¹¹ (√a + √b + (a² b k)^{1/6}) (1 + ln(a + b + 1))` for every estimate
  `1 ≤ r̂ ≤ 2 min(k, b)`, with the list length `s = min(r̂, max(1, ⌈(a r̂²/b)^{1/3}⌉))` and all
  roundings; a numerical evaluation of the exact budget gives about `2·10¹⁰`. Hence `10¹²`.
- Lemma 2.7: per degree group, counting with error `1/(10Γ)`, `Γ = ⌊log₂ n⌋ + 1`, then three
  amplified trials for `1 ≤ r̂ ≤ min(|U_g|, 2b/2^g)`. The base test is bounded by
  `2·10⁵ (√|U| + √b) (1 + ln(n + 1))²`; numerically about `6·10³`. Hence `10⁶`.
- Lemma 2.9: the bipartite test on a copy with `a = n`, `b = |U| ≤ n`, and
  `√n + √|U| + (n² |U| k)^{1/6} ≤ 3 √n (1 + k)^{1/6}`, `1 + ln(n + |U| + 1) ≤ 2 (1 + ln(n + 1))`;
  `6·10¹² ≤ 10¹³`.

**Marked-neighbourhood sampling and degree reduction.**
- Lemma 4.1 (`ε < 1`; for `ε ≥ 1` nothing is deleted and no query is made): counting on `S`,
  `s = ⌈(2r̂/θ) ln(3n/ε)⌉` samples for `1 ≤ r̂ ≤ min(a, 2R)`, and counting on `N_G(Z)`, each with
  error `ε/3`. A vertex with more than `θ` marked neighbours in `S` is missed by every sample with
  probability at most `(1 − θ/(2r̂))^s ≤ ε/(3n)` when `r ≤ 2r̂`. With `labelCountBudget_le`,
  `sampleBudget_le` and `r̂ ≤ 2R`, the budget is below `3.7·10⁴ (√n + √(aR)/θ) (1 + ln(n + 1))
  (1 + ln(1/ε))`; floating-point spot checks give at most `0.051` of `sampleNbrBudget`. Hence `10⁵`.
- Lemma 4.2 (`d < n`, `ε < 1`; otherwise no query is needed): `k = ⌈(n/d)^{3/2}⌉`, `T` the least
  `t` with `n ≤ 4k · 2^t`, round `i < T` with `R_i = n/2^i` and `θ_i = d/2^{i+3}`. The rounds'
  terms `√(n R_i)/θ_i = 8 n 2^{i/2}/d` sum to at most `13.7 n^{3/2}/(d √k) ≤ 13.7 n^{3/4}/d^{1/4}`;
  `T √n ≤ 1.45 (1 + ln(n + 1)) n^{3/4}/d^{1/4}`, and the error `ε/(2T)` brings the third power of
  `1 + ln(n + 1)`. The final test costs at most
  `10¹³ · 9^{1/6} n^{3/4}/d^{1/4} (1 + ln(n + 1)) (1 + ln(2/ε)) + 1`, since `1 + 4k ≤ 9 (n/d)^{3/2}`;
  it dominates. Floating-point spot checks give at most `0.05` of `capDegreesBudget`. Hence `10¹⁴`.
- Appendix C: `γ = partGamma n = 8 (⌊log₂ n⌋ + 1)²`, which is at most the paper's `32 (log₂ n)²`
  for `n ≥ 2`, is exactly what the trimming bound `4m/γ ≤ m/(2L²)` needs. With at least
  `m/(2L²)` edges per piece, the edge count halves every `2L²` pieces, and `m₀ < n² < 4^L` edges,
  so there are at most `2L · 2L² = 4 L³ = partCount n` pieces. Numerically, on 1497 random
  bipartite graphs the number of pieces was at most `0.02` of `partCount n`.
- Lemma 4.5 (`ε < 1`): each recorded graph's bipartite test has error `1/3` and budget `q` with
  `q + 1 ≤ 4·10¹² X (1 + ln(n + 1))`, `X = √a + √b + (a² b k)^{1/6}`, and the selection rule gives
  `X² ≤ 3 c_{u,R} (1 + ln(n + 1)) Br²`, `Br = s_A^{-1/2} + √(d_A/δ) + s_A^{-1/3} (θ_B/θ_A)^{1/6}` (the
  cube-root term by comparing sixth powers); the recorded edge lists account for at most `m` edges, so
  `√(∑ (q + 1)²) ≤ 7·10¹² (1 + ln(n + 1))² Br √m`. Lemma 2.5's budget bound (`10⁵`, with
  `1 + log₂ j ≤ 2 (1 + ln(n + 1))`, `3 + log₂(1 + ∑ q) ≤ 47 (1 + ln(n + 1))` and
  `1 + log₂(1/ε) ≤ 2 (1 + ln(1/ε))`) gives at most `6.2·10²¹ √m Br (1 + ln(n + 1))⁵ (1 + ln(1/ε))`.
  Hence `10²²`. On random and extremal recorded families the exact budget was at most `7.6·10⁻⁷` of
  `extractBudget`.
- Lemma 4.6 (`ε < 1`, `A ≠ ∅`): counting with error `ε/3` costs at most `3000 (√a + 1)(1 + ln(3/ε))`;
  for `0 < r̂ ≤ min(a, 2R)`, sampling `(2j + 1) h` samples with error `ε/3` costs at most
  `80 ((2j + 1) h + 1 + ln(3/ε)) √(a/r̂)`, with `h √(a/r̂) ≤ 34 √(aRv/δ²) + 2√a` (`r̂ ≤ 2R`,
  `v ≤ δ²`) and `2j + 1 ≤ 6 (1 + ln(n + 1)) (1 + ln(1/ε))`. The total is below
  `(16320 √(aRv/δ²) + 19200 √a) (1 + ln(n + 1)) (1 + ln(1/ε))`; numerically at most `0.104` of
  `estimateBudget`. Hence `10⁵`.
- The sharp (4.3): the same chain with `h √(a/r̂) ≤ 24 √(2 a R)·v/δ² + 2 √a ≤ 34 √(a R)·v/δ² + 2 √a`
  (`r̂ ≤ 2R`; `576 · 2 ≤ 34²`) gives at most `(16320 √(a R)·v/δ² + 19200 √a) (1 + ln(n + 1))
  (1 + ln(1/ε))`. Hence `10⁵` in `sharpEstimateBudget`.
- Lemma 4.8: `L = 1 + ln(n + 1)`, `t = 64 L³ T` (the paper's `K log^{10}(2n) T`), `c = 1/2000`. Crude
  counts (`ln 2 > 2/3`, so `⌊log₂ n⌋ + 1 ≤ 1.5 L`): `γ ≤ 18 L²`, `j ≤ partCount n ≤ 14 L³`, at most `2L`
  rounds, `N ≤ 29 L⁴`. On a large piece of a running round: `v_A/δ² ≤ 2 j⁴ γ^{11/2} n⁶ d²/(c² t¹¹)`, and
  `(v_A/δ²)² ≤ 4·18¹¹·14⁸·2000⁴/64²² ≈ 0.0011` (`T¹¹ ≥ n^{13/2} d^{3/2} ≥ n⁶ d²`); the retained volume
  `ℓ/(32j) + ℓ/(32j) + 4 √(26 a b p δ) ≤ ℓ/(4j)` with `√(26 a b p δ) ≤ 3ℓ/(64 j)` (`γ ≥ 8`); the sharp
  estimation term `≤ j⁴ γ⁶ n^{13/2} d^{3/2}/(16 c² t^{10}) ≤ 0.0044 t`; the extraction terms `≤ t`
  (`m/s_A < t²`, `√(m d_A/δ) ≤ j γ d n^{3/2}/(2√(2c) t²) ≤ t`, `√m/s^{1/3} ≤ t`); sampling `√n + t`; the
  cover bound `b_out ≤ 212992 c t² < 121 t²`. So one call costs at most `7·10²² t L⁵ (1 + ln(7N/ε))`
  (`vrQ`). With `1 + ln(7N/ε) ≤ 7N (1 + ln(1/ε)) ≤ 203 L⁴ E` (`ln x ≤ x − 1`), all `N` calls cost at most
  `2.7·10²⁸ T L¹⁶ E + 29 L⁴ < 10³² T L²⁰ E` (the sharper `1 + ln(7N/ε) ≤ 7 L E` of the review would give
  `< 9.1·10²⁶ T L¹³ E`); in the direct branch one cover test costs at most `2·10⁶ √(nd) L² E + 1 ≤
  10³² (√(nd)/(64 L³)) L²⁰ E`. Hence `10³²` with `(1 + ln(n + 1))²⁰`.
- Lemma 4.7: `η = 26 δ` (Lemma 4.6's accuracy), so Lemma 4.3's outside bound `4 p η (…)` is
  `b_out = 104 p δ (d_A b/τ_A² + d_B a/τ_B²)` and its retained bound `4 √(a b p η) = 4 √(26 a b p δ)`;
  each of the seven calls has error `ε/7`; `reduceBudget` is their exact sum, with the cover test at
  bound `⌊b_out⌋` (a natural marked volume at most the real `b_out` is at most its floor).

**Theorem 1.1.** `n ≥ 2` (otherwise there is no edge), `0 < ε < 1` (otherwise a constant law),
`d = ⌈n^{7/17}⌉`, so `n^{7/17} ≤ d ≤ 2 n^{7/17}`; `L = 1 + ln(n + 1)`, `E = 1 + ln(1/ε)`,
`X = n^{11/17} L²⁰ E ≥ 1`.
- Degree reduction with error `ε/2`: `n^{3/4}/d^{1/4} ≤ n^{3/4 − 7/68} = n^{11/17}`,
  `1 + ln(2/ε) ≤ 2E` (`ln 2 ≤ 1`) and `L³ ≤ L²⁰`, so `capDegreesBudget n d (ε/2) ≤ 2·10¹⁴ X + 1`.
- The low-degree algorithm on `2n` labels with error `ε/2`: `min(√(2nd), T) ≤ T`, and
  `(2n)^{13/22} d^{3/22} ≤ 2^{8/11} n^{11/17}`, `√(2n) d^{1/3} ≤ 2^{5/6} n^{65/102}`, both `≤ 2 n^{11/17}`
  (`13/22 + (7/17)(3/22) = 11/17`, `65/102 < 11/17`); `1 + ln(2n + 1) ≤ 2L`; so
  `lowDegBudget (2n) d (ε/2) ≤ 2²²·10³² X + 1`.
- The total is at most `(4.2·10³⁸ + 2·10¹⁴) X + 2 ≤ 10³⁹ X ≤ upperBudget n ε`. (The sharper rounded
  factors `1.8` and `1.7` of the review give `3.21·10³⁸`; numerically the two budgets together are
  at most `2.1·10⁻⁵` of `upperBudget`.)
- `Q₂`: `1 + ln 3 ≤ 2.5` (`ln 3 ≤ 3/2`), so `upperBudget n (1/3) ≤ 2.5·10³⁹ n^{11/17} L²⁰ + 1 ≤
  3·10³⁹ n^{11/17} L²⁰` for `n ≥ 1`; for `n = 0` both sides are `0`.
- High probability: `1/n^{-a} = n^a` and `1 + a ln n ≤ (a + 1) L`, so
  `upperBudget n (n^{-a}) ≤ highProbBudget n a` for `n ≥ 1`.

## Checks

- [`Test/GraphCollisionAxioms.lean`](../../QuantumQueryProblems/Test/GraphCollisionAxioms.lean):
  every declaration of the thirty-one modules depends only on `propext`, `Classical.choice` and
  `Quot.sound`, with pins on the results above.
- [`Test/GraphCollisionEndpoints.lean`](../../QuantumQueryProblems/Test/GraphCollisionEndpoints.lean):
  Theorems 6.1 and 1.2 restated in full, in both oracle models, with their query-complexity
  corollaries, the nonexistence forms (no workspace and algorithm beat the bound), the form with
  constants, threshold and graph chosen before the algorithm, the padded form of Theorem 6.1, the
  facts about `hardGraph n`, and concrete workspaces; and Theorem 1.1 restated in full: the
  algorithm and outcome-law forms for any finite vertex type, the `Fin n` forms in both oracle
  models, the `Q₂` bounds (the ceiling form, and the real form with the constant `3·10³⁹`),
  error `n^{-a}`, and the paper's form with the constant first and one
  algorithm per graph chosen before the input.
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

All three are compiled by the default build and run directly with `lake env lean --trust=0`.
