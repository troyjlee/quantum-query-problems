# Four-cycle detection: correspondence with the papers

This document maps the `FourCycle` library target to T. Lee, *A superlinear quantum query lower
bound for four-cycle detection*, manuscript in progress, 2026 (abbreviated [4C]); numbers refer to
its December 2026 version. Its Theorem 1, an
`Ω(N^{19/18})` decision lower bound for adjacency queries, is formalized as
`Lower.detection_lower` (every graph on `Fin N`) and `Lower.unique_bipartite_detection_lower`
(public bipartition, at most one four-cycle), each with a value-oracle version, for `N ≥ 10⁴⁵`
with `C = 10⁴⁸`. Its Theorem 2, the upper bound, is in the section "The log-free upper bound",
and the section "The standard XOR model" restates both theorems in [4C]'s query model. The plan
for the lower bound is [`FORMALIZATION_PLAN.md`](FORMALIZATION_PLAN.md); all seven milestones are
done: the rectangle combinatorics of Lemma 11 (milestone 1); the distributions, Lemmas 13 and 14,
and the local map of Lemma 15 (milestone 2); the estimates of §5, that is the degree tail, the
interaction counts and the star estimates (order), (block) and (move), Lemmas 16 to 19
(milestone 3); the rectangle sums of Lemma 20 and the query bound of §6 (milestone 4); the
parameters of Lemma 25, the verifier and the planted finding bound of Theorem 26 (milestone 5);
the masked finder of Lemma 27, a promised decider gives a finder at constant query cost
(milestone 6); and the transport to all graph sizes in the proof of Theorem 1 (milestone 7).
The section "The `Ω(N^{13/12})` lower bound of [Ta]" maps the improved `Ω(N^{13/12})` lower
bound of The-Anh Ta ([Ta]) to the `Quadratic` part of the target. [Ta] uses the rectangle distributions of [4C] and proves its
final step by its own Lemma 2; the formalization reuses the model and the laws of [4C] and, in
place of that lemma, the final step of [4C] (its verifier and masked finder).
Unqualified Lean names are in the namespace `QuantumQueryProblems.FourCycle`; `Lower.x` is
`QuantumQueryProblems.FourCycle.Lower.x` (the endpoint module `Lower/Main.lean`). The endpoints are
restated in full in [`Test/Endpoints.lean`](QuantumQueryProblems/FourCycle/Test/Endpoints.lean),
and [`Test/Axioms.lean`](QuantumQueryProblems/FourCycle/Test/Axioms.lean) audits the axioms of
every declaration.

The last three sections go beyond the four-cycle. [Subgraph detection: the working
notes](#subgraph-detection-the-working-notes) maps the `Subgraph` part of the target (the plan
[`SUBGRAPH_FORMALIZATION_PLAN.md`](SUBGRAPH_FORMALIZATION_PLAN.md)) to the working notes
`subgraph-interpolation.tex` and `high-girth-certificates.tex`: lower bounds for `K₂,₃`, `K₃,₃`,
`C₆` and the Heawood graph, the general interpolation theorem, and near-quadratic bounds for
high-girth patterns. [Block transfer: the working notes](#block-transfer-the-working-notes) maps
the `Subgraph.Blocks` part (the plan [`BLOCK_TRANSFER_PLAN.md`](BLOCK_TRANSFER_PLAN.md)) to
`block-transfer.tex` and `cyclic-patterns.tex`: the transfer of lower bounds from a two-connected
block to the whole pattern, and a superlinear lower bound for every pattern that is not a forest.
[The critical planting density: the working
note](#the-critical-planting-density-the-working-note) maps the endpoint plan
[`ENDPOINT_FORMALIZATION_PLAN.md`](ENDPOINT_FORMALIZATION_PLAN.md) to pages 6–9 of
`cyclic-patterns.tex`: the general interpolation theorem at the critical planting density `θ_P`,
for every connected pattern of minimum degree at least two with no balance condition, its block
form, and `13/12` for two squares sharing an edge.
The notes are not in this repository; each section gives their dates and SHA-256.

## The model

- A **four-cycle** of a simple graph `G` is four pairwise distinct vertices `a, b, c, d` with the
  edges `ab, bc, cd, da` (`IsFourCycle G a b c d`); the chords `ac`, `bd` may or may not be edges,
  as in Theorem 1. `fourCycles G` is the finset of the edge sets `{ab, bc, cd, da}`, so a cycle is
  counted once, not once per traversal.
- The hard inputs live on `K_{n,n}` with public parts `L`, `U`. In Lean the parts are any finite
  types `α`, `β` (the paper's square case is `α = β = Fin n`; the bipartite endpoint has parts
  `Fin (N/2)` and `Fin (N − N/2)`, so for odd `N` one part has an extra vertex). An input is `x : α × β → Bool`, the bits of the possible edges
  `I = L × U`, and `bipGraph x` is the graph it describes on `α ⊕ β`.
- A **rectangle** is a pair of rows and a pair of columns (`Rect α β = Pair α × Pair β`, with
  `Pair α` the two-element finsets), identified with its four edges `Rect.edges C = rows × cols`.
  `Rect.Present C x`: all four edges are present.
- The laws live on `I = Fin n × Fin n`. `Density` is an edge density `0 < p ≤ 1/2` (the paper's
  `p = n^{-2/3}/100` is fixed only in milestone 5, as `qOf n`). `prior n q` is `ν`, and `negDist n q` is
  `μ = ν( · | no rectangle)`, realized as the library's conditioned Bernoulli distribution
  `negCB n q` with the rectangles' edge sets as forbidden sets, so that the library's Lemmas 4.2,
  4.5, 4.6 of [CGZ] and its domination lemma apply.
- Vertices of `K_{n,n}` are `Vert n = Fin n ⊕ Fin n` (rows `inl u`, columns `inr v`); `star w` is `st(w)` (written `B_w` in
  the Lean docstrings and below), `degIn x w` is `deg_x(w)`, `maxDegIn x` is `max_w deg_x(w)`, and `dThr n q = ⌈4np⌉` is
  the paper's `Δ` (written `D` in the Lean docstrings and below). As in the paper,
  `b` is any upper bound on `Pr_μ[max_w deg_x(w) > Δ]`.
- The decision problem on the square instance: `presentRects x` are the rectangles present in
  `x` (as many as the four-cycles of `bipGraph x`, `card_presentRects`), `hasRect x` is the
  answer (`hasRect_eq_true_iff`: `bipGraph x` has a four-cycle), and `Promised n` is the subtype
  of inputs with at most one rectangle. A decider is an XOR-oracle algorithm `A` with
  `XorComputesWithErrorOn A t (·.1) (hasRect ·.1) (1/3)` on `Promised n`. The finder built from it
  is a value-oracle algorithm (`QAlg` with the library's value oracle), as `theorem_4_1_std`
  expects.
- The endpoints. An `N`-vertex graph `G : SimpleGraph (Fin N)` is read in the unordered adjacency
  model (`Lower.adjRead`: index type `Sym2 (Fin N)`, the bit at `s(u, v)` is `1` iff `uv` is an
  edge, diagonal pairs read `0`), as in the repository's triangle endpoint. The answer is
  `Lower.fourCycleAnswer G` (`true` iff `HasFourCycle G`). The bipartite endpoint reads the
  cross-edge bits `x : Fin (N/2) × Fin (N − N/2) → Bool` of `bipGraph x` on the subtype
  `Lower.PromisedBip` (at most one four-cycle). "Success probability at least `2/3` on every
  input" is the library's `XorComputesWithErrorOn` (XOR oracle) or `ComputesWithErrorOn` (value
  oracle) at error `1/3`, for every finite workspace.

## The correspondence

| [4C] | Lean | Class |
| --- | --- | --- |
| §1, "four-cycle": four distinct vertices with the four cyclic edges, chords allowed | `IsFourCycle`, `HasFourCycle`, `fourCycles`, `hasFourCycle_iff_nonempty` | As in the paper |
| Lemma 11(a): the four-cycles of a bipartite graph are, as edge sets, the present rectangles | `fourCycles_bipGraph`, `card_fourCycles_bipGraph`, `hasFourCycle_bipGraph_iff` | As in the paper (each four-cycle comes from exactly one present rectangle) |
| `C_4 = K_{2,2}`: one four-cycle on the smallest host | `card_fourCycles_K22` | As in the paper |
| §4, the set `𝒞` of rectangles, each identified with its four edges; Lemma 11(b), a rectangle is determined by its four edges | `Rect`, `Rect.edges`, `Rect.card_edges`, `Rect.edges_injective` | As in the paper |
| Lemma 11(b), `M = C(n,2)^2` | `card_rect` (`C(a,2) C(b,2)`), `card_rect_fin` | Generalization (any part sizes) |
| Lemma 11(c), the rectangles sharing exactly one edge with `C` | `card_share_one` (`4(a-2)(b-2)`), `card_share_one_fin` (`4(n-2)^2`) | As in the paper (the proof of Lemma 13 then uses the bound `4(n-1)^2`) |
| Lemma 11(c), the rectangles sharing exactly two edges with `C` | `card_share_two` (`2(a-2) + 2(b-2)`), `card_share_two_fin` (`4(n-2)`) | As in the paper (the proof of Lemma 13 then uses the bound `4(n-1)`) |
| Lemma 11(c): a rectangle sharing three edges with `C` is `C`; two edges with distinct rows and distinct columns determine the rectangle | `Rect.eq_of_opposite`, `Rect.eq_of_three_le_card_inter` | As in the paper |
| Lemma 11(d), the rectangles through a query `e` (the family `𝒜`) | `card_mem_edges` (`(a-1)(b-1)`), `card_mem_edges_fin` (`(n-1)^2`) | As in the paper |
| Lemma 11(e), `𝓑_u`, `𝓑_v`; "a rectangle containing both `u` and `v` contains `e`" | `oneEndRow`, `oneEndCol`, `oneEndCol_eq_map_swap`, `card_oneEndRow`, `card_oneEndCol`, `mem_edges_of_mem_of_mem` | As in the paper |
| Lemma 11(d): an edge sharing an endpoint with `e` lies in `n-1` rectangles of `𝒜` | `card_mem_edges_adj_row`, `card_mem_edges_adj_col` (`a-1`, `b-1`); `card_mem_edges_adj_row_fin`, `card_mem_edges_adj_col_fin` | As in the paper |
| Lemma 11(d): an edge disjoint from `e` lies in exactly one | `card_mem_edges_opp` | As in the paper |
| Lemma 11(e): an edge `(u, v')` lies in `(n-1)(n-2)` rectangles of `𝓑_u` | `card_oneEndRow_mem_row` (`(a-1)(b-2)`), `card_oneEndRow_mem_row_fin`; for `𝓑_v`: `card_oneEndCol_mem_col` | As in the paper |
| Lemma 11(e): an edge `(u', v')` with `u' ≠ u` lies in `n-2` of them | `card_oneEndRow_mem_other` (`b-2`), `card_oneEndRow_mem_other_fin`; for `𝓑_v`: `card_oneEndCol_mem_other` | As in the paper |
| §4.2 and Definition 12, the negative distribution `μ`: `ν` conditioned on no rectangle being present | `Density`, `prior`, `negDist`, `negCB`, `rectSets`, `avoids_negCB_iff` (allowed = no four-cycle in `bipGraph x`) | As in the paper |
| Definition 12: `G_C`, the planted distribution `μ_C` ("`z` conditioned on `G_C`, then `(z, C)`"), the positive distribution `μ⁺` with a uniform label `C` | `setC` (the input `(z, U)`), `UniqueRect`, `PlantOK` (`G_C`), `uniqueRect_iff`, `probOf_uniqueRect_pos` (all-zero outside coordinates lie in `G_C`), `posDist`, `mass_pos_posDist_iff`, `posMix`, `mass_pos_negDist_iff` | As in the paper (`μ_C` is `ν` conditioned on `C` being the unique rectangle, which is the same law) |
| Lemma 13 (Planting): `μ(G_C) ≥ 1 − 4(n−1)²p³ − 4(n−1)p²` | `one_sub_le_probOf_plantOK` | As in the paper (the proof uses the exact counts `4(n−2)²`, `4(n−2)` and domination, `CondBern.probOf_le_prior`) |
| Lemma 14(b), (c): `Z`, `Z_C`, `r_C = Z/((1−p)⁴Z_C)`, `μ(G_C) = (1−p⁴)Z_C/Z`, `r_C = (1−p⁴)/((1−p)⁴μ(G_C))`, and `r_C ≤ 17` when `np ≥ 1`, `1000n²p³ ≤ 1` | `Z`, `ZC`, `rC`, `Z_eq`, `Z_pos`, `ZC_pos`, `rC_pos`, `probOf_uniqueRect_eq`, `posDist_mass`, `probOf_plantOK_eq`, `rC_eq`, `rC_le` (`r_C ≤ 17` when `np ≥ 1` and `1000n²p³ ≤ 1`) | As in the paper |
| Lemma 14(a), (b): the inputs `(z, J)` with `J ⊊ C` are negative; `μ_C(z, C) = r_C μ(z, ∅)` | `mass_pos_negDist_setC`, `posDist_mass_eq` | As in the paper |
| §4.3, `T_C f = f₀ + ∑_{i∈C}(f_i − f₀)`; Lemma 15(a), `T_C` is local and `T_C 1 = 1` | `fZero`, `fOne`, `fiveMap`, `wvec_fiveMap_mul`, `fiveMap_mul_eq`, `fiveMap_mulVec_ket` | As in the paper |
| Lemma 15(b), (c): `‖f₀‖² ≤ r_C‖f‖²`, `‖f_i − f₀‖² ≤ (r_C/p)‖D_i f‖²`, `‖T_C f‖² ≤ 5r_C(‖f‖² + p⁻¹∑_{i∈C}‖D_i f‖²)`, `‖T_C f‖² ≤ (25r_C/p)‖f‖²` | `jNormSq_fZero_le`, `jNormSq_fOne_sub_fZero_le`, `jNormSq_fiveMap_mul_le` (constant `5r_C`), `jNormSq_fiveMap_mul_le_div` (`25r_C/p`) | As in the paper |
| Lemma 15(d): `Q⁺_e T_C = T_C Q_e` for `e ∉ C`; for `e ∈ C` the phase difference `−2∑_{i∈C∖{e}}(f_i − f₀)` and the bound `12r_C/p` | `phaseComm_fiveMap_mul_of_mem` (`−2∑_{i∈C∖{e}}(f_i − f₀)`), `jNormSq_phaseComm_fiveMap_mul_le` (`12r_C/p`), `phaseComm_fiveMap_of_not_mem` | As in the paper |
| §3.2, two distinct edges `i, j` interact ([CGZ, (4.16)]); §4.2, for the rectangles | the library's `CondBern.Interact` for `negCB n q`; `interact_negCB_iff` | As in the paper (the library's predicate also allows `i = j`; every count below is over `j ≠ i`) |
| §5, `Δ = ⌈4np⌉`, `c₀ = 4 ln 4 − 3`; Lemma 16 (Degree tail): `μ(maxdeg(x) > Δ) ≤ 2n e^{−c₀np}` | `dThr`, `cTail` (`c₀ = 4 log 4 − 3`), `one_le_cTail`, `prior_probOf_degIn_ge`, `negDist_probOf_maxDegIn_gt` (`b ≤ 2n exp(−c₀ np)`) | As in the paper |
| Lemma 17(a): at most `3Δ'²` interacting edges when `maxdeg(x) ≤ Δ'` | `card_interact_le` | As in the paper |
| Lemma 17(b): at most `Δ'²` interacting edges in `st(w)`, for every setting of `st(w)` | `outStar`, `outStar_congr`, `maxDegIn_outStar_le`, `blockInteract_star_le` | As in the paper (the hypothesis is on `outStar w x`, which ignores the coordinates of `B_w`) |
| §5, `h_C(j)`, the number of endpoints of `j` in `V(C)`; `h_C ≤ 2`, `∑ⱼ h_C(j) = 4n`; Lemma 17(a), interacting weight at most `6Δ'²` | `rectVerts`, `hC`, `hC_eq`, `hC_le_two`, `sum_hC`, `sum_hC_interact_le` | As in the paper |
| §5, `L_w`, `F_w`, `H_C = ∑_{w∈V(C)} L_w = ∑ⱼ h_C(j)Dⱼ`, `F_C` | `starOp`, `starAvg`, `rectOp`, `rectOp_eq_sum_starOp`, `rectAvg` | As in the paper |
| §5, `F_C` preserves constants and contracts both norms (Lemma 4, [CGZ, Lemma 4.2]) | `rectAvg_mulVec_ket`, `infNormSq_rectAvg_mul_le`, `jNormSq_rectAvg_mul_le` | As in the paper |
| Lemma 19, (order): `‖F_C Dᵢ f‖² ≤ ⟨Dᵢ f, F_w Dᵢ f⟩` for `w ∈ V(C)` | `rectAvg_le_starAvg`, `rectAvg_sq_le_rectAvg`, `jNormSq_rectAvg_condDiff_le` | As in the paper |
| Lemma 18: under `np ≥ 1` and `1000n²p³ ≤ 1`, `Δ ≤ 5np`, `pΔ² ≤ 1/10`, `6Δ² ≤ 4n`, `6pΔ² ≤ 2/5` | `dThr_le` (`D ≤ 5np`), `p_mul_dThr_sq_le` (`pD² ≤ 1/10`), `six_mul_dThr_sq_le` (`d = 6D² ≤ 4n`), `six_mul_p_mul_dThr_sq_le` (`pd = 6pD² ≤ 2/5`, the non-strict form that `CondBern.lemma_4_6` requires), under `np ≥ 1` and `1000 n²p³ ≤ 1` | As in the paper (the paper's `p` gives `n²p³ = 10⁻⁶`; `np ≥ 1` for `n ≥ 10⁶`) |
| Lemma 19, (block): `∑_{j∈st(w)} ⟨Dⱼf, F_wDⱼf⟩ ≤ 3R‖f‖² + nb‖f‖∞²` | `starAvg_block` (via `CondBern.lemma_4_5`) | As in the paper |
| Lemma 19, (move): `‖DᵢF_Cf‖² ≤ 4‖F_CDᵢf‖² + (p/R)‖f‖² + (τ/R²)‖f‖∞²`, `τ = 64p²(4n)²b` | `rectAvg_move` (via `CondBern.lemma_4_6`), with the coefficient `64p²(4n)²b/R²` written out | As in the paper |
| §6: a rectangle meeting `{u, v}` lies in exactly one of `𝒜`, `𝓑_u`, `𝓑_v`, where `h_C(e) = 2, 1, 1`; `h_C(e) = 0` elsewhere | `rectThrough`, `mem_rectThrough`, `card_rectThrough`, `card_rectThrough_le`, `card_oneEndRow_le`, `card_oneEndCol_le`, `hC_eq_two_of_mem_rectThrough`, `hC_eq_one_of_mem_oneEndRow`, `hC_eq_one_of_mem_oneEndCol`, `notMem_edges_of_mem_oneEndRow`, `notMem_edges_of_mem_oneEndCol`, `hC_eq_zero_of_notMem` | As in the paper |
| Lemma 20 (Rectangle sums), (5) and (6) | `rectangle_sums_through` and `rectangle_sums_through_le` (`(36nR + 3n²p/R)‖f‖² + 780n⁴b‖f‖∞²`); `rectangle_sums_oneEndRow`, `rectangle_sums_oneEndCol` and their `_le` forms (`(24n²R + 2n³p/R)‖f‖² + 520n⁵b‖f‖∞²`) | As in the paper; the `_le`-free forms keep the coefficient of (move); `𝓑_v` is proved directly rather than by transposition |
| Lemmas 9 and 22: `[Q_e, F_C] = (h_C(e)/R) F_C K_e F_C` | `rectAvg_phase_comm` (the library's `FinDist.phaseOp_comm_resolvent`) | As in the paper |
| Definition 21, `(Υf)(C, y) = (T_C F_C f)(y)`; Lemma 22, `Υ` is local and `Υ1 = 1`, and the squared norm on positive inputs is `M⁻¹∑_C‖g_C‖²` | `upsilon`, `posDist_mass_pos_of_posMix`, `wvec_upsilon_mul`, `upsilon_mulVec_ket`, `jNormSq_phaseComm_upsilon` | As in the paper |
| Lemma 22: `g_C = (Q_e⁺T_C − T_CQ_e)F_C f + T_C[Q_e, F_C]f`, and `g_C = 0` when `h_C(e) = 0` | `phaseComm_fiveMap_rectAvg`, `phaseComm_fiveMap_rectAvg_eq_zero` | As in the paper |
| Lemma 23 (One rectangle) and the proof of Proposition 24: the sums over `𝒜`, `𝓑_u` and `𝓑_v` | `sum_rectThrough_le` (`(15000nR/p + 1300n²/R + 14000n²/R²)‖f‖² + 320000n⁶b‖f‖∞²`), `sum_oneEndRow_le`, `sum_oneEndCol_le` (`(70000n²/R + 12000n³p/R²)‖f‖² + 3·10⁶n⁶b‖f‖∞²`) | As in the paper (the `𝓑` sums use the first bound of Lemma 15(c)) |
| Proposition 24 (The query bound): the criterion of Theorem 5 with `α = (K₁/M)(nR/p + n²/R + n²/R² + n³p/R²)`, `β = K₂n⁶b/M` | `queryBound`: the library's `CompBound` for `upsilon n q R` with `α = alphaShape qbK₁ n q R`, `β = betaShape qbK₂ n b`, for every finite workspace | As in the paper (`K₁ = K₂ = 10¹²`; the proof needs about `1.4·10⁵` and `6.3·10⁶`) |
| §7 and Lemma 25: `p = n^{−2/3}/100`, `R = (np)^{2/3}`; for `n ≥ 10⁶`, `np ≥ 1`, `1000n²p³ ≤ 1`, `1/p ≤ n`, `R ≥ 1`, `M ≥ n⁴/16` | `pOf`, `qOf`, `pOf_eq`, `ROf`, `n_mul_qOf_p`, `one_le_n_mul_p`, `thousand_mul_le`, `inv_p_le`, `one_le_ROf`, `card_rect_ge` | As in the paper (`pOf` uses `max n 1`, so `qOf n` is a density for every `n`) |
| Lemma 25: `μ(maxdeg(x) > Δ) ≤ K₃n⁻⁷` with `K₃ = 2·24!·10⁴⁸` | `tailConst` (`2·24!·10⁴⁸`), `tail_le` (via `Real.pow_div_factorial_le_exp` at degree 24) | As in the paper |
| Lemma 25: `α + n²β ≤ Kn^{−19/9}` with `K = 320K₁ + 16K₃K₂` | `alphaShape`, `betaShape`, `finalConst` (`320K₁ + 16·tailConst·K₂`), `alpha_add_beta_le`, `sqrt_alpha_add_beta_le` | As in the paper |
| §7, the verifier: on a rectangle it queries the four edges and accepts if all are present; on `⊥` it makes four queries and rejects. It rejects every output on `supp μ` | `RectOut`, `rectEdge`, `rectQry`, `rectVerifier`, `rectVerifier_accepts_iff`, `rectVerifier_complete`, `rectVerifier_sound` | As in the paper (outputs have type `Option (Rect …)`, with `none` for `⊥`) |
| Theorem 5 (Comparison of computations, [CGZ, Theorem 4.1]): `√σ ≤ (t + ℓ)(max_e α_e + ∑_e β_e)^{1/2}` | `finding_bound` (via `theorem_4_1`), `finding_bound_std` (value oracle, `2t + 4`, via `theorem_4_1_std`) | As in the paper |
| Theorem 26 (Planted finding bound) | `finding_bound_params`, `finding_bound_params_std`: `√σ ≤ (t+4)√K n^{−19/18}` (resp. `2t+4`) for `n ≥ 10⁶`, `K = finalConst qbK₁ qbK₂` | As in the paper |
| Lemma 27, the promise (at most one present rectangle) and the answer | `presentRects`, `card_presentRects`, `hasRect`, `hasRect_eq_true_iff`, `Promised` | As in the paper |
| Lemma 27, a mask `s` on the `2n` vertices keeps the edges whose two endpoints are selected | `Mask`, `maskIn`, `maskIdx`, `padRead_maskIdx`, `present_maskIn_iff` | As in the paper |
| Lemma 27: `x^s` has at most as many rectangles as `x`, and its answer is `a(s) = ∏_{w∈V(C)} s_w` | `card_presentRects_maskIn_le`, `hasRect_maskIn` | As in the paper |
| Lemma 27, "Masked queries": a query to `x^s`, controlled by `s`, costs two queries to `x` | `maskDecider` (`QAlg.restrictIdx` along `maskIdx s`: an exact `t`-query XOR simulation with erased edges as known zeros; then `QAlg.simToStd`: two value queries per XOR query), `maskRoutine`, `maskDecider_init`, `maskDecider_readout` (all masks share the initial vector and the readout) | Change of proof (index restriction instead of computing and uncomputing the masked bit; the same two queries per query) |
| Lemma 27, "Amplification": `168 = 12·14` copies, majority error `η ≤ 2^{-14}`, a sign on the majority answer, and uncomputation | `signedRoutine` (168 copies by `powRoutine`, `maj_twelve_le` at `14`, `signMat` of the majority bit, `QRoutine.conjFixed`), `signedRoutine_len` (`2 · 168 · 2t = 672t`) | As in the paper |
| Lemma 27: `‖V_sψ₀ − (−1)^{a(s)}ψ₀‖ ≤ 2√η = 1/64` | `qNormSq_signedRun_sub_le` (squared distance `≤ 4 · 2^{-14}`) | As in the paper |
| Lemma 27, "Interference": `V_s` controlled by a uniform superposition of masks; the branches are orthogonal | `QRoutine.sig` (one invocation costs the common length `672t`), `finderInit`, `finderRoutine` | As in the paper |
| Lemma 27: the Hadamard transform on the mask register | `walshSign`, `sum_walshSign_mul`, `walsh`, `walsh_mem_unitaryGroup`, `maskWalsh`, `maskWalsh_mem_unitaryGroup`, `maskWalsh_mulVec_sum` | As in the paper (character orthogonality proved directly rather than through `ZqFourier`) |
| Lemma 27: the ideal amplitude at `1_{V(C)}` is `−1/8` | `walshCoeff_rectMask` | As in the paper |
| Lemma 27: the finder outputs the rectangle whose rows and columns are the selected vertices | `rectMask`, `decode`, `decode_rectMask`, `finderReadout` | As in the paper |
| Lemma 27: `672t` queries, and `C` is output with probability at least `(1/8 − 1/64)² = 49/4096` | `maskedFinder`, `maskedFinder_prob` (`≥ 49/4096` after `672t` value queries, on every input whose only rectangle is `C`), `maskedFinder_successProbOn` (the witness relation, on every input with exactly one rectangle) | Weaker statement: `672t` value queries, which is `1344t` XOR queries; the paper's `672t` XOR queries are not formalized |
| Proof of Theorem 1: `7/64 ≤ (672t + 4)√K n^{−19/18}`, so `t = Ω(n^{19/18})` | `Lower.promised_square_bound` (a `t`-query XOR decider on `Promised n` gives `7/64 ≤ (1344t + 4)√K n^{−19/18}` for `n ≥ 10⁶`, by `maskedFinder_successProbOn` on the support of `posMix` and `finding_bound_params_std` applied to the finder at `q = 672t` value queries, whose factor `2q + 4 = 1344t + 4` comes from the XOR simulation and the four verifier queries), `Lower.sqrt_finalConst_le` (`√K ≤ 5·10⁴²`) | Different constant: `1344t + 4` in place of the paper's `672t + 4`, from the value-query count of Lemma 27 (see that row); both give the constant of Theorem 1 |
| Proof of Theorem 1: `n = ⌊N/2⌋`, a zero column when `N − n = n + 1`, and queries inside a part answered without information | `Lower.padIdx` (columns `j ≥ n` of `Fin (N − N/2)` are known zeros), `Lower.widen`, `Lower.present_widen_iff`, `Lower.exists_widen_of_present`, `Lower.card_present_padRead_le`, `Lower.hasFourCycle_padRead_iff`, `Lower.promised_of_bip` (restriction along `padIdx` with the same query count, the library's `QAlg.restrictIdx`) | As in the paper |
| Theorem 1, second claim: bipartite graphs with parts `{1, …, ⌊N/2⌋}` and `{⌊N/2⌋ + 1, …, N}` and at most one four-cycle | `Lower.PromisedBip`, `Lower.fourCycleAnswer`, `Lower.fourCycleAnswer_eq_true_iff`, `Lower.unique_bipartite_detection_lower` (`N^{19/18}/10⁴⁸ ≤ t` for `N ≥ 10⁴⁵`, XOR oracle on the cross-edge bits), `Lower.unique_bipartite_detection_lower_std` (value oracle, `N^{19/18}/(2·10⁴⁸) ≤ t`) | As in the paper, with the queries restricted to the cross-edge bits, the adjacency queries that are not known zeros for a public bipartition; with the full adjacency oracle, `Plain.unique_bipartite_detection_lower_plain_offDiag` (standard model, below) |
| Theorem 1, first claim: `N`-vertex graphs, adjacency-matrix oracle, success at least `2/3` on every graph, at least `N^{19/18}/10⁴⁸` queries | `Lower.adjRead`, `Lower.bipEmb`, `Lower.liftBip`, `Lower.crossIdx`, `Lower.adjRead_liftBip`, `Lower.hasFourCycle_map_iff`, `Lower.detection_lower` (`N^{19/18}/10⁴⁸ ≤ t` for `N ≥ 10⁴⁵`, XOR oracle), `Lower.detection_lower_std` (value oracle, `N^{19/18}/(2·10⁴⁸) ≤ t`) | As in the paper (a decider correct on every graph restricts, with the same query count, to a decider for the bipartite promise problem, whose inputs are graphs on `Fin N` with the parts `{0, …, N/2 − 1}` and `{N/2, …, N − 1}`) |

The charging in the proof of Lemma 20 (`∑_w m_w ≤ 3n` for `𝒜` and `2n²` for `𝓑_u`, `𝓑_v`) is
not stated separately: it enters when the sums are assembled in `Lower/RectangleSums.lean` (sums
of `‖F_C D_i f‖²` at most `3n` times the star bound for `𝒜` and `2n²` times it for `𝓑_u`,
`𝓑_v`).

**Constants of Theorem 1.** The planted finding bound holds with `K = finalConst qbK₁ qbK₂ =
320·10¹² + 32·24!·10⁶⁰ ≈ 1.99·10⁸⁵` (`√K ≤ 5·10⁴²`), from `qbK₁ = qbK₂ = 10¹²` and the tail
constant `2·24!·10⁴⁸`. With `n = N/2 ≥ 5·10⁴⁴`, the verifier cost `4` is absorbed and
`N ≤ 3n`, `3^{19/18} ≤ 4` give `N^{19/18}/10⁴⁸ ≤ t` for `N ≥ 10⁴⁵`. The plan's recipe,
`N₀ = 2 max(n₀, ⌈80√K⌉)` and `C = 26880·3^{19/18}√K`, gives about `7.1·10⁴⁴` and `3.8·10⁴⁷`,
below the round values used.

## The log-free upper bound

This section maps the upper bound, Theorem 2 of [4C] and its §8, to the Lean code. Theorem 2 is
formalized as `Upper.detection_upper` / `Upper.detection_upper_std` (all graphs) and
`Upper.detection_upper_rms` / `Upper.detection_upper_rms_std` (degree promise), with the explicit
constant `K = Upper.upperConst = 8192(1 + √55)`; `Upper.x` is
`QuantumQueryProblems.FourCycle.Upper.x`. The plan is [`UPPER_BOUND_PLAN.md`](UPPER_BOUND_PLAN.md).

- Both bounds use the same read and answer, `Lower.adjRead` and `Lower.fourCycleAnswer`
  (`FourCycle/Basic.lean`; the upper-bound plan's `Triangle.Lower.adjRead` is the same
  definition). "Bounded-error quantum query complexity" is the library's `qQueryOn` (value oracle)
  or `xorQQueryOn` (XOR oracle) at error `1/3`: the least query count of a single algorithm on a
  finite workspace, chosen before the input, correct with probability at least `2/3` on every
  input of the domain. `Upper.exists_queryCount_upper` and `Upper.exists_queryCount_family` exhibit
  the algorithm, so the bounds are not the junk value of an empty set.
- The dual adversary bound of [4C] (Theorem 10, the vector form of Reichardt's Lemma 2.1) is the
  library's promise dual
  (`DualPairOn`, `HasDualOn`) with its extraction `exists_algorithm_of_dualPairOn_uniform`
  (error `1/16` with at most `8192(1 + c)` queries for a dual of cost `c`).

| [4C] | Lean | Class |
| --- | --- | --- |
| Lemma 3: a graph contains a four-cycle iff two distinct vertices have two distinct common neighbors | `hasFourCycle_iff_commonNeighbors`, `commonNeighbors_subsingleton`, `Upper.hasFourCycle_iff_exists_posPair`, `Upper.card_inter_nbrs_le_one` | As in the paper (the four-vertex definition of the lower bound is kept, and the paper's characterization is proved equivalent) |
| Theorem 10 (dual adversary bound): vectors `a_{x,e}`, `b_{y,e}` with `∑_{e : x_e ≠ y_e} ⟨a, b⟩ = 1` give `O(√(C₀C₁))` queries, by reciprocal rescaling | Library `exists_algorithm_of_dualPairOn_uniform` (the extraction); the library's general vector form `hasDual_of_oriented` is for total functions | Not formalized in this form, and not used: the formal proof derives Theorem 28 directly |
| §8.1, extended learning graphs (from [CLM, Definitions 3.1 and 3.2]) and Theorem 28 ([CLM, Theorem 3.3]): complexities `C₀(x) ≤ C₀`, `C₁(y) ≤ C₁` give `O(√(C₀C₁))` queries | Library `ExtLearningGraph`, `ExtLearningGraph.sum_cut` (the flow identity of the proof), `ExtLearningGraph.hasDualOn` (a promise dual of cost `√(C₀C₁)`), with the extraction `exists_algorithm_of_dualPairOn_uniform` | Proved for promise problems directly through the library's arc systems (`ArcSystem`), not through Theorem 10. Weaker hypotheses: the graph need not be acyclic, the flow need not be nonnegative, and an arc may load an index already in its tail's label |
| §8.2, "The learning graph": row vertices `(v, D)`, continuation vertices `(v, S, u, D)`, row arcs `(v, w)` and continuation arcs `(v, S, u, w)`, their labels, and the arcs a graph visits | `Upper.Vtx`, `Upper.Arc`, `Upper.Arc.tail`, `Upper.Arc.head`, `Upper.Arc.edge`, `Upper.Vtx.label`, `Upper.label_head`; visits through the query nodes `Upper.Node`, `Upper.Arc.node`, `Upper.NegVisits`, `Upper.PosVisits` (with `Upper.rowOf`, `Upper.nbrs`, `Upper.maskRow`, `Upper.onesBefore`) | Lean's row arcs include `w = v` (the diagonal pair, always `0`); its continuation arcs range over all `S`, `u`, `w`, with a dead end (`Upper.Vtx.dead`) after each arc with `w ∉ S \ {u}`; no graph visits the extra arcs, so their weights are `0`. A graph reads its weights on an arc at the node where it crosses the arc (`Upper.Arc.node`): the arc with the graph's answers before it |
| §8.2, "Weights and flows" and Lemma 29 (The learning graph): consistency, the path of `H` as a unit flow from the root, and its end as a sink | `Upper.weight`, `Upper.negPay`, `Upper.negArcWeight`, `Upper.posArcWeight`, `Upper.posPath`, `Upper.pathOf`, `Upper.upperGraph` (built by the library's `ExtLearningGraph.ofPaths`); `Upper.node_eq_and_negVisits_iff_of_agree` (consistency), `Upper.mem_posPath`, `Upper.posPath_nodup`, `Upper.posPath_isChain`, `Upper.posPath_start` (the flow), `Upper.posPath_cert` (the sink) | As in the paper; the flow is the indicator of a duplicate-free path from the root |
| §8.2, row weights `w₀ = h(k) = (λ+k)(λ+k+1)/λ`, `w₁ = N`; Lemma 30(a), (b): positive row at most `2`, negative row at most `N h(d_v) + N d_v` | `Upper.hW`, `Upper.weight`, parts of `Upper.posCost_le` and `Upper.negCost_le` | As in the paper |
| §8.2, continuation weights `w₀ = 1`, `w₁ = max(1, \|S\|)`; Lemma 30(a), (b): positive continuation at most `3`, so `C₁ ≤ 5`; negative continuation at most `2d_v` | `Upper.posCost_le` (`≤ 5`), part of `Upper.negCost_le` | As in the paper |
| Lemma 30(c), (d): `h(k) ≤ 4(λ + k²/λ)`, `λ = D`, Cauchy–Schwarz, `C₀ = 11N²D` | `Upper.hW_le`, `Upper.negCost_le` (`∑_v (N h(d_v) + 3N d_v)`), `Upper.negCost_le_rms` (`≤ 11N²D`); the complexities as sums over query nodes: `Upper.sum_negArcWeight`, `Upper.sum_posComplexity`, `Upper.sum_negCoef_sq`, `Upper.sum_posCoef_sq` | As in the paper |
| Theorem 2, second claim: `∑_v d_v² ≤ ND²` on every graph without a four-cycle gives `O(N√D)` | `Upper.exists_queryCount_family`, `Upper.detection_upper_rms` (`2K·N·√D` XOR queries), `Upper.detection_upper_rms_std` (`K·N·√D` value queries) | Explicit constants (positive inputs unrestricted) |
| Lemma 31 (Degree moment): `∑_v d_v² ≤ 2N(N−1)`, counting the triples `(v, a, b)` with `a, b ∈ N(v)` | `Upper.sum_degree_sq_eq` (ordered walks of length two), `Upper.sum_degree_sq_le` | As in the paper |
| Theorem 2, first claim: `O(N^{5/4})`, with `D = √(2N)` | `Upper.exists_queryCount_upper`, `Upper.detection_upper` (`2K·2^{1/4}·N^{5/4}` XOR queries), `Upper.detection_upper_std` (`K·2^{1/4}·N^{5/4}` value queries) | Explicit constants |
| Proof of Theorem 2: without graphs of both kinds, the constant answer needs no query (graphs on fewer than four vertices) | `Upper.not_hasFourCycle_of_lt_four` (the constant answer, zero queries) | As in the paper |
| Remark 32 (the learning graph is tight) | — | Not formalized (a remark, not used by Theorem 2) |

## The standard XOR model

[4C] counts queries (§3.1) to the standard XOR oracle `|e, b⟩ ↦ |e, b ⊕ x_e⟩` on the pairs of
distinct vertices. The endpoints above use the library's oracle model instead: its XOR oracle has an
idle query index and a blank answer, on which it acts as the identity, and the bounds on all graphs
read them through `Sym2 (Fin N)`, which contains the diagonal pairs (they read `0`). Two pieces
close this gap. The library defines the standard model and proves it equivalent to its own XOR
model, in `Quantum/PlainOracle.lean` and `Quantum/PlainSimulation.lean`; in the first four rows
`Plain.x` is `QuantumQueryComplexity.Plain.x`. `FourCycle/PlainEndpoints.lean` applies the
equivalence to both endpoints; in the last two rows `Plain.x` is
`QuantumQueryProblems.FourCycle.Plain.x`.

| Statement | Lean | Class |
| --- | --- | --- |
| The standard model: basis `ι × Bool × W`, oracle `\|i, b, w⟩ ↦ \|i, b ⊕ a i, w⟩`, algorithms, error and query complexity | `Plain.PBasis`, `Plain.plainOracleMat`, `Plain.PAlg`, `Plain.PAlg.state`, `Plain.PlainComputesWithErrorOn`, `Plain.PlainQueryCounts`, `Plain.plainQQueryOn` | Library definitions (as in the paper) |
| A standard-model algorithm is a library algorithm with the same queries and output distribution | `Plain.PAlg.toXor`, `Plain.qProb_toXor_state`, `Plain.xorComputes_toXor` | Library (the unitaries act on the sector `(some i, some b, w)` and as the identity elsewhere) |
| A library XOR-model algorithm is simulated in the standard model with the same number of queries | `QuantumQueryComplexity.QAlg.toPlain`, `Plain.qProb_toPlain_state`, `Plain.plainComputes_toPlain` | Library (the plain register is parked at an index `i₀` with answer `(\|0⟩ + \|1⟩)/√2`; an involutive permutation around each query moves `(some i, some b)` into it, so idle and blank queries become harmless plain queries) |
| The two models have the same query counts and complexities, for a nonempty index type | `Plain.plainQueryCounts_eq`, `Plain.plainQQueryOn_eq` | Library |
| [4C] Theorem 1 in the standard model, indices = pairs of distinct vertices | `Plain.OffDiag`, `Plain.offRead`, `Plain.detection_lower_plain` (`N^{19/18}/10⁴⁸ ≤ t` for `N ≥ 10⁴⁵`), `Plain.unique_bipartite_detection_lower_plain` (cross-edge bits, at most one four-cycle), `Plain.unique_bipartite_detection_lower_plain_offDiag` (the same promise with the full oracle on the pairs of distinct vertices of `Fin N`) | Same constants as the XOR endpoints |
| [4C] Theorem 2 in the standard model | `Plain.exists_plain_upper`, `Plain.detection_upper_plain` (`2K·2^{1/4}·N^{5/4}`), `Plain.detection_upper_rms_plain` (`2K·N·√D`) | Same constants as the XOR endpoints; for `N ≥ 2`, where the index type is nonempty (for `N ≤ 1` the standard model has no basis states) |

## The `Ω(N^{13/12})` lower bound of [Ta]

This section maps the `Quadratic` part of the `FourCycle` target to The-Anh Ta,
*Ω(N^{13/12}) Quantum Query Lower Bound for Four-Cycle Detection*, manuscript, 29 December 2026
(abbreviated [Ta]; numbers refer to that version). Its Theorem 1 is formalized as
`Quadratic.detection_lower` (every graph on `Fin N`) and
`Quadratic.unique_bipartite_detection_lower` (public bipartition, at most one four-cycle), each
with a value-oracle version and restatements in the standard XOR model, for `N ≥ 10²⁰` with
`N^{13/12}/10¹² ≤ t`, and in the paper's own form as `Quadratic.theorem_1` and
`Quadratic.theorem_1_bipartite`. `Quadratic.x` is `QuantumQueryProblems.FourCycle.Quadratic.x`
(the endpoint module `Quadratic/Main.lean`). The plan is
[`LOWER_BOUND_13_12_PLAN.md`](LOWER_BOUND_13_12_PLAN.md); all nine milestones are done. The
endpoints are restated in full in
[`Test/QuadraticEndpoints.lean`](QuantumQueryProblems/FourCycle/Test/QuadraticEndpoints.lean), and
`Test/Axioms.lean` audits every declaration. The `Ω(N^{19/18})` endpoints above are unchanged. For
large `N` the new bound is the stronger one: `Test/QuadraticEndpoints.lean` checks
`N^{19/18}/10⁴⁸ ≤ N^{13/12}/10¹²` for every `N ≥ 1`.

**The model** is that of [4C] (above), unchanged: the read `Lower.adjRead`, the answer
`Lower.fourCycleAnswer`, the promise `Lower.PromisedBip`, error at most `1/3` on every input of the
domain, on any finite workspace. [Ta, §3] counts queries to the standard XOR oracle; the `_plain`
restatements use the library's standard model (section "The standard XOR model" above). [Ta]
keeps the laws and the density of [4C], which are reused: `negDist` (`µ`), `posDist` (`ν_C`,
written `µ_C` in [4C]), `posMix` (`ν`, with `ν(C, y) = ν_C(y)/M` for the number `M` of
rectangles, written `µ⁺` in [4C] and in the Lean docstrings) and `qOf n` (`p = n^{-2/3}/100`).

**Changes of proof.** The statement is formalized as in [Ta], with explicit constants. The proof
departs from [Ta] in four places (plan, §4).

1. *The averaging operator* (Route R, plan §4.1). [Ta] averages with the heat semigroup
   `S_C(T) = e^{−TH_C}` at `T = n^{-1/4}` and, in Section 7, moves differences through it by time
   integration: the Duhamel formula (32), the energy identity (33), the Grönwall-type estimate
   (34), integration by parts and Cauchy–Schwarz in time. The formalization uses the resolvent
   `F_C = (I + H_C/R)⁻¹` of the same four stars at `R = 1/T = n^{1/4}` (`rectAvg n q R C` of [4C]),
   with algebraic proofs: the exact identity `[B, F] = R⁻¹F[H, B]F` with an absorption at
   `R² ≥ 12` in place of (32)–(34); the exact query error `[Qₑ, F_C] = (w_C(e)/R)F_C Kₑ F_C` in
   place of the equation (39); and the first-difference energy at the final time in place of the
   time integral (38). The comparison map is `(Υf)_C = T_C F_C f` (`Quadratic.upsilon13`). At the
   final time and the parameters (7), the main coefficient of each estimate used has the power of
   `n` of [Ta]'s estimate at `t = T`.
2. *The final step* (plan §4.2). [Ta, §8.3] applies Lemma 2 (the comparison of decision algorithms,
   with the absolute row bound `17` of `U`) after majority amplification to error `10⁻⁴`. The
   formalization uses the library's comparison theorem for finders (`theorem_4_1` and
   `theorem_4_1_std`, [CGZ, Theorem 4.1]) with the four-query verifier `rectVerifier` and the
   masked finder of [4C] (`maskedFinder_successProbOn`: `672t` value queries, success at least
   `49/4096`), which turns a decider into a finder. This gives the factor `1344t + 4` of
   `Quadratic.promised_square_bound`. Lemma 2 is not formalized (Decision D5); it also needs
   `α, β ≥ 0`, which the paper leaves implicit (plan, §3).
3. *Interactions and the degree tail* (plan §4.3). [Ta] counts interactions with `Λᵢⱼ` (the
   permitted settings of `(xᵢ, xⱼ)` are exactly `{00, 10, 01}`), with `Δ = ⌈8np⌉`, `d = 3Δ²` and
   `b = 2n exp(−(8 log 8 − 7)np)`, and collects the exceptional terms in `ρ = n⁴√b` (12) and the
   normalization (28). The formalization uses the library's interaction indicator
   `A_{ij} ≥ Λᵢⱼ` (`CondBern.Interact`) with the counts of [4C] (`D = dThr n q = ⌈4np⌉`,
   `d = 6D²`) and its tail `negDist_probOf_maxDegIn_gt` (`2n exp(−(4 log 4 − 3)np)`). Neither `ρ`
   nor (28) is formed: every bound is homogeneous, `a‖f‖² + c‖f‖∞²` with an explicit exceptional
   coefficient `c`, a polynomial in `n` times `b`, and the tail `b ≤ n^{-20}` for `n ≥ 10¹⁹`
   (`Quadratic.tail_le13`) takes the place of [Ta]'s `ξ = n^{-20}`.
4. *Explicit constants* (plan §4.4). Every `≲` of the estimates of [Ta] that Route R uses is a
   stated numeral; the estimates it replaces, such as the time integrals of Section 7 (in (36),
   (37) and (38)), are not formalized. The comparison criterion has `K₁ = 2·10⁹` and
   `K₂ = 10¹¹`, and the endpoints `N₀ = 10²⁰` and `a = 10⁻¹²`.

| [Ta] | Lean | Class |
| --- | --- | --- |
| §3, the model: the XOR oracle `O_x\|e, b, w⟩ = \|e, b ⊕ x_e, w⟩` on the entries of the adjacency matrix, an unrestricted workspace, an output bit | the library's algorithms `QAlg` with the XOR oracle on `Sym2 (Fin N)` (an idle query index and a blank answer) and its standard model `PAlg` on `Plain.OffDiag N` (section "The standard XOR model"); every finite workspace | As in the paper (the two models have the same query counts) |
| Lemma 2 (Decision comparison), its conclusion (6) with the absolute row bound `17`, and the majority amplification of §8.3 | — (its hypothesis (5) is the library's `CompBound`, below) | Not formalized, not used (change 2) |
| §4.1, the laws `π`, `µ`, `ν_C` and `ν(C, y) = ν_C(y)/M` (`µ_C` and `µ⁺` in [4C]); Lemma 3 (Domination) | `prior`, `negCB`, `negDist`, `posDist`, `posMix` (of [4C]); the library's `CondBern.probOf_le_prior` | As in [4C] (reused) |
| Lemma 4 (Mass on a planted exterior): `(z, J)` is negative for `J ⊊ C`; `µ(G_C) ≥ 1 − 4(n − 2)²p³ − 4(n − 2)p²`; `ν_C(z, C) = r_C µ(z, ∅)` with `r_C = (1 − p⁴)/((1 − p)⁴µ(G_C)) = O(1)` | `mass_pos_negDist_setC`, `one_sub_le_probOf_plantOK`, `posDist_mass_eq`, `rC_eq`, `rC_le` (`r_C ≤ 17` when `np ≥ 1` and `1000n²p³ ≤ 1`) (of [4C]) | As in [4C] (reused): the planting bound is stated with `n − 1` in place of `n − 2`, which suffices, and `O(1)` is `17` |
| (7): `p = n^{-2/3}/100` and `T = n^{-1/4}` | `pOf`, `qOf` (of [4C]) and `Quadratic.R₁₃` (`R = 1/T = n^{1/4}`); the hypotheses of the query bound at these parameters: `one_le_n_mul_p`, `thousand_mul_le` (`n ≥ 10⁶`), `Quadratic.one_le_R₁₃`, `Quadratic.R₁₃_le`, `Quadratic.twelve_le_R₁₃_sq` (`R² ≥ 12` for `n ≥ 144`), `Quadratic.n_mul_p_sq_le_R₁₃_cube` (`(np)² ≤ R³`) | As in the paper (with `R = 1/T`, change 1) |
| (2): `T_C`, with the coefficients `3`, `−2`, `1` on `∅`, the four slots and the six pairs of `C`; `∂ᵢⱼ` | `Quadratic.fSet`, `Quadratic.mixDiff`, `Quadratic.mixDiff_pair`, `Quadratic.elevenMap`, `Quadratic.wvec_elevenMap_mul`, `Quadratic.elevenMap_mul_eq` | As in the paper |
| Lemma 5 (Local differences): `‖g₀‖² ≤ r_C‖g‖²`, `‖∂ᵢg‖² ≤ (r_C/p)‖Dᵢg‖²` and `‖∂ᵢⱼg‖² ≤ (r_C/p²)‖DⱼDᵢg‖²`, also with `i, j` reversed | `jNormSq_fZero_le`, `jNormSq_fOne_sub_fZero_le` (of [4C]); `Quadratic.jNormSq_mixDiff_le`, `Quadratic.jNormSq_mixDiff_le'` (both orders of the differences) | As in the paper |
| Proposition 6: `T_C` preserves constants; (8); (3) and (9) | `Quadratic.elevenMap_mulVec_ket`; `Quadratic.jNormSq_elevenMap_mul_le_diff` and `Quadratic.jNormSq_elevenMap_mul_le` ((8), constant `11r_C`, for any orientation of the pairs); `Quadratic.phaseComm_elevenMap_of_not_mem`, `Quadratic.phaseComm_elevenMap_mul_of_mem` ((3)) and `Quadratic.jNormSq_phaseComm_elevenMap_mul_le` ((9), constant `12r_C/p²`) | As in the paper; the absolute row sum `17` is not formalized (only Lemma 2 uses it) |
| Lemma 7 (Two-slot estimates): `Zᵢ = Dᵢ − Xᵢ` with `‖Zᵢ‖ ≤ √p`; `[Dᵢ, Dⱼ]` vanishes off `Λᵢⱼ`, (10) and (11) | `Quadratic.xOp`, `Quadratic.zOp`, `Quadratic.zOp_mul_self`, `Quadratic.zOp_sq_le`, `Quadratic.infNormSq_zOp_mul_le`, `Quadratic.condDiff_comm_zOp_sq_le`, `Quadratic.commute_xOp_condDiff`, `Quadratic.condDiff_comm_zOp_of_ne`; for (10) and (11) the library's `CondBern.lemma_4_3` and `diffComm_sq_le_interactOp` | As in the paper, for any conditioned Bernoulli law, with `A_{ij}` in place of `Λᵢⱼ` (change 3) |
| (12), Lemma 8 (Counting interactions) and (13) | `Quadratic.InteractionBound` (weights `w ≥ 0` of total at most `W`, an event `G` failing with probability at most `b`, `∑_{j≠i} wⱼA_{ij} ≤ d` on `G`, `d ≤ W` and `pd ≤ 2/5`), `Quadratic.interactionBound_hC` (for `H_C`: `W = 4n`, `G` the event that every degree is at most `D = dThr n q = ⌈4np⌉`, `d = 6D²`, and `b` any bound on `µ(Gᶜ)`, such as the tail `negDist_probOf_maxDegIn_gt` of [4C]), `Quadratic.InteractionBound.mono`; (13): `Quadratic.sum_jNormSq_interactOp_le` (`∑_{j≠i} vⱼ‖A_{ij}h‖² ≤ d‖h‖² + Wb‖h‖∞²` for `0 ≤ v ≤ w`) | Change of proof 3 |
| Lemma 9 (Single and summed commutators): (14), (15), (16) | `Quadratic.jNormSq_varOp_comm_condDiff_le_sum` (the first step of (16)), `Quadratic.jNormSq_varOp_comm_condDiff_le` and `Quadratic.jNormSq_varOp_comm_condDiff_le'` ((14)), `Quadratic.sum_jNormSq_varOp_comm_condDiff_le` ((15)) | As in the paper, with explicit constants (the library's private [CGZ, (4.29)] and its helper are copied, Decision D4) |
| Lemma 10 (Two differences): (17), (18), (19) | `Quadratic.energy_zOp_mul_le` ((18)), `Quadratic.varOp_comm_condDiff_mul_condDiff` ((19)), `Quadratic.xOp_comm_varOp_comm`, `Quadratic.jNormSq_xOp_comm_varOp_comm_le`, `Quadratic.jNormSq_zOp_comm_varOp_comm_le`, `Quadratic.jNormSq_condDiff_comm_varOp_comm_le`, `Quadratic.jNormSq_varOp_comm_condDiff_mul_condDiff_le` ((17), squared) | As in the paper (squared form, explicit constants) |
| Lemma 11 (Commutators of the query phase): (20) | the library's `recordComm_sq_le`, `condDiff_comm_recordComm_sq_le`; `Quadratic.condDiff_comm_condDiff_comm_recordComm_sq_le` | As in the paper |
| §6, `L_u`, `H_C`, `w_C`; §6.1, `F_H(t) ⪯ F_L(t)` and (21) | `starOp`, `rectOp`, `rectOp_eq_sum_starOp`, `hC` (of [4C]); the library's `lemma_4_2` and `resolvent_le_resolvent`; `Quadratic.resolvent_mul_mul_resolvent_le_resolvent`, `Quadratic.conjTranspose_mul_resolvent_mul_le`, `Quadratic.energy_resolvent_le_re_jInner`, `Quadratic.jNormSq_varOp_mul_resolvent_le`, `Quadratic.energy_resolvent_le`, `Quadratic.jNormSq_resolvent_mul_le_re_jInner` | As in the paper, with `R = 1/t` |
| Lemma 12 (Resolvent sums): (22) and (23) | (22): `Quadratic.sum_jNormSq_resolvent_condDiff_le` (`∑ᵢ wᵢ‖F Dᵢg‖² ≤ 3E_H(Fg) + (32p²W³b/R²)‖g‖∞²`); (23) for a single star `H = L_u`, the only case used (in Lemma 15): `starAvg_block` of [4C] | As in the paper ((23) as in [4C]) |
| (25) and Lemma 13 (Partial stars), (24) | (25): `Quadratic.jNormSq_varOp_partial_le`; Lemma 13 for the resolvent: `Quadratic.jNormSq_resolvent_le_partial` (`‖F_H v‖² ≤ 5‖F_L v‖² + (4pW²b/R²)‖v‖∞²` for any weights `0 ≤ l ≤ w` of `L`) | Change of proof 1 (the resolvent `F_H` in place of `S_C(t)`, with the same proof) |
| §6.2, Definition 14 (Admissible family) | `Quadratic.AdmFamily`, `Quadratic.AdmFamily.sum_le_sum_star`, `Quadratic.AdmFamily.sum_fst_le`, `Quadratic.AdmFamily.card_le` (`\|J\| ≤ n²`) | As in the paper |
| Lemma 15 (Joint smoothing before commuting): (26), (27) | (26): `Quadratic.sum_jNormSq_rectAvg_condDiff_condDiff_le` (`∑_J ‖F_C DⱼDᵢf‖² ≤ 45R²‖f‖² + 11000n⁴b‖f‖∞²`); (27): `Quadratic.sum_re_jInner_rectAvg_condDiff_le`, `Quadratic.sum_jNormSq_rectAvg_condDiff_le` | Change of proof 1 (for `F_C` at the final time) |
| §7.1, `P_r`, `E_r`, the normalization (28), and (29)–(34) | `Quadratic.famNormSq` (`P₀²`), `Quadratic.famDiffSq` (`P₁²`), `Quadratic.famMixSq` (`P₂²`), `Quadratic.famEnergy` (`E₀`), `Quadratic.famDiffEnergy` (`E₁`), each summed over the triples of an admissible family; in place of (29)–(34), the moving rule `Quadratic.famNormSq_rectAvg_le`, `Quadratic.famEnergy_rectAvg_le`, `Quadratic.famDiffSq_rectAvg_le`, `Quadratic.famDiffEnergy_rectAvg_le`, `Quadratic.famMixSq_rectAvg_le` (the families `y_C = F_C z_C` in terms of `z`, from `[B, F] = R⁻¹F[H, B]F` and Lemmas 9 and 10) | Change of proof 1 (algebraic, at the final time); (28) is not formed (change 3) |
| Proposition 16 (35), (36), with (37) and (38) | `Quadratic.famNormSq_smoothed_le` ((37): `P₀(h)² ≤ n²‖f‖²`), `Quadratic.famEnergy_smoothed_le` (`E₀(h) ≤ (R/4)n²‖f‖²`, in place of the time integral in (37)), `Quadratic.famDiffSq_smoothed_le` ((35) at `t = T`: `P₁(h)² ≤ 26nR‖f‖² + 520n⁴b‖f‖∞²`), `Quadratic.famDiffEnergy_smoothed_le` (`E₁(h) ≤ 16nR²‖f‖² + 200n⁴b‖f‖∞²`, in place of (38)), `Quadratic.famMixSq_smoothed_le` ((36) at `t = T`: `P₂(h)² ≤ 2000R²‖f‖² + 120000n⁴b‖f‖∞²`), for `h_C = F_C f` | Change of proof 1: the bounds at `t = T`, without the time integrals. The Lean bounds are homogeneous; their main coefficients have [Ta]'s orders at (7) (`26nR = 26n^{5/4}` for `P₁²`, `2000R² = 2000n^{1/2}` for `P₂²`), and under the normalization (28) and `b ≤ n^{-20}` they give `P₂(h(T))² ≤ 122000n^{1/2}` |
| §7.3, (39), (41) and Proposition 17 (40) | `Quadratic.queryErr`, `Quadratic.queryErr_eq` (`q_C = [Qₑ, F_C]f = (w_C(e)/R) F_C Kₑ F_C f`, where `w_C(e)` is `hC C e`); (41): `Quadratic.famNormSq_recordComm_le`, `Quadratic.famDiffSq_recordComm_le`, `Quadratic.famMixSq_recordComm_le`; (40): `Quadratic.famNormSq_queryErr_le`, `Quadratic.famDiffSq_queryErr_le`, `Quadratic.famMixSq_queryErr_le` | Change of proof 1 (the exact commutator in place of (39); the powers of (40) at the final time) |
| §8.1, `𝒜`, `𝓑_u`, `𝓑_v`; Lemma 18 (Families for a fixed query) and Table 2 | `rectThrough`, `oneEndRow`, `oneEndCol` (of [4C]); `Quadratic.throughFamily`, `Quadratic.oneEndRowFamily`, `Quadratic.oneEndColFamily` (three families for `𝒜`, `6n` for each of `𝓑_u`, `𝓑_v`), `Quadratic.throughFamily_mem`, `Quadratic.oneEndRowFamily_mem`, `Quadratic.oneEndColFamily_mem` (no pair contains `e`); the orders `Quadratic.throughOrder`, `Quadratic.rowOrder`, `Quadratic.colOrder` and the identities `Quadratic.sum_throughFamily_pairs`, `Quadratic.sum_oneEndRowFamily_pairs` | As in the paper |
| §8.2, the map `U` and the split (45) | `Quadratic.upsilonOf`, `Quadratic.upsilon13` (`(Υf)_C = T_C F_C f`), `Quadratic.upsilon13_mulVec_ket`, `Quadratic.jNormSq_phaseComm_upsilonOf`; `Quadratic.phaseComm_elevenMap_rectAvg`, `Quadratic.phaseComm_elevenMap_rectAvg_mul`, `Quadratic.phaseComm_elevenMap_rectAvg_eq_zero` | Change of proof 1 (`F_C` in place of `S_C(T)`) |
| (47), (48), (49) and Table 3 | `Quadratic.sum_rectThrough_phaseComm_le` (`𝒜`: (47) and (48)), `Quadratic.sum_oneEndRow_phaseComm_le` and `Quadratic.sum_oneEndCol_phaseComm_le` (`𝓑_u`, `𝓑_v`: (49)) | As in the paper, with explicit coefficients (module docstring of `Quadratic/QueryBound.lean`) |
| Proposition 19 (Simultaneous query estimate), (46) | `Quadratic.queryBound13`: the library's `CompBound` ([CGZ, (4.1)], the hypothesis (5) of Lemma 2) for `upsilon13`, for every finite workspace, with `α = alpha13 qb13K₁ n q R = (K₁/M)(R²/p² + n³p/R² + n²/R)` and `β = beta13 qb13K₂ n b = K₂n⁷b/M`, `K₁ = 2·10⁹`, `K₂ = 10¹¹` | As in the paper, in the homogeneous form of change 3 |
| §7.1 and §8.3: the tail `ξ = n^{-20}` from (12); `α = Kn^{-13/6}`, `β = n^{-10}α` | `Quadratic.tail_le13` (`b ≤ n^{-20}` for `n ≥ 10¹⁹`), `Quadratic.alpha13_add_beta13_le` (`α₁₃ + n²β₁₃ ≤ (16(10⁴ + 2)K₁ + 16K₂)n^{-13/6}` for `K₁, K₂ ≥ 0`), `Quadratic.quadConst` (`3.21664·10¹⁴`), `Quadratic.sqrt_alpha13_add_beta13_le`, `Quadratic.sqrt_quadConst_le` (`√quadConst ≤ 2·10⁷`) | Change of proof 3 (here `n²β₁₃ ≤ 16K₂n^{-15}`) |
| §8.3, no counterpart in [Ta]: the planted finding bound, the formalization's replacement for Lemma 2 | `Quadratic.finding_bound13`, `Quadratic.finding_bound13_std` (`√σ ≤ (t + 4)√(α₁₃ + n²β₁₃)`, resp. `(2t + 4)`), `Quadratic.finding_bound13_params`, `Quadratic.finding_bound13_params_std` (`√σ ≤ (t + 4)√quadConst·n^{-13/12}`, resp. `(2t + 4)`, for `n ≥ 10¹⁹`) | Change of proof 2 |
| §8.3, proof of Theorem 1: Lemma 2 at `ε = 10⁻⁴`, so `q = Ω(n^{13/12})` | `Quadratic.promised_square_bound` (a `t`-query XOR decider on `Promised n` gives `7/64 ≤ (1344t + 4)√quadConst·n^{-13/12}` for `n ≥ 10¹⁹`) | Change of proof 2 (the masked finder and the finding bound in place of Lemma 2 and amplification) |
| §8.3: `n = ⌊N/2⌋`, an isolated vertex in the larger part for odd `N`, queries inside a part read known zeros, and an algorithm correct on all graphs is correct on the promised subclass | `Lower.padIdx`, `Lower.promised_of_bip`, `Lower.liftBip`, `Lower.crossIdx`, `Lower.adjRead_liftBip`, `Lower.hasFourCycle_map_iff` (of [4C]) | As in the paper (the transport of [4C], reused) |
| Theorem 1, second claim: a known bipartition of sizes `⌊N/2⌋`, `⌈N/2⌉` and at most one four-cycle | `Lower.PromisedBip`; `Quadratic.unique_bipartite_detection_lower` (`N^{13/12}/10¹² ≤ t` for `N ≥ 10²⁰`, XOR oracle on the cross-edge bits), `Quadratic.unique_bipartite_detection_lower_std` (value oracle, `N^{13/12}/(2·10¹²) ≤ t`), `Quadratic.unique_bipartite_detection_lower_plain`, `Quadratic.unique_bipartite_detection_lower_plain_offDiag` (the full adjacency oracle on the pairs of distinct vertices of `Fin N`), `Quadratic.theorem_1_bipartite` (some `a > 0` and `N₀`) | As in the paper, with explicit constants; the main forms query the cross-edge bits, the adjacency queries that are not known zeros for a public bipartition |
| Theorem 1, first claim: `N`-vertex graphs, error at most `1/3` on every graph, at least `aN^{13/12}` adjacency-matrix queries for `N ≥ N₀` | `Quadratic.detection_lower` (`N^{13/12}/10¹² ≤ t` for `N ≥ 10²⁰`, XOR oracle), `Quadratic.detection_lower_std` (value oracle, `N^{13/12}/(2·10¹²) ≤ t`), `Quadratic.detection_lower_plain` (standard model), `Quadratic.theorem_1` (some `a > 0` and `N₀`; the witnesses are `a = 10⁻¹²` and `N₀ = 10²⁰`) | As in the paper, with explicit constants |

**Constants of Theorem 1.** The planted finding bound holds with
`quadConst = 16(10⁴ + 2)·2·10⁹ + 16·10¹¹ = 3.21664·10¹⁴` (`√quadConst ≤ 2·10⁷`), from the
constants `qb13K₁ = 2·10⁹` and `qb13K₂ = 10¹¹` of the query bound, for `n ≥ 10¹⁹`, a threshold set
by the degree tail (`50400⁴ ≈ 6.45·10¹⁸` suffices). With `n = ⌊N/2⌋ ≥ 5·10¹⁹`, `N ≤ 3n` and
`3^{13/12} ≤ 4`, the bound of `Quadratic.promised_square_bound` gives
`N^{13/12} ≤ (5.12·10⁹/7)(1344t + 4)`, of slope `≈ 9.83·10¹¹ < 10¹²`; and `n^{13/12} ≥ 5·10¹⁹`
forces `t ≥ 2·10⁸`, which absorbs the verifier cost `4`. So `N^{13/12}/10¹² ≤ t` for `N ≥ 10²⁰`.
The plan proposed `N ≥ 10³⁰` and `N^{13/12}/10²⁴ ≤ t`; the user chose the smaller numerals
(plan, Decision D3).

**In the vocabulary of subgraph detection.** Milestone S0 of
[`SUBGRAPH_FORMALIZATION_PLAN.md`](SUBGRAPH_FORMALIZATION_PLAN.md) restates the second claim for
the pattern `C₄ = cycleGraph 4` as `Subgraph.c4_unique_bipartite_detection_lower`, with the same
constants: its promise `Subgraph.PromisedCopies (cycleGraph 4)` equals `Lower.PromisedBip`
(`Subgraph.promisedCopies_cycleGraph_four`) and its answer `Subgraph.answer (cycleGraph 4)` equals
`Lower.fourCycleAnswer` (`Subgraph.answer_cycleGraph_four`). It follows from
`Quadratic.unique_bipartite_detection_lower`, with no new proof, and `Subgraph.c4_bipLowerBound`
gives its value-oracle, standard-model and all-graph forms. It is restated in full in
[`Test/SubgraphStatements.lean`](QuantumQueryProblems/FourCycle/Test/SubgraphStatements.lean).
The other subgraph endpoints are in the section [Subgraph detection: the working
notes](#subgraph-detection-the-working-notes).

Every step of [Ta] was checked while planning (plan, §3), and Route R at the level of the plan's
Appendix B. Lemma 2 needs `α, β ≥ 0`, which the paper leaves implicit; apart from this, no
mathematical error was found. The constants hidden in `≲` are not given in [Ta]; the
formalization makes explicit those of the estimates it uses.

## Subgraph detection: the working notes

This section maps the `Subgraph` part of the `FourCycle` target to two working notes:
`subgraph-interpolation.tex` (*Proposed proof*, 30 December 2026, 11 pages) and
`high-girth-certificates.tex` (*Research draft*, 30 December 2026, 3 pages). The notes are not in
this repository; they live in `output/pdf/` beside the checkout, and page and equation numbers
refer to the versions with these SHA-256:

```
76a12c937703f368c0a3997f0710ee8712dfaa69f3a3ba1fc17f6706540af529  subgraph-interpolation.tex
a338cc0db3c7f73a5375f8946c19c89bfb6dffc5a7d826f84cef9764cf4a7df7  high-girth-certificates.tex
```

The plan is [`SUBGRAPH_FORMALIZATION_PLAN.md`](SUBGRAPH_FORMALIZATION_PLAN.md); its milestones
S0–S8 and its certificate track G1–G3 are all done, and each **Done** note there records what
landed. `Subgraph.x` is `QuantumQueryProblems.FourCycle.Subgraph.x`, `Certificates.x` is
`QuantumQueryProblems.FourCycle.Subgraph.Certificates.x`. The endpoints are restated in full in the
drivers [`Test/SubgraphStatements.lean`](QuantumQueryProblems/FourCycle/Test/SubgraphStatements.lean)
(S0), [`Test/SubgraphEndpoints.lean`](QuantumQueryProblems/FourCycle/Test/SubgraphEndpoints.lean)
(S5), [`Test/SubgraphQueryBoundD.lean`](QuantumQueryProblems/FourCycle/Test/SubgraphQueryBoundD.lean)
(S8), [`Test/CertificateGirth.lean`](QuantumQueryProblems/FourCycle/Test/CertificateGirth.lean) (G2)
and [`Test/CertificatePattern.lean`](QuantumQueryProblems/FourCycle/Test/CertificatePattern.lean)
(G3), with one driver per other milestone, and `Test/Axioms.lean` audits every declaration.

**The model.** The notes write `Q(H; n)` for bounded-error quantum adjacency queries detecting a
fixed simple graph `H` as a subgraph of an `n`-vertex graph, extra edges allowed, and say
separately that the proof applies under the promise of at most one copy, counted as an edge set
(p. 1). The formalization reads graphs as the four-cycle bounds do (`Lower.adjRead` on
`Sym2 (Fin N)`, or `Plain.offRead` in the standard model, error at most `1/3` on every input of the
domain). A graph is a yes input for `H` when it contains a copy (`Subgraph.answer`); the copies are
the distinct image edge sets of the labellings of `H` (`Subgraph.copies`). The promised instance
(`Subgraph.PromisedCopies`) has two public parts of sizes `⌊N/2⌋` and `⌈N/2⌉`: its inputs are the
bipartite graphs `bipGraph x.1` between them with at most one copy, and a decider reads only the
cross-edge bits `x.1`. `Subgraph.BipLowerBound H N L` says that every XOR decider for that instance
makes at least `L` queries. It gives the other forms: ordinary detection on all graphs on `Fin N`,
the notes' `Q(H; n)` (`Subgraph.BipLowerBound.detection`), the value oracle with the bound halved
(`.detection_std`, and `.std` on the promised inputs), the standard model (`.detection_plain`,
`.plain`), and the standard model on the pairs of distinct vertices of `Fin N`, read on the
bipartite inputs lifted to `Fin N` (`.plain_offDiag`, through `Lower.liftBip`).

**Changes of proof.** The statements are formalized as in the notes, with explicit constants for the
named patterns. The proof departs from the notes in six places.

1. *The final step* (plan, section 4 and Decision S-D1). The notes compare decision algorithms
   through (3), `ε² = α + C(n, 2)β`, on p. 2. The formalization uses the library's comparison
   theorem for finders (`theorem_4_1`, `theorem_4_1_std`, [CGZ, Theorem 4.1]) on the comparison
   bound `CompBound` (the estimate in (3)), with a masked finder and a verifier.
   `Subgraph.finding_bound`: an XOR algorithm with `t` queries that outputs the vertex set of the
   planted copy with average success `σ` on the planted law has
   `√σ ≤ (t + v²)√(sup α + ∑ β)`, the `v²` being the verifier's reads
   (`Subgraph.finding_bound_std`: `2t + v²` for the value oracle).
   `Subgraph.Host.maskedFinder_prob` turns a promised `t`-query decider into a value-oracle
   algorithm with `96(v + 2)t` queries that outputs the vertex set of the only copy with probability
   at least `(9/4)·4^{−v}`, and `Subgraph.promised_finding_bound` (with `CompBound` at the
   verifier's workspace) and `Subgraph.promised_finding_bound_of_forall` (with `CompBound` at every
   workspace) give `(3/2)·2^{−v} ≤ (192(v + 2)t + v²)√(sup α + ∑ β)`. At the parameters the
   coefficient is explicit: `√(sup α + ∑ β) ≤ √(Subgraph.squareConst H)/(κ n^{expo H 2})` at degree
   two on the square host (`Subgraph.finding_bound_quad`, `Subgraph.finding_bound_quad_std`), and
   `√(Subgraph.degConst H d)/(√(κ^d) n^{expo H d})` at degree `d` on any host with at least
   `n^v/(2^v v!)` copies (`Subgraph.finding_bound_deg`, `Subgraph.finding_bound_deg_std`), with the
   same factors `t + v²` and `2t + v²`. The two-sided decision lemma is not formalized.
   *The verifier as built* (`Subgraph.Host.copyVerifier`, `v²` reads) accepts an output `S` with
   `|S| ≤ v` whose reads contain a copy with its vertices in `S`, where the plan's verifier accepts
   only `|S| = v`. The two agree when `H` has no isolated vertices, which covers every named pattern
   and every pattern of the general theorem; which form to keep has not been decided.
2. *Hosts* (Decision S-D2). The analysis runs on an abstract host (`Subgraph.Host`): the square
   bipartite host `Subgraph.Host.square` for the named patterns, with the all-graph forms by
   restriction, and the complete host `Subgraph.Host.complete` for the general theorem.
3. *The planting exponent* is a parameter (`Subgraph.OverlapHyp`, `Subgraph.OverlapGap`), so that
   the block track can use the uniform density `(v − 2)/(v − 1)`; at `θ = (v − 2)/(m − 1)` it is the
   notes' (1).
4. *Explicit tails.* The notes' negligible errors (`n^{−ω(1)}`, the relation `≲*`) are explicit:
   each estimate carries, beside its main terms, a tail term `c‖f‖∞²` (the sup norm on the support
   of the law), with the degree tail and the moment tail `n^{−A}` of S2 in `c`. S2 expands the
   moment of `Y_i` of order `(A + 3)⌈log₂ n⌉` (`Subgraph.momentOrder A n`) where p. 3 uses
   `⌈(log n)²⌉`. The two routes fix `A` differently. At degree two (S4–S5: `Subgraph.QuadParams`,
   `Subgraph.quad_contract`) `A = 8`: moments of order `11⌈log₂ n⌉`, tails `n^{−8}`, density
   `p = κ⁴n^{−θ}`. At degree `d` (S8: `Subgraph.DegParams`) `A = 11d + 8` (`Subgraph.tailExp d`):
   moments of order `(11d + 11)⌈log₂ n⌉`, tails `n^{−(11d+8)}`, density `p = κ^{d+2}n^{−θ}`.
5. *The single-slot estimate (7)* (Decision S-D6) is CGZ (4.29) as the library states it, with the
   energy bounded by (6) (`Subgraph.jNormSq_varOp_comm_condDiff_le_of_degreeBound`), not the
   notes' proof with the stronger event `Λᵢⱼ` and the occupied pivotal count. It is weaker than
   the notes' (7): beside the term `O(pD)‖g‖²` it has the term `(1 + p)(pd)²‖D_i g‖²`, with `d` the
   interaction bound (gap g of the plan). That term carries into the first bound of (13), which
   has `3s²8^s(1 + p)(pd)²‖D_L h‖²` (`s = |L|`) beside the notes' sum over the proper sublists of
   `L`, and (14) and (15) absorb it under `12r²8^r ≤ R²`. The comparison of powers (9)–(11) is
   proved without half powers or the spectral Jensen step, with constants depending on `k`, under
   the scale conditions `ν^{k−2} ≤ R²` for (9), `ν^{k−1} ≤ R²` for (10), with
   `ν ≥ 1 + (2Λ + 2p w_max + 1)/R`, and `(1 + a/R)^{k−1} ≤ R²` for (11).
6. *Constants* (Decisions S-D3, S-D4). The named patterns have explicit numerals, fixed when each
   endpoint landed; they are below the plan's proposals (table below). The general theorem has
   existential constants.

### `subgraph-interpolation.tex`

| Notes | Lean | Class |
| --- | --- | --- |
| p. 1: `H` connected, minimum degree at least two, girth `g`, strictly 2-balanced; (1), `θ = (v − 2)/(m − 1)` and `v(J) − 2 > θ(\|J\| − 1)` for proper `J` with at least two edges; the degree `1 ≤ d ≤ g − 2` | `Subgraph.InterpHyp H d` (connected, every degree at least two, strict 2-balance as (1), `1 ≤ d`, and every set of at most `d + 1` edges spans a forest, which is `d + 2 ≤ g`: `Blocks.interpHyp_iff_girth`) | As in the notes |
| p. 1, (2): `Q(H; n) = Ω_H(n^{1 + (1 − θ)d/(2(d + 2))})` | `Subgraph.expo H d`; `Subgraph.interpolation_lower` (graphs on `Fin N` with at most one copy, read through `Lower.adjRead`: `c N^{expo H d} ≤ t` for `N ≥ N₀`) and `Subgraph.interpolation_detection_lower` (all graphs) | As in the notes, with existential `c` and `N₀` (change 6); proved on the complete host |
| p. 1, the table: `K₃,₃` at `9/8`, `C₆` at `16/15`, the Heawood graph at `17/15` (`C₄` at `13/12` is Ta's bound); p. 10, `K_{a,b}` at `d = 2` with exponent `1 + (a − 1)(b − 1)/(4(ab − 1))`, which is `11/10` at `K₂,₃` | `Subgraph.K23`, `Subgraph.K33`, `Subgraph.C6` (`cycleGraph 6`), `Subgraph.heawood`, with `InterpHyp` at `d = 2` (`K₂,₃`, `K₃,₃`) and `d = 4` (`C₆`, Heawood); strict 2-balance by kernel evaluation over bit masks (`Subgraph.Balance`, `Subgraph.heawood_gap_masks`) | As in the notes, for these four patterns; the table's `K₄` and `C₅` are not instantiated |
| p. 2, the model; (3) | `Subgraph.answer`, `Subgraph.copies`, `Subgraph.PromisedCopies`, `Subgraph.BipLowerBound`; `CompBound` and the finder route: `Subgraph.walshCoeff_vertMask`, `Subgraph.Host.copyVerifier`, `Subgraph.Host.maskedFinder_prob`, `Subgraph.promised_finding_bound` | Change 1 |
| p. 2, the proposed map `(P_C F_C^b)_C` with `b = ⌈d/2⌉`, and (4) | `Subgraph.localMap` (`P_C`), `Subgraph.upsilonS` (`d = 2`, `b = 1`) and `Subgraph.upsilonD` (`b = Subgraph.resPow d`); `Subgraph.compBound_upsilonS`, `Subgraph.queryBound_closing` (`R = D^{3/4}`: `sup α + ∑ β ≤ K_H n^{−2} D^{−1/2}`), `Subgraph.compBound_upsilonD`, `Subgraph.queryBoundD_closing` (`R = D^{(d+1)/(d+2)}`, `Subgraph.radiusD`: `sup α + ∑ β ≤ K_H n^{−2} D^{−d/(d+2)}`) | As in the notes, with explicit coefficients and tails (change 4) |
| p. 3, planting: `μ`, `ν_C`, the good exterior, the cost of planting | `Subgraph.subCB`, `Subgraph.negDist`, `Subgraph.posDist`, `Subgraph.OverlapHyp`, `Subgraph.half_le_probOf_plantOK`, `Subgraph.rC_le_four` | Change 3 |
| p. 3, (5) | `Subgraph.jNormSq_mixDiff_le` | As in the notes |
| p. 3, a uniform bound on the interactions `Y_i` | `Subgraph.yCount`, `Subgraph.OverlapGap`, `Subgraph.prefixSum_le`, `Subgraph.prior_moment_le`, `Subgraph.negDist_probOf_yCount_gt`; the degree tail `Subgraph.negDist_probOf_degIn_gt`; `Subgraph.interactionBound_vertWeight`, `Subgraph.interactionBound_vertWeight_pow` (`Quadratic.InteractionBound` for the stars, failure probability `n^{−A}`) | Change 4 (moments of order `(A + 3)⌈log₂ n⌉`) |
| p. 4, (6) | `Subgraph.energy_le_of_degreeBound`, `Subgraph.jNormSq_varOp_mul_le_of_degreeBound`, on the degree event `Subgraph.DegreeBound` | As in the notes |
| p. 4, (7) | `Subgraph.jNormSq_varOp_comm_condDiff_le_of_degreeBound` (the library's CGZ (4.29), `Quadratic.jNormSq_varOp_comm_condDiff_le`, with (6)); the `X/Z` expansion `Subgraph.wA_le_wAX`, `Subgraph.wAX_le_wA` | Change 5: the extra term `(1 + p)(pd)²‖D_i g‖²` |
| p. 5, (8), the scale | `Subgraph.radiusD`; the closing condition of `Subgraph.queryBoundD_closing` | As in the notes |
| p. 5, (9), (10), (11) | (9): `Subgraph.re_jInner_resolvent_pow_le_partial`; (10): `Subgraph.jPow_succ_le`, `Subgraph.le_jPow_succ`; (11): `Subgraph.sPow_succ_le`, and at `k = 1` from `InteractionBound` alone `Subgraph.sum_re_jInner_condDiff_resolvent_le` | Change 5 (no half powers, constants depending on `k`) |
| p. 6, the rooted-forest families, (12) and `W_A` | `Subgraph.ForestFamily`, `Subgraph.ForestFamily.sum_levSum_le`, `Subgraph.ForestFamily.sum_jNormSq_copyAvg_pow_le`; S4's admissible families as the case `r = 2` (`Subgraph.AdmFamily.toForest`) | As in the notes, with explicit constants |
| p. 7, (13) | `Subgraph.jNormSq_varOp_comm_ordProd_le` (first bound, squared, for a list `L` without repetition and weights at most `2`: the proper sublists through `Subgraph.properSum` and `Subgraph.mixConst`, and the full-list term `3s²8^s(1 + p)(pd)²‖D_L h‖²`); `Subgraph.sqrt_jNormSq_ordProd_recordComm_le` (second bound, for a list without repetition avoiding the queried slot `e`, as the notes require) | First bound: change 5 (the full-list term); second bound: as in the notes |
| p. 7, (14), (15) | (14): `Subgraph.ForestFamily.famLev_smooth_le` (the sublists of each level `t ≤ r` of the members' lists), `Subgraph.ForestFamily.sum_jNormSq_ordProd_smooth_le` (the full list of each member, for `r ≤ v`, `r ≤ 2c` and `ν^{r−2} ≤ R²`); (15): `Subgraph.ForestFamily.famLev_queryErrPow_le` (families whose lists all avoid the queried slot `e`); all under `12r²8^r ≤ R²` and `mixConst ≤ R²`; at `d = 2` (S4, Propositions 16′ and 17′ of the plan) `Subgraph.famMixSq_smoothed_le`, `Subgraph.famMixSq_queryErr_le` | As in the notes, with the term of change 5 absorbed under `12r²8^r ≤ R²` |
| p. 8, (16) | `Subgraph.phaseComm_localMap_mul_of_mem` | As in the notes |
| p. 8, counting the forest families | `Subgraph.cover_forestA`, `Subgraph.cover_forestB` (copies through a slot and copies meeting an endpoint of it), `Subgraph.card_forestIdxA_le`, `Subgraph.card_forestIdxB_le`, `Subgraph.sum_coverForest_le`; at `d = 2`, `Subgraph.cover_classA`, `Subgraph.cover_classB` | As in the notes |
| p. 8, the three costs before division by `M` | `Subgraph.alphaD_le_closing`, `Subgraph.sum_betaD_le_closing`, `Subgraph.queryBoundD_closing` | As in the notes, with explicit coefficients |
| no counterpart: the finder bounds, the parameters and the contract of the plan's section 4 | `Subgraph.finding_bound`, `Subgraph.finding_bound_std`, `Subgraph.promised_finding_bound`, `Subgraph.promised_finding_bound_of_forall`; `Subgraph.QuadParams`, `Subgraph.quad_contract`, `Subgraph.finding_bound_quad`, `Subgraph.finding_bound_quad_std`, `Subgraph.promised_square_bound_quad` (`d = 2`); `Subgraph.DegParams`, `Subgraph.deg_contract`, `Subgraph.finding_bound_deg`, `Subgraph.finding_bound_deg_std`, `Subgraph.promised_bound_deg`, `Subgraph.promised_square_bound_deg` (degree `d`) | Change 1 (the constants there), change 4 (the two routes) |
| pp. 9–11: the obstruction (17), optimality, the full interpolant, complete bipartite graphs and cliques, projective planes, the families approaching `3/2` | — (only the instances `K₂,₃` and `K₃,₃` of the complete bipartite calculation, above) | Not formalized (outside the Lean targets) |

**The named endpoints.** Each is proved as `BipLowerBound` and in the four forms of the plan's
section 2.3: the promised bipartite bound (`…_unique_bipartite_detection_lower`), all graphs on
`Fin N` (`…_detection_lower`), the value oracle with the constant doubled (`…_detection_lower_std`)
and the standard model on the pairs of distinct vertices (`…_detection_lower_plain`). The `C₄` row
is Ta's bound restated (section "The `Ω(N^{13/12})` lower bound of [Ta]").

| Pattern | Exponent | Lean names | `N₀` | `C` (XOR) | Value oracle | Plan's proposal |
| --- | --- | --- | --- | --- | --- | --- |
| `C₄` | `13/12` | `Subgraph.c4_unique_bipartite_detection_lower`, `Subgraph.c4_detection_lower`, `_std`, `_plain` | `10²⁰` | `10¹²` | `2·10¹²` | — |
| `K₂,₃` | `11/10` | `Subgraph.k23_bipLowerBound`, `Subgraph.k23_unique_bipartite_detection_lower`, `Subgraph.k23_detection_lower`, `_std`, `_plain` | `10¹¹⁰` | `10¹⁹` | `2·10¹⁹` | `10³⁰⁰`, `10⁶⁰` |
| `K₃,₃` | `9/8` | `Subgraph.k33_…` (the same five) | `10⁵⁰` | `10²¹` | `2·10²¹` | `10³⁰⁰`, `10⁶⁰` |
| `C₆` | `16/15` | `Subgraph.c6_…` (the same five) | `10²²⁷` | `10⁵⁴` | `2·10⁵⁴` | `10⁴⁰⁰`, `10¹⁰⁰` |
| Heawood | `17/15` | `Subgraph.heawood_…` (the same five) | `10²⁰⁹` | `10⁷⁴` | `2·10⁷⁴` | `10⁴⁰⁰`, `10¹⁰⁰` |

Each form reads `N^r/C ≤ t` for `N ≥ N₀` (`N^r/(2C) ≤ t` for the value oracle). The parameters
behind them (plan, S5 and S8 Done notes): `K₂,₃` at `κ = 1/100`, `θ = 3/5`, gap `γ = 1/5`,
`n ≥ 2³⁶⁴`, `√K ≤ 3·10¹¹`; `K₃,₃` at `κ = 1/250`, `θ = 1/2`, `γ = 1/2`, `n ≥ 2¹⁶⁵`,
`√K ≤ 10¹³`; `C₆` at `κ = 2⁻⁵`, `θ = 4/5`, `γ = 1/5`, `n ≥ 2⁷⁵⁰`, `√K ≤ 5·10⁴⁴`; Heawood at
`κ = 2⁻¹⁵`, `θ = 3/5`, `γ = 2/5`, `n ≥ 2⁶⁹⁰`, `√K ≤ 10⁵⁶`. The plan's proposed numerals follow from
the proved ones, and the S5 and S8 drivers check this in all four forms for each pattern. The
notes give no constants. On the standard model on the pairs of distinct vertices, the promised
bipartite inputs lifted to `Fin N` carry each named bound with the same numerals
(`Subgraph.BipLowerBound.plain_offDiag`; for `C₄`,
`Quadratic.unique_bipartite_detection_lower_plain_offDiag`). For arbitrary graphs on `Fin N` with
at most one copy no named pattern has numerals of its own (plan, Decision S-D7):
`Subgraph.interpolation_lower` gives that form, through `Lower.adjRead`, with existential
constants.

### `high-girth-certificates.tex`

| Note | Lean | Class |
| --- | --- | --- |
| p. 1, what was known: GZ Theorem 5.4 for `K_{r,r}` with `2 ≤ h < r`, the exponent `65821/42800` at `r = 100`, `h = 7` | `Certificates.girthHyp_biclique` (`GirthHyp` for `K_{r,s}`, `1 ≤ h < r ≤ s`, at `Δ = s`, `a = (r + s − 2h)/(rs − h²)` = `Certificates.bicliqueAlpha r s h` and `B = r + s − ars` = `Certificates.bicliqueB r s h`), `Certificates.girthExpo_biclique_self` (GZ's exponent at `r = s`), `Certificates.girthExpo_K100_7`; `Certificates.biclique_bipLowerBound` (`c N^{B/(h+1)·(1 − (h − 1)(s − 1/2)/(rs)) − ξ}`), `Certificates.biclique_self_bipLowerBound`, `Certificates.biclique_K100_7_bipLowerBound` | GZ's bound at `r = s` and `h ≥ 2`, at exponent `γ − ξ` (below); the unbalanced `K_{r,s}` and `h = 1` are an extension, by the same theorem |
| p. 1, the proposed consequence: for `g ≥ 4` and `ε > 0` a fixed connected, strictly 2-balanced bipartite `H` of girth at least `g` with `Ω_H(n^{2−ε})`, known bipartition, at most one copy | `Certificates.highGirth_bipLowerBound` (`BipLowerBound H N (c N^{2−ε})` for `N ≥ N₀`, with `H` chosen before `c`, `N₀` and `N`); `Certificates.exists_highGirth_pattern` | As in the note, for every `g` |
| p. 1, the sufficient condition, (1) and (2) | `Certificates.GirthHyp H h Δ B` (a 2-colouring; strict balance `v·e(U) < m·\|U\|` for every nonempty proper `U`; `1 ≤ h`; every degree at most `Δ`; `(h − 1)Δ < m`; `0 < B ≤ v`; and (1), `B ≤ \|U\| − a·e(U)` whenever `\|U\| ≥ 2h`, with `a = (v − B)/m` = `Certificates.hostExpo H B`); `Certificates.girthExpo H h Δ B = B/(h + 1)·(1 − (h − 1)(Δ − 1/2)/m)`, the `γ` of (2), and `Certificates.girthExpo_eq` | Weaker hypotheses: `h ≥ 1`, `B ≤ v` and any degree bound `Δ`, without connectedness or `2h ≤ v` |
| p. 1, the input from Gilani and Zhou (Corollary 3.2) | For a family `F` of `q`-sets with low families below `d < q` (`Certificates.LowFamilies`), at most `δ·C(\|S\|, i)` crossings when `j ∉ S` is added to `S`, and the product law of density `p`: `Certificates.certificate_search` (GZ Theorem 3.1, XOR), `√(σ/(\|F\|p^q)) ≤ √(2^q/(\|F\|p^d)) + √(2^{i+2}C(q − 1, d)δ/(i!\|F\|p^{d−i/2}))·t^{(i+2)/2}`; `Certificates.certificate_search_queries` (Corollary 3.2, XOR), under `\|F\|p^q = 1` and `σ ≥ 2^{q+2}p^{q−d}`, `(i!σ/(2^{i+4}C(q − 1, d)δp^{q−d+i/2}))^{1/(i+2)} ≤ t`; the note's form at `i = h − 1` and success at least a fixed `σ₀ > 0`, with existential `c > 0` and `p₀ > 0` for `p ≤ p₀`: `Certificates.certificate_search_lower` (XOR, `c(δp^{q−d+(h−1)/2})^{−1/(h+1)} ≤ t`) and `Certificates.certificate_search_lower_std` (value oracle, `≤ 2t`) | As in GZ, in the library's models, without `h ≥ 2`, `δ ≥ 1` or `σ ≤ 1` |
| p. 2, many copies with few extensions: `\|F\| = Θ(n^b)`, every `h`-matching in at most `δ = (log n)^{v+2}` copies | `Certificates.eventually_exists_goodHost` (for all large `n` a graph on the square host with at least `n^B/(2^{v+1}v!)` present copies, `Certificates.copyConst V`, every `h`-matching in at most `n^{ξ₁}` of them, and overlap sum at most `1/8` at the thinning density `Certificates.thinDensity`), from `Certificates.prob_few_le`, `Certificates.prob_many_ext_le`, `Certificates.prob_overlap_le` | `δ = n^{ξ₁}` with a fixed number of moments in place of `(log n)^{v+2}` with `⌈log n⌉` prefix moments, absorbed by the slack `n^{−ξ}` |
| p. 2, retaining exactly one copy: masking with retention `2^{−1/m}`, `Pr[Z = 1] ≥ 1/4 − W` | `Certificates.exists_mask_unique` | As in the note |
| p. 2, the finder: binary splitting with amplified tests | `Certificates.edgeFinder` (the masked finder of S5 and `v²` reads, `Certificates.edgeQueries v t = 192(v + 2)t + v²` XOR queries, all charged on every input); `Certificates.edgeFinder_spec` (success at least `(9/4)·4^{−v}` on every input with exactly one copy, when that copy is good); `Certificates.le_avgXorSuccessProb_edgeFinder` (after thinning by a slot mask, average success at least `(9/4)·4^{−v}` times the probability that exactly one copy survives) | A constant factor in place of a polylogarithmic one |
| p. 2, applying the bound: low sets of matching number below `h`, König, crossings; (2) | `Certificates.lowSets`, `Certificates.exists_matching_cover`, `Certificates.card_le_of_forall_matching_lt`, `Certificates.card_crossing_le`, `Certificates.le_avgXorSuccessProb_edgeFinder`; `Certificates.girth_square_lower`, `Certificates.girth_bipLowerBound` (`BipLowerBound H N (c N^{γ−ξ})` for every `ξ > 0`) | Fixed slack: `c N^{γ−ξ}` for every fixed `ξ > 0` in place of `n^{γ−o(1)}` |
| p. 3, a bipartite graph of girth at least `g` and large average degree, by deleting short cycles | `Certificates.exists_bipGraph_girth` (`Certificates.sum_bernMass_seqPresent_le`, `Certificates.sum_bernMass_shortCount_le`, `Certificates.card_seqSlots`) | The note's density with `g + 3` in place of `g`, and explicit sizes |
| p. 3, the densest set: `λ = e(U)/(\|U\| − (2h − 1))`, (1) by maximality, strict balance, strict 2-balance, connectedness, the bound on `γ` | `Certificates.IsDensest`, `Certificates.exists_isDensest`, `Certificates.onFin`; for `λ ≥ 16h²`: `Certificates.girthHyp_onFin` (bipartite starting graph, `h ≥ 1`), `Certificates.strictTwoBal_onFin` (`h ≥ 2`), `Certificates.girthExpo_onFin_ge` (`γ ≥ (2h − 1)/(h + 1) − 4h/λ`), `Certificates.connected_of_strictBal`, `Certificates.le_egirth_onFin`, `Certificates.coloring_onFin` | `Δ = v` in place of the maximum degree (a weaker bound on `γ`); `λ ≥ 16h² + 8h/ε` is the explicit form of "`λ` sufficiently large" |
| p. 3, the incidence graphs of `PG(2, q)` | — | Not formalized |

## Block transfer: the working notes

This section maps the `Subgraph.Blocks` part of the target to two working notes:
`block-transfer.tex` (*Research note*, 31 December 2026, 4 pages) and `cyclic-patterns.tex`
(*Proposed proof*, 31 December 2026, 9 pages), in `output/pdf/` beside the checkout:

```
629c61435efabe9fcceda14ec417db70b235081752a3f10f5a88c69dbe0b3ba3  block-transfer.tex
1c0f9c2225f53901905ba783efb7fd89f28ceca06e975340dd12a00070591829  cyclic-patterns.tex
```

The plan is [`BLOCK_TRANSFER_PLAN.md`](BLOCK_TRANSFER_PLAN.md); its milestones B0, B1, B2 (with A1),
B3, B4a, B4b, B5 and A2 are all done. `Blocks.x` is `QuantumQueryProblems.FourCycle.Subgraph.Blocks.x`.
The drivers are `Test/BlockEndpoints.lean` (B0, B1, B3), `Test/BlockExistence.lean` (B2, A1),
`Test/BlockComponents.lean` (B4a), `Test/BlockTransfer.lean` (B4b and B5), `Test/BlockGirth.lean` (the last
rows of B5 and the girth bridge), `Test/BlockUniform.lean` (A2) and `Test/BlockCyclic.lean` (the
end of A2).

**The model.** `Blocks.Cost H N t` says that `t` XOR queries compute `Subgraph.answer H` on all
graphs on `Fin N`, read through `Lower.adjRead`, with error at most `1/3`; `Blocks.LB H r` says
that there are `c > 0` and `N₀` with `c N^r ≤ t` for every such `t` and `N ≥ N₀`. A block is
`Blocks.NoCut` (the separation form of two-connectivity, `Blocks.noCut_iff_connected`) on at least
three vertices and inclusion-maximal (`Blocks.IsBlock`, `Blocks.isBlock_iff_maximal`);
`Blocks.BlockIn B H` says that `B` is a block of `H`, `Blocks.HasSize H b` that `H` has a block on
`b` vertices.

**Changes of proof.**

1. *The two-connected bound is proved, not assumed.* `block-transfer.tex` takes Senge's
   two-connected theorem as an external input (p. 1) and leaves the randomized amplification and the
   final asymptotic deductions on paper (p. 4). The formalization proves the two-connected bound
   from `cyclic-patterns.tex` (A2: `Blocks.two_connected_lower`), the amplification (B3) and the
   deductions (B5); no axiom is added.
2. *The randomized reduction* uses `k = 4b^b` trials, each amplified to error `1/(6k)` by
   `s = ⌊log₂(6k)⌋ + 1` rounds (`Blocks.seeded_cost`, `688 s k t` queries), in place of
   `k = ⌈b^b log 6⌉`; the overhead is `Blocks.overhead b = 688 · Blocks.rounds b · 4b^b`.
3. *Sizes.* The note appends the other components `K` of `H` to the host of the component `C` and
   takes `n = ⌊(N − |V(K)|)/|V(C)|⌋` (p. 4). In Lean the two steps are separate.
   `Blocks.component_cost_supp` passes from `H` on `N` vertices to `C` on `N − |V(K)|` vertices,
   as the note does, and the connected reduction (`Blocks.exact_cost`, `Blocks.labelled_cost`)
   pads with isolated vertices to any `n` with `n|V(C)| ≤ N − |V(K)|`, the note's `n` included.
   The combined statement `Blocks.any_block_cost` asks instead for `1 ≤ n` and `n|V| ≤ N`, a
   simpler condition that can exclude the note's `n`: for a component on four vertices beside one
   isolated vertex and `N = 21`, the note takes `n = 5` and `any_block_cost` allows `n ≤ 4`. The
   exponent transfer loses only a constant factor by this, and the explicit corollaries take
   `n = ⌊N/|V|⌋`.
4. *The affine estimate of `cyclic-patterns.tex`* is proved with the library's move estimate
   (`CondBern.lemma_4_6`) and S2's interaction count at the uniform density
   (`Blocks.uniform_interactionBound`, at the tail power `A = 8`), in place of the
   occupied-pivotal-edge estimate (3) of p. 3; S2's moment of order `11⌈log₂ n⌉`
   (`Subgraph.momentOrder 8 n`) replaces the moment of order `⌈(log n)²⌉` of p. 2. The final step
   is the finder route of S5, as for the subgraph endpoints (change 1 above).
5. *The minimum order of a block* replaces the size of the 2-core in the main claim of
   `cyclic-patterns.tex` (p. 1), which is stated for connected `H` with a cycle (the note then says
   that every graph with a cycle, disconnected ones included, has a superlinear bound). For such
   `H` every block survives leaf deletion (`block-transfer.tex`, p. 1), so a block has at most as
   many vertices as the 2-core and the block form is the stronger statement; it holds for every
   finite `H`, connected or not. The 2-core form itself is not stated in Lean.

### `block-transfer.tex`

| Note | Lean | Class |
| --- | --- | --- |
| p. 1, the theorem: `Q(H; N) = Ω_H(N^{1+1/(6(b−1))})` for every `H` with a cycle, `b` the least order of a block, disconnected patterns included | `Blocks.cyclic_lower` (a block on `Fin b` such that no block of `H` has fewer vertices, and `LB H (Blocks.uniformExp b)`, `uniformExp b = 1 + 1/(6(b − 1))`); the plan's `Blocks.Target H` for every finite `H` (`Blocks.target`); `Blocks.cyclic_lower_card` (`b` replaced by `\|V\|`), `Blocks.cyclic_superlinear_lower` (`¬ H.IsAcyclic → ∃ ε > 0, LB H (1 + ε)`); the blocks themselves: a finite `H` has a block iff it is not a forest (`Blocks.exists_hasSize_iff`), and then a block of least order (`Blocks.exists_min_hasSize`, `Blocks.exists_min_blockIn`) and a block with the most edges (`Blocks.exists_blockIn_mostEdges`) | Change 1; no hypothesis beyond the graph |
| p. 1, the general transfer: `Q(B; n) = Ω(n^α)` implies `Q(H; N) = Ω(N^α)` | for an abstract reduction `Cost H N t → Cost B n (L·t)` whenever `1 ≤ n` and `n·h ≤ N`: `Blocks.transfer_lower` (`c/(L(2h)^r)·N^r ≤ t` for `N ≥ 2h max(1, n₀)`) and `Blocks.lower_of_transfer` (`LB B r → LB H r`); for blocks: `Blocks.lower_of_block` (`BlockIn B H → LB B r → LB H r` for `r ≥ 0`), `Blocks.block_lower` (`c_H = c/(overhead \|I\| · (2\|V\|)^r)`, `N₀ = 2\|V\| max(1, n₀)`), and for a block with the most edges, without overhead, `Blocks.maximum_block_lower` (`c/(2\|V\|)^r`) and `Blocks.lower_of_maximum_block` | As in the note |
| p. 1, the two forms of the reduction for connected `H`: `Q(B; n) ≤ Q(H; hn)` for a block with the most edges, `Q(B; n) ≤ c_B Q(H; hn)` for any block | `Blocks.exact_cost` (with `Blocks.MostEdges B H`), `Blocks.maximum_block_detector`; `Blocks.connected_finite_transfer`, `Blocks.labelled_cost` | As in the note (change 2 for `c_B`) |
| p. 1, the example with repeated blocks (28 vertices, `13/12`) | an instance of `Blocks.square_block_lower` with `h = 28` (plan, section 6) | The graph itself is not built in the drivers |
| p. 2, the lemma (a copy cannot hide in a branch) and the invariant set | `Blocks.no_escape` (the metric argument), `Blocks.Layout`, `Blocks.layout_of_block` | As in the note |
| p. 3, 1: the deterministic reduction, the farthest copy, `H ⊑ F ⟺ B ⊑ G`, finding | `Blocks.block_transfer` (connected `H`, `NoCut B`, every copy of `B` with a layout: one attachment with `H ⊑ L.attach b G ↔ B ⊑ G`), `Blocks.exposed_layout`, `Blocks.Layout.attach`, `Blocks.maximum_block_transfer`; `Blocks.maximum_block_finding` | As in the note, for `MostEdges B H` (no induced `NoCut` subgraph with more edges) |
| p. 3, 2: the randomized reduction, labels, success `b^{−b}`, amplification | `Blocks.Layout.selectBranch`, `Blocks.arbitrary_block_transfer` (every labelling sound, at least a `1/\|I\|^{\|I\|}` fraction complete), `Blocks.seeded_cost`, `Blocks.labelled_cost` | Change 2 |
| p. 3, the query cost: isolated padding, a target bit is a constant or one source bit | `Blocks.maximum_block_detector`, `Blocks.exact_cost` (one source query per simulated query) | As in the note |
| p. 4, cancelling a common summand | `Blocks.disjoint_cancel` (`C ⊕g K ⊑ G ⊕g K ↔ C ⊑ G` for finite `K`) | As in the note |
| p. 4, completing the lower bound: the component of the block, appending the other components | `Blocks.BlockIn.exists_component` (the component of a block, connected, with the block as a block), `Blocks.component_detector`, `Blocks.component_cost`, `Blocks.component_cost_supp` (`Cost H N t → Cost C (N − \|V(K)\|) t`), `Blocks.BlockIn.exists_component_cost`; `Blocks.any_block_cost` (`Cost H N t → Cost B n (overhead \|I\| · t)` for `1 ≤ n`, `n \|V\| ≤ N`), `Blocks.maximum_any_block_cost`, the plan's `Blocks.FiniteTransfer` as `Blocks.finiteTransfer` | Change 3 |
| p. 4, what Lean checks: `⌊N/h⌋^{13/12}/10¹² ≤ t` for `N ≥ 10²⁰ h`, connected `H`, a square block with the most edges | `Blocks.square_block_lower` and `Blocks.square_block_lower_cost` (the same for every attainable budget); for any square block `Blocks.square_any_block_lower`, `Blocks.square_any_block_lower_cost` (`⌊N/\|V\|⌋^{13/12}/10¹² ≤ overhead 4 · t`), `Blocks.square_maximum_block_lower` (without connectivity) | As in the note, and beyond it |

**The rows of B5** combine the transfer with the subgraph endpoints, beyond the note. Each named row
has five forms (plan, section 4, B5): two for the block itself, `n^r/C ≤ t` for every budget
`Cost B n t` with `n ≥ N₀` (`…_cost_lower`) and `LB B r` (`…_lower`, with `c = 1/C`); and three
for a pattern `H` containing it, `LB H r` for every finite `H` with `BlockIn B H`
(`…_any_block_lower`), `⌊N/|V|⌋^r/C ≤ overhead |I| · t` for `N ≥ N₀ |V|`
(`…_any_block_lower_cost`), and `⌊N/|V|⌋^r/C ≤ t` for `N ≥ N₀ |V|` when `B ⊑ H` and `B` has the
most edges (`…_maximum_block_lower`, without connectivity). The floor forms are
`Blocks.block_floor_lower` and `Blocks.maximum_block_floor_lower`.

| Block `B` | `r` | `C` | `N₀` | Overhead | Lean names |
| --- | --- | --- | --- | --- | --- |
| square | `13/12` | `10¹²` | `10²⁰` | `overhead 4` | `Blocks.square_cost_lower`, `Blocks.square_lower`, `Blocks.square_any_block_lower`, `_cost`, `Blocks.square_maximum_block_lower` |
| `K₂,₃` | `11/10` | `10¹⁹` | `10¹¹⁰` | `overhead 5` | `Blocks.k23_cost_lower`, `Blocks.k23_lower`, `Blocks.k23_any_block_lower`, `_cost`, `Blocks.k23_maximum_block_lower` |
| `K₃,₃` | `9/8` | `10²¹` | `10⁵⁰` | `overhead 6` | `Blocks.k33_…` (the same five) |
| `C₆` | `16/15` | `10⁵⁴` | `10²²⁷` | `overhead 6` | `Blocks.c6_…` (the same five) |
| Heawood | `17/15` | `10⁷⁴` | `10²⁰⁹` | `overhead 14` | `Blocks.heawood_…` (the same five) |
| any `B` with `InterpHyp B d` | `expo B d` | — | — | — | `Blocks.interpHyp_lower` (`LB B (expo B d)`, from S8's `Subgraph.interpolation_detection_lower`), `Blocks.interpolation_of_block` (`BlockIn B H → InterpHyp B d → LB H (expo B d)`), the plan's `Blocks.GirthTransfer` as `Blocks.girthTransfer` |

The girth bridge: fewer edges than the girth span a forest (`Blocks.acyclic_of_card_lt_girth`), so
`d + 2 ≤ g(B)` gives the field `acyclic` of `InterpHyp` (`Blocks.acyclic_of_add_two_le_girth`), and
conversely that field gives `d + 2 ≤ g(B)` when `B` is not a forest
(`Blocks.add_two_le_girth_of_acyclic`); `Blocks.interpHyp_iff_girth` (`InterpHyp B d` iff `B` is
connected, of minimum degree at least two and strictly 2-balanced, `1 ≤ d` and `d + 2 ≤ g(B)`),
`Blocks.interpHyp_girth`
(`InterpHyp B (g − 2)` for a strictly 2-balanced `NoCut` `B` on at least three vertices),
`Blocks.expo_girth_sub_two` (the exponent `1 + (1 − θ_B)(g − 2)/(2g)` at `d = g − 2`),
`Blocks.expo_le_expo_girth` (`d = g − 2` is the best degree) and `Blocks.girth_block_lower`. The
blocks `K₂,₃`, `K₃,₃` and the Heawood graph are `NoCut` by `Blocks.noCut_completeBipartite` and
`Blocks.noCut_heawood`.

### `cyclic-patterns.tex`, pages 1–5

| Note | Lean | Class |
| --- | --- | --- |
| p. 1, the main claim: for connected `H` with a cycle, `Q(H; n) = Ω_H(n^{1+1/(6(v−1))})`, `v` the order of the 2-core; a superlinear bound for every graph with a cycle | `Blocks.cyclic_lower`, `Blocks.target`, `Blocks.cyclic_lower_card`, `Blocks.cyclic_superlinear_lower` (above), for every finite `H` | Change 5 |
| p. 1, the key observation: at least `r + 1` new edges for `r` missing vertices | `Blocks.card_add_le_of_connected`; `Blocks.room_uniform`, `Blocks.slack_uniform` | As in the note |
| p. 1, the stronger target with `θ_P`, for a connected `H` of minimum degree two and girth `g` | `Subgraph.interpolation_detection_lower_endpoint` at `d = g − 2` (`Subgraph.endpointHyp_iff_girth`, `Subgraph.expoTheta_girth_sub_two`; next section). Beyond the note, the block form `Blocks.endpoint_block_lower`, with `θ_P(B)` and `g(B)` of a block `B`, for every finite `H` | As in the note |
| p. 2, planting at `θ = (v − 2)/(v − 1)`, `p = c n^{−θ}`; (1) | `Blocks.uniformTheta`, `Blocks.overlapHyp_uniform`, `Blocks.overlapGap_uniform` (gap `1/(v − 1)`), `Blocks.cB` (`1/(10(m² + 1)2^{m+v+1}v^v)`), `Blocks.uniform_half_le_probOf_plantOK`, `Blocks.uniform_rC_le_four`; the complete host `Subgraph.Host.complete` (`Subgraph.Host.card_slotCopies_complete_bounds`, `Subgraph.Host.xorComputes_complete`) | As in the note, for every connected pattern of minimum degree at least two |
| p. 2, the simultaneous good event: degrees `O(D)`, `Y_i = O(1/p)` | `Blocks.uniform_interactionBound` (S2's `InteractionBound` at `c_B`) | Change 4 |
| p. 3, (2), the two slots and the commutator (3) | the move estimate `Blocks.jNormSq_condDiff_vertRes_le` (`CondBern.lemma_4_6` with the interaction bound of the stars, then `F_U² ⪯ F_U ⪯ F_w`) | Change 4 |
| p. 4, (4) one common star; (5) a query through the average | (4): `Blocks.sum_star_jInner_le` (S3's (11) at `k = 1` for one star); (5): `Blocks.jNormSq_phase_vertRes_le`, `Blocks.jNormSq_condDiff_q_le`, `Blocks.jNormSq_phaseComm_affMap_of_not_mem`, `Blocks.jNormSq_phaseComm_affMap_of_mem` | As in the note, with explicit constants |
| p. 5, the local map `Φ_C = P_C F_C`, (6) | `Blocks.affMap`, `Blocks.affUpsilon`, `Blocks.sum_jNormSq_phaseComm_affMap_le`, `Blocks.affine_compBound` (`κ = 2¹⁹(m + 1)²`, `Λ = (2v)^v n^v`), `Blocks.uniform_bracket_le` | As in the note, with explicit coefficients |
| p. 5, comparison of computations | `Blocks.affine_promised_bound`; `Blocks.uniform_complete_lower` (on the complete host `Subgraph.Host.complete N` with at most one copy, at `p = (c_B/2)N^{−θ}` = `Blocks.uniformP`, `D = Np`, `R = D^{2/3}`: if `2v ≤ N`, S2's moment threshold at `A = 8` holds, `9 log N + log 4 ≤ D` and `D ≥ 1`, then `Blocks.uniformConst H · N^{1+1/(6(v−1))} ≤ 192(v + 2)t + v²` for every promised `t`-query XOR decider); `Blocks.eventually_uniform_thresholds` (the thresholds hold for all large `N`); then the existential forms on all graphs, `Blocks.min_degree_two_lower` (connected, minimum degree at least two), `Blocks.two_connected_lower`, `Blocks.two_connected_lower_cost` (`NoCut`, `v ≥ 3`); in `LB` form `Blocks.min_degree_two_uniform_lower`, `Blocks.two_connected_uniform_lower` | Change 4 (the finder route) |
| p. 5, removing leaves and handling components | the block transfer: `Blocks.block_uniform_lower` (`BlockIn B H → LB H (uniformExp \|I\|)`), then `Blocks.cyclic_lower` at a block of minimum order | Change 5 |
| pp. 6–9: the modified negative law, the cap, higher differences, (7)–(13), the predictions | the next section | — |

The tests of `Test/BlockCyclic.lean` determine the minimum order `b` on the rows of the block plan's
section 6: `C₄` (`b = 4`, `19/18`), two squares sharing an edge (`b = 6`, `31/30`), two squares
sharing a vertex (`b = 4`), a square and `K₄` sharing a vertex (`b = 4`), the kite and two
triangles with an isolated vertex (`b = 3`, `13/12`), and the Heawood graph and a square sharing a
vertex (`b = 4`). For two squares sharing a vertex the note's 2-core has seven vertices; the
minimum-order block gives `19/18` where the 2-core gives `37/36`.

## The critical planting density: the working note

This section maps the endpoint plan
[`ENDPOINT_FORMALIZATION_PLAN.md`](ENDPOINT_FORMALIZATION_PLAN.md) to the working note
`cyclic-patterns.tex`, in the version of the previous section (same SHA-256):
the page "At the critical planting density" (p. 6, bookmarked `critical`), the exponent (7) on the
next page, "Higher degrees and partial stars" (p. 7, bookmarked `powers`), and the table "What the
formula predicts" (p. 9). The plan's milestones E0–E5 and E6a–E6d are all done, and each **Done**
note there records what landed. The statements extend the general interpolation theorem at every
planting exponent `θ` that satisfies the overlap condition (`Subgraph.interpolation_lower_theta`,
`Subgraph.interpolation_detection_lower_theta`, `Subgraph.interpolation_bipartite_lower_theta`,
under `Subgraph.InterpHypTheta H d θ`, with exponent
`Subgraph.expoTheta θ d = 1 + (1 − θ)d/(2(d + 2))`) to the critical planting density `θ_P`. There
the weak overlap condition always holds (`Subgraph.weakOverlap_thetaP`), and the strict condition
`OverlapHyp H θ_P` holds exactly when no proper critical edge set has at least two edges
(`Subgraph.overlapHyp_thetaP_iff`): it holds for `K₂,₃` and fails for two squares sharing an edge.
The drivers are `Test/EndpointCritical.lean` (E0),
`Test/EndpointLaws.lean` (E1a), `Test/EndpointLegal.lean` (E1b), `Test/EndpointPlant.lean` (E2),
`Test/EndpointPivot.lean` (E3), `Test/EndpointTails.lean` (E4), `Test/EndpointMultiplicities.lean`
(E5), `Test/EndpointCalculus.lean` (E6a), `Test/EndpointClosing.lean` (E6b),
`Test/EndpointParams.lean` (E6c) and [`Test/Endpoint.lean`](QuantumQueryProblems/FourCycle/Test/Endpoint.lean)
(E6d), which restates the six statements below in full; `Test/Axioms.lean` audits every
declaration. `Blocks.x` is `QuantumQueryProblems.FourCycle.Subgraph.Blocks.x`, as in the
previous section.

**The statements** (section 1 of the plan). The hypotheses are `Subgraph.EndpointHyp H d`: `H`
connected, of minimum degree at least two, `1 ≤ d`, and every set of at most `d + 1` edges a forest,
which is `d + 2 ≤ g(H)` (`Subgraph.endpointHyp_iff_girth`). There is no balance or overlap
condition. `Subgraph.thetaP H` is the note's parameter in edge-set form,
`θ_P = max (v − v(J))/(m − |J|)` over the nonempty proper edge sets `J`. The exponent is
`Subgraph.expoTheta (Subgraph.thetaP H) d = 1 + (1 − θ_P)d/(2(d + 2))`, which is (7) at
`θ = θ_P`. The constants `c > 0` and `N₀` are existential (decision E-D5).

| Note | Lean | Class |
| --- | --- | --- |
| p. 6: `θ_P ≤ (v − 2)/(v − 1) < 1` | `Subgraph.thetaP`, `Subgraph.thetaP_pos`, `Subgraph.thetaP_lt_one`, `Subgraph.thetaP_le_uniformTheta`; the weak overlap condition at `θ_P` (`Subgraph.weakOverlap_thetaP`), `θ_P` the least exponent with it (`Subgraph.thetaP_le_iff`), and `θ_P ≤ θ` under `OverlapHyp H θ` (`Subgraph.thetaP_le_of_overlapHyp`) | As in the note (`θ_P = 0` by convention when `m ≤ 1`) |
| p. 7: (7) at `θ = θ_P` | `Subgraph.interpolation_lower_endpoint` (graphs on `Fin N` with at most one copy, read through `Lower.adjRead`: `c N^{r} ≤ t` for `N ≥ N₀`, `r = expoTheta (thetaP H) d`) | As in the note, under the promise of at most one copy (which `subgraph-interpolation.tex`, p. 1, allows), with existential constants; proved on the complete host |
| the same on all graphs, the note's `Q(H; n)` | `Subgraph.interpolation_detection_lower_endpoint` | As in the note |
| the same with a known bipartition | `Subgraph.interpolation_bipartite_lower_endpoint` (`BipLowerBound H N (c N^r)` for `H` with a proper 2-colouring, proved on the square host) | Beyond the note, which does not state this form |
| p. 1 and p. 7: for a connected `H` of minimum degree two and girth `g`, at the maximal degree `d = g − 2`, the exponent `1 + (1 − θ_P)(g − 2)/(2g)` | the theorem at `d = g − 2` (`Subgraph.endpointHyp_iff_girth`, `Subgraph.expoTheta_girth_sub_two`); beyond the note, for every block `B` of a finite pattern `H`, `Blocks.endpoint_block_lower` (`LB H (1 + (1 − θ_P(B))(g(B) − 2)/(2g(B)))`, with `θ_P` and the girth of `B`, from `Blocks.BlockIn.endpointHyp` and the block transfer `Blocks.lower_of_block`) | As in the note; the block form extends it to every finite `H` through its blocks |
| p. 9: "at 2-balance, even without strictness, the maximum is attained at a single edge and `θ_P = (v − 2)/(m − 1)`" | `Subgraph.thetaP_eq_of_balanced`; `Blocks.balanced_block_lower` (a block that is 2-balanced with ties allowed gives `1 + (1 − (b − 2)/(m_B − 1))(g − 2)/(2g)`, the exponent of `Blocks.girth_block_lower` without its strictness) | As in the note |
| p. 9, the table, two squares sharing an edge: `v, m = 6, 7`, `θ_P = 2/3`, quadratic exponent `13/12` | `Subgraph.squaresSharingEdge`, `Subgraph.thetaP_squaresSharingEdge`, `Subgraph.critical_squaresSharingEdge_iff` (among the edge sets with at least two edges, exactly the two squares and the pattern are critical); `Blocks.two_squares_lower` (`LB squaresSharingEdge (13/12)`) and `Blocks.two_squares_any_block_lower` (every pattern with it as a block) | As in the note. The overlap condition fails at `θ_P` (`Subgraph.not_overlapHyp_thetaP_squaresSharingEdge`), and the driver checks that every admissible `θ` of the theorem at `θ` gives less than `13/12` (the uniform density gives `21/20`). The affine exponent `19/18` is the theorem at `d = 1`, not instantiated |
| p. 9, the table, two squares sharing a vertex: `θ_P = 3/4`, quadratic exponent `17/16` | — (the theorem applies at `d = 2`; the blocks are squares, so `Blocks.square_any_block_lower` gives the larger `13/12`) | Not instantiated |

**Changes of proof.** The statements are formalized as in the note. The proof departs from the note
in five places, beyond the changes of the subgraph section that it inherits.

1. *The laws* (E1a, E1b; decisions E-D2, E-D3). The note conditions the product law on legality
   and lets `G_C` ask that filling `C` give a unique copy and respect every cap. The formalization
   builds both from the laws of the subgraph section with an extra forbidden family
   (`Subgraph.ExtraFamily`, in `Subgraph/ExtraFamily.lean`; the empty family gives back the laws
   of S1 under their names): the cap witnesses `Subgraph.capFamily`, the unions of `L_* + 1`
   critical copies through one slot, `L_* = Subgraph.Lstar H = 2^m`. The negative law forbids the
   copies and the cap witnesses, which
   is conditioning on legality (`Subgraph.mass_pos_negDist_capFamily_iff`; avoiding both is
   avoiding the minimal illegal supports, `Subgraph.avoids_slotCopies_union_capFamily_iff`,
   `Subgraph.legalFamily`), and the planted event is the note's `G_C`
   (`Subgraph.plantOK_capFamily_iff`). The support of the planted law of `C` is exactly the inputs
   whose only copy is `C` and which respect every cap (`Subgraph.mass_pos_posDist_capFamily_iff`).
   A critical edge set is encoded as the graph on its support (`Subgraph.edgeGraph`), so its
   copies are counted as those of `H` are.
2. *Explicit tails* (E4, decision E-D4). The note's "outside a set of probability `n^{−ω(1)}`" is
   the failure bound `2^{m+v} m²/n^{A+3}` at the moment order `(A + v + 3)⌈log₂ n⌉`
   (`Subgraph.momentOrder (A + v) n`); the union bound over the placements costs `(2n)^v`. The
   positive gap `Subgraph.criticalGap` over the finitely many noncritical edge sets makes the
   note's strict inequalities uniform. The partner event (`Subgraph.PartnersGood`) asks
   `|T_a(y)| ≤ κ` for every `y ≤ x` and every slot `a` with `y + a` legal (the note counts `T_a(x)`
   at the slots `a` with `x + a` legal); it asks it at every `y ≤ x` since the vacant case reads
   `T_i` and `T_a` at `z = x ∖ {i}`.
3. *The interaction count* (E3, E5, E6a). The note bounds the three-setting event `Λᵢⱼ` and observes
   that counting pairs in a common forbidden set loses its property. The formalization uses the
   library's non-product indicator, copied here (`Quadratic.NonProd`, decision E-D1), in the
   hypothesis `Quadratic.PivotBound`, in place of S2's `Quadratic.InteractionBound`. The count of
   `CondBern.Interact` that `InteractionBound` bounds can be too large at `θ_P`: for two squares
   sharing an edge, already at one fixed slot, `p` times the count exceeds every fixed `D` with
   probability bounded below (the docstring of `Quadratic/Pivot.lean` gives the argument). The
   single-slot estimate keeps the library's form, CGZ (4.29), now under `PivotBound` (change 5 of
   the subgraph section). The calculus of S3–S8 is restated under `PivotBound` by translating its
   proofs (the tool of `Quadratic/PivotTranslate.lean`; `Subgraph/EndpointCalculus.lean`, 33
   theorems, each checked by the kernel), up to `Subgraph.Extra.compBound_upsilonD_pivot`.
4. *The final step and the affine case.* The final step is the finder route of the subgraph
   section (its change 1), at degree `d`, with S8's closing bounds
   (`Subgraph.queryBoundD_closing_endpoint`). The note obtains the affine exponent
   `1 + (1 − θ_P)/6` on p. 6 from its pp. 2–5. The formalization has it as the case `d = 1` of
   the theorem (`EndpointHyp H 1` asks only connectivity and minimum degree two, since two edges
   never form a cycle), by the degree-`d` route and not by the affine map of
   `Subgraph/Blocks/Affine.lean`.
5. *Parameters* (E6c). `Subgraph.DegParamsEndpoint H d κ n` at the density
   `p = κ^{d+2} n^{−θ_P}` collects the conditions of E2, E4 and E5. The parameters of the theorem
   at `θ` (`Subgraph.DegParamsTheta`) carry a positive overlap gap; they imply the strict overlap
   condition, so they cannot be used at `θ_P` when a proper critical edge set with at least two
   edges exists (as for two squares sharing an edge).

### `cyclic-patterns.tex`, pages 6–9

| Note | Lean | Class |
| --- | --- | --- |
| p. 6: `w(J) = v(J) − θ e(J)`, `w(J) ≥ w(H)`, the critical sets (`H` included), `p = c n^{−θ}` | `Subgraph.weight`, `Subgraph.weight_edgeFinset_le`, `Subgraph.Critical`, `Subgraph.critical_edgeFinset`, `Subgraph.critSets`; `Subgraph.overlapHyp_thetaP_iff` (the strict overlap condition fails at `θ_P` exactly at the proper critical sets with at least two edges); `Subgraph.criticalGap`, `Subgraph.criticalGap_pos`, `Subgraph.weight_add_criticalGap_le` | As in the note, with the gap of change 2 |
| p. 6, the modified negative law: legal graphs (no `H`, every edge in at most `L = 2^m` present critical copies, counted together by their image edge sets); the prior conditioned on legality | `Subgraph.Lstar`, `Subgraph.critCopies`, `Subgraph.critCount`, `Subgraph.Legal`, `Subgraph.legal_iff`; `Subgraph.capFamily`, `Subgraph.legalFamily`, `Subgraph.avoids_legalFamily_iff`, `Subgraph.mass_pos_negDist_capFamily_iff` | Change 1 |
| p. 6: `G_C`; filling `C` is safe when no critical copy crosses it; a crossing type costs `O(c)`; `μ(G_C) ≥ 1/2`, and (1) for the modified law | `Subgraph.plantOK_capFamily_iff`; `Subgraph.crossCopies`, `Subgraph.critCount_setC_le`, `Subgraph.plantOK_capFamily_of_noCross`; `Subgraph.overlapTerm_le`, `Subgraph.weakDense_edgeGraph`, `Subgraph.crossErr_le`; `Subgraph.one_sub_crossErr_le`, `Subgraph.half_le_probOf_plantOK_capFamily` (for `2^{2m+v+1} v^v c ≤ 1`), `Subgraph.rC_le_four_capFamily` | As in the note, with explicit constants |
| p. 6, partial copies through one edge: `T_a(x)` for the slots `a` with `x + a` legal; the root set (a maximal critical `R` containing `a` and avoiding `j`, or `{a}`); the placements through `a`, bounded by the cap; the completions and the moment proof with `P` for `H` and `R ∪ S` for `J`; the union bound before the selection; domination | `Subgraph.critPartners`, `Subgraph.rootSet`, `Subgraph.eq_rootSet_of_critical`, `Subgraph.card_placementsAt_le`, `Subgraph.completions`, `Subgraph.compType`, `Subgraph.prefixSum_completions_le`, `Subgraph.moment_le_of_reqPrefixSum_le`, `Subgraph.prior_moment_compCount_le`, `Subgraph.Extra.negDist_probOf_not_compGood_le`, `Subgraph.card_critPartners_le_of_compGood`; `Subgraph.PartnersGood`, `Subgraph.Extra.negDist_probOf_not_partnersGood_le_pow`, `Subgraph.negDist_capFamily_probOf_not_partnersGood_le_pow` | Change 2 |
| p. 6, the cap can create interactions: a witness of at most `(L + 1)m` edges (the occupied case); the vacant case at `z = x ∖ {i}`, through `T_i` and `T_a` with at most `Lm` choices of `a`; the total `O_H(1/p)` | `Subgraph.exists_witness_of_not_legal`, `Subgraph.card_le_of_mem_legalFamily`, `Subgraph.card_nonProd_occupied_le`; `Subgraph.nonProd_capFamily_iff`, `Subgraph.nonProd_vacant_mem`, `Subgraph.card_capSlots_le`, `Subgraph.card_nonProd_vacant_le`; `Subgraph.card_nonProd_le`, `Subgraph.pivotBound_vertWeight_partnersGood_pow`, `Subgraph.forestPivotHyp_partnersGood_pow` | Change 3 |
| p. 6: "Equations (2)–(6) now apply, giving exponent `1 + (1 − θ_P)/6`" | the theorem at `d = 1` | Change 4 |
| p. 6: the bound uses the three-setting event `Λᵢⱼ`; the cap is internal to the distributions, and the algorithm answers the original question | `Quadratic.NonProd`, `Quadratic.nonProdOp`, `Quadratic.interact_of_nonProd`, `Quadratic.lemma_4_3_nonProd`, `Quadratic.lemma_4_6_nonProd`, `Quadratic.PivotBound`, `Quadratic.InteractionBound.toPivot`; the statements keep the promise (at most one copy of `H`) and the oracle of the statements at `θ` | Change 3; the statements as in the note |
| p. 7: (7) for either law, and at the critical density and maximal degree | the statements above | As in the note |
| pp. 7–9, the proof of (7): (8)–(10) (inverse powers, `J_k`, `S_k`), (11) and (12) (the rooted forests), (13) (smoothing), the local map and the family counts | the proofs of `subgraph-interpolation.tex`, pp. 5–8, where the same steps are (9)–(16) (the rows of that section), restated under `PivotBound` by E6a (up to `Subgraph.Extra.compBound_upsilonD_pivot`) and closed at `θ_P` by `Subgraph.queryBoundD_closing_endpoint` (E6b) at the parameters `Subgraph.DegParamsEndpoint` (E6c) | Changes 4 and 5 of the subgraph section, and change 3 above |

This correspondence was prepared with AI assistance and checked against [4C], [Ta] and the
Lean statements; that review was AI-assisted, not independent. The three sections on the working
notes were prepared and checked the same way, against the notes and the Lean statements.
