# Four-cycle detection: correspondence with the paper

This document maps the `FourCycle` library target to T. Lee, *A superlinear quantum query lower
bound for four-cycle detection*, manuscript in progress, 2026 (abbreviated [4C]); numbers refer to
its December 2026 version. Its Theorem 1, an
`Ω(N^{19/18})` decision lower bound for adjacency queries, is formalized as
`Lower.detection_lower` (every graph on `Fin N`) and `Lower.unique_bipartite_detection_lower`
(public bipartition, at most one four-cycle), each with a value-oracle version, for `N ≥ 10⁴⁵`
with `C = 10⁴⁸`. Its Theorem 2, the upper bound, is in the last two sections. The plan for the
lower bound is [`FORMALIZATION_PLAN.md`](FORMALIZATION_PLAN.md); all seven milestones are done:
the rectangle combinatorics of Lemma 11 (milestone 1); the distributions, Lemmas 13 and 14, and
the local map of Lemma 15 (milestone 2); the estimates of §5, that is the degree tail, the
interaction counts and the star estimates (order), (block) and (move), Lemmas 16 to 19
(milestone 3); the rectangle sums of Lemma 20 and the query bound of §6 (milestone 4); the
parameters of Lemma 25, the verifier and the planted finding bound of Theorem 26 (milestone 5);
the masked finder of Lemma 27, a promised decider gives a finder at constant query cost
(milestone 6); and the transport to all graph sizes in the proof of Theorem 1 (milestone 7).
Unqualified Lean names are in the namespace `QuantumQueryProblems.FourCycle`; `Lower.x` is
`QuantumQueryProblems.FourCycle.Lower.x` (the endpoint module `Lower/Main.lean`). The endpoints are
restated in full in [`Test/Endpoints.lean`](QuantumQueryProblems/FourCycle/Test/Endpoints.lean),
and [`Test/Axioms.lean`](QuantumQueryProblems/FourCycle/Test/Axioms.lean) audits the axioms of
every declaration.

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
distinct vertices. The endpoints above use the library's oracle model instead: its XOR oracle has
an idle query index and a blank answer, on which it acts as the identity, and graphs are read
through `Sym2 (Fin N)`, which contains the diagonal pairs (they read `0`). Two pieces close this
gap. The library defines the standard model and proves it equivalent to its own XOR model, in
`Quantum/PlainOracle.lean` and `Quantum/PlainSimulation.lean`; in the first four rows `Plain.x` is
`QuantumQueryComplexity.Plain.x`. `FourCycle/PlainEndpoints.lean` applies the equivalence to both
endpoints; in the last two rows `Plain.x` is `QuantumQueryProblems.FourCycle.Plain.x`.

| Statement | Lean | Class |
| --- | --- | --- |
| The standard model: basis `ι × Bool × W`, oracle `\|i, b, w⟩ ↦ \|i, b ⊕ a i, w⟩`, algorithms, error and query complexity | `Plain.PBasis`, `Plain.plainOracleMat`, `Plain.PAlg`, `Plain.PAlg.state`, `Plain.PlainComputesWithErrorOn`, `Plain.PlainQueryCounts`, `Plain.plainQQueryOn` | Library definitions (as in the paper) |
| A standard-model algorithm is a library algorithm with the same queries and output distribution | `Plain.PAlg.toXor`, `Plain.qProb_toXor_state`, `Plain.xorComputes_toXor` | Library (the unitaries act on the sector `(some i, some b, w)` and as the identity elsewhere) |
| A library XOR-model algorithm is simulated in the standard model with the same number of queries | `QuantumQueryComplexity.QAlg.toPlain`, `Plain.qProb_toPlain_state`, `Plain.plainComputes_toPlain` | Library (the plain register is parked at an index `i₀` with answer `(\|0⟩ + \|1⟩)/√2`; an involutive permutation around each query moves `(some i, some b)` into it, so idle and blank queries become harmless plain queries) |
| The two models have the same query counts and complexities, for a nonempty index type | `Plain.plainQueryCounts_eq`, `Plain.plainQQueryOn_eq` | Library |
| [4C] Theorem 1 in the standard model, indices = pairs of distinct vertices | `Plain.OffDiag`, `Plain.offRead`, `Plain.detection_lower_plain` (`N^{19/18}/10⁴⁸ ≤ t` for `N ≥ 10⁴⁵`), `Plain.unique_bipartite_detection_lower_plain` (cross-edge bits, at most one four-cycle), `Plain.unique_bipartite_detection_lower_plain_offDiag` (the same promise with the full oracle on the pairs of distinct vertices of `Fin N`) | Same constants as the XOR endpoints |
| [4C] Theorem 2 in the standard model | `Plain.exists_plain_upper`, `Plain.detection_upper_plain` (`2K·2^{1/4}·N^{5/4}`), `Plain.detection_upper_rms_plain` (`2K·N·√D`) | Same constants as the XOR endpoints; for `N ≥ 2`, where the index type is nonempty (for `N ≤ 1` the standard model has no basis states) |

This correspondence was prepared with AI assistance and checked against [4C] and the
Lean statements; that review was AI-assisted, not independent.
