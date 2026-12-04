# Four-cycle detection: correspondence with the papers

This document maps the `FourCycle` library target to *A superlinear quantum query lower bound for
four-cycle detection* (draft of 19 November 2026, abbreviated [4C]), and, in its last section,
to the companion log-free upper bound [4CU]. The lower-bound target is Theorem 1 of [4C], an
`Ω(N^{19/18})` decision lower bound for adjacency queries, formalized as
`Lower.detection_lower` (every graph on `Fin N`) and `Lower.unique_bipartite_detection_lower`
(public bipartition, at most one four-cycle), each with a value-oracle version, for `N ≥ 10⁴⁵`
with `C = 10⁴⁸`. The plan is [`FORMALIZATION_PLAN.md`](FORMALIZATION_PLAN.md); all seven
milestones are done: the rectangle combinatorics of §2 and of Lemma `lem:sums` (milestone 1); the
negative and planted laws, Lemma `lem:plant` and the local comparison map of Lemma `lem:local`
(milestone 2); the resampling estimates of §3, that is the degree tail, Lemma `lem:interact` and
the estimates (block), (move) and (order) (milestone 3); Lemma `lem:sums` and the query bound of
§4 (milestone 4); the parameters, the verifier and the planted finding bound (milestone 5); the
vertex-mask reduction of the proof of Theorem 1, a promised decider gives a finder at constant
query cost (milestone 6); and the transport to all graph sizes (milestone 7). Unqualified Lean
names are in the namespace `QuantumQueryProblems.FourCycle`; `Lower.x` is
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
- Vertices of `K_{n,n}` are `Vert n = Fin n ⊕ Fin n` (rows `inl u`, columns `inr v`); `star w` is
  `B_w`, `degIn x w` is `deg_x(w)`, `maxDegIn x` is `max_w deg_x(w)`, and `dThr n q = ⌈4np⌉` is
  `D`. The paper's `b = Pr_μ[max_w deg_x(w) > D]` enters the estimates as any upper bound `b` on
  that probability.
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
| Theorem 1, "contains a four-cycle" | `IsFourCycle`, `HasFourCycle`, `fourCycles`, `hasFourCycle_iff_nonempty` | As in the paper |
| §1–2, a four-cycle of a bipartite adjacency matrix is an all-ones `2 × 2` rectangle | `fourCycles_bipGraph`, `card_fourCycles_bipGraph`, `hasFourCycle_bipGraph_iff` | As in the paper (each four-cycle comes from exactly one present rectangle) |
| `C_4 = K_{2,2}`: one four-cycle on the smallest host | `card_fourCycles_K22` | As in the paper |
| §2, the family `𝒞` of rectangles, "each identified with its four edges" | `Rect`, `Rect.edges`, `Rect.card_edges`, `Rect.edges_injective` | As in the paper |
| §2, `M = C(n,2)^2` | `card_rect` (`C(a,2) C(b,2)`), `card_rect_fin` | Generalization (any part sizes) |
| Lemma `lem:plant`, candidates sharing exactly one edge with `C` | `card_share_one` (`4(a-2)(b-2)`), `card_share_one_fin` (`4(n-2)^2`) | Exact count; the paper uses the bound `4(n-1)^2` |
| Lemma `lem:plant`, candidates sharing two edges | `card_share_two` (`2(a-2) + 2(b-2)`), `card_share_two_fin` (`4(n-2)`) | Exact count; the paper uses the bound `4(n-1)` |
| Lemma `lem:plant`, "opposite edges determine the rectangle"; three shared edges | `Rect.eq_of_opposite`, `Rect.eq_of_three_le_card_inter` | As in the paper |
| §3, rectangles through a query `e` (the family `𝒜`) | `card_mem_edges` (`(a-1)(b-1)`), `card_mem_edges_fin` (`(n-1)^2`) | As in the paper |
| §3, `𝓑_u`, `𝓑_v`; "a rectangle containing both endpoints contains `e`" | `oneEndRow`, `oneEndCol`, `oneEndCol_eq_map_swap`, `card_oneEndRow`, `card_oneEndCol`, `mem_edges_of_mem_of_mem` | As in the paper |
| Lemma `lem:sums`, table: `𝒜`, adjacent edge, `n-1` copies | `card_mem_edges_adj_row`, `card_mem_edges_adj_col` (`a-1`, `b-1`); `card_mem_edges_adj_row_fin`, `card_mem_edges_adj_col_fin` | As in the paper |
| Lemma `lem:sums`, table: `𝒜`, opposite edge, `1` copy | `card_mem_edges_opp` | As in the paper |
| Lemma `lem:sums`, table: `𝓑_u`, edge in row `u`, `(n-1)(n-2)` copies | `card_oneEndRow_mem_row` (`(a-1)(b-2)`), `card_oneEndRow_mem_row_fin`; for `𝓑_v`: `card_oneEndCol_mem_col` | As in the paper |
| Lemma `lem:sums`, table: `𝓑_u`, edge in row `a ≠ u`, `n-2` copies | `card_oneEndRow_mem_other` (`b-2`), `card_oneEndRow_mem_other_fin`; for `𝓑_v`: `card_oneEndCol_mem_other` | As in the paper |
| §2, the negative law `μ`, "`ν` conditioned on avoiding every rectangle" | `Density`, `prior`, `negDist`, `negCB`, `rectSets`, `avoids_negCB_iff` (allowed = no four-cycle in `bipGraph x`) | As in the paper |
| §2, `G_C`, the positive law `μ_C` ("outside coordinates conditioned on `G_C`, then fill `C`"), uniform labels | `setC` (the input `(z, U)`), `UniqueRect`, `PlantOK` (`G_C`), `uniqueRect_iff`, `probOf_uniqueRect_pos` (all-zero outside coordinates lie in `G_C`), `posDist`, `mass_pos_posDist_iff`, `posMix`, `mass_pos_negDist_iff` | As in the paper (`μ_C` is `ν` conditioned on `C` being the unique rectangle, which is the same law) |
| Lemma `lem:plant`: `μ(G_C) ≥ 1 − 4(n−1)²p³ − 4(n−1)p²` | `one_sub_le_probOf_plantOK` | As in the paper (the proof uses the exact counts `4(n−2)²`, `4(n−2)` and domination, `CondBern.probOf_le_prior`) |
| Proof of Lemma `lem:local`: `Z`, `Z_C`, `μ(G_C) = (1−p⁴)Z_C/Z`, `r_C = Z/((1−p)⁴Z_C) = (1−p⁴)/((1−p)⁴μ(G_C)) = O(1)` | `Z`, `ZC`, `rC`, `Z_eq`, `Z_pos`, `ZC_pos`, `rC_pos`, `probOf_uniqueRect_eq`, `posDist_mass`, `probOf_plantOK_eq`, `rC_eq`, `rC_le` (`r_C ≤ 17` when `np ≥ 1` and `1000n²p³ ≤ 1`) | Explicit constant |
| "These five inputs are negative"; the positive weight of `z` is `r_C` times the negative weight of `(z, ∅)` | `mass_pos_negDist_setC`, `posDist_mass_eq` | As in the paper |
| §2, `T_C f = f₀ + ∑_{i∈C}(f_i − f₀)`, constant-preserving | `fZero`, `fOne`, `fiveMap`, `wvec_fiveMap_mul`, `fiveMap_mul_eq`, `fiveMap_mulVec_ket` | As in the paper |
| Lemma `lem:local`, (local): `E‖f₀‖² ≤ r_C‖f‖²`, `E‖f_i − f₀‖² ≤ r_C‖D_i f‖²/p`, `‖T_C f‖² ≲ ‖f‖² + p⁻¹∑_{i∈C}‖D_i f‖²`, `‖T_C‖² ≲ p⁻¹` | `jNormSq_fZero_le`, `jNormSq_fOne_sub_fZero_le`, `jNormSq_fiveMap_mul_le` (constant `5r_C`), `jNormSq_fiveMap_mul_le_div` (`25r_C/p`) | Explicit constants |
| Lemma `lem:local`, (localphase), and "for `e ∉ C` the local query discrepancy vanishes" | `phaseComm_fiveMap_mul_of_mem` (`−2∑_{i∈C∖{e}}(f_i − f₀)`), `jNormSq_phaseComm_fiveMap_mul_le` (`12r_C/p`), `phaseComm_fiveMap_of_not_mem` | Explicit constants |
| §3, "two distinct edges `i, j` interact" ([CGZ, (4.16)]) | the library's `CondBern.Interact` for `negCB n q`; `interact_negCB_iff` | As in the paper (the library's predicate also allows `i = j`; every count below is over `j ≠ i`) |
| §3, `D = ⌈4np⌉`, `b ≤ 2n exp(−Ω(np))` | `dThr`, `cTail` (`c₀ = 4 log 4 − 3`), `one_le_cTail`, `prior_probOf_degIn_ge`, `negDist_probOf_maxDegIn_gt` (`b ≤ 2n exp(−c₀ np)`) | Explicit constant |
| Lemma `lem:interact`, first part: `≤ 3D²` interacting edges under `max_w deg_x(w) ≤ D` | `card_interact_le` | As in the paper |
| Lemma `lem:interact`, second part: `≤ D²` interacting edges of `B_w`, uniformly over the settings of `B_w` | `outStar`, `outStar_congr`, `maxDegIn_outStar_le`, `blockInteract_star_le` | As in the paper (the hypothesis is on `outStar w x`, which ignores the coordinates of `B_w`) |
| §3, `h_C(j) = \|V(j) ∩ V(C)\|`, `h_C ≤ 2`, `∑ⱼ h_C(j) = 4n`, interacting weight `≤ d = 6D²` | `rectVerts`, `hC`, `hC_eq`, `hC_le_two`, `sum_hC`, `sum_hC_interact_le` | As in the paper |
| §3, `L_w`, `F_w`, `H_C = ∑_{w∈V(C)} L_w`, `F_C` | `starOp`, `starAvg`, `rectOp`, `rectOp_eq_sum_starOp`, `rectAvg` | As in the paper |
| §3, `F_C` preserves constants and contracts both norms ([CGZ, Lemma 4.2]) | `rectAvg_mulVec_ket`, `infNormSq_rectAvg_mul_le`, `jNormSq_rectAvg_mul_le` | As in the paper |
| §3, (order): `‖F_C Dᵢ f‖² ≤ ⟨Dᵢ f, F_w Dᵢ f⟩` for `w ∈ V(C)` | `rectAvg_le_starAvg`, `rectAvg_sq_le_rectAvg`, `jNormSq_rectAvg_condDiff_le` | As in the paper |
| §3, "for large `n`": `D ≤ 5np`, `pD² ≤ 1/10`, `d ≤ 4n`, `pd < 2/5` | `dThr_le` (`D ≤ 5np`), `p_mul_dThr_sq_le` (`pD² ≤ 1/10`), `six_mul_dThr_sq_le` (`d = 6D² ≤ 4n`), `six_mul_p_mul_dThr_sq_le` (`pd = 6pD² ≤ 2/5`, the non-strict form that `CondBern.lemma_4_6` requires), under `np ≥ 1` and `1000 n²p³ ≤ 1` | Explicit hypotheses (the paper's `p` gives `n²p³ = 10⁻⁶`; `np ≥ 1` for `n ≥ 10⁶`) |
| (block): `∑_{j∈B_w} ⟨Dⱼf, F_wDⱼf⟩ ≤ 3R‖f‖² + nb‖f‖∞²` | `starAvg_block` (via `CondBern.lemma_4_5`) | As in the paper |
| (move): `‖DᵢF_Cf‖² ≤ 4‖F_CDᵢf‖² + (p/R)‖f‖² + O(n²b)‖f‖∞²` | `rectAvg_move` (via `CondBern.lemma_4_6`), with the coefficient `64p²(4n)²b/R²` written out | Explicit constant |
| Lemma `lem:sums`, the families `𝒜`, `𝓑_u`, `𝓑_v` and `h_C(e) = 2, 1, 1, 0` on them | `rectThrough`, `mem_rectThrough`, `card_rectThrough`, `card_rectThrough_le`, `card_oneEndRow_le`, `card_oneEndCol_le`, `hC_eq_two_of_mem_rectThrough`, `hC_eq_one_of_mem_oneEndRow`, `hC_eq_one_of_mem_oneEndCol`, `notMem_edges_of_mem_oneEndRow`, `notMem_edges_of_mem_oneEndCol`, `hC_eq_zero_of_notMem` | As in the paper |
| Lemma `lem:sums`, (sa) and (sb) | `rectangle_sums_through` and `rectangle_sums_through_le` (`(36nR + 3n²p/R)‖f‖² + 780n⁴b‖f‖∞²`); `rectangle_sums_oneEndRow`, `rectangle_sums_oneEndCol` and their `_le` forms (`(24n²R + 2n³p/R)‖f‖² + 520n⁵b‖f‖∞²`) | Explicit constants; the `_le`-free forms keep the coefficient of (move); `𝓑_v` is proved directly rather than by transposition |
| (res): `[Q_e, F_C] = (h_C(e)/R) F_C K_e F_C` | `rectAvg_phase_comm` (the library's `FinDist.phaseOp_comm_resolvent`) | As in the paper |
| §3, `(Υf)_C = T_C F_C f`; it preserves constants (`T_C` and `F_C` do, §2 and §3); the norm on positive inputs is `M⁻¹∑_C‖g_C‖²` (§2, the comparison criterion) | `upsilon`, `posDist_mass_pos_of_posMix`, `wvec_upsilon_mul`, `upsilon_mulVec_ket`, `jNormSq_phaseComm_upsilon` | As in the paper |
| §4, `g_C = (Q_e⁺T_C − T_CQ_e)F_C f + T_C[Q_e, F_C]f`; "it vanishes when `C` avoids both endpoints" | `phaseComm_fiveMap_rectAvg`, `phaseComm_fiveMap_rectAvg_eq_zero` | As in the paper |
| §4, (a) and (b) | `sum_rectThrough_le` (`(15000nR/p + 1300n²/R + 14000n²/R²)‖f‖² + 320000n⁶b‖f‖∞²`), `sum_oneEndRow_le`, `sum_oneEndCol_le` (`(70000n²/R + 12000n³p/R²)‖f‖² + 3·10⁶n⁶b‖f‖∞²`) | Explicit constants; the tail terms are stated with `n⁶b`, and the `𝓑` sums use the variance form of (local) |
| §4, (criterion) with `α ≲ M⁻¹(nR/p + n²/R + n²/R² + n³p/R²)`, `β ≲ n⁶b/M` | `queryBound`: the library's `CompBound` for `upsilon n q R` with `α = alphaShape qbK₁ n q R`, `β = betaShape qbK₂ n b`, for every finite workspace | Explicit constants `qbK₁ = qbK₂ = 10¹²` (the proof needs about `1.4·10⁵` and `6.3·10⁶`) |
| Parameters: `p = n^{−2/3}/100`, `R = (np)^{2/3}`; for large `n`, `np ≥ 1`, `1/p ≤ n`, `M ≥ n⁴/16` | `pOf`, `qOf`, `pOf_eq`, `ROf`, `n_mul_qOf_p`, `one_le_n_mul_p`, `thousand_mul_le`, `inv_p_le`, `one_le_ROf`, `card_rect_ge` | Explicit threshold `n ≥ 10⁶` (`pOf` uses `max n 1`, so `qOf n` is a density for every `n`) |
| `b = O(n⁻⁷)` since `np = n^{1/3}/100` | `tailConst` (`2·24!·10⁴⁸`), `tail_le` (via `Real.pow_div_factorial_le_exp` at degree 24) | Explicit constant |
| `α + mβ = O(n^{−19/9})` with `m = n²` | `alphaShape`, `betaShape`, `finalConst` (`320K₁ + 16·tailConst·K₂`), `alpha_add_beta_le`, `sqrt_alpha_add_beta_le` | Explicit constants |
| "A verifier checks that the output specifies two vertices in each part, then queries the four cross edges. Its accepting projection annihilates the negative state" | `RectOut`, `rectEdge`, `rectQry`, `rectVerifier`, `rectVerifier_accepts_iff`, `rectVerifier_complete`, `rectVerifier_sound` | As in the paper (outputs have type `Option (Rect …)`, so a valid specification is enforced by the type) |
| (hybrid): `√σ ≤ (t+4)√(α + mβ)` ([CGZ, Theorem 4.1]) | `finding_bound` (via `theorem_4_1`), `finding_bound_std` (value oracle, `2t + 4`, via `theorem_4_1_std`) | As in the paper |
| The planted finding bound at the chosen parameters | `finding_bound_params`, `finding_bound_params_std`: `√σ ≤ (t+4)√K n^{−19/18}` (resp. `2t+4`) for `n ≥ 10⁶`, `K = finalConst qbK₁ qbK₂` | Explicit constants |
| Proof of Theorem 1, the promise and the answer | `presentRects`, `card_presentRects`, `hasRect`, `hasRect_eq_true_iff`, `Promised` | As in the paper |
| Proof of Theorem 1, a mask `s ∈ {0,1}^{2n}` keeps the edges with both endpoints selected, "leaving other vertices isolated" | `Mask`, `maskIn`, `maskIdx`, `padRead_maskIdx`, `present_maskIn_iff` | As in the paper |
| "Every masked graph satisfies the promise. Its answer is `a_W(s) = ∏_{w∈W} s_w`" | `card_presentRects_maskIn_le`, `hasRect_maskIn` | As in the paper |
| "A query to the masked graph uses at most two original queries, coherently in `s`" | `maskDecider` (`QAlg.restrictIdx` along `maskIdx s`: an exact `t`-query XOR simulation with erased edges as known zeros; then `QAlg.simToStd`: two value queries per XOR query), `maskRoutine`, `maskDecider_init`, `maskDecider_readout` (all masks share the initial vector and the readout) | Change of proof (index restriction instead of computing and uncomputing the masked bit; the same two queries per query) |
| "Amplify the decider to error `η = 2^{-14}` using a constant number of repetitions … apply a sign for acceptance, and uncompute" | `signedRoutine` (168 copies by `powRoutine`, `maj_twelve_le` at `14`, `signMat` of the majority bit, `QRoutine.conjFixed`), `signedRoutine_len` (`2 · 168 · 2t = 672t`) | Explicit constant (168 copies) |
| "For each mask the resulting state is within `2√η` … of the ideal phase `(−1)^{a_W(s)}` on clean ancillas" | `qNormSq_signedRun_sub_le` (squared distance `≤ 4 · 2^{-14}`) | As in the paper |
| "The same error bound holds on a uniform superposition because different masks remain orthogonal" | `QRoutine.sig` (one invocation costs the common length `672t`), `finderInit`, `finderRoutine` | As in the paper |
| "Apply a Hadamard transform to the mask" | `walshSign`, `sum_walshSign_mul`, `walsh`, `walsh_mem_unitaryGroup`, `maskWalsh`, `maskWalsh_mem_unitaryGroup`, `maskWalsh_mulVec_sum` | As in the paper (character orthogonality proved directly rather than through `ZqFourier`) |
| "The ideal amplitude at the indicator of `W` is … `= −1/8`" | `walshCoeff_rectMask` | As in the paper |
| "The bipartition determines the four edges from `W`" | `rectMask`, `decode`, `decode_rectMask`, `finderReadout` | As in the paper |
| "Measurement therefore returns `W` with probability at least `(1/8 − 2√η)² > 1/100`"; "this search algorithm uses `O(q)` queries" | `maskedFinder`, `maskedFinder_prob` (`≥ 49/4096` after `672t` value queries, on every input whose only rectangle is `C`), `maskedFinder_successProbOn` (the witness relation, on every input with exactly one rectangle) | Explicit constants |
| "… so `q = Ω(n^{19/18})`" | `Lower.promised_square_bound` (a `t`-query XOR decider on `Promised n` gives `7/64 ≤ (1344t + 4)√K n^{−19/18}` for `n ≥ 10⁶`, by `maskedFinder_successProbOn` on the support of `posMix` and `finding_bound_params_std` applied to the finder at `q = 672t` value queries, whose factor `2q + 4 = 1344t + 4` comes from the XOR simulation and the four verifier queries), `Lower.sqrt_finalConst_le` (`√K ≤ 5·10⁴²`) | Explicit constants |
| "Taking `n = ⌊N/2⌋` and adding one isolated vertex for odd `N`", bipartite case | `Lower.padIdx` (columns `j ≥ n` of `Fin (N − N/2)` are known zeros), `Lower.widen`, `Lower.present_widen_iff`, `Lower.exists_widen_of_present`, `Lower.card_present_padRead_le`, `Lower.hasFourCycle_padRead_iff`, `Lower.promised_of_bip` (restriction along `padIdx` with the same query count, the library's `QAlg.restrictIdx`) | As in the paper |
| Theorem 1, "the same bound holds when `G` is bipartite with a given bipartition and contains at most one four-cycle" | `Lower.PromisedBip`, `Lower.fourCycleAnswer`, `Lower.fourCycleAnswer_eq_true_iff`, `Lower.unique_bipartite_detection_lower` (`N^{19/18}/10⁴⁸ ≤ t` for `N ≥ 10⁴⁵`, XOR oracle on the cross-edge bits), `Lower.unique_bipartite_detection_lower_std` (value oracle, `N^{19/18}/(2·10⁴⁸) ≤ t`) | Explicit constants (the queries are to the cross-edge bits, the adjacency queries that are not known zeros for a public bipartition) |
| Theorem 1: `N`-vertex simple graph, adjacency-matrix oracle, success at least `2/3` on every input needs `Ω(N^{19/18})` queries | `Lower.adjRead`, `Lower.bipEmb`, `Lower.liftBip`, `Lower.crossIdx`, `Lower.adjRead_liftBip`, `Lower.hasFourCycle_map_iff`, `Lower.detection_lower` (`N^{19/18}/10⁴⁸ ≤ t` for `N ≥ 10⁴⁵`, XOR oracle), `Lower.detection_lower_std` (value oracle, `N^{19/18}/(2·10⁴⁸) ≤ t`) | Explicit constants (a decider correct on every graph restricts, with the same query count, to a decider for the bipartite promise problem, whose inputs are graphs on `Fin N` with the parts `{0, …, N/2 − 1}` and `{N/2, …, N − 1}`) |

The "number of stars" column of the table (`2`, `n-1`, `1`, `n-1`) is not stated separately: it
is the number of choices of the shared endpoint or of the other row, and enters when the sums
are assembled in `Lower/RectangleSums.lean` (sums of `‖F_C D_i f‖²` at most `3n` times the star
bound for `𝒜` and `2n²` times it for `𝓑_u`, `𝓑_v`).

**Constants of Theorem 1.** The planted finding bound holds with `K = finalConst qbK₁ qbK₂ =
320·10¹² + 32·24!·10⁶⁰ ≈ 1.99·10⁸⁵` (`√K ≤ 5·10⁴²`), from `qbK₁ = qbK₂ = 10¹²` and the tail
constant `2·24!·10⁴⁸`. With `n = N/2 ≥ 5·10⁴⁴`, the verifier cost `4` is absorbed and
`N ≤ 3n`, `3^{19/18} ≤ 4` give `N^{19/18}/10⁴⁸ ≤ t` for `N ≥ 10⁴⁵`. The plan's recipe,
`N₀ = 2 max(n₀, ⌈80√K⌉)` and `C = 26880·3^{19/18}√K`, gives about `7.1·10⁴⁴` and `3.8·10⁴⁷`,
below the round values used.

## The log-free upper bound

This section maps the upper-bound part of the target to *A log-free quantum query upper bound for
four-cycle detection* (draft of 19 November 2026, abbreviated [4CU]). Its Theorem 1 is formalized
as `Upper.detection_upper` / `Upper.detection_upper_std` (all graphs) and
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
- [4CU]'s dual adversary bound [CLM, Definition 2.1 and Theorem 2.2] is the library's promise dual
  (`DualPairOn`, `HasDualOn`) with its extraction `exists_algorithm_of_dualPairOn_uniform`
  (error `1/16` with at most `8192(1 + c)` queries for a dual of cost `c`).

| [4CU] | Lean | Class |
| --- | --- | --- |
| §1, "a graph contains a four-cycle iff two vertices have two distinct common neighbors" | `hasFourCycle_iff_commonNeighbors`, `commonNeighbors_subsingleton`, `Upper.hasFourCycle_iff_exists_posPair`, `Upper.card_inter_nbrs_le_one` | As in the paper (the four-vertex definition of the lower bound is kept, and the paper's characterization is proved equivalent) |
| (dual): vectors `a_{x,e}`, `b_{y,e}` with `∑_{e : x_e ≠ y_e} ⟨a, b⟩ = 1` give `O(√(C₀C₁))` queries, by reciprocal rescaling | `Upper.ownVec`, `Upper.upperDual` (the library's two-copy promise dual, as in `hasDual_of_oriented`), `Upper.hasDualOn_upper` (cost `√A·√B` for witness sizes `A`, `B`) | As in the paper |
| "Query histories": the row of `v`, the continuation for `u ≠ v` over `S ∖ {u}` stopping at the second one; a negative input visits every row and continuation, a positive input one path | `Upper.Node`, `Upper.Node.edge`, `Upper.rowOf`, `Upper.nbrs`, `Upper.maskRow`, `Upper.onesBefore`, `Upper.NegVisits`, `Upper.PosVisits`, `Upper.IsPosPair`, `Upper.posPair` | As in the paper (a node is labelled by `v`, the completed row through `S`, `u` and the answer prefix in the library's fixed order `idxRank`) |
| "Give each query node an orthogonal coordinate … `√w_{x_e}(q)` … `1/√w_{1−y_e}(q)` … Thus (dual) holds" | `Upper.negCoefW`, `Upper.posCoefW` and `Upper.filtered_negCoefW_posCoefW` (for any positive node weights), `Upper.existsUnique_firstDisagreement` (exactly one shared node reads different bits); at the construction's weights `Upper.weight`: `Upper.negCoef`, `Upper.posCoef`, `Upper.filtered_negCoef_posCoef` | As in the paper |
| "Reading the first neighborhood": `w₀ = h(k) = (t+k)(t+k+1)/t`, `w₁ = N`; positive row at most `2`, negative row at most `N h(d) + N d` | `Upper.hW`, `Upper.weight`, parts of `Upper.posCost_le` and `Upper.negCost_le` | As in the paper |
| "Checking a second vertex": `w₀ = 1`, `w₁ = max(1, d)`; positive continuation at most `3`, so `C₁ ≤ 5`; negative continuation at most `2d` | `Upper.posCost_le` (`≤ 5`), part of `Upper.negCost_le` | As in the paper |
| "Summing over vertices": `h(d) ≤ 4(t + d²/t)`, (cost), `t = D`, Cauchy–Schwarz, `C₀ = O(N²D)` | `Upper.hW_le`, `Upper.negCost_le` (`∑_v (N h(d_v) + 3N d_v)`), `Upper.negCost_le_rms` (`≤ 11N²D`) | Explicit constant |
| Theorem 1, second sentence: `∑_v d_v² ≤ ND²` on every negative input gives `O(N√D)` | `Upper.exists_queryCount_family`, `Upper.detection_upper_rms` (`2K·N·√D` XOR queries), `Upper.detection_upper_rms_std` (`K·N·√D` value queries) | Explicit constants (positive inputs unrestricted) |
| "Counting length-two paths by their endpoints gives `∑_v C(d_v, 2) ≤ C(N, 2)` … `∑_v d_v² ≤ 2N(N−1)`" | `Upper.sum_degree_sq_eq` (ordered walks of length two), `Upper.sum_degree_sq_le` | As in the paper (ordered-pair form of the count) |
| Theorem 1, first sentence: `O(N^{5/4})`, with `D = √(2N)` | `Upper.exists_queryCount_upper`, `Upper.detection_upper` (`2K·2^{1/4}·N^{5/4}` XOR queries), `Upper.detection_upper_std` (`K·2^{1/4}·N^{5/4}` value queries) | Explicit constants |
| Graphs on fewer than four vertices | `Upper.not_hasFourCycle_of_lt_four` (the constant answer, zero queries) | Detail not in the paper |
| The projective-plane remark (the second stage is tight) | — | Not formalized (a remark, not used by Theorem 1) |

## The standard XOR model

Both papers count queries to the standard XOR oracle `|e, b⟩ ↦ |e, b ⊕ x_e⟩` on the pairs of
distinct vertices. The endpoints above use the library's oracle model instead: its XOR oracle has
an idle query index and a blank answer, on which it acts as the identity, and graphs are read
through `Sym2 (Fin N)`, which contains the diagonal pairs (they read `0`). Two pieces close this
gap. The library defines the standard model and proves it equivalent to its own XOR model, in
`Quantum/PlainOracle.lean` and `Quantum/PlainSimulation.lean`; in the first four rows `Plain.x` is
`QuantumQueryComplexity.Plain.x`. `FourCycle/PlainEndpoints.lean` applies the equivalence to both
endpoints; in the last two rows `Plain.x` is `QuantumQueryProblems.FourCycle.Plain.x`.

| Statement | Lean | Class |
| --- | --- | --- |
| The standard model: basis `ι × Bool × W`, oracle `\|i, b, w⟩ ↦ \|i, b ⊕ a i, w⟩`, algorithms, error and query complexity | `Plain.PBasis`, `Plain.plainOracleMat`, `Plain.PAlg`, `Plain.PAlg.state`, `Plain.PlainComputesWithErrorOn`, `Plain.PlainQueryCounts`, `Plain.plainQQueryOn` | Library definitions (as in the papers) |
| A standard-model algorithm is a library algorithm with the same queries and output distribution | `Plain.PAlg.toXor`, `Plain.qProb_toXor_state`, `Plain.xorComputes_toXor` | Library (the unitaries act on the sector `(some i, some b, w)` and as the identity elsewhere) |
| A library XOR-model algorithm is simulated in the standard model with the same number of queries | `QuantumQueryComplexity.QAlg.toPlain`, `Plain.qProb_toPlain_state`, `Plain.plainComputes_toPlain` | Library (the plain register is parked at an index `i₀` with answer `(\|0⟩ + \|1⟩)/√2`; an involutive permutation around each query moves `(some i, some b)` into it, so idle and blank queries become harmless plain queries) |
| The two models have the same query counts and complexities, for a nonempty index type | `Plain.plainQueryCounts_eq`, `Plain.plainQQueryOn_eq` | Library |
| [4C] Theorem 1 in the standard model, indices = pairs of distinct vertices | `Plain.OffDiag`, `Plain.offRead`, `Plain.detection_lower_plain` (`N^{19/18}/10⁴⁸ ≤ t` for `N ≥ 10⁴⁵`), `Plain.unique_bipartite_detection_lower_plain` (cross-edge bits, at most one four-cycle), `Plain.unique_bipartite_detection_lower_plain_offDiag` (the same promise with the full oracle on the pairs of distinct vertices of `Fin N`) | Same constants as the XOR endpoints |
| [4CU] Theorem 1 in the standard model | `Plain.exists_plain_upper`, `Plain.detection_upper_plain` (`2K·2^{1/4}·N^{5/4}`), `Plain.detection_upper_rms_plain` (`2K·N·√D`) | Same constants as the XOR endpoints; for `N ≥ 2`, where the index type is nonempty (for `N ≤ 1` the standard model has no basis states) |

This correspondence was prepared with AI assistance and checked against the [4C] draft and the
Lean statements; that review was AI-assisted, not independent.
