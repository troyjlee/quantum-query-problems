# Triangle finding: correspondence with the papers

This document maps the `Triangle` library target to Cornelissen, Gilani and Zhou, *A Quantum
Lower Bound for Triangle Finding* [CGZ]. It covers Theorem 1.1 and all of Section 5. Section,
lemma, equation and page numbers refer to arXiv:2611.06751v1. It
also covers the decision version of Theorem 1.1, which [CGZ] state on page 4 without proof, proved
here through the search-to-decision reduction of [CGP26, Lemma 3.4]
([triangle detection](#triangle-detection)), and Corollary 1.2, proved here by a deterministic
reduction from triangle detection ([Corollary 1.2](#corollary-12)). The log-free `O(N^{5/4})` upper bound of
Carette, Laurière and Magniez [CLM] is mapped in [its own section](#the-log-free-upper-bound-clm);
unless said otherwise, the rest of this document concerns the lower bound.

Each row is classed as one of:

- **As in the paper:** same statement, same argument.
- **Explicit constant:** the paper's unspecified absolute constant `c` (or `C₀`, `C₁`) is a
  number, or an explicit expression in `r_T`, which `rT_le` bounds by `9`.
- **Equivalent definition:** a different definition, proved equal to the paper's.
- **Change of statement:** the statement differs from the paper's; the difference is explained.
- **Change of proof:** the statement follows the paper, the argument does not.

Unqualified Lean names are in `QuantumQueryProblems.Triangle.Lower`, in the modules under
[`QuantumQueryProblems/Triangle/Lower/`](../../QuantumQueryProblems/Triangle/Lower/). Names
from the `QuantumQueryComplexity` library are written without the `QuantumQueryComplexity.`
prefix. The library is
[github.com/troyjlee/quantum-query-complexity](https://github.com/troyjlee/quantum-query-complexity).
It is pinned in `lakefile.toml` at `194b3f5`. Its pull request #3 added `Realizes.bind` and
`xorQQueryOn_le_of_padRead` for the detection proof. The library's
[paper correspondence][lib-corr] covers the results of [CGZ] Section 4 and Lemma 5.2.

Contents: [endpoints](#endpoints), [the correspondence](#the-correspondence),
[triangle detection](#triangle-detection), [Corollary 1.2](#corollary-12),
[the log-free upper bound](#the-log-free-upper-bound-clm),
[results used from the library](#results-used-from-the-library),
[changes of statement](#changes-of-statement), [changes of proof](#changes-of-proof),
[constants](#constants), [positivity and nonemptiness](#positivity-and-nonemptiness),
[checks and reproducibility](#checks-and-reproducibility).

## Endpoints

### Theorem 1.1

[CGZ] page 3: the quantum query complexity of triangle finding is `Ω(N^{13/12})`.

```lean
theorem theorem_1_1 (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G o => IsTriangleOut G o) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ≤ t
```

- **Input:** an `N`-vertex simple graph `G : SimpleGraph (Fin N)`. It is read in the unordered
  adjacency model: the query index is `Sym2 (Fin N)`, and the bit at `s(u, v)` is `1` iff `uv` is
  an edge (`adjRead`). Diagonal pairs `s(v, v)` can be queried and always read `0`.
- **Algorithm:** any algorithm `A` on any finite workspace `W`, making `t` XOR queries. The
  workspace is chosen with the algorithm, after `N`.
- **Output:** an ordered triple of vertices. It is valid iff it is pairwise adjacent
  (`IsTriangleOut`), so any triangle counts, in any order.
- **Hypothesis:** success probability at least `2/3` on every graph containing a triangle.
  Nothing is assumed on triangle-free graphs. This is the paper's bounded-error search
  ([CGZ] Section 3.2, page 15).
- **Conclusion:** `t ≥ N^{13/12}/50000` for every `N ≥ 3·10⁸`.
- **Value oracle:** `theorem_1_1_std` gives `t ≥ N^{13/12}/100000` for an algorithm making `t`
  value queries (`successProbOn`). It is derived through the library's `QAlg.simToXor`, which
  simulates one value query with two XOR queries.
- **Standard model:** `Plain.theorem_1_1_plain`
  ([Lower/PlainEndpoints](../../QuantumQueryProblems/Triangle/Lower/PlainEndpoints.lean)) gives
  the same `t ≥ N^{13/12}/50000` for an algorithm `A : PAlg (OffDiag N) _ W` making `t` standard
  XOR queries to the pairs of distinct vertices (`offRead`). The algorithm is embedded in the
  library's model (`Plain.PAlg.toXor`) and its queries extended to `Sym2 (Fin N)` along the
  inclusion (`QAlg.restrictIdx`), at the same query count and with the same success.

### Theorem 5.1

[CGZ] page 26, (5.1)–(5.2), with `C₀ = 1` and `C₁ = 2200`.

```lean
theorem theorem_5_1 [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Coord G) Bool (V × V × V) W) (t : ℕ) :
    Real.sqrt ((posMix G q).avgXorSuccessProb A t (fun ty => ty.2) (fun ty o => TriOut G ty.2 o))
      ≤ 2200 * ((t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6))
```

- **Host graph:** `G : SimpleGraph V` on a finite vertex type, with `m` edges, maximum degree `Δ`,
  and `M ≥ 1` triangles (`[Nonempty (Tri G)]`).
- **Inputs:** subgraphs of `G`, as bit strings on the host edges, `Coord G → Bool`. The labelled
  positive distribution `μ⁺` is `posMix G q`.
- **Hypotheses:** (5.1) with `C₀ = 1`, that is, `p ≤ 1/(10√Δ)` and `log(2m) ≤ Δp`. The structure
  `q : Density` also requires `0 < p ≤ 1/2`. The bound `p ≤ 1/2` follows from (5.1), because
  `M ≥ 1` forces `Δ ≥ 2`. No comparison estimate is a hypothesis: Lemma 5.6 is proved for the
  actual comparison map `Υ`, and Theorem 4.1 is applied to it inside the proof.
- **Success:** relational (`TriOut`): output the vertex set of any candidate present in the input,
  in any order. On the support of `μ_T` the only present candidate is `T`, so this is the
  paper's "finding the triangle".
- **Conclusion:** `√σ ≤ 2200 (t + 3) Δ^{1/3} / (√M p^{1/6})` for every finite workspace, every
  algorithm and every `t`.
- **Value oracle:** `theorem_5_1_std` gives the same with `2t + 3` in place of `t + 3`.
- **Standard model:** `Plain.theorem_5_1_plain`
  ([Lower/PlainEndpoints](../../QuantumQueryProblems/Triangle/Lower/PlainEndpoints.lean)) gives
  the same `C₁ = 2200` and `t + 3` for an algorithm `A : PAlg (Coord G) _ W` making `t` standard
  XOR queries to the host edges, with the average success written out as
  `∑ ty, (posMix G q).mass ty * goodProb A.readout (TriOut G ty.2) (A.state ty.2 t)`. The algorithm
  is embedded in the library's model (`Plain.PAlg.toXor`) at the same query count and with the same
  output distribution.

Both endpoints are restated in full, and proved from the theorems, in
[`QuantumQueryProblems/Test/TriangleEndpoints.lean`](../../QuantumQueryProblems/Test/TriangleEndpoints.lean).

## The correspondence

### Setting and Section 5.1: distributions and local comparison (pages 26–29)

| [CGZ] | Lean | Relation |
| --- | --- | --- |
| Host graph `G`, coordinates `I = E(G)`, candidates `𝒯` (its triangles), `y^U` | `Coord G`, `Tri G` (3-cliques), `triEdges`, `Present`, `setT` ([Graph](../../QuantumQueryProblems/Triangle/Lower/Graph.lean)) | As in the paper. |
| A candidate has three edges; distinct candidates share at most one edge; at most `Δ` candidates contain an edge (page 28, before (5.5)) | `card_triEdges`, `card_triEdges_inter_le_one`, `card_tri_mem_le_maxDegree` | As in the paper. |
| Density `p` and (5.1) | `Density` (`0 < p ≤ 1/2`); hypotheses `hp`, `hlog` of `theorem_5_1` | Explicit constant `C₀ = 1`. See [changes of statement](#changes-of-statement), item 5. |
| `ν = Bernoulli(p)^{⊗I}`, `Ω₋`, `μ₋ = ν( · | Ω₋)` (page 27) | `prior`, `negCB`, `negDist = (negCB G q).dist` ([Distributions](../../QuantumQueryProblems/Triangle/Lower/Distributions.lean)); `avoids_negCB_iff`, `mass_pos_negDist_iff` (`supp μ₋ = Ω₋`) | As in the paper. `μ₋` is the library's conditioned Bernoulli distribution `CondBern` (Section 4.3) whose forbidden sets are the candidates' edge sets. |
| `Z = ν(Ω₋)` | `Z`, `Z_eq`, `Z_pos` | As in the paper. |
| `G_T`, `Z_T = ν_T̄(G_T)`, `μ_T` (pages 27–28) | `PlantOK`, `UniqueTri`, `ZT`, `posDist`; `uniqueTri_iff`, `probOf_uniqueTri_pos`, `probOf_uniqueTri_eq`, `ZT_pos`, `mass_pos_posDist_iff`, `posDist_mass` | Equivalent definition. `posDist` is `ν` conditioned on "`T` is the unique candidate present". `posDist_mass` proves the paper's formula `μ_T(z, 1_T) = ν_T̄(z)/Z_T` on `G_T`, and `0` elsewhere. `ZT` is computed as `ν(G_T)`, which equals `ν_T̄(G_T)` because `G_T` ignores the coordinates of `T`. |
| `μ⁺ = M⁻¹ ∑_T μ_T`, label kept, `|μ⁺⟩` (pages 26–27) | `posMix` (`FinDist.mixture` of the uniform distribution on `Tri G` and `posDist`) | As in the paper. The label is part of the input register but hidden from the queries, which read only `y`. |
| (5.3), `‖g‖² = M⁻¹ ∑_T ‖g_T‖²` | `jNormSq_phaseComm_upsilon` ([QueryError](../../QuantumQueryProblems/Triangle/Lower/QueryError.lean)) | Proved for the vectors it is applied to, `g = (Q⁺ₑΥ − ΥQ⁻ₑ)f`. The general decomposition is not stated separately. |
| Lemma 5.2 | Library `CondBern.probOf_le_prior` | Change of statement and of proof (in the library): only the consequence is formalized, by Harris's inequality instead of the coupling. See [results used from the library](#results-used-from-the-library). |
| (5.5) | `one_sub_le_probOf_plantOK`: `1 − 3Δp² ≤ μ₋(G_T)` | As in the paper. The paper's `≥ 0.97` is this bound under `100Δp² ≤ 1`. |
| (5.6) | `probOf_plantOK_eq`, `rT`, `rT_eq`, `rT_pos`, `rT_le` | Explicit constant: `r_T ≤ 9` when `100Δp² ≤ 1` (the paper's `c`; `8/0.97 < 9`). |
| `y^U ∈ Ω₋` for proper `U ⊊ T` (page 28) | `mass_pos_negDist_setT` | As in the paper. |
| (5.7), `T_T`, `f₀^(T)`, `f_i^(T)` | `fourMap`, `wvec_fourMap_mul`, `fourMap_mul_eq`, `fZero`, `fOne` ([LocalComparison](../../QuantumQueryProblems/Triangle/Lower/LocalComparison.lean)) | As in the paper. `fourMap` is a matrix between the two input registers; its entries carry the weights `√μ_T(y)/√μ₋(x)`. |
| (5.8) | `posDist_mass_eq` | As in the paper. |
| (5.9) | `jNormSq_fZero_le`, `jNormSq_fOne_sub_fZero_le` | Explicit constants: `‖f₀‖² ≤ r_T‖f‖²` and `‖fᵢ − f₀‖² ≤ (r_T/p)‖Dᵢf‖²`. |
| Lemma 5.3: `T_T|μ₋⟩ = |μ_T⟩` | `fourMap_mulVec_ket` | As in the paper. |
| Lemma 5.3, (5.10) | `jNormSq_fourMap_mul_le` | Explicit constant `4r_T`. |
| Lemma 5.3, (5.11) | `jNormSq_fourMap_mul_le_div` | Explicit constant `16r_T/p`. |
| Lemma 5.3, `Q⁺ₑT_T = T_TQ⁻ₑ` for `e ∉ T` | `phaseComm_fourMap_of_not_mem` | As in the paper. |
| Lemma 5.3, (5.12), for `e ∈ T` | `phaseComm_fourMap_mul_of_mem` | As in the paper. |
| Lemma 5.3, (5.13), for `e ∈ T` | `jNormSq_phaseComm_fourMap_mul_le` | Explicit constant `8r_T/p`. |

### Section 5.2: star averages and sums over triangles (pages 29–32)

| [CGZ] | Lean | Relation |
| --- | --- | --- |
| `st(w)`, `d_w`, `d*`, `d₀ = ⌈8Δp⌉` | `star`, `degIn`, `maxDegIn`, `d0`, `card_star` ([Degrees](../../QuantumQueryProblems/Triangle/Lower/Degrees.lean)) | As in the paper. |
| (5.16) | `d0_le`, `p_mul_d0_le` | As in the paper, with the standing assumption `Δp ≥ 1` as a hypothesis, and also `100Δp² ≤ 1` for `pd₀ ≤ 9/100`. |
| Exponential moment bound (page 30) | `prior_probOf_degIn_ge` | As in the paper. |
| (5.17), `b`, `c_tail = 8 log 8 − 7` | `bExc`, `cTail`, `negDist_probOf_maxDegIn_gt` | As in the paper, through the library's domination theorem (the consequence of Lemma 5.2). |
| `h_T`, `L_w`, `H_T`, `F_w`, `F_T` | `hT`, `starOp` (the library's `CondBern.blockOp`), `triOp`, `starAvg`, `triAvg` (the library's `resolvent`) ([StarAverages](../../QuantumQueryProblems/Triangle/Lower/StarAverages.lean)); `hT_le_two`, `sum_hT_le` | As in the paper. |
| (5.14) | `triOp_eq_sum_starOp` | As in the paper. |
| (5.15) | `triAvg_le_starAvg`, `triAvg_sq_le_triAvg` (for `R > 0`, `w ∈ V(T)`) | As in the paper. |
| (5.20) | `jNormSq_triAvg_condDiff_le` (for `R > 0`) | Generalized, same argument: the paper states it for an edge `i ∈ T` and an endpoint `w` of `i`; Lean allows any coordinate `i` and any vertex `w ∈ V(T)`. |
| Lemma 5.4, (5.18) | `lemma_5_4_star` (for `R > 0`, as in the paper) | As in the paper, with the standing assumptions `Δp ≥ 1` and `100Δp² ≤ 1` as hypotheses and any bound `b ≥ μ₋(d* > d₀)` in place of the specific `b` of (5.17). The good event is the outside-star degree event, as the paper requires (page 29). |
| Lemma 5.4, (5.19), `τ² = 144p²Δ²b` | `lemma_5_4_move` (for `R ≥ 1`, as in the paper) | As in the paper (same constants `4`, `p/R`, `4τ²/R²`), with the same density and `b` hypotheses as `lemma_5_4_star`. The good event is `d* ≤ d₀` on the full input. |
| `A_e`, `B_{u,v}` and their sizes | `triThrough`, `triAt`, `card_triThrough_le`, `card_tri_vertex_le` ([TriangleSums](../../QuantumQueryProblems/Triangle/Lower/TriangleSums.lean)) | As in the paper. |
| (5.23), (5.24) | Inside the proofs of `lemma_5_5_through`, `lemma_5_5_at` | Not stated separately. The charging to stars follows the paper. |
| Lemma 5.5, (5.21) | `lemma_5_5_through` | Explicit constants: `(24R + 2Δp/R)‖f‖² + (8Δb + 8Δτ²/R²)‖f‖∞²`. |
| Lemma 5.5, (5.22) | `lemma_5_5_at` | Explicit constants: `(24ΔR + 2Δ²p/R)‖f‖² + (8Δ²b + 8Δ²τ²/R²)‖f‖∞²`. |

### Section 5.3: query error and lower bound (pages 32–35)

| [CGZ] | Lean | Relation |
| --- | --- | --- |
| (5.25), `Υ` | `upsilon`, `wvec_upsilon_mul`, `upsilon_mulVec_ket` (`Υ|μ₋⟩ = |μ⁺⟩` for `R > 0`) ([QueryError](../../QuantumQueryProblems/Triangle/Lower/QueryError.lean)) | As in the paper. |
| (5.26) | `phaseComm_fourMap_triAvg`; `phaseComm_fourMap_triAvg_eq_zero` (`h_T(e) = 0 ⟹ g_T = 0`) | As in the paper. |
| (5.30) | `triAvg_phase_comm` | As in the paper. |
| (5.31), for `T ∈ A_e` | `sum_A_le` ([QueryBound](../../QuantumQueryProblems/Triangle/Lower/QueryBound.lean)) | Explicit constants: `(4000R/p + 300Δ/R + 5000Δ/R²)‖f‖² + (1200Δb/p + 1200Δτ²/(pR²))‖f‖∞²`. |
| (5.32)–(5.35) | Inside the proof of `sum_B_le` | Not stated separately. As in the paper, the bound on `‖T_T q_T‖²` uses (5.10), not (5.11). |
| (5.33) | Library `CondBern.condDiff_comm_recordComm_sq_le` | As in the paper. |
| (5.36), for `T ∈ B_{u,v}`, `e = uv` | `sum_B_le` | Explicit constants: `(28000Δ/R + 5000Δ²p/R²)‖f‖² + (10000Δ²b/R² + 11000Δ²τ²/(pR⁴))‖f‖∞²`. |
| Lemma 5.6, (5.27)–(5.29) | `lemma_5_6`, `alphaQ`, `betaQ` | Explicit constant `c = 10⁵`. The conclusion is the library's `CompBound` (the bound (4.1)), for every `e` and every finite workspace, as in the paper's "uniformly in `e ∈ I` and the workspace". Hypotheses as in Lemma 5.4. |
| (5.37), `R = (Δp)^{2/3}` | `paramR`, `one_le_paramR` ([Parameters](../../QuantumQueryProblems/Triangle/Lower/Parameters.lean)) | As in the paper. |
| (5.38) | `alphaQ_paramR_le` | Explicit constant: `α ≤ 4·10⁵ A₀`, `A₀ = Δ^{2/3}/(M p^{1/3})`. |
| (5.39) | `card_mul_betaQ_paramR_le` | Explicit constant: `mβ ≤ 4·10⁶ A₀` with `b = bExc`, when `log(2m) ≤ Δp`. The paper takes `C₀` large; `C₀ = 1` suffices because `c_tail ≥ 4`. |
| The three-query verifier (page 34) | `TriOut`, `pairCoord`, `triVerifier`, `triVerifier_accepts_iff`, `not_triOut_of_mass_pos_negDist` ([Verifier](../../QuantumQueryProblems/Triangle/Lower/Verifier.lean)) | As in the paper. Membership of `{a, b, c}` in `𝒯` is checked without queries; three queries check the edges. The verifier rejects every output on the support of `μ₋`. |
| Theorem 5.1 and its proof (pages 26, 34) | `theorem_5_1`, `theorem_5_1_std`, `Plain.theorem_5_1_plain` ([Theorem51](../../QuantumQueryProblems/Triangle/Lower/Theorem51.lean), [Lower/PlainEndpoints](../../QuantumQueryProblems/Triangle/Lower/PlainEndpoints.lean)) | Explicit constants `C₀ = 1`, `C₁ = 2200`. The value-oracle and standard-model versions are additions. |

### Theorem 1.1 and its proof (pages 3 and 35)

| [CGZ] | Lean | Relation |
| --- | --- | --- |
| `K_{n,n,n}`: `m = 3n²`, `Δ = 2n`, `M = n³` | `tripartite` (Mathlib's `completeEquipartiteGraph 3 n`), `card_edgeFinset_tripartite`, `maxDegree_tripartite`, `card_tri_tripartite`, `nonempty_tri_tripartite` ([Tripartite](../../QuantumQueryProblems/Triangle/Lower/Tripartite.lean)) | As in the paper. |
| `p = 1/(10√(2n))`; (5.1) for large `n` | `tripDensity`, `tripDensity_hyp` | Explicit constant: `n ≥ 10⁸` suffices for `log(6n²) ≤ √(2n)/10`. |
| `√σ ≤ c(t + 3)n^{−13/12}` | `tripartite_bound` | Explicit constant `c = 4400`. |
| The extra vertices are isolated and their pairs have known answer `0` | `embedV`, `presentGraph`, `liftGraph`, `coordOf`, `adjRead_liftGraph`; library `QAlg.restrictIdx`, `padRead`, `xorSuccessProbOn_restrictIdx` ([Main](../../QuantumQueryProblems/Triangle/Lower/Main.lean)) | As in the paper. The simulation that answers known pairs without queries is the library's index restriction, at the same query count. |
| Outputs map back to the host graph | `outMap`, `triOut_of_isTriangleOut`; library `QAlg.postcomp`, `xorSuccessProbOn_postcomp` | Not explicit in the paper; needed to compare output conventions. |
| Pointwise success `≥ 2/3` implies average success `≥ 2/3` | `not_cliqueFree_liftGraph` (each planted input lifts to a graph with a triangle) | As in the paper. |
| Theorem 1.1 | `adjRead`, `IsTriangleOut`, `theorem_1_1`, `theorem_1_1_std`, `Plain.theorem_1_1_plain` | Change of statement: an explicit-constant form in a fixed input model. See [changes of statement](#changes-of-statement), items 1–4. |

## Triangle detection

[CGZ] state on page 4 that detecting a triangle also needs `Ω(N^{13/12})` queries. They derive it
from the constant-overhead search-to-decision reduction of [CGP26, Lemma 3.4] (which they cite as
Lemma 23) and do not prove it. It is proved here, with the same input model and explicit
constants. The comparison method of [CGZ] cannot give detection directly: its endpoint needs exact
rejection on the negative distribution.

**Endpoint.** `detection_lower`
([Detection](../../QuantumQueryProblems/Triangle/Lower/Detection.lean)): for `N ≥ 3·10⁸`, every
finite workspace `W`, every XOR algorithm `A : QAlg (Sym2 (Fin N)) Bool Bool W` and every `t`, if
`A` after `t` queries is correct (`IsDetectOut G b`: `b = true ↔ ¬ G.CliqueFree 3`) with
probability at least `2/3` on **every** `N`-vertex graph, then `N^{13/12}/(2·10¹⁶) ≤ t`. The
value-oracle form `detection_lower_std` has `4·10¹⁶`. The standard-model form
`Plain.detection_lower_plain`
([Lower/PlainEndpoints](../../QuantumQueryProblems/Triangle/Lower/PlainEndpoints.lean)) has the
XOR constant `2·10¹⁶`.

| [CGP26] / [CGZ] | Lean | Relation |
| --- | --- | --- |
| Detection on `n` vertices, `T_n` its query complexity | `graphOf`, `triDetect`, `detCost`, `graphOf_adjRead`, `triDetect_adjRead` ([DetectCost](../../QuantumQueryProblems/Triangle/Lower/DetectCost.lean)) | Equivalent definition. `D(m) = detCost m` is the bounded-error XOR complexity of the total function `triDetect m` on all of `Sym2 (Fin m) → Bool`; diagonal bits are ignored. On adjacency bits `triDetect` answers the triangle question. |
| `T_n` is increasing (embed `n` vertices into `n + 1`) | `detCost_mono`; library `xorQQueryOn_le_of_padRead` | As in [CGP26]. The extra vertices are isolated; their pairs are known zeros of the library's index restriction. |
| Regularity: `Q(OR_ℓ ∘ Subgraph_n) ∈ Θ(√ℓ Q(Subgraph_n))` [Rei11], so `T_{ℓn} ≥ K T_n` | `detCost_regular`, `pairMap`, `triDetect_padRead_pairMap`; library `xorQQuery_characterized_by_advPM`, `advPM_composeFun_eq`, `sqrt_card_le_advPM_orN` | Change of proof, with explicit constants: `√k · D(m) ≤ 2359296 · D(km)` for all `k ≥ 1` and `m`. The `k` disjoint copies embed `OR_k ∘ triDetect m` in `triDetect (km)`; the library's characterization `(1/72)ADV± ≤ Qˣ_{1/3} ≤ 2¹⁵ADV±` and exact composition replace Reichardt's composition theorem up to constants. |
| Random restriction to `n` of `ℓn` vertices with amplification ([CGP26] Lemma 2.5), then three recursive calls with certificate checks; `F_{ℓn} ≤ C T_n + 3F_n` and the master theorem | `HasTriIn`, `enumMap`, `testFun`, `testFun_iff`, `partUnion`, `card_partUnion_le`, `exists_partUnion`, `nextSet`, `hasTriIn_nextSet`, `baseDecode`, `baseDecode_good` ([Split](../../QuantumQueryProblems/Triangle/Lower/Split.lean)); `exists_test`, `exists_level`, `exists_base` ([Tests](../../QuantumQueryProblems/Triangle/Lower/Tests.lean)); `levelCost_le` ([FinderCost](../../QuantumQueryProblems/Triangle/Lower/FinderCost.lean)); `realizes_step`, `exists_finder` ([Finder](../../QuantumQueryProblems/Triangle/Lower/Finder.lean)); library `Realizes.bind`, `amplify_plurality`, `exists_tuple_computes`, `readAllAlg`, `QAlg.restrictIdx`, `QAlg.simToStd`, `QAlg.simToXor` | Change of proof. The finder is deterministic and runs one chain. At level `j` it keeps a set `S` with `|S| ≤ ⌊N/2^j⌋`, splits it into 8 parts, and tests the 56 unions of three parts, each with at most `⌊N/2^{j+1}⌋` vertices, with the optimal detector for that size. Each test is restricted to its union, converted to the value oracle and amplified to error `2^{-(j+9)}`. The finder keeps a union that tested positive. Below 25 vertices it reads the 300 pairs of `Fin 24` along `S` (1200 value queries). The levels are composed adaptively by `Realizes.bind`. The total error is at most `56/256 < 1/3`, and the cost is at most `10¹¹ · D(N) + 1200` value queries, summed explicitly instead of by the master theorem. |
| Detection is at most finding plus a check | — | Not formalized; the lower bound needs only the other direction. |
| A detector for graphs detects the total function | `detCost_le_of_decides` | Not explicit in [CGP26]. The diagonal bits are dropped by index restriction: on input `x` the detector sees `adjRead (graphOf x)`. |
| `Ω(N^{13/12})` for detection | `detCost_lower`, `detection_lower`, `detection_lower_std`, `Plain.detection_lower_plain` | Change of statement: explicit constants `c = 1/(2·10¹⁶)` (value oracle `1/(4·10¹⁶)`), `N₀ = 3·10⁸`. `theorem_1_1`, applied to the finder simulated in the XOR model (`2q` queries), gives `N^{13/12}/50000 ≤ 2q`, hence `D(N) ≥ N^{13/12}/(2·10¹⁶)`. |

The detection hypothesis is two-sided bounded error: success at least `2/3` on every graph, with
or without a triangle. [CGP26]'s general statement for every connected `H` of constant size is not
formalized.

## Corollary 1.2

[CGZ] Corollary 1.2 (page 3, proved on page 35): for every fixed connected non-bipartite graph `H`,
detecting `H` as a subgraph of an `N`-vertex graph needs `Ω(N^{13/12})` queries. [CGZ] combine
detection with [GZ26, Corollary 5.3]: detecting such an `H` is at least as hard as detecting a
triangle, up to constant factors in the number of vertices and queries. Here that reduction is
replaced by a deterministic one.

**Endpoint.** `corollary_1_2`
([Corollary12](../../QuantumQueryProblems/Triangle/Lower/Corollary12.lean)): for a graph
`H : SimpleGraph U` on a finite type with `k = Fintype.card U` vertices, connected and not
2-colourable, `N ≥ 3·10⁸ k`, every finite workspace `W`, every XOR algorithm
`A : QAlg (Sym2 (Fin N)) Bool Bool W` and every `t`, if `A` after `t` queries is correct
(`IsSubgraphDetectOut H G b`: `b = true ↔ H ⊑ G`, where `H ⊑ G` is an injective homomorphism
`H → G`) with probability at least `2/3` on **every** `N`-vertex graph, then
`(N/(2k))^{13/12}/(2·10¹⁶) ≤ t`. The value-oracle form `corollary_1_2_std` has `4·10¹⁶`; the
standard-model form `Plain.corollary_1_2_plain` (XOR queries to the pairs of distinct vertices,
`offRead`) has `2·10¹⁶`.

| [CGZ] / [GZ26] | Lean | Relation |
| --- | --- | --- |
| "Fixed connected non-bipartite `H`" | `H.Connected`, `¬ H.Colorable 2` | As in the paper. |
| Detecting `H` is at least as hard as detecting a triangle ([GZ26, Corollary 5.3], via their Theorem 5.2) | `triRed`, `triRed_adj`, `exists_k3_split`, `exists_triangle_reduction` ([SubgraphReduction](../../QuantumQueryProblems/Triangle/Lower/SubgraphReduction.lean)) | Change of proof. [GZ26] compose two reductions of Dalirrooyfard and Vassilevska Williams through a `K_r` minor of the core of `H`; the second uses a random colouring, and is repeated with amplification. Here one deterministic graph does both: `triRed H col G` on `U × V` joins `(h, u)` and `(h', v)` when `hh'` is an edge of `H` and `u = v` (if `col h = col h'`) or `uv` is an edge of `G` (otherwise). With `col = β ∘ r`, where `r` maps `H` onto a minimal retract `C` (every endomorphism of `C` is a bijection) and `β` colours `C` so that three connected, pairwise adjacent sets of vertices get one colour each, a `K₃` minor (a vertex and the geodesics from it to the two ends of an edge, both of the least possible length), `H ⊑ triRed H col G` iff `G` has a triangle, for every `G`. |
| Constant factors in vertices and queries | `maskAlg`, `xorState_maskAlg`, `xorSuccessProbOn_maskAlg`; library `QAlg.restrictIdx` | Change of proof. `triRed H col G` for `G` on `n = ⌊N/k⌋` vertices is placed in `Fin N`, the other vertices isolated; a copy of `H` avoids them, since every vertex of `H` has a neighbour. Each adjacency bit of the placed graph is a known `0`, a known `1`, or one adjacency bit of `G`. The known ones are XORed into the oracle by a fixed mask (`maskAlg`), the known zeros handled by index restriction, so the query count is unchanged, and `n ≥ N/(2k)`. |
| `Ω(N^{13/12})` | `corollary_1_2`, `corollary_1_2_std`, `Plain.corollary_1_2_plain` | Change of statement: explicit constants, `(N/(2k))^{13/12}/(2·10¹⁶)` (value oracle `4·10¹⁶`) for `N ≥ 3·10⁸ k`. `detection_lower` on `n` vertices gives `n^{13/12}/(2·10¹⁶) ≤ t`. |

## The log-free upper bound [CLM]

[CLM] Theorem 5.1: triangle detection, and finding, in `O(N^{5/4})` bounded-error adjacency
queries, without the logarithmic factor of Le Gall's algorithm [LG14]. The proof builds a dual
adversary solution from an extended learning graph whose final amplitudes depend on bits already
read. The plan followed is [`UPPER_BOUND_PLAN.md`](UPPER_BOUND_PLAN.md). Lean names in this section
are in `QuantumQueryProblems.Triangle.Upper` (modules under
[`QuantumQueryProblems/Triangle/Upper/`](../../QuantumQueryProblems/Triangle/Upper/)) unless they
carry `Lower.` or `Plain.`.

**Endpoints** ([Main](../../QuantumQueryProblems/Triangle/Upper/Main.lean),
[PlainEndpoints](../../QuantumQueryProblems/Triangle/Upper/PlainEndpoints.lean)):

- `detCost_upper`: for every `N`, including `0`, `Lower.detCost N ≤ 16793600 · N^{5/4}`. The
  constant is `K_D = 2·8192·1025`.
- `detection_upper`: an XOR-model detector on a finite workspace for every graph, with at most
  `K_D N^{5/4}` queries and error `1/3`.
- `finding_upper`: for `N ≥ 1`, a value-oracle finder with at most `(10¹¹ K_D + 1200) N^{5/4}`
  queries, which returns a triangle (`Lower.IsTriangleOut`) with probability `≥ 2/3` on every graph
  that has one.
- `Plain.detection_upper_plain` and `Plain.finding_upper_plain`: the same for `N ≥ 2` in the
  library's standard XOR model on the pairs of distinct vertices, with at most `K_D N^{5/4}` and
  `2(10¹¹ K_D + 1200) N^{5/4}` queries.

| [CLM] | Lean | Relation |
| --- | --- | --- |
| Theorem 3.3: an extended learning graph of complexity `C` gives an algorithm with `O(C)` queries | `BlockSys`, `BlockSys.arcSys`, `sum_load_firstDiff`, `arcSys_cross`, `arcSys_cost_neg`, `arcSys_cost_pos`, `pathMass`, `sum_pathMass_mul`, `posCost_le_of_budget`, `hasDualOn_of_paths` (library [LearningGraph/BlockSys](https://github.com/troyjlee/quantum-query-complexity/blob/a43a2fbd1c181d9cf42774a6242a809b075e29c3/QuantumQueryComplexity/LearningGraph/BlockSys.lean), moved there from this repository's `Upper/Arcs.lean` at the library pin `a43a2fb` and generalized to promise problems); library `ArcSystem.hasDualOn`, `exists_algorithm_of_dualPairOn_uniform` | Change of proof. The learning graph is a library arc system in which every arc of a block carries the record of the input on everything its path has loaded. A negative input has amplitude `√c`, a positive one `m/√c`. The conductance `c` is read from that record, so it agrees at a first disagreement. The cross sum telescopes block by block (`sum_load_firstDiff`) and then path by path, so feasibility is proved and not assumed. The dual becomes an algorithm through the library's uniform extraction (`8192(1 + cost)` queries at error `1/16`). |
| Lemma 4.1 (loading stages; the OR of continuations pays the sum of their negative costs; sending equal flow to every sample makes the negative cost a mean) | `Blk.cond` and `triMu` ([Construction](../../QuantumQueryProblems/Triangle/Upper/Construction.lean)); `posCost_le_one` ([PosCost](../../QuantumQueryProblems/Triangle/Upper/PosCost.lean)); `negCost_le` ([NegCost](../../QuantumQueryProblems/Triangle/Upper/NegCost.lean)) | As in [CLM], with explicit scales. A block of maximal length `d` has conductance `d` times its scale. The sample average multiplies every conductance by `1/C(n,s)`. The positive cost is at most one, from per-block budgets `1`, `1/4`, `1/16` that add up to one along each path. |
| Theorem 4.2: the subset stage with two marked vertices | `choose_setup_le`, `choose_add1_le`, `choose_add2_le`, `choose_cont_le`, `subsetStage_le` ([SubsetStages](../../QuantumQueryProblems/Triangle/Upper/SubsetStages.lean)) | As in [CLM], with explicit constants. Flow goes evenly through the `C(m−2,k−2)` starting `(k−2)`-subsets that avoid both marked vertices, then adds the first and then the second. The cost is `≤ 16[S² + (m/k)²(kU² + E_A H(A))]`, with the mean continuation cost `E_A H(A)` kept inside. |
| Section 5.1: a triangle meets the sample `X`, or an edge of it is a residual candidate `Δ_G(X, B, w)` | `crossEdges`, `IsTri`, `candPairs`, `mk_mem_candPairs_iff`, `mk_mem_candPairs_of_isTri`, `not_cliqueFree_iff_meets_or_cand`, `fillRec`, `candPairs_fillRec`, `agree_eq_zero_of_isTri` ([Candidates](../../QuantumQueryProblems/Triangle/Upper/Candidates.lean)) | As in [CLM], for each sample. Membership in `Δ` is read off the record of the pairs between `X ∪ {w}` and `B` (`candPairs_fillRec`). No block loads a diagonal pair (`Blk.load_not_isDiag`), so the certificate covers inputs with arbitrary diagonal bits. |
| Lemma A.1: `E_{X,w} |Δ_G(X, B, w)| ≤ |B|²/s` | `card_mul_choose_le`, `sum_card_candPairs_le` ([Sampling](../../QuantumQueryProblems/Triangle/Upper/Sampling.lean)) | Change of proof: a finite count, with the sample drawn without replacement. For a pair with common-neighbour set `T`, the favourable `(X, w)` inject into the `(s+1)`-subsets by `(X, w) ↦ X ∪ {w}`. |
| Theorem 5.1 and Appendix A: the two nested subset stages, the parameters `a = n^{3/4}`, `b = s = n^{1/2}`, and the cost `O(n^{5/4})` | `Blk`, `triSys`, `triWit`, `triPath`, `triMu`, `sum_triMu`, `triPath_telescope`, `condOf_pos_of_triMass` ([Construction](../../QuantumQueryProblems/Triangle/Upper/Construction.lean)); `negCost_le`; `sizes_pow`, `negBound_pow_eq`, `hasDualOn_triDetect` ([Parameters](../../QuantumQueryProblems/Triangle/Upper/Parameters.lean)); `detCost_pow_four_le`, `detCost_upper` | Change of proof: fourth-power padding. With `n = L⁴`, `s = b = L²` and `a = L³` the negative cost is `793L¹⁰ + 16L⁹ ≤ (32L⁵)²` and the positive cost is at most `1`, so a dual of cost `32L⁵` exists. A general `N` is padded to `L⁴` vertices with `L = max(2, ⌈N^{1/4}⌉)` by `Lower.detCost_mono`, using `N ≤ L⁴` and `L⁵ ≤ 32N^{5/4}`. The negative cost is bounded for each negative input. The means over the sample, the outer subset and the inner subset are finite sums, so they commute before Lemma A.1 is applied to each fixed `B`. |
| Finding from detection | `finding_upper`; `Lower.exists_finder` | Not in [CLM], whose Theorem 5.1 is about the Boolean function `Triangle`. Here the search-to-decision finder of the lower-bound section (`10¹¹ D(N) + 1200` value queries) is reused. |
| — | `Plain.detection_upper_plain`, `Plain.finding_upper_plain` | Not in [CLM]. The XOR-model algorithms are restricted to the off-diagonal pairs (`QAlg.restrictIdx`) and simulated in the standard model at the same count (`QAlg.toPlain`, `Plain.qProb_toPlain_state`). Success for a relation transfers output by output. |

Checks: the six upper-bound endpoints are restated in full in
[`TriangleEndpoints.lean`](../../QuantumQueryProblems/Test/TriangleEndpoints.lean), along with the
dual certificate and a sandwich `N^{13/12}/(2·10¹⁶) ≤ detCost N ≤ 16793600 · N^{5/4}` for
`N ≥ 3·10⁸`. The ten upper-bound modules are audited and their headline declarations pinned in
[`TriangleAxioms.lean`](../../QuantumQueryProblems/Test/TriangleAxioms.lean).
[`TriangleUpperExamples.lean`](../../QuantumQueryProblems/Test/TriangleUpperExamples.lean) checks
these small instances:

- a raw three-vertex input whose only set bits are diagonal;
- `K₃` with a sample meeting the triangle;
- a triangle plus an isolated sampled vertex (the residual branch);
- `K₄` with a singleton sample, where the triangle disjoint from the sample has all three edges
  filtered;
- the standard oracle at `N = 2`;
- the zero-query detector at `N = 0`.

## Results used from the library

The results of [CGZ] Section 4, and the consequence of Lemma 5.2, are generic. They are in the
`QuantumQueryComplexity` library and are documented in its [paper correspondence][lib-corr]. The
triangle argument uses:

| [CGZ] | Library |
| --- | --- |
| Theorem 4.1 and (4.1) | `theorem_4_1`, `theorem_4_1_std`, `CompBound`, `VerWS`, `QAlg.appendVerifier` |
| Section 4.3: conditioned Bernoulli inputs; (4.12) | `CondBern`, `CondBern.normConst_pos`, `CondBern.jNormSq_condDiff_mul_eq` |
| Lemma 4.5 (for (5.18)) and Lemma 4.6 (for (5.19)) | `CondBern.lemma_4_5`, `CondBern.lemma_4_6` |
| Resolvents `(I + H/R)⁻¹` | `resolvent` (that is, `QuantumQueryComplexity.resolvent`, not Mathlib's `resolvent`), `resolvent_posDef`, `resolvent_le_resolvent`, `resolvent_sq_le`, `CondBern.blockOp_nonneg`, `FinDist.varOp_posSemidef` |
| (4.13), (4.14), (4.15), (5.33) | `FinDist.recordComm`, `FinDist.phaseOp_comm_resolvent`, `CondBern.recordComm_sq_le`, `CondBern.infNormSq_recordComm_mul_le`, `CondBern.phaseOp_comm_resolvent_sq_le`, `CondBern.condDiff_comm_recordComm_sq_le` |
| Lemma 5.2 (its consequence) | `CondBern.probOf_le_prior` |
| Oracle models | `xorSuccessProbOn`, `successProbOn`, `QAlg.simToXor`, `xorSuccessProbOn_simToXor`, `QAlg.restrictIdx`, `QAlg.postcomp` |
| Detection: regularity ([CGP26] Lemma 3.4, via [Rei11]) | `xorQQuery_characterized_by_advPM`, `advPM_composeFun_eq`, `composeFun`, `orN`, `sqrt_card_le_advPM_orN`, `advPM_nonneg` |
| Detection: restriction and the finder's subroutines | `xorQQueryOn_le_of_padRead`, `xorQueryCounts_nonempty`, `Realizes`, `Realizes.bind`, `Realizes.map`, `amplify_plurality`, `exists_tuple_computes`, `readAllAlg`, `QAlg.simToStd` |

The library's correspondence records its own changes of proof: Harris's inequality (from
Mathlib's FKG inequality) for Lemma 5.2, a direct infinity-norm argument for Lemma 4.2, per-fibre
identities for Lemma 4.3, and a projection argument for Lemma 4.5. They change no statement used
here.

## Changes of statement

1. **Explicit constants.** Every unspecified constant is a number, listed under
   [constants](#constants). Theorem 1.1 becomes `t ≥ N^{13/12}/50000` for `N ≥ 3·10⁸`, in place
   of `Ω(N^{13/12})`.
2. **Input model.** The input is a `SimpleGraph (Fin N)`, queried on unordered pairs
   `Sym2 (Fin N)`. Diagonal pairs are queryable and read `0`. The paper's query (3.1) is the
   phase oracle. It equals the XOR (bit) oracle conjugated by a Hadamard on the answer register,
   and the library proves this bridge exactly. Both oracle models are stated: XOR
   (`theorem_1_1`) and value (`theorem_1_1_std`, at twice the queries). So is the standard XOR
   model on the pairs of distinct vertices, with no idle query and no diagonal pairs
   (`Plain.theorem_1_1_plain`, at the XOR constant). An algorithm on ordered pairs
   `Fin N × Fin N` is not covered directly; that corollary is not formalized.
3. **Outputs.** An algorithm outputs an ordered triple of vertices. Any pairwise-adjacent triple
   is valid, in any order (`IsTriangleOut`). In Theorem 5.1 a valid output is the vertex set of a
   present candidate (`TriOut`), which on the support of `μ_T` means `T` itself.
4. **Success hypothesis.** Theorem 1.1 assumes success at least `2/3` on every `N`-vertex graph
   containing a triangle and nothing on triangle-free graphs. This is the paper's bounded-error
   search ([CGZ] page 15), stated pointwise.
5. **The density.** `q : Density` requires `0 < p ≤ 1/2`, and (5.1) appears as the two
   hypotheses `hp` and `hlog`. The bound `p ≤ 1/2` is implied by (5.1): `M ≥ 1` forces `Δ ≥ 2`,
   so `1/(10√Δ) < 1/2`.
6. **Standing assumptions as hypotheses.** The paper assumes (5.1) throughout Section 5 and takes
   `C₀` large enough that `Δp ≥ 1`. The Lean lemmas of Sections 5.2 and 5.3 instead take
   `Δp ≥ 1` and `100Δp² ≤ 1` (equivalent to `p ≤ 1/(10√Δ)`) as explicit hypotheses. Lemmas 5.4–5.6
   hold for any `b ≥ μ₋(d* > d₀)`; the paper uses the `b` of (5.17), which `bExc` and
   `negDist_probOf_maxDegIn_gt` supply.
7. **Instances only.** (5.3) is proved for the query-error vectors it is applied to. Lemma 5.2 is
   formalized only through its consequence for increasing events.
8. **Additions.** The value-oracle forms of Theorems 5.1 and 1.1, the standard-model forms of
   Theorems 5.1 and 1.1 and of detection, and the output map back to the host (`outMap`), are not in the
   paper. The decision version of Theorem 1.1, which [CGZ] state
   on page 4 without proof, is proved through [CGP26] with explicit constants
   ([triangle detection](#triangle-detection)).
9. **Corollary 1.2** has explicit constants: `(N/(2k))^{13/12}/(2·10¹⁶) ≤ t` for `H` on `k`
   vertices and `N ≥ 3·10⁸ k` ([Corollary 1.2](#corollary-12)).
10. **Not formalized.** The informal Theorem 1.3, and a statement about the
   minimum query count over all algorithms. The last would also need some algorithm that succeeds
   (for instance one reading every pair), so that the minimum is taken over a nonempty set.

## Changes of proof

On the triangle side, the arguments follow the paper. The differences are:

- **The planted distribution** is defined by conditioning `ν` on "`T` is the unique candidate
  present", not by sampling outside `T` from `ν_T̄( · | G_T)`. `posDist_mass` proves that the two
  definitions agree.
- **Constants** are tracked through every estimate. In (5.39) this shows that the paper's
  "`C₀` sufficiently large" can be `C₀ = 1`: `c_tail = 8 log 8 − 7 ≥ 4` and `log(2m) ≤ Δp` give
  `m b Δ² ≤ 2m⁴(2m)^{−4} ≤ 1/8`.
- **The triangle count** `M = n³` of `K_{n,n,n}` is proved by a bijection with `Fin 3 → Fin n`.
  The degree and edge counts come from Mathlib's `completeEquipartiteGraph`.
- **The padding in Theorem 1.1** ("all additional pairs have known answer zero") is an explicit
  simulation, the library's `QAlg.restrictIdx`. It runs the `N`-vertex algorithm on the host's edge
  coordinates at the same query count, with exactly the same success on the padded input.

The changes of proof for detection, relative to [CGP26], are in the
[triangle detection](#triangle-detection) table. Corollary 1.2 uses a deterministic reduction from
triangle detection in place of [GZ26, Corollary 5.3] ([Corollary 1.2](#corollary-12)). The library-side changes of proof are listed in
[results used from the library](#results-used-from-the-library).

## Constants

| [CGZ] | Lean value | Lean name |
| --- | --- | --- |
| `C₀` in (5.1) | `1` | `theorem_5_1` (`hlog`) |
| `C₁` in (5.2) | `2200`; value oracle `2200`, factor `2t + 3` | `theorem_5_1`, `theorem_5_1_std` |
| `r_T ≤ c` in (5.6) | `9`, under `100Δp² ≤ 1` | `rT_le` |
| `c` in (5.9) | `r_T` and `r_T/p` | `jNormSq_fZero_le`, `jNormSq_fOne_sub_fZero_le` |
| `c` in (5.10), (5.11), (5.13) | `4r_T`, `16r_T`, `8r_T` | `jNormSq_fourMap_mul_le`, `jNormSq_fourMap_mul_le_div`, `jNormSq_phaseComm_fourMap_mul_le` |
| (5.16) | `d₀ ≤ 9Δp`, `pd₀ ≤ 9/100` (as in the paper) | `d0_le`, `p_mul_d0_le` |
| (5.17) | `c_tail = 8 log 8 − 7`, `b = min{1, 2m e^{−c_tail Δp}}` (as in the paper) | `cTail`, `bExc` |
| (5.18), (5.19) | as in the paper | `lemma_5_4_star`, `lemma_5_4_move` |
| `c` in (5.21) | `24`, `2`, `8`, `8` | `lemma_5_5_through` |
| `c` in (5.22) | `24`, `2`, `8`, `8` | `lemma_5_5_at` |
| `c` in (5.31) | `4000`, `300`, `5000`; `1200`, `1200` | `sum_A_le` |
| `c` in (5.36) | `28000`, `5000`; `10000`, `11000` | `sum_B_le` |
| `c` in (5.28), (5.29) | `10⁵` | `alphaQ`, `betaQ`, `lemma_5_6` |
| `c` in (5.38) | `4·10⁵` | `alphaQ_paramR_le` |
| `c` in (5.39) | `4·10⁶` | `card_mul_betaQ_paramR_le` |
| "sufficiently large `n`" (page 35) | `n ≥ 10⁸` | `tripDensity_hyp` |
| `c` in `√σ ≤ c(t + 3)n^{−13/12}` | `4400` | `tripartite_bound` |
| Theorem 1.1 | `c = 1/50000`, `N₀ = 3·10⁸`; value oracle `c = 1/100000` | `theorem_1_1`, `theorem_1_1_std` |
| [CGP26] regularity constant `K` | `√k · D(m) ≤ 2359296 · D(km)`, `2359296 = 72 · 2¹⁵` | `detCost_regular` |
| [CGP26] finding cost `O(T_n)` | `q ≤ 10¹¹ · D(N) + 1200` value queries, error `≤ 56/256` | `exists_finder`, `levelCost_le` |
| Detection, page 4 of [CGZ] | `c = 1/(2·10¹⁶)`, `N₀ = 3·10⁸`; value oracle `c = 1/(4·10¹⁶)` | `detection_lower`, `detection_lower_std` |
| Corollary 1.2, `H` on `k` vertices | `(N/(2k))^{13/12}/(2·10¹⁶)` for `N ≥ 3·10⁸ k`; value oracle `4·10¹⁶` | `corollary_1_2`, `corollary_1_2_std`, `Plain.corollary_1_2_plain` |

The constants are far from optimal; they are explicit and proved.

## Positivity and nonemptiness

Every conditional distribution, inverse, maximum, supremum, default value and choice in the
definitions and proofs is listed here, with what makes it well defined. None of the endpoints
depends on a default value.

| Construction | What it needs | Where it is guaranteed |
| --- | --- | --- |
| `negDist = ν( · | Ω₋)` | `ν(Ω₋) > 0` | The library's `CondBern` requires every forbidden set to be nonempty (here, the candidates' edge sets, `triEdges_nonempty`), so the empty subgraph is allowed and `CondBern.normConst_pos` holds. `Z_pos`. |
| `posDist = ν( · | T is the unique candidate)` | `ν(UniqueTri T) > 0` | `FinDist.condOn` takes the proof as an argument: `probOf_uniqueTri_pos`. |
| `posMix`, the uniform distribution on candidates | `M ≥ 1` | The instance `[Nonempty (Tri G)]` is a hypothesis of `posMix`, `upsilon`, `lemma_5_6` and `theorem_5_1`. For `K_{n,n,n}` it is `nonempty_tri_tripartite` (`n > 0`). |
| Conditional averages `Eᵢ`, `Dᵢ` of `μ₋` | Conditioning on fibres of positive mass | Defined in the library on the support of `μ₋` (`FinDist.condExp`). |
| `rT = Z / ((1 − p)³ Z_T)` | `Z_T > 0`, `1 − p > 0` | `ZT_pos`, and `p ≤ 1/2` from `Density`. `rT_pos`. |
| The denominator `μ₋(G_T)` in `rT_eq` | `μ₋(G_T) > 0` | `probOf_plantOK_eq` gives `μ₋(G_T) = (1 − p³) Z_T / Z`, positive by `ZT_pos`, `Z_pos` and `p ≤ 1/2`. |
| `fourMap` entries `√μ_T(y)/√μ₋(x)` | `μ₋(x) > 0` | The matrix is indexed by the supports `(posDist G q T).Supp` and `(negDist G q).Supp`, whose elements carry a proof of positive mass. |
| `fZero`, `fOne`: the library's `FinDist.wvecAt`, the workspace vector at an arbitrary input, `0` off the support | `y^∅`, `y^{i}` in `supp μ₋` | For `y ∈ supp μ_T`, every proper `U ⊊ T` gives `y^U ∈ supp μ₋` (`mass_pos_negDist_setT`), so the default `0` is never used. |
| `upsilon`, factor `M^{-1/2}` | `M ≥ 1` | `[Nonempty (Tri G)]`. |
| `starAvg`, `triAvg` = `resolvent R H = (I + H/R)⁻¹` (a matrix inverse, `0` if singular) | `R > 0` and `H ⪰ 0` | `H ⪰ 0` by the library's `CondBern.blockOp_nonneg` (for `L_w`) and `FinDist.varOp_posSemidef` with `hT_nonneg` (for `H_T`). Then `I + H/R` is positive definite, hence invertible, and `F` is positive definite (`resolvent_posDef`). Every estimate that uses these properties assumes `R > 0` or `R ≥ 1`; algebraic identities such as (5.25)–(5.26) hold for every `R`. In Theorem 5.1, `R = paramR ≥ 1` by `one_le_paramR`. |
| `paramR = (Δp)^{2/3}` (`Real.rpow`) | `Δp > 0` | `Δp ≥ 1`, which the proof of `theorem_5_1` derives from `log(2m) ≤ Δp` and `m ≥ 3`. |
| `alphaQ`, `betaQ`: division by `M`, `p`, `R` | `M ≥ 1`, `p > 0`, `R ≥ 1` | `[Nonempty (Tri G)]`, `Density.pos`, `one_le_paramR`. |
| `bExc = min 1 (2m e^{−c_tail Δp})` | none (any value in `[0, 1]`) | Used only as an upper bound on `μ₋(d* > d₀)` (`negDist_probOf_maxDegIn_gt`) and through `0 ≤ b`. |
| `d0 = ⌈8Δp⌉₊` | none | Natural-number ceiling. |
| `maxDegIn` = `d*`, a maximum over vertices (`Finset.sup`, `0` for an empty vertex set) | none | A finite maximum of natural numbers. |
| `infNormSq` = `‖f‖∞²`, a real supremum over `supp μ₋` (library) | a finite nonempty index | `supp μ₋` is finite and contains the empty subgraph, so the supremum is a maximum. |
| `⨆ₑ αₑ` in Theorem 4.1 (a real supremum, `0` for an empty family) | nonempty coordinates | `αₑ = alphaQ` does not depend on `e`, and `Coord G` is nonempty (`nonempty_coord`), so the supremum is `alphaQ` (`ciSup_const`). |
| `Δ^{1/3}`, `p^{1/6}`, `√M` in (5.2) | `p > 0`, `M ≥ 1` | `Density.pos`, `[Nonempty (Tri G)]`. |
| `pairCoord`: a default coordinate for a non-edge | a host edge exists | Chosen from `[Nonempty (Tri G)]`. An output whose pairs are not all host edges is rejected by the query-free candidate check, so the default is never relevant (`triVerifier_accepts_iff`). |
| `exists_minimal_retract`: a minimal set `S` onto which `H` retracts (`wellFounded_lt.has_min`) | some set qualifies | `Finset.univ`, with the identity. |
| `exists_k3_split`: the least `d` (`Nat.find`) such that some edge `uv` has both ends at distance `d` from some vertex `x`; Mathlib's `dist`, `0` between unreachable vertices | such an edge exists; the core `C` is connected | Otherwise `s ↦ d(x, s) mod 2` would be a 2-colouring of `C`. `C` is the image of the connected `H` under the onto map `r` (`Connected.map`), so the default `0` is never used. |
| `τ = σ^[orderOf σ − 1]` in `exists_triangle_reduction` (`orderOf` is `0` for an element of infinite order) | `orderOf σ ≥ 1` | `σ` is a permutation of a finite set (`orderOf_pos`), so `σ ∘ τ = id`. |
| `n = ⌊N/k⌋` in Corollary 1.2 (natural division, `0` if `k = 0`) | `k ≥ 1` | `H` is connected, so `U` is nonempty (`Connected.nonempty`). Then `n ≥ 3·10⁸` follows from `N ≥ 3·10⁸ k`, and `N/(2k) ≤ n`. |
| The placement `f : U × Fin n ↪ Fin N` and the known bits `φ`, `m`, choices in Corollary 1.2 | `kn ≤ N`; a bit for every pair | `Nat.mul_div_le` and `Function.Embedding.nonempty_of_card_le`; `exists_bit` for every pair. Any choices work: the proof uses only `adjRead ((triRed H col G).map f) = m ⊕ padRead φ (adjRead G)` for every `G`. |
| `isContained_map_iff`: a preimage under `f` of each vertex of a copy of `H` | every vertex of `H` has a neighbour | `exists_adj_of_connected`, from `H` connected and not 2-colourable. |
| `tripDensity n hn` | `n > 0` | The argument `hn`. In Theorem 1.1, `n = ⌊N/3⌋ ≥ 10⁸`. |
| `coordOf`: `Classical.choose` of the host edge with a given image | existence, and uniqueness | The choice is made only in the branch where the existence proof `he : ∃ c, Sym2.map (embedV h) c = e` is available; otherwise `coordOf` returns `none`. `embedV` is injective, so the chosen edge is the only one with that image. `adjRead_liftGraph` proves the coherent restriction. |
| `outMap`: `Function.invFun (embedV h)` | `Nonempty (Fin 3 × Fin n)` | `[NeZero n]`. Off the image of `embedV` the value is arbitrary, but every vertex of a valid output on a lifted graph lies in the image (`triOut_of_isTriangleOut`). |
| `adjRead G e = decide (e ∈ G.edgeSet)`, the instance `DecidablePred (IsTriangleOut G)` | decidability | Classical. |
| In the proof of `lemma_5_5_at` (private `charge_at`): an endpoint of each edge, `(i : Sym2 V).out.1` | none | Any endpoint works; `Sym2.out_fst_mem` proves it is an endpoint. Proofs only; no statement depends on the choice. |
| In the proof of `card_tri_tripartite` (`triOfFun_bijective`): one vertex per part, by `choose` | existence | Chosen from the proof that each part meets the triangle. Proofs only. |
| `detCost m` = `sInf` of the achievable XOR query counts (`0` for an empty set) | an algorithm exists | `detCost_mem`: the set is nonempty (library `xorQueryCounts_nonempty`; reading every pair works), so `detCost m` is attained. Every algorithm that the finder runs at cost `detCost m` comes from `detCost_mem`, and `detCost_mono` uses it for the `hne` hypothesis of `xorQQueryOn_le_of_padRead`. |
| `tri8Equiv`: an enumeration of the 56 three-element sets of parts (`Fintype.equivFinOfCardEq`) | the count `C(8, 3) = 56` | `Fintype.card_finset_len`. Any enumeration works. |
| `nextSet`: `Classical.choose` of a test that answered `true`; the first union if none did | none | With correct answers some test is `true` (`hasTriIn_nextSet`); the size bound holds in both branches (`card_nextSet_le`). |
| `baseDecode`: `Classical.choose` of a triangle in the read record; `(v₀, v₀, v₀)` otherwise; `Option.getD v₀` for unlisted vertices | `v₀ : Fin N`, so `N > 0` | `exists_finder` assumes `0 < N` and takes `v₀ = 0`. On a set `S` with `|S| ≤ 24` that contains a triangle, the record shows one and every vertex of the chosen triangle is listed (`baseDecode_good`), so no default is used. |
| The number of levels `J`, the least `j` with `⌊N/2^j⌋ < 25` (`Nat.find`) | existence | `j = N` works, since `N < 2^N`. |
| The instance `DecidablePred (IsDetectOut G)` | decidability | Classical. |

## Checks and reproducibility

- **Axioms.** [`QuantumQueryProblems/Test/TriangleAxioms.lean`](../../QuantumQueryProblems/Test/TriangleAxioms.lean)
  checks every declaration of the thirty-two modules (twenty-two for the lower bound, nine for
  the upper bound, and the small-instance checks), transitively, against `propext`,
  `Classical.choice` and `Quot.sound`. It fails on `sorryAx`, `Lean.ofReduceBool`,
  `Lean.trustCompiler` and any other axiom, and pins 140 results, including the four lower-bound
  endpoints (Theorems 5.1 and 1.1, detection, and Corollary 1.2) in both oracle models and in the
  standard model, and the upper-bound endpoints. It uses the library's
  `#audit_axioms_of_modules`.
- **Endpoint statements.** [`QuantumQueryProblems/Test/TriangleEndpoints.lean`](../../QuantumQueryProblems/Test/TriangleEndpoints.lean)
  restates the nine lower-bound endpoints, the three forms of Corollary 1.2 and the reduction
  behind them, and the six upper-bound endpoints in full, and proves each restatement from its
  theorem, and pins the meanings of `IsDetectOut`, `IsSubgraphDetectOut` and `triRed`.
- **Running the checks.** The default `lake build` compiles both files (target
  `QuantumQueryProblemsChecks`), which runs them. CI also runs them directly:

  ```sh
  lake build
  lake env lean --trust=0 QuantumQueryProblems/Test/TriangleAxioms.lean
  lake env lean --trust=0 QuantumQueryProblems/Test/TriangleEndpoints.lean
  ```

- **Reproducible build.** All dependencies are pinned in `lakefile.toml` and
  `lake-manifest.json` to revisions of their GitHub repositories: the library at `194b3f5`, and
  Lean and Mathlib at `v4.35.0-rc2`. There are no local path dependencies. A fresh clone of this
  repository, with `lake exe cache get` and `lake build`, fetches every dependency from GitHub,
  builds the problem target and the checks, and passes both checks when they are run directly.
  The CI workflow repeats the build and both checks on every push to `main` and on every pull
  request.

This correspondence was prepared with AI assistance and checked against [CGZ]
and the Lean statements; that review was AI-assisted, not independent.

## Reference

- **[CGZ]** Arjan Cornelissen, Amin Shiraz Gilani and Xingyu Zhou, *A Quantum Lower Bound for
  Triangle Finding*, [arXiv:2611.06751v1](https://arxiv.org/abs/2611.06751v1) (2026). Numbers
  refer to v1.
- **[CGP26]** Arjan Cornelissen, Amin Shiraz Gilani and Subhasree Patro, *Quantum algorithms for
  path and cycle containment problems*, APPROX/RANDOM 2026; arXiv:2605.09017v2. Lemma 3.4
  (search to decision with constant overhead) and Lemma 2.5 (amplification).
- **[Rei11]** Ben W. Reichardt, *Reflections for quantum query algorithms*, SODA 2011
  (composition of quantum query complexity, cited by [CGP26]).
- **[GZ26]** Amin Shiraz Gilani and Xingyu Zhou, *Superlinear Quantum Query Lower Bounds for
  Subgraph Detection*, arXiv:2609.40263v2 (2026). [CGZ] cite Corollary 5.3, which [GZ26] prove
  via their Theorem 5.2, for Corollary 1.2; replaced here by a deterministic reduction.
- **[CLM]** Titouan Carette, Mathieu Laurière and Frédéric Magniez, *Extended learning graphs for
  triangle finding*, STACS 2017; Algorithmica 82 (2020); arXiv:1609.07786. Theorems 3.3, 4.2, 5.1,
  Lemmas 3.7, 4.1, A.1.
- **[LG14]** François Le Gall, *Improved quantum algorithm for triangle finding via combinatorial
  arguments*, FOCS 2014; arXiv:1407.0085.

[lib-corr]: https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/docs/quantum-query/PAPER_CORRESPONDENCE.md
