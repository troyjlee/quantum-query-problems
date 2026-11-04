# Triangle finding lower bound: correspondence with the paper

This document maps the `Triangle` library target to Cornelissen, Gilani and Zhou, *A Quantum
Lower Bound for Triangle Finding* [CGZ]. It covers Theorem 1.1 and all of Section 5. Section,
lemma, equation and page numbers refer to the manuscript version consulted on 4 November 2026.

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
prefix. The library is pinned in `lakefile.toml` to commit `23891d9` of
[github.com/troyjlee/quantum-query-complexity](https://github.com/troyjlee/quantum-query-complexity).
Its [paper correspondence][lib-corr] covers the results of [CGZ] Section 4 and Lemma 5.2.

Contents: [endpoints](#endpoints), [the correspondence](#the-correspondence),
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
  ([CGZ] Section 3.2, page 14).
- **Conclusion:** `t ≥ N^{13/12}/50000` for every `N ≥ 3·10⁸`.
- **Value oracle:** `theorem_1_1_std` gives `t ≥ N^{13/12}/100000` for an algorithm making `t`
  value queries (`successProbOn`). It is derived through the library's `QAlg.simToXor`, which
  simulates one value query with two XOR queries.

### Theorem 5.1

[CGZ] page 25, (5.1)–(5.2), with `C₀ = 1` and `C₁ = 2200`.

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

Both endpoints are restated in full, and proved from the theorems, in
[`QuantumQueryProblems/Test/TriangleEndpoints.lean`](../../QuantumQueryProblems/Test/TriangleEndpoints.lean).

## The correspondence

### Setting and Section 5.1: distributions and local comparison (pages 25–28)

| [CGZ] | Lean | Relation |
| --- | --- | --- |
| Host graph `G`, coordinates `I = E(G)`, candidates `𝒯` (its triangles), `y^U` | `Coord G`, `Tri G` (3-cliques), `triEdges`, `Present`, `setT` ([Graph](../../QuantumQueryProblems/Triangle/Lower/Graph.lean)) | As in the paper. |
| A candidate has three edges; distinct candidates share at most one edge; at most `Δ` candidates contain an edge (page 27, before (5.5)) | `card_triEdges`, `card_triEdges_inter_le_one`, `card_tri_mem_le_maxDegree` | As in the paper. |
| Density `p` and (5.1) | `Density` (`0 < p ≤ 1/2`); hypotheses `hp`, `hlog` of `theorem_5_1` | Explicit constant `C₀ = 1`. See [changes of statement](#changes-of-statement), item 5. |
| `ν = Bernoulli(p)^{⊗I}`, `Ω₋`, `μ₋ = ν( · | Ω₋)` (page 26) | `prior`, `negCB`, `negDist = (negCB G q).dist` ([Distributions](../../QuantumQueryProblems/Triangle/Lower/Distributions.lean)); `avoids_negCB_iff`, `mass_pos_negDist_iff` (`supp μ₋ = Ω₋`) | As in the paper. `μ₋` is the library's conditioned Bernoulli distribution `CondBern` (Section 4.3) whose forbidden sets are the candidates' edge sets. |
| `Z = ν(Ω₋)` | `Z`, `Z_eq`, `Z_pos` | As in the paper. |
| `G_T`, `Z_T = ν_T̄(G_T)`, `μ_T` (page 26) | `PlantOK`, `UniqueTri`, `ZT`, `posDist`; `uniqueTri_iff`, `probOf_uniqueTri_pos`, `probOf_uniqueTri_eq`, `ZT_pos`, `mass_pos_posDist_iff`, `posDist_mass` | Equivalent definition. `posDist` is `ν` conditioned on "`T` is the unique candidate present". `posDist_mass` proves the paper's formula `μ_T(z, 1_T) = ν_T̄(z)/Z_T` on `G_T`, and `0` elsewhere. `ZT` is computed as `ν(G_T)`, which equals `ν_T̄(G_T)` because `G_T` ignores the coordinates of `T`. |
| `μ⁺ = M⁻¹ ∑_T μ_T`, label kept, `|μ⁺⟩` (pages 25–26) | `posMix` (`FinDist.mixture` of the uniform distribution on `Tri G` and `posDist`) | As in the paper. The label is part of the input register but hidden from the queries, which read only `y`. |
| (5.3), `‖g‖² = M⁻¹ ∑_T ‖g_T‖²` | `jNormSq_phaseComm_upsilon` ([QueryError](../../QuantumQueryProblems/Triangle/Lower/QueryError.lean)) | Proved for the vectors it is applied to, `g = (Q⁺ₑΥ − ΥQ⁻ₑ)f`. The general decomposition is not stated separately. |
| Lemma 5.2 | Library `CondBern.probOf_le_prior` | Change of statement and of proof (in the library): only the consequence is formalized, by Harris's inequality instead of the coupling. See [results used from the library](#results-used-from-the-library). |
| (5.5) | `one_sub_le_probOf_plantOK`: `1 − 3Δp² ≤ μ₋(G_T)` | As in the paper. The paper's `≥ 0.97` is this bound under `100Δp² ≤ 1`. |
| (5.6) | `probOf_plantOK_eq`, `rT`, `rT_eq`, `rT_pos`, `rT_le` | Explicit constant: `r_T ≤ 9` when `100Δp² ≤ 1` (the paper's `c`; `8/0.97 < 9`). |
| `y^U ∈ Ω₋` for proper `U ⊊ T` (page 27) | `mass_pos_negDist_setT` | As in the paper. |
| (5.7), `T_T`, `f₀^(T)`, `f_i^(T)` | `fourMap`, `wvec_fourMap_mul`, `fourMap_mul_eq`, `fZero`, `fOne` ([LocalComparison](../../QuantumQueryProblems/Triangle/Lower/LocalComparison.lean)) | As in the paper. `fourMap` is a matrix between the two input registers; its entries carry the weights `√μ_T(y)/√μ₋(x)`. |
| (5.8) | `posDist_mass_eq` | As in the paper. |
| (5.9) | `jNormSq_fZero_le`, `jNormSq_fOne_sub_fZero_le` | Explicit constants: `‖f₀‖² ≤ r_T‖f‖²` and `‖fᵢ − f₀‖² ≤ (r_T/p)‖Dᵢf‖²`. |
| Lemma 5.3: `T_T|μ₋⟩ = |μ_T⟩` | `fourMap_mulVec_ket` | As in the paper. |
| Lemma 5.3, (5.10) | `jNormSq_fourMap_mul_le` | Explicit constant `4r_T`. |
| Lemma 5.3, (5.11) | `jNormSq_fourMap_mul_le_div` | Explicit constant `16r_T/p`. |
| Lemma 5.3, `Q⁺ₑT_T = T_TQ⁻ₑ` for `e ∉ T` | `phaseComm_fourMap_of_not_mem` | As in the paper. |
| Lemma 5.3, (5.12), for `e ∈ T` | `phaseComm_fourMap_mul_of_mem` | As in the paper. |
| Lemma 5.3, (5.13), for `e ∈ T` | `jNormSq_phaseComm_fourMap_mul_le` | Explicit constant `8r_T/p`. |

### Section 5.2: star averages and sums over triangles (pages 28–31)

| [CGZ] | Lean | Relation |
| --- | --- | --- |
| `st(w)`, `d_w`, `d*`, `d₀ = ⌈8Δp⌉` | `star`, `degIn`, `maxDegIn`, `d0`, `card_star` ([Degrees](../../QuantumQueryProblems/Triangle/Lower/Degrees.lean)) | As in the paper. |
| (5.16) | `d0_le`, `p_mul_d0_le` | As in the paper, with the standing assumption `Δp ≥ 1` as a hypothesis, and also `100Δp² ≤ 1` for `pd₀ ≤ 9/100`. |
| Exponential moment bound (page 29) | `prior_probOf_degIn_ge` | As in the paper. |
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

### Section 5.3: query error and lower bound (pages 31–34)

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
| The three-query verifier (page 33) | `TriOut`, `pairCoord`, `triVerifier`, `triVerifier_accepts_iff`, `not_triOut_of_mass_pos_negDist` ([Verifier](../../QuantumQueryProblems/Triangle/Lower/Verifier.lean)) | As in the paper. Membership of `{a, b, c}` in `𝒯` is checked without queries; three queries check the edges. The verifier rejects every output on the support of `μ₋`. |
| Theorem 5.1 and its proof (pages 25, 33) | `theorem_5_1`, `theorem_5_1_std` ([Theorem51](../../QuantumQueryProblems/Triangle/Lower/Theorem51.lean)) | Explicit constants `C₀ = 1`, `C₁ = 2200`. The value-oracle version is an addition. |

### Theorem 1.1 and its proof (pages 3 and 34)

| [CGZ] | Lean | Relation |
| --- | --- | --- |
| `K_{n,n,n}`: `m = 3n²`, `Δ = 2n`, `M = n³` | `tripartite` (Mathlib's `completeEquipartiteGraph 3 n`), `card_edgeFinset_tripartite`, `maxDegree_tripartite`, `card_tri_tripartite`, `nonempty_tri_tripartite` ([Tripartite](../../QuantumQueryProblems/Triangle/Lower/Tripartite.lean)) | As in the paper. |
| `p = 1/(10√(2n))`; (5.1) for large `n` | `tripDensity`, `tripDensity_hyp` | Explicit constant: `n ≥ 10⁸` suffices for `log(6n²) ≤ √(2n)/10`. |
| `√σ ≤ c(t + 3)n^{−13/12}` | `tripartite_bound` | Explicit constant `c = 4400`. |
| The extra vertices are isolated and their pairs have known answer `0` | `embedV`, `presentGraph`, `liftGraph`, `coordOf`, `adjRead_liftGraph`; library `QAlg.restrictIdx`, `padRead`, `xorSuccessProbOn_restrictIdx` ([Main](../../QuantumQueryProblems/Triangle/Lower/Main.lean)) | As in the paper. The simulation that answers known pairs without queries is the library's index restriction, at the same query count. |
| Outputs map back to the host graph | `outMap`, `triOut_of_isTriangleOut`; library `QAlg.postcomp`, `xorSuccessProbOn_postcomp` | Not explicit in the paper; needed to compare output conventions. |
| Pointwise success `≥ 2/3` implies average success `≥ 2/3` | `not_cliqueFree_liftGraph` (each planted input lifts to a graph with a triangle) | As in the paper. |
| Theorem 1.1 | `adjRead`, `IsTriangleOut`, `theorem_1_1`, `theorem_1_1_std` | Change of statement: an explicit-constant form in a fixed input model. See [changes of statement](#changes-of-statement), items 1–4. |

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
   (`theorem_1_1`) and value (`theorem_1_1_std`, at twice the queries). An algorithm on ordered
   pairs `Fin N × Fin N` is not covered directly; that corollary is not formalized.
3. **Outputs.** An algorithm outputs an ordered triple of vertices. Any pairwise-adjacent triple
   is valid, in any order (`IsTriangleOut`). In Theorem 5.1 a valid output is the vertex set of a
   present candidate (`TriOut`), which on the support of `μ_T` means `T` itself.
4. **Success hypothesis.** Theorem 1.1 assumes success at least `2/3` on every `N`-vertex graph
   containing a triangle and nothing on triangle-free graphs. This is the paper's bounded-error
   search ([CGZ] page 14), stated pointwise.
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
8. **Additions.** The value-oracle forms of Theorems 5.1 and 1.1, and the output map back to the
   host (`outMap`), are not in the paper.
9. **Not formalized.** Corollary 1.2 (detecting a fixed connected non-bipartite subgraph), the
   decision version of triangle finding, the informal Theorem 1.3, and a statement about the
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

The library-side changes of proof are listed in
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
| "sufficiently large `n`" (page 34) | `n ≥ 10⁸` | `tripDensity_hyp` |
| `c` in `√σ ≤ c(t + 3)n^{−13/12}` | `4400` | `tripartite_bound` |
| Theorem 1.1 | `c = 1/50000`, `N₀ = 3·10⁸`; value oracle `c = 1/100000` | `theorem_1_1`, `theorem_1_1_std` |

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
| `tripDensity n hn` | `n > 0` | The argument `hn`. In Theorem 1.1, `n = ⌊N/3⌋ ≥ 10⁸`. |
| `coordOf`: `Classical.choose` of the host edge with a given image | existence, and uniqueness | The choice is made only in the branch where the existence proof `he : ∃ c, Sym2.map (embedV h) c = e` is available; otherwise `coordOf` returns `none`. `embedV` is injective, so the chosen edge is the only one with that image. `adjRead_liftGraph` proves the coherent restriction. |
| `outMap`: `Function.invFun (embedV h)` | `Nonempty (Fin 3 × Fin n)` | `[NeZero n]`. Off the image of `embedV` the value is arbitrary, but every vertex of a valid output on a lifted graph lies in the image (`triOut_of_isTriangleOut`). |
| `adjRead G e = decide (e ∈ G.edgeSet)`, the instance `DecidablePred (IsTriangleOut G)` | decidability | Classical. |
| In the proof of `lemma_5_5_at` (private `charge_at`): an endpoint of each edge, `(i : Sym2 V).out.1` | none | Any endpoint works; `Sym2.out_fst_mem` proves it is an endpoint. Proofs only; no statement depends on the choice. |
| In the proof of `card_tri_tripartite` (`triOfFun_bijective`): one vertex per part, by `choose` | existence | Chosen from the proof that each part meets the triangle. Proofs only. |

## Checks and reproducibility

- **Axioms.** [`QuantumQueryProblems/Test/TriangleAxioms.lean`](../../QuantumQueryProblems/Test/TriangleAxioms.lean)
  checks every declaration of the thirteen modules, transitively, against `propext`,
  `Classical.choice` and `Quot.sound`. It fails on `sorryAx`, `Lean.ofReduceBool`,
  `Lean.trustCompiler` and any other axiom, and pins 74 results, including both endpoints in both
  oracle models. It uses the library's `#audit_axioms_of_modules`.
- **Endpoint statements.** [`QuantumQueryProblems/Test/TriangleEndpoints.lean`](../../QuantumQueryProblems/Test/TriangleEndpoints.lean)
  restates the four endpoints in full and proves each restatement from its theorem.
- **Running the checks.** The default `lake build` compiles both files (target
  `QuantumQueryProblemsChecks`), which runs them. CI also runs them directly:

  ```sh
  lake build
  lake env lean --trust=0 QuantumQueryProblems/Test/TriangleAxioms.lean
  lake env lean --trust=0 QuantumQueryProblems/Test/TriangleEndpoints.lean
  ```

- **Reproducible build.** All dependencies are pinned in `lakefile.toml` and
  `lake-manifest.json` to GitHub revisions: the library at `23891d9`, and Lean and Mathlib at
  `v4.35.0-rc2`. There are no local path dependencies. On 5 November 2026 a fresh clone of this
  repository, with `lake exe cache get` and `lake build`, fetched every dependency from GitHub,
  built all 2861 jobs (the problem target and the checks) and passed both checks when run
  directly. The CI workflow repeats the build and both checks on every push to `main` and on
  every pull request.

This correspondence was prepared with AI assistance and checked against the [CGZ] manuscript
and the Lean statements; that review was AI-assisted, not independent.

## Reference

- **[CGZ]** Arjan Cornelissen, Amin Shiraz Gilani and Xingyu Zhou, *A Quantum Lower Bound for
  Triangle Finding*, manuscript (2026). Numbers refer to the version consulted on 4 November 2026.

[lib-corr]: https://github.com/troyjlee/quantum-query-complexity/blob/23891d9335b42ec35e506a15ce82c6de27e97bfa/docs/quantum-query/PAPER_CORRESPONDENCE.md
