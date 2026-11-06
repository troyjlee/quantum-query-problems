# Element Distinctness search lower bound: correspondence with the paper

This document maps the `KDistinctness` library target to Belovs, *Tight Quantum Lower Bound for
k-Distinctness* [Bel26] (FOCS 2026, arXiv:2604.05133v2). It covers the Element Distinctness
case `k = 2`: Section 4 (the Equal Element Problem), Section 5.1 (anti-concentration),
Sections 6.1–6.3 (highlighted partitions, the two lemmata, Element Distinctness) and
Theorem 6.10. The general k-distinctness bound (Theorem 5.4, Sections 6.4–6.5, Theorem 6.16) is
a later goal; the shared machinery below is stated for general partitions so that it can be
reused there.

Each row is classed as one of:

- **As in the paper:** same statement, same argument.
- **Explicit constant:** the paper's `O(·)` is a number.
- **Change of statement:** the statement differs from the paper's; the difference is explained.
- **Change of proof:** the statement follows the paper, the argument does not.

Unqualified Lean names are in `QuantumQueryProblems.KDistinctness.Lower`, in the modules under
[`QuantumQueryProblems/KDistinctness/Lower/`](../../QuantumQueryProblems/KDistinctness/Lower/).
Names from the `QuantumQueryComplexity` library are written without the `QuantumQueryComplexity.`
prefix. The library ([github.com/troyjlee/quantum-query-complexity](https://github.com/troyjlee/quantum-query-complexity))
provides the framework of [Bel26] Section 3: product-distribution records, the transfer operator,
knowledge, the phase oracle over `Z_q`, the simulation of the value oracle by the phase oracle,
and the lower-bound framework (Lemma 3.18).

Contents: [endpoints](#endpoints), [the correspondence](#the-correspondence),
[results used from the library](#results-used-from-the-library),
[changes of statement](#changes-of-statement), [changes of proof](#changes-of-proof),
[constants](#constants), [positivity and nonemptiness](#positivity-and-nonemptiness),
[checks](#checks).

## Endpoints

[Bel26] Theorem 6.10: for `q = Ω(n²)`, any algorithm solving the search version of Element
Distinctness in `T` queries has success probability `O(1/n² + T³/n²)`.

| Lean | Statement |
| --- | --- |
| `theorem_6_10_zq` | Phase oracle over `Z_q`, `n ≥ 2`, `q ≥ n²`: `√σ ≤ (8 + 6 t^{3/2})/n` |
| `theorem_6_10_std` | Value oracle: `√σ ≤ (8 + 17 t^{3/2})/n` |
| `theorem_6_10_zq_two_thirds` | Phase oracle, `n ≥ 30`: success `2/3` on every strict input forces `n^{2/3}/6 ≤ t` |
| `theorem_6_10_std_two_thirds` | Value oracle, `n ≥ 30`: `n^{2/3}/12 ≤ t` |

Here `σ` is the average success over the inputs `x : Fin n → ZMod q` with exactly one pair of
equal elements (`IsUniqueCollision`), written as a sum divided by their number; an output
`r : Finset (Fin n)` is valid when it is a pair of equal elements (`IsKEqual 2 x r`), so on these
inputs the pair is the only valid output. The bounds hold for every finite workspace and every
`t`. `√σ ≤ (8 + 6t^{3/2})/n` gives `σ ≤ 2(64 + 36 t³)/n²`, which is the paper's
`O(1/n² + T³/n²)`.

## The correspondence

| [Bel26] | Lean | Class |
| --- | --- | --- |
| Def. 4.1, partition | `Part n` (a `Finpartition` of `Finset.univ : Finset (Fin n)`), `Part.singletons` | As in the paper |
| (4.1), `z↑μ` | `liftBlocks`, `IsBlockConst` | As in the paper |
| Def. 4.3, relaxed problem, and its average-case version | `RInput`, `relaxedDist` (mass `1/(\|M\| q^{\|μ\|})`), `rRead`, `rType` | Change of statement (collections) |
| Def. 4.2, strict problem (Element Distinctness only) | `IsUniqueCollision` | Change of statement |
| Def. 4.7, finding `k` equal elements | `KEqualOut`, `IsKEqual` | As in the paper |
| Def. 6.1, highlighted partitions and their knowledge | `hlKnow`, `isKnowledgeSystem_hlKnow` | Change of statement (collections) |
| Def. 6.3, splitting off | `IsSplitOff` | As in the paper |
| Prop. 4.5, Claim 4.6, Parseval (4.5) | `qNormSq_knowOp_mulVec`, `jNormSq_knowOp_mul`, with `blockSum`, `foldSq` (and the library's `fourierCoeff`, `zsupp`) | As in the paper (stated as a norm identity) |
| Lemma 5.3, local alterations | `local_alterations` | Change of statement (counting core) |
| Thm. 5.2, anti-concentration | `ed_antiConc`: `γ = √(2/C(n−2−t,2))` for `t + 4 ≤ n` | Explicit constant |
| Claim 6.4 | `foldSq_boundary_le_of_isSplitOff` | As in the paper |
| Lemma 6.6 | `jNormSq_gainOp_le_of_isSplitOff` | Change of statement (collections) |
| Cor. 6.7, `k = 2` | `ed_gainOp_pair_le`: `‖Ψ^∂₂ψ‖² ≤ (2/(n−1))‖Υ⁺₁ψ‖²` | Explicit constant |
| Lemma 6.8 | `jNormSq_knowOp_singleton_le` | Change of statement (collections) |
| (6.4) | `ed_knowOp_single_le`: `‖Υ⁺₁ψ‖² ≤ (t/n)‖ψ‖²` | Explicit constant |
| (3.30) for `M◦₁` | `jNormSq_xferOp_unitPart_mul` | As in the paper |
| Thm. 6.9 | `ed_knowledge`: `‖Υ⁺₂ψ_t‖ ≤ 4t^{3/2}/n` | Explicit constant |
| Lemma 3.18 for Element Distinctness | `ed_relaxed_zq` | Explicit constant |
| Prop. 4.4 for Element Distinctness | `ed_strict_le_relaxed_zq` (factor `2` for `q ≥ n²`) | Explicit constant, change of proof |
| Thm. 6.10 | the four endpoints above | Explicit constant, change of statement |
| §6.3, the collections `M₂`, `M₁`, `M◦₁` | `PairIdx`, `pairPart`, `pairHl`; `singlePart`, `singleHl`; `unitPart` | As in the paper |

## Results used from the library

- Records of product distributions: `recProj`, `recLe`, `recIn`, `recLe_mul_jOracle`,
  `recProj_uniform_mulVec_fourier` (the records of the uniform distribution are the Fourier
  supports), `isFullProduct_uniform`.
- The transfer operator and knowledge: `xferOp`, `knowOp`, `boundary`, `gainOp`,
  `IsKnowledgeSystem`.
- The phase oracle over `Z_q`: `zqChar`, `fourierVec`, `phaseZqOracleMat`, `zqState`,
  `zqSuccessProbOn`, `jointZqState`, `avgZqSuccessProb`, `isSectorLocal_phaseZqOracleMat`; the
  unit-norm facts `zqState_isQState` and `FinDist.jNormSq_jointZqState`.
- Fourier analysis on `Z_qⁿ` (`Quantum/Records/ZqFourier.lean`): character orthogonality and
  Parseval for character sums; the Fourier coefficients `fourierCoeff ϕ σ = ⟨σ̂|ϕ⟩` and the
  support `zsupp σ`; Fourier inversion and Parseval `qNormSq_eq_sum_fourierCoeff`; the record
  projections `recIn_mulVec_fourierVec` [Bel26, (3.20)] and the knowledge operator
  `knowOp_mulVec_apply` in the Fourier basis; `fourierCoeff_eq_zero_of_recLe`.
- Small facts on records: `recLe_mul_recLe`, `recIn_univ`, `knowOp_univ`, and
  `jNormSq_eq_sum_qNormSq_col`.
- The knowledge bound in the phase model, [Bel26, Corollary 3.24]:
  `FinDist.jNorm_knowOp_jointZqState_le`; the record-count bound `recLe_mul_jointZqState`.
- The framework, [Bel26, Lemma 3.18]: `FinDist.sqrt_avgZqSuccessProb_le_of_knowledge`, with
  anti-concentration `FinDist.IsAntiConc` [Bel26, Definition 3.8].
- The value oracle in the phase model: `QAlg.simStdToZq` and `zqSuccessProbOn_simStdToZq`
  (exact, at two phase queries per value query).

## Changes of statement

- **Collections.** [Bel26] uses orbits of a partition under the symmetric group, with the uniform
  distribution on the orbit. Here a collection is any finite type `M` with `part : M → Part n`
  (and `hl : M → Finset (Fin n)` for the highlighted block), with the uniform distribution on
  `M`. The counting that orbits provide is a hypothesis of each lemma: injectivity of the
  splitting map in Lemma 6.6, and in Lemma 6.8 that every singleton is highlighted exactly once
  and that every partition has at least `s` singletons. For Element Distinctness the
  collections are concrete (the 2-subsets of `[n]`, the indices, and one type).
- **Lemma 5.3** is stated as its counting core, `K ∑_{a∈A}|β_a|² ≤ C K' ∑_p |β_p|²`. The
  translation to `‖Π Υ⁻ϕ‖` is done in the proof of `ed_antiConc` through the Fourier norm
  formula.
- **The strict problem** is defined only for Element Distinctness: the inputs with exactly one
  2-subset of equal values. Valid outputs are the pairs of equal elements.
- **Theorem 6.10** is stated as an explicit bound on `√σ` for every `t`, with `q ≥ n²` in place
  of `q = Ω(n²)`, and in the two-thirds forms for `n ≥ 30`.

## Changes of proof

- **Proposition 4.4.** The paper conditions the relaxed distribution on distinct block values.
  Here the strict average is compared to the relaxed one by an injection of the strict inputs
  into the relaxed inputs, and the number of strict inputs is bounded below by a union bound:
  `q^k ≤ q.descFactorial k + C(k,2) q^{k−1}`, so `C(n,2) q^{n−1} ≤ 2·#{strict inputs}` when
  `q ≥ n²` (`choose_mul_pow_le_two_mul_card_uniqueCollision`).
- **Anti-concentration.** The block values `τ` of a pair partition are encoded by their lifts
  `w = τ↑μ : Fin n → ZMod q` (`pairFold`, `pairCoef`), which makes the local alterations a map
  on a non-dependent index type `PairIdx n × (Fin n → ZMod q)`.

## Constants

- **Anti-concentration:** `K = C(n−2−t, 2)` labels (pairs of zero singletons), local constant
  `C = 2` (the QM–AM step (5.8)), multiplicity `K' = 1`, so `γ² = 2/C(n−2−t,2)`.
- **Knowledge:** `|M₁|/|M₂| = n/C(n,2) = 2/(n−1)` in Lemma 6.6 and `s = n` in Lemma 6.8, so
  `‖Ψ^∂₂ψ_j‖² ≤ (2/(n−1))(j/n)` for a state with at most `j` records. Corollary 3.24 sums
  `2t` such terms, each at most `√(2t/(n(n−1)))`, and `n(n−1) ≥ n²/2`, so the knowledge is at
  most `4t^{3/2}/n`.
- **Strict versus relaxed:** factor `2` in `σ`, hence `√2` in `√σ`.
- **Theorem 6.10, phase oracle:** if `8 + 6t^{3/2} ≥ n` the bound is at least `1`. Otherwise
  `t < (n−8)/6`, hence `t + 4 ≤ n` and `C(n−2−t,2) ≥ n²/16`, so `√2·γ ≤ 8/n`, and
  `√2·4 ≤ 6`.
- **Theorem 6.10, value oracle:** `t` value queries are `2t` phase queries, and
  `6·(2t)^{3/2} = 12√2·t^{3/2} ≤ 17 t^{3/2}`.
- **Two-thirds forms:** `√(2/3) ≥ 0.8`, so for `n ≥ 30` the endpoint gives `n/2 ≤ c t^{3/2}`
  (`c = 6` or `17`), hence `t³ ≥ n²/(4c²) ≥ n²/k³` with `k = 6` (`144 ≤ 216`) or `k = 12`
  (`1156 ≤ 1728`), that is `n^{2/3}/k ≤ t` (`le_of_two_thirds`).

## Positivity and nonemptiness

- **The strict-input count is positive**, proved explicitly: `card_uniqueCollision_pos` (for
  `n ≥ 2` and `q ≥ n²`), from the lower bound above. The two-thirds forms use it to pass from
  success on every strict input to the average; the average forms need no positivity, since
  the bound holds also for an empty set by the division convention, but the set is nonempty.
- Every relaxed input has positive mass (`relaxedDist_mass_pos`), so the relaxed distribution's
  support is all of `RInput`.
- The collections are nonempty: `PairIdx n` and `Fin n` for `n ≥ 2` (instances from
  `Fact (2 ≤ n)`), and `Unit`.
- `C(n−2−t, 2) > 0` for `t + 4 ≤ n`, so `γ` is finite.

## Checks

- `QuantumQueryProblems/Test/KDistinctnessAxioms.lean`: every declaration of the six modules
  uses only `propext`, `Classical.choice` and `Quot.sound`, with pins on the results above.
- `QuantumQueryProblems/Test/KDistinctnessEndpoints.lean`: the four endpoints, the nonexistence
  form, the positivity of the strict-input count and a concrete workspace, restated in full.

Both run in the default build (target `QuantumQueryProblemsChecks`) and directly in CI.
