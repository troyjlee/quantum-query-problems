# Element Distinctness and k-distinctness search lower bounds: correspondence with the paper

This document maps the `KDistinctness` library target to Belovs, *Tight Quantum Lower Bound for
k-Distinctness* [Bel26] (FOCS 2026, arXiv:2604.05133v2). It covers Section 4 (the Equal Element Problem), Section 5
(anti-concentration, Theorems 5.2 and 5.4), Sections 6.1–6.3 (highlighted partitions, the two
lemmata, Element Distinctness, Theorem 6.10) and Sections 6.5–6.6 (the refined query gain,
k-distinctness, Theorems 6.15 and 6.16). Section 6.4, the first attempt at 3-distinctness, only
motivates Section 6.5 and is not formalized.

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

[Bel26] Theorem 6.16: for constant `k` and `q = Ω(n²)`, solving the search version of
k-distinctness with constant success needs `Ω(n^{(3·2^{k−2}−1)/(2^k−1)})` queries, even when the
input has exactly one `k`-tuple of equal elements and the number of `ℓ`-tuples is known for every
`ℓ < k`. Below `β = (3·2^{k−2}−1)/(2^k−1)` and `D = k·2^{k+3}`.

| Lean | Statement |
| --- | --- |
| `theorem_6_16_zq` | Phase oracle, `k ≥ 2`, `n ≥ (8k)^{3k}`, `q ≥ n²`: success `2/3` on every input with exactly one `k`-subset of equal elements forces `n^β/D^{k+1} ≤ t` |
| `theorem_6_16_std` | Value oracle: `n^β/(2D^{k+1}) ≤ t` |
| `theorem_6_16_profile_zq` | One orbit (a hard partition `P₀` with `m ≥ 4k`), average over its strict inputs, phase oracle: `√σ ≤ √(2k(4k)^k n^{k−1}/m^k) + 2D^k t^{2−2^{1−k}}/m^{3/2−2^{1−k}}` |
| `theorem_6_16_profile_std` | The same, value oracle, with `8D^k` |
| `theorem_6_16_profile_zq_two_thirds` | One orbit, `13k(4k)^k n^{k−1} ≤ m^k`: success `2/3` on its strict inputs forces `m^β/(5D^k) ≤ t` |
| `theorem_6_16_profile_std_two_thirds` | The same, value oracle: `m^β/(10D^k) ≤ t` |
| `kd_exponent_eq` | `β = 3/4 − 1/(4(2^k−1))` |

The orbit forms are the "even if" part of Theorem 6.16: the strict inputs of one orbit are the
strings with exactly the numbers of `ℓ`-tuples of `P₀`. `theorem_6_16_zq` is proved from them
with the hard partition of `exists_isKDPart` (one `k`-block, `⌊n/k²⌋` blocks of each size
`2, …, k−1`, singletons elsewhere).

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
| Def. 5.1, orbit | `Orbit P₀` (the partitions with the block-size profile `Part.profile` of `P₀`), `ProfColl` | Change of statement (profiles) |
| §6.1, the collections `M_k`, `M_ℓ`, `M◦_ℓ` | `Orbit P₀` with `kKnow k`; `HlColl P₀ k ℓ` (profile `splitProfile`); `UColl P₀ k ℓ` | As in the paper |
| §6.1, the partition `μ_k` | `IsKDPart k m P₀`, `exists_isKDPart` | Explicit constant |
| Claim 6.5 | `succ_mul_card_hlColl`, `mul_card_orbit`, `card_hlColl` (exact identities) | Explicit constant |
| Def. 4.2, strict problem (every orbit) | `levelPart`, `IsStrictFor`; `IsUniqueKEqual` (Def. 4.8) | As in the paper |
| §4.3, knowledge of finding `k` equal elements | `kKnow`, `isKnowledgeSystem_kKnow` | As in the paper |
| Thm. 5.4, anti-concentration with singletons | `antiConc_singletons`: `γ² = k 2^b n^{k−1}/C(s−t,k)` for `t + k ≤ s` | Explicit constant, change of proof |
| Def. 6.11, Claim 6.12 | `hlXi`, `knowOp_boundary_eq_zero_of_not_hlXi` | As in the paper |
| Lemma 6.13 | library `FinDist.jNormSq_knowOp_jOracle_sub_le` (with `xiMask`) | As in the paper |
| Lemma 6.14 | `jNormSq_xiMask_knowOp_le`: `‖ΞΥ⁺_ℓψ'_t‖² ≤ k4^k/m`, `1 ≤ ℓ ≤ k−1` | Explicit constant, change of statement |
| (6.17) | `kd_knowOp_one_le`: `‖Υ⁺₁ψ'_t‖² ≤ t/m` | Explicit constant |
| Cor. 6.7, general `k` | `kd_gainOp_le`, `kd_gainOp_top_le`: `‖Ψ^∂_{ℓ+1}ψ‖² ≤ (k/m)‖Υ⁺_ℓψ‖²` | Explicit constant |
| Thm. 6.15 (the induction) | `kd_knowledge_level`: `‖Υ⁺_ℓψ'_t‖² ≤ D^{ℓ−1}(t/m)^{2−2^{1−ℓ}}`, `t ≤ m` | Explicit constant, change of statement |
| Thm. 6.15 | `kd_knowledge`: `‖Υ⁺_kψ'_t‖ ≤ D^k t^{2−2^{1−k}}/m^{3/2−2^{1−k}}`, `t ≤ m` | Explicit constant, change of statement |
| Lemma 3.18 for k-distinctness | `kd_relaxed_zq` | Explicit constant |
| Prop. 4.4, every orbit | `strict_le_relaxed_zq` (factor `2` for `q ≥ n²`, `k ≥ 1`) | Explicit constant, change of proof |
| Thm. 6.16 | the endpoints above | Explicit constant, change of statement |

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
- **Orbits** (k-distinctness). Two partitions of `[n]` lie in the same `S_n`-orbit iff they have
  the same multiset of block sizes, so an orbit is the type of partitions with a given profile.
  No group action is formalized. The collections `M_k`, `M_ℓ`, `M◦_ℓ` of Section 6.1 are concrete
  types, and the counting of Claim 6.5 is proved exactly, by splitting and merging blocks.
- **Lemma 6.14** is stated for the algorithm states `ψ'_t`, as in the paper, and holds for
  `1 ≤ ℓ ≤ k − 1` (the paper needs `2 ≤ ℓ ≤ k − 1`).
- **Theorem 6.15** is stated for `t ≤ m`: the paper's `O(·)` proof uses `(t+1)/n ≤ 1`. The
  endpoints treat larger `t` separately, where the bound exceeds `1`.
- **Theorem 6.16** is stated with `q ≥ n²`, `n ≥ (8k)^{3k}` and explicit constants, both for one
  orbit (the "even if" form) and for all inputs with exactly one `k`-subset of equal elements.

## Changes of proof

- **Theorem 5.4.** The alterations `J ⊆ ρ ∪ D` are indexed by swaps: `X ⊆ ρ` and `Y ⊆ D` with
  `|X| = |Y|`, giving `J = (ρ \ X) ∪ Y`. Then `μ_J` is the image of `μ` under the involution that
  exchanges `X` and `Y`, which keeps the profile, and `τ_J` is `τ` composed with it. Identity
  (5.10) is proved exactly, with coefficients `(−1)^i/C(k,i)`.
- **Proposition 4.4 for every orbit.** As for Element Distinctness: the strict inputs of type `μ`
  are the lifts of injective block values, `(q)_b` of the `q^b` lifts, and `q^b ≤ 2(q)_b` when
  `b² ≤ q`.

- **Proposition 4.4.** The paper conditions the relaxed distribution on distinct block values.
  Here the strict average is compared to the relaxed one by an injection of the strict inputs
  into the relaxed inputs, and the number of strict inputs is bounded below by a union bound:
  `q^k ≤ q.descFactorial k + C(k,2) q^{k−1}`, so `C(n,2) q^{n−1} ≤ 2·#{strict inputs}` when
  `q ≥ n²` (`choose_mul_pow_le_two_mul_card_uniqueCollision`).
- **Anti-concentration.** The block values `τ` of a pair partition are encoded by their lifts
  `w = τ↑μ : Fin n → ZMod q` (`pairFold`, `pairCoef`), which makes the local alterations a map
  on a non-dependent index type `PairIdx n × (Fin n → ZMod q)`.

## Constants

**k-distinctness** (`D = k 2^{k+3}`, `s₁` the number of singletons of `P₀`, `s₁ ≥ m`):

- **Theorem 5.4:** `K = C(s−t,k)` labels, local constant `C = k` (`∑_{J≠ρ} c_J² = k` with
  `|c_J| = 1/C(k,i)` and `C(k,i)²` sets `J` with `|J ∩ D| = i`), multiplicity `K' ≤ 2^b n^{k−1}`.
- **Claim 6.5:** `|M_ℓ|/|M_{ℓ+1}| = (ℓ+1)/(s₁+k−ℓ) ≤ k/m` and `|M_{k−1}|/|M_k| = k/(s₁+1) ≤ k/m`.
- **Lemma 6.14:** inclusion–exclusion gives `|β⁺|² ≤ 2^ℓ ∑_{J⊆B} |β[μ_J,τ_J]|²`; with exact
  fibre counts and `|M◦_j|/|M_ℓ|` from Claim 6.5, the total is at most `(ℓ+1)4^ℓ/m ≤ k4^k/m`.
- **Theorem 6.15:** `C_1 = 1` and `C_{ℓ+1} ≤ 2^{k+2}k√C_ℓ + 4kC_ℓ ≤ D C_ℓ`, so `C_ℓ ≤ D^{ℓ−1}`;
  at the top, `2√(kD^{k−2}) ≤ D^k`.
- **The orbit endpoints:** for `2t ≤ m`, `C(m−t,k) ≥ (m/(2k))^k` (from `a^k ≤ k^k C(a,k)`); for
  `2t > m` the bound exceeds `1`. Value queries cost two phase queries each, `(2t)^e ≤ 4t^e`.
- **Two-thirds forms:** `hnm` makes the first term at most `√(2/13) < 0.4`, and
  `√(2/3) − 0.4 > 0.4`, so `t ≥ (0.2/D^k)^{1/e} m^{(e−1/2)/e} ≥ m^β/(5D^k)`.
- **Theorem 6.16:** `n ≥ (8k)^{3k} ≥ 13k(8k³)^k` gives `m ≥ 4k` and `hnm` for the hard partition
  with `n ≤ 2k²m`, and `m^β ≥ n^β/(2k²)`, `10k² ≤ D`.

**Element Distinctness:**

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
- k-distinctness: the strict inputs of every orbit exist when `n ≤ q`, proved explicitly
  (`card_isStrictFor_pos`, and in the proofs from the count `|Orbit P₀|·(q)_b`); the collections
  `M_ℓ`, `M◦_ℓ` are nonempty (`nonempty_hlColl`, `nonempty_uColl`); `C(m−t,k) ≥ 1` for
  `t + k ≤ m`.

## Checks

- `QuantumQueryProblems/Test/KDistinctnessAxioms.lean`: every declaration of the ten modules
  uses only `propext`, `Classical.choice` and `Quot.sound`, with pins on the results above.
- `QuantumQueryProblems/Test/KDistinctnessEndpoints.lean`: the endpoints of Theorems 6.10 and
  6.16, the nonexistence forms, the existence of strict inputs and concrete workspaces, restated
  in full.

Both run in the default build (target `QuantumQueryProblemsChecks`) and directly in CI.
