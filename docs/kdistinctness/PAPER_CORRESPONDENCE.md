# k-distinctness: correspondence with the papers

This document maps the `KDistinctness` library target to two papers by Aleksandrs Belovs:

- **the lower bound**, *Tight Quantum Lower Bound for k-Distinctness* [Bel26] (FOCS 2026,
  arXiv:2604.05133v2): Section 4 (the Equal Element Problem), Section 5 (anti-concentration,
  Theorems 5.2 and 5.4), Sections 6.1–6.3 (highlighted partitions, the two lemmata, Element
  Distinctness, Theorem 6.10) and Sections 6.5–6.6 (the refined query gain, k-distinctness,
  Theorems 6.15 and 6.16). Section 6.4, the first attempt at 3-distinctness, only motivates
  Section 6.5 and is not formalized. See [Part I](#part-i-the-lower-bound-after-bel26).
- **the upper bound**, *Learning-graph-based quantum algorithm for k-distinctness* [Bel12]
  (FOCS 2012, arXiv:1205.1534v2): Theorem 8, the reduction at the opening of Section 5, and the
  final construction of Section 6 (labels, feasibility, Lemma 9, complexity). Section 4 (graph
  collision) and the rest of Section 5 (the first attempt, which the paper shows infeasible) are
  not formalized. See
  [Part II](#part-ii-the-upper-bound-after-bel12).

Together they give a checked two-sided bound for finding the unique `k`-subset of equal elements
([Part III](#part-iii-the-two-sided-bound)).
The separate [approximate degree proof](APPROXIMATE_DEGREE.md) gives a polynomial lower
bound for total decision and combines it with the algorithm of Part II to obtain matching
bounds on approximate degree and value-query complexity.

Each row is classed as one of:

- **As in the paper:** same statement, same argument.
- **Explicit constant:** the paper's `O(·)` is a number.
- **Change of statement:** the statement differs from the paper's; the difference is explained.
- **Change of proof:** the statement follows the paper, the argument does not.

Names from the `QuantumQueryComplexity` library are written without the `QuantumQueryComplexity.`
prefix. The library ([github.com/troyjlee/quantum-query-complexity](https://github.com/troyjlee/quantum-query-complexity))
provides the framework of [Bel26] Section 3 (product-distribution records, the transfer operator,
knowledge, the phase oracle over `Z_q`, the simulation of the value oracle by the phase oracle,
the lower-bound framework of Lemma 3.18) and, for the upper bound, arc-system duals, the
dual-to-algorithm theorem, amplification, adaptive programs and mixtures.

Contents: [Part I](#part-i-the-lower-bound-after-bel26) ([endpoints](#endpoints),
[the correspondence](#the-correspondence),
[results used from the library](#results-used-from-the-library),
[changes of statement](#changes-of-statement), [changes of proof](#changes-of-proof),
[constants](#constants), [positivity and nonemptiness](#positivity-and-nonemptiness));
[Part II](#part-ii-the-upper-bound-after-bel12) ([endpoints](#upper-bound-endpoints),
[the correspondence](#the-upper-bound-correspondence),
[results used from the library](#library-results-used-by-the-upper-bound),
[changes of statement](#upper-bound-changes-of-statement),
[changes of proof](#upper-bound-changes-of-proof),
[source corrections](#source-corrections-to-bel12), [constants](#upper-bound-constants));
[Part III](#part-iii-the-two-sided-bound); [checks](#checks).

## Part I: the lower bound after [Bel26]

Unqualified Lean names in this part are in `QuantumQueryProblems.KDistinctness.Lower`, in the
modules under [`QuantumQueryProblems/KDistinctness/Lower/`](../../QuantumQueryProblems/KDistinctness/Lower/).

### Endpoints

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

### The correspondence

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

### Results used from the library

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

### Changes of statement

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
- **The strict problem.** For Element Distinctness it is `IsUniqueCollision`, the inputs with
  exactly one 2-subset of equal values, and valid outputs are the pairs of equal elements. For
  k-distinctness the strict inputs of an orbit are defined for every block-size profile
  (`IsStrictFor P₀`: the level-set partition has the profile of `P₀`), and `IsUniqueKEqual k`
  says that exactly one `k`-subset carries equal values.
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
- **Theorem 6.16** is stated with explicit constants, for all inputs with exactly one `k`-subset
  of equal elements under `k ≥ 2`, `n ≥ (8k)^{3k}` and `q ≥ n²` (`theorem_6_16_zq`,
  `theorem_6_16_std`), and for one orbit (the "even if" form) under `IsKDPart k m P₀`, `4k ≤ m`
  and `q ≥ n²` (`theorem_6_16_profile_zq`, `theorem_6_16_profile_std`), with the additional size
  condition `13k(4k)^k n^{k−1} ≤ m^k` in the two-thirds forms.

### Changes of proof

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

### Constants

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

### Positivity and nonemptiness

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

## Part II: the upper bound after [Bel12]

Unqualified Lean names in this part are in `QuantumQueryProblems.KDistinctness.Upper`, in the
modules under [`QuantumQueryProblems/KDistinctness/Upper/`](../../QuantumQueryProblems/KDistinctness/Upper/).
The plan, with the route of every milestone, is [`FORMALIZATION_PLAN.md`](FORMALIZATION_PLAN.md).

### Upper-bound endpoints

[Bel12] Theorem 8: for constant `k`, k-distinctness on `n` elements has bounded-error quantum
query complexity `O(n^β)`, with `β = 1 − 2^{k−2}/(2^k − 1)`. Below
`β = (3·2^{k−2} − 1)/(2^k − 1)` (`beta k`, the same number, and the exponent of
`Lower.theorem_6_16_std`), `C_k = (4k)^{4k²}` (`dualConst k`), `C''_k = 2^40 (k + 1)^4 C_k`
(`searchConst k`) and `C'_k = 2^60 · 128^k · C_k` (`totalConst k`). `KBounded k x` says that every
value occurs at most `k` times in `x`; `kdFun k` is the library's k-distinctness function.

| Lean | Statement |
| --- | --- |
| `feasible` | `k ≥ 2`, any part sizes `r : ℕ → ℕ` (size `r i` for every part at level `i`, zero allowed) with `totalSize k r + k ≤ n`, where `totalSize k r = ∑_{ℓ : Label k} r (level ℓ)` counts every label, any positive weights: every positive `KBounded k` input and every negative input satisfy the dual constraint of the Section 6 construction with value `1` |
| `hasDualOn_kBounded` | `k ≥ 2`, every `n`, every finite alphabet: `kdFun k` has a promise dual adversary solution on `{x : Fin n → σ // KBounded k x}` of cost at most `C_k n^β` |
| `theorem_8_kBounded` | one algorithm on a finite workspace, chosen before the input, with `⌊8192(1 + C_k n^β)⌋` value queries, decides `kdFun k` with error at most `1/16` on every `KBounded k` input |
| `qQueryOn_kBounded_le` | on that promise, `qQueryOn` at error `1/3` is at most `8192(1 + C_k n^β)` |
| `search_kBounded` | one algorithm with `⌈C''_k n^β⌉` value queries outputs a set of `k` indices with equal values (`KEqualSet k x`) with probability at least `2/3` on every positive `KBounded k` input |
| `search_uniqueKEqual` | the same over `Z_q` (any `q ≥ 1`) on every input with exactly one `k`-subset of equal elements, with the success notion `successProbOn A t id (IsKEqual k) x` of `Lower.theorem_6_16_std` |
| `theorem_8` | every finite index type `ι` (`n = \|ι\|`, including `n = 0` and `n < k`), every finite alphabet: one algorithm with `⌈C'_k n^β⌉` value queries decides `kdFun k` with error at most `1/3` on every input |
| `theorem_8_boundedErrorQQuery` | `Q_{1/3}(kdFun k) ≤ ⌈C'_k n^β⌉` |
| `theorem_8_real` | for `n ≥ 1`, `Q_{1/3}(kdFun k) ≤ 2 C'_k n^β` |

The upper bounds are existential: some algorithm on some finite workspace, with exactly the stated
number of value queries (shorter programs are padded with idle queries). `n^β` is the real power,
with `0^β = 0`.

### The upper-bound correspondence

| [Bel12] | Lean | Class |
| --- | --- | --- |
| §6, labels `(i; d_1, …, d_{i−1}; D)`, "reads from", `μ(D)` | `RawLabel` (0-based, canonical zeros), `Label k` (the valid ones), `Label.ReadsFrom`, `muF` | As in the paper |
| §6, the label choices at level `i` (the paper estimates only sizes: `O(k!)` labels at a level, hence `\|R_i\| = O(k!) r_i` loaded indices) | `Label.card_level`: exactly `(k−1)!/(k−i)! · (2^{k−i} − 1)` labels at level `1 ≤ i < k`, with `descFactorial` | Explicit constant (exact count) |
| §6, labelled sets, `V_1`, `V_s(D_1, …, D_{s−1})`, `R[D_1←a_1, …]` | `LSet`, `LSet.partSize`, `IsV1`, `IsDTuple`, `keyLabel`, `IsVs`, `insertCert`, `isVs_insertCert` | As in the paper |
| §6, the order on `R` | `LSet.Precedes`, `LSet.before` (by level, then by index) | As in the paper |
| §6, assignments with `⋆`, matched elements | `shownUpTo`, `shown` (the fixed point "level 1, or matched by a shown element of a part read from", `mem_shown_iff`), `assign`, `Matched` | As in the paper |
| §6, the unique `k`-tuple and consistent `R` | `cert` (all copies of a value occurring exactly `k` times), `certElem`, `exists_certSeq`, `Consistent` | Change of statement |
| §6, the normalization `q` | `qNorm`, `avoidSet`, `card_consistent_mul_qNorm` (relabelling by a permutation; positive for `totalSize k r + k ≤ n`, `card_avoid_pos`) | As in the paper |
| §§5–6, arcs, the stages I.`s` and II.`s`, the block tables | `Arc` (`stI`, `stII`), `Arc.load`, `Arc.loaded`, `state`, `amp`, `Weights` | Change of statement (Gram vectors) |
| eq. (14): the arcs taken, grouped by `R` | `Owns`, `stI_prod`, `stII_prod`, assembled in `feasible` | As in the paper |
| §6, Feasibility: adding the next element keeps the assignment (the prefix case) | `mem_shown_before_iff`, `assign_before`, `lowest_disagreement` | As in the paper |
| §6, Feasibility "for `i′ > i`, … `x` and `y` disagree", first sentence of the proof of Lemma 9 | `disagree_mono` (every extension of a labelled set), `shown_update` | Change of proof |
| §6, faults and the set `I` | `goodIdx`, `agree_succ_iff`, `exists_fault_iff`, `goodIdx_nonempty` (`I ≠ ∅`) | Change of proof |
| Lemma 9 | `block_sum` (downward induction), `stageII_block` | As in the paper |
| §6, the contribution `q` of one consistent `R` | `stageI_add_stageII` | As in the paper |
| §6, feasibility of the final construction | `feasible` | Change of statement |
| §6, Complexity (by analogy with §5.2) | `Counting.lean`, `Chains.lean`, `Cost.lean`, `Parameters.lean`, `CostBound.lean` (below) | Explicit constant, change of proof |
| §5.2/§6, counting vertices and arcs | `card_v1_tuple_mul`, `tupleCount_cons`, `tupleCount_of_injective`, `tupleCount_none`, `card_avoid_mul`, `card_v1_labels_mul`, `sum_vs_fibre_none_mul`, `exists_reload`, `qNorm_mul_card_v1_le` | Change of proof |
| §5.2, "`O(n)` tuples of equal elements", matched elements | `card_eqTuples_le` (`n k^{s−1}` equal `s`-tuples under `KBounded k`), `card_matched_le_card_chains`, `sum_card_matched_mul_le` | Change of statement, change of proof |
| §6, weights and the parameters `r_i = n^{ρ_i}` | `powWeights`, `rho`, `eExp`, `fExp`, `rPar` (capped), `thresh`; `rho_sub_eExp`, `eExp_add_sum_rho`, `sum_rho_fExp`, `fExp_le_betaExp` | Change of proof |
| §6, the cost of every input, stage by stage | `cost_le_pos`, `cost_le_neg`, `cost_le_stageConst_pos`, `cost_le_stageConst_neg`, `stageConst_le` | Explicit constant |
| Theorem 2 (`Q = Θ(ADV±)`), the upper direction, for a promise | library `exists_alg_of_hasDualOn` (error `1/16` with `⌊8192(1 + c)⌋` queries for a dual of cost `c`) | Explicit constant |
| Theorem 8 on the promise | `hasDualOn_kBounded`, `theorem_8_kBounded`, `qQueryOn_kBounded_le` | Explicit constant, change of statement |
| — (search is not in [Bel12]) | `SearchProg.lean`: `enum`, `PosOn`, `part`, `restSet`, `exists_posOn_restSet`, `card_restSet_le`, `searchProg`, `searchProg_bad`, `searchProg_budget`; `search_kBounded`, `search_uniqueKEqual` | Change of statement (addition) |
| §5, opening: reduction to a unique `k`-tuple, after Ambainis | `Sampling.lean`: `bexp`, `sum_selP_prod`, `goodProb_ge`, `exists_good_scale`, `markov_cap`, `exists_scale_goodCap`; `TotalProg.lean`: `totalProg`, `totalProg_true_le`, `totalProg_false_le`, `totalProg_budget_le` | Change of proof |
| Theorem 8 | `theorem_8`, `theorem_8_boundedErrorQQuery`, `theorem_8_real` | Explicit constant, change of statement |

The promise facts are in `Promise.lean`: `KBounded.comp` (closed under restriction along an
injection), `kBounded_of_kdFun_eq_false` (every negative input), `IsUniqueKEqual.kBounded` and
`IsUniqueKEqual.kdFun_eq_true` (inputs with exactly one equal `k`-subset), and
`kdFun_eq_true_iff_of_kBounded` (on the promise, positive iff some value occurs exactly `k` times).

### Library results used by the upper bound

- Arc-system duals (`LearningGraph/ArcSystem.lean`, added for this milestone): `ArcSystem` with
  `load`, `state` and `amp`, the feasibility hypothesis `ArcSystem.Feasible` (the dual constraint
  with the queried letters), and `ArcSystem.hasDualOn` (a promise dual of cost `b` when every
  input `x` of the promise has `∑_e ∑_c amp(e, x, c)² ≤ b`); `LGFlow.hasDual` is recovered as a
  special case (`LGFlow.hasDual_of_arcSystem`).
- Small inputs: `hasDual_two_mul_card` (a dual of cost `2n` for any function),
  `HasDual.restrictToOn`, `HasDualOn.mono`.
- From a dual to an algorithm (`Quantum/DualAlgorithm.lean`): `exists_alg_of_hasDualOn` (error
  `1/16` with `⌊8192(1 + c)⌋` queries for a dual of cost `c`), and `exists_alg_amplify` (error
  `2^{−s}` with `4s` times the queries).
- Adaptive programs (`Quantum/Program.lean`): `Prog`, `Prog.law`, `Prog.budget`, `Prog.law_call`,
  `Prog.sum_law`, `Prog.realizes` (one algorithm, chosen before the input, realizes the program's
  law with exactly `budget` queries), `Prog.bad_call_le`; `Realizes.reindex` (a subroutine on the
  restriction of the input to an index subset, at the same query count); `padAlg`, `padAlg_prob`;
  `goodProb_eq_sum`, `successProbOn`.
- Mixtures (`Quantum/Mixture.lean`): `mixAlg`, `mixAlg_prob`, with the constant algorithms
  `constAlg`, give zero-query random choices (`realizes_const_law`).
- The value oracle in the phase model: `QAlg.simStdToZq`, `zqSuccessProbOn_simStdToZq`.
- `qQueryOn_le`, `kdFun`, `kdFun_eq_true_iff`.

### Upper-bound changes of statement

- **The promise `KBounded k` and the certificate.** [Bel12] builds the Section 6 dual for inputs
  with a unique `k`-tuple of equal elements, reached by the reduction at the opening of Section 5.
  Here the dual is built on the promise `KBounded k`, which contains every negative input and
  every input with exactly one equal `k`-subset and is closed under restriction. The certificate
  `M(x)` (`cert`) is the set of all copies of the value of the least index whose value occurs
  exactly `k` times. No index outside `M(x)` carries that value, which is what the paper's
  uniqueness gives in the fault count. `feasible` holds for every negative input, with no promise.
- **Explicit constants, every `k ≥ 2`, every alphabet, every `n`.** Theorem 8 is for constant `k`
  with implicit constants. Here `k ≥ 2` is arbitrary, the constants are explicit, the alphabet is
  any finite type, `n` is arbitrary (small `n` and `n = 0` included), and `theorem_8` holds for any
  finite index type (the algorithm on `Fin n` moved along `ι ≃ Fin n`; `kdFun_comp_equiv`).
- **The dual as Gram vectors.** [Bel12] writes the dual as positive semidefinite matrices `X_j`.
  Here it is an arc system: Gram vectors with a side bit, indexed by the arc, the input's
  assignment on the arc's loaded set, and a component (two components on stage I.`s`, `s ≥ 2`, for
  the rank-2 block). This is a change of presentation, not of the argument.
- **Feasibility for all sizes and weights.** `feasible` holds for all part sizes with
  `totalSize k r + k ≤ n` (the total number `totalSize k r = ∑_{ℓ : Label k} r (level ℓ)` of loaded
  indices of a vertex of `V_1`; individual sizes may be zero) and all positive weights; the
  parameters are chosen only in the cost proof. The condition is needed: without it no `R ∈ V_1`
  is consistent with a positive input, which then takes no arc.
- **Equal tuples.** The bound on equal `s`-tuples is `n k^{s−1}` under `KBounded k`
  (`card_eqTuples_le`, with `k` in place of `k − 1`); the paper's footnote that `O(n)` pairs
  suffice is not used (it is false for `k ≥ 4`, see the corrections).
- **Search versions.** [Bel12] treats the decision problem only. `search_kBounded` and
  `search_uniqueKEqual` are additions, needed to match the search lower bound of [Bel26].

### Upper-bound changes of proof

- **Persistence of disagreement.** `disagree_mono`: if `x` and `y` disagree on a labelled set,
  they disagree on every extension of it (every element loaded into the same part). The paper
  asserts persistence in the feasibility argument and Lemma 9 and proves only the prefix case.
  Proof: shown values stay shown under extension (`mem_shown_iff`), and at the lowest level where
  the assignments differ the raw values differ and one of them is shown (`lowest_disagreement`).
- **The fault lemma.** `agree_succ_iff` characterizes agreement after inserting `a_{ℓ+1}` by
  `D_{ℓ+1} ⊆ I` (`goodIdx`), with `I` the whole index range when there is no level `ℓ + 2`;
  `goodIdx_nonempty` gives `I ≠ ∅` by counting the copies of `x_{a_1}` in the negative input.
- **Exact counting by symmetry.** The paper argues the complexity of Section 6 by analogy with
  Section 5.2. Here every count is exact: for an injective tuple `b`,
  `#{R ∈ V_1 : R ∘ b = p} · (n)_m = ∑_{R ∈ V_1} #{injective b′ : R ∘ b′ = p}`
  (`card_v1_tuple_mul`, a permutation taking `b` to `b′` preserves `V_1`), the inner count is a
  product of falling factorials of the fibre sizes (`tupleCount_cons`), and the stage-II count is
  an identity (`sum_vs_fibre_none_mul`).
- **Matched elements by chains.** A matched element at level `s` ends a chain of equal values
  through levels `1, …, s` (`card_matched_le_card_chains`); over-counting matches is sound because
  a matched arc costs more than an unmatched one ("this only reduces the complexity").
- **Weights and parameters.** The weights are powers of `n` (`w₁ = n^{−e(s)}`, `w₀ = n^{e(s)}`,
  `w_II = n^{−f(s)}`, `powWeights`) and the parts are capped,
  `r_i = min(⌈n^{ρ_i}⌉, ⌊n/B⌋)` (`rPar`), `ρ_i = 1 − 2^{k−1−i}/(2^k − 1)`, `B = 4k(Λ + 1)` (`thresh`),
  `Λ` the number of labels. The exponent identities are proved as finite sums
  (`rho_sub_eExp`, `eExp_add_sum_rho`, `sum_rho_fExp`, `fExp_le_betaExp`), with no recurrence to
  solve. For `n < B` the dual is the library's cost-`2n` dual restricted to the promise.
- **Search** (not in [Bel12]). Keep an index set `I` on which the restriction is positive, split
  it deterministically into `k + 1` parts by rank modulo `k + 1`, test the deletions of the parts in
  order with the promise decision algorithm amplified to error `2^{−(2k+2t+4)}` in round `t`,
  recurse on the first accepted deletion (which keeps at most `(1 − 1/(2(k+1)))|I|` indices), and
  return `I` once `|I| ≤ k`. Errors add up to `1/3` (`bad_call_le`),
  and a potential bounds the worst-case cost.
- **The total function.** The paper reduces to a unique `k`-tuple by random restriction "after
  Ambainis", with a constant `1/2` that is false (see the corrections). Here: `2^{3k+5}` sweeps over
  the scales `2^{−i}`, `0 ≤ i ≤ n`; at each scale a zero-query call samples `T` keeping every index
  independently with probability `2^{−i}`, and if `T` is nonempty and `|T| ≤ 8^{k+1} 2^{−i} n` the
  amplified promise decision algorithm runs on the restriction to `T` (error at most
  `2^{−(4k+2i+6)}` when the restriction is `KBounded k`; off the promise its output is arbitrary).
  A negative input has only negative `KBounded k` restrictions, and on a positive input the error
  guarantee is used only on the good samples, whose restrictions are `KBounded k`. On a positive input, the expectation
  of a product of functions of the kept counts of the classes of equal values factorizes
  (`sum_selP_prod`), so at the scale where `μ = ∑_v C(c_v, k) 2^{−ik} ∈ (2^{−k−1}, 1/2]`
  (`exists_good_scale`) the restriction is a positive `KBounded k` input with probability at least
  `½ 4^{−k} μ` (`goodProb_ge`); the size cap fails with probability at most `8^{−k−1}` by Markov
  (`markov_cap`); and every sweep draws fresh samples (each call's law is conditional on the
  earlier outcomes).

### Source corrections to [Bel12]

| Location in [Bel12] v2 | Issue | Formal treatment |
| --- | --- | --- |
| Section 5, opening paragraph (reduction to a unique `k`-tuple, after Ambainis) | Only sketched. The claim that some scale `T_i` contains a unique `k`-tuple "with probability at least `1/2`" is false. Exact counterexample: for `k = 2` and an input of 20 disjoint pairs (`n = 40`), a uniform `m`-subset contains exactly one complete pair with probability `P_m = 20·C(19, m−2)·2^{m−2}/C(40, m)`, maximized at `P_9 = 192/407 ≈ 0.472 < 1/2` over all sizes `m`. For fixed `k`, inputs made of disjoint `k`-tuples and sample sizes `m ∼ c n^{1−1/k}`, the number of completed tuples is asymptotically Poisson, so the maximum over `c` tends to `1/e`. Harmless: any constant suffices. | A positive `KBounded k` restriction with probability at least `8^{−k}/4` at the good scale, and `8^{−k}/8` together with the size cap (`goodProb_ge`, `exists_scale_goodCap`), with independent sampling. Change of proof. |
| Section 5, footnote "Actually, this is an overkill" | Claims that "at most `O(n)` pairs of equal elements" suffices. False for `k ≥ 4`: the stage-I.`s` cost needs `O(n)` equal `s`-tuples for every `s ≤ k − 1`. Two values of multiplicity `d` among `n = d²` entries give `O(n)` pairs but `Θ(n^{3/2})` ordered equal triples; hiding one value, as the Section 6 footnote suggests, still leaves `Θ(n^{3/2})` triples from the other. | Not used. `KBounded k` gives the tuple bound directly (`card_eqTuples_le`). Change of statement. |
| Section 6, footnote on faults ("adjudge that elements in `x` equal to `x_{a_1}` are represented by `⋆`") | Not developed. Masking breaks the first-disagreement argument when the queried raw letters are equal. Example: `k = 2`, `x = (v, v, v)` with the first two positions marked, `R = {3}`, `y = (u, w, v)`: `x` shows `⋆` and `y` shows `v` at position 3, the query there is excluded since `x_3 = y_3`, and the stage-II states already disagree, so the sum is `0`. | Not used; the choice of `M(x)` on the promise `KBounded k` handles the fault count. |
| Section 6, Feasibility: "for `i′ > i`, … `x` and `y` disagree before loading `t_{i′}`", and the first sentence of the proof of Lemma 9 | Persistence of disagreement when elements are added to lower-level parts (the `a_i` inserted at stage II) is asserted, not proved; the paper proves only the prefix case. | `disagree_mono`, for every extension. Change of proof. |
| Section 6, proof of Lemma 9 | Uses `R_{ℓ+2}` without a convention for `ℓ + 2 > k − 1` (no such level). | `I` is the whole index range there (`goodIdx`). |
| Section 6, Figure 2 caption | "The vertex belongs to `V_2({2,3},{1,2})`", but two `D`-arguments mean `s − 1 = 2`, so by the size definition the vertex is in `V_3`. | Typo; `IsVs` follows the definition. |
| Section 6, Complexity paragraph | The cost of the final construction is argued by analogy with Section 5.2 (`O(k!)` labels at a level, so `\|R_i\| = O(k!) r_i` loaded indices at level `i`; `2^{O(k²)}` arcs per stage-II step): enough for fixed-`k` order estimates, not for explicit constants. | Proved directly with exact counts and explicit constants. Change of proof. |
| Theorem 8 | `k = O(1)`, constants implicit. | Explicit constants for every `k ≥ 2` and every alphabet. |

### Upper-bound constants

- **The promise dual**, `C_k = (4k)^{4k²}`. For `n ≥ B = 4k(Λ + 1)`, with `Λ ≤ k^{k+1} 2^k`
  labels (`card_label_le`), every input of the promise has cost at most `stageConst k · n^β`
  (`cost_le_stageConst_pos`, `cost_le_stageConst_neg`; the stage bounds add up to the coefficient
  `stageConst k`), and `stageConst k ≤ 2^{2k²+5k+2} k^{k²+3k+1} ≤ (4k)^{4k²}` (`stageConst_le`); the
  normalization gives `q·#V_1 ≤ 2^k` (`qNorm_mul_card_v1_le`). For `n < B`, `2n ≤ 2B n^β` and
  `2B ≤ (4k)^{4k²}`.
  `(4k)^{4k²}` is `2^{O(k² log k)}`; the stage-II branch count is already `2^{Θ(k²)}`.
- **The promise algorithm:** `⌊8192(1 + C_k n^β)⌋` queries at error `1/16`, from the library's
  uniform extraction.
- **Search**, `C''_k = 2^40 (k + 1)^4 C_k`. Round `t` makes at most `k + 1` tests, each at most
  `4 s_t ⌊8192(1 + C_k |I|^β)⌋ ≤ 4 s_t · 16384 C_k |I|^β` queries, `s_t = 2k + 2t + 4`, and leaves at
  most `(1 − 1/(2(k+1)))|I|` indices, with `(1 − 1/(2(k+1)))^β ≤ 1 − 1/(4(k+1))` since `β ≥ 1/2`.
  The potential `c g_t |I|^β`, `c = 4(k+1)·16384 C_k`, `g_t = 40(k+1)² + 8(k+1)t`, bounds every
  path: `2^{16}·40 (k+1)^3 C_k n^β ≤ C''_k n^β`. Errors: `(k+1) 2^{−s_t} ≤ 1/(3(t+1)(t+2))`,
  telescoping to `1/3`.
- **The total function**, `C'_k = 2^60 · 128^k · C_k`. `J = 2^{3k+5}` sweeps, cap factor
  `M = 8^{k+1}`. A test at scale `i` has error at most `2^{−(4k+2i+6)}` on a `KBounded k`
  restriction and costs at most `65536 C_k (4k + 2i + 6)(M n 2^{−i})^β`; the
  potential `g_i = 16k + 48 + 8i` with `(1/2)^β ≤ 3/4` bounds a sweep by `65536 C_k g_0 (M n)^β`, and
  the program by `2^{3k+5} · 65536 · (16k + 48) · 8^{k+1} C_k n^β ≤ 2^{7k+30} C_k n^β`. Errors: a
  negative input is accepted with probability at most `J 2^{−(4k+5)} = 2^{−k} ≤ 1/4`; at the good
  scale a positive input gives a good, capped sample with probability at least
  `½ 4^{−k} 2^{−k−1} − 8^{−k−1} = 2^{−3k−3}`, the test then accepts with probability at least `1/2`,
  and all `J` sweeps reach their end with probability at most
  `(1 − 2^{−3k−4})^J ≤ 1/(1 + J 2^{−3k−4}) = 1/3`.
- **Real forms:** `⌈y⌉ ≤ 2y` for `y = C'_k n^β ≥ 1` (`n ≥ 1`).

## Part III: the two-sided bound

[Bel26] Theorem 6.16 and [Bel12] Theorem 8 have the same exponent. `theorem_6_16_tight` (in
`QuantumQueryProblems.KDistinctness`, module `Tight.lean`) makes this a checked statement for the
search problem of [Bel26]. Below `D = k 2^{k+3}`.

| Lean | Statement |
| --- | --- |
| `theorem_6_16_tight` | `k ≥ 2`, `n ≥ (8k)^{3k}`, `q ≥ n²`: the sets of attainable budgets (`valueSearchBudgets`, `phaseSearchBudgets`: the `t` for which some algorithm on a finite workspace finds the unique `k`-subset with success `2/3` on every input with exactly one equal `k`-subset, after `t` value or phase queries) are nonempty; the least value budget lies between `n^β/(2D^{k+1})` and `⌈C''_k n^β⌉`, the least phase budget between `n^β/D^{k+1}` and `2⌈C''_k n^β⌉` |
| `theorem_6_16_tight_real` | the same with the ceilings absorbed: upper bounds `2C''_k n^β` (value) and `4C''_k n^β` (phase) |

The lower bounds are `Lower.theorem_6_16_std` and `Lower.theorem_6_16_zq` applied to the least
attainable budget; the upper witnesses are `Upper.search_uniqueKEqual` and its simulation in the
phase model, `QAlg.simStdToZq`, at two phase queries per value query. The least budget is defined
per oracle for the search relation; the library's `qQueryOn` minimizes over algorithms computing a
function, which is not this notion.

Not formalized: the decision lower bound. [Bel26] says it follows from the search bound by the
standard reduction; the search program of the upper bound runs the decision algorithm on shorter
inputs, so the reverse direction would need a padding argument.

## Checks

- `QuantumQueryProblems/Test/KDistinctnessAxioms.lean`: every declaration of the ten `Lower`
  modules, the twenty-one `Upper` modules and `Tight` uses only `propext`, `Classical.choice` and
  `Quot.sound`, with pins on the results above.
- `QuantumQueryProblems/Test/KDistinctnessEndpoints.lean`: the endpoints of [Bel26] Theorems 6.10
  and 6.16, the nonexistence forms, the existence of strict inputs and concrete workspaces, the
  feasibility of the Section 6 dual, the promise dual and Theorem 8 on the promise, the search
  versions, Theorem 8 for the total function, and the two-sided `theorem_6_16_tight`, restated in
  full with every constant written out.

Both run in the default build (target `QuantumQueryProblemsChecks`) and directly in CI.
