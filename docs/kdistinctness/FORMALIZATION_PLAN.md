# k-distinctness upper bound formalization plan

Prepared 2026-11-19. Revised 2026-11-20 after a Codex review (verdict REVISE: one blocker, six
major and three minor findings, all checked and incorporated). The review is kept locally (not
committed, like the other audits) in `audits/AUDIT-KD-UPPER-PLAN-2026-11-20.md` of the main
worktree. Approved 2026-11-20 with the total function (KU5) in scope.

Status 2026-11-21: KU0 statements written and reviewed (17 `sorry`s, see
[KU0](#ku0-statements-for-review)); KU1 merged in the library (PR #11); KU2 proved
(`Upper.feasible` and the five promise lemmas, see [KU2](#ku2-the-construction-and-its-feasibility));
KU3 proved (the promise dual, Theorem 8 on the promise and `card_level`, see
[KU3](#ku3-complexity-parameters-and-the-promise-dual)); KU4 proved (search and the tight two-sided
Theorem 6.16, see [KU4](#ku4-search-and-the-two-sided-theorem)); KU5 proved (Theorem 8 for the
total function, see [KU5](#ku5-the-total-function-in-scope-separable)); KU6 done (the
correspondence and the README, see [KU6](#ku6-documentation-and-checks)). No `sorry` remains.

Formalize the query upper bound of Aleksandrs Belovs, *Learning-graph-based quantum algorithm for
k-distinctness* [Bel12]: for every fixed `k ≥ 2`, k-distinctness on `n` elements has bounded-error
quantum query complexity `O(n^β)` with

```text
β = β_k = 1 − 2^{k−2}/(2^k − 1) = (3·2^{k−2} − 1)/(2^k − 1) = 3/4 − 1/(4(2^k − 1)).
```

This is the exponent of the lower bound already formalized from Belovs, *Tight Quantum Lower Bound
for k-Distinctness* [Bel26], Theorem 6.16 (`QuantumQueryProblems.KDistinctness.Lower.theorem_6_16_zq`
and `theorem_6_16_std`, with `kd_exponent_eq`). The aim is a checked two-sided statement: for the
search version on inputs with exactly one `k`-subset of equal elements over `Z_q`, `q ≥ n²`, the
query complexity is between `n^β/(2(k·2^{k+3})^{k+1})` and `C_k·n^β`.

The algorithm is not a learning graph in the library's sense. Its final version (Section 6 of
[Bel12]) has no flow. It is a feasible solution of the dual adversary bound built directly: the
loaded values are partially hidden behind a symbol `⋆`, some arcs carry rank-2 blocks whose
weight depends on whether the loaded value has a match, and negative inputs see signed entries
that cancel by inclusion–exclusion over a fault-tolerant family of hiding sets. The plan follows
the paper's own route ("we rely on Theorem 2 only"): build the dual, prove feasibility, bound its
cost, and then use the library's dual-to-algorithm theorem.

## Source and repository baseline

- **Paper.** [Bel12] = arXiv:1205.1534v2 (FOCS 2012, pp. 207–216). This plan was written from the
  arXiv v2 TeX source; the e-print archive has SHA-256
  `00c2c482b1e310b46009f7b6cd26495b938ae425f8b865a77aa7804e30ff788f`. No local PDF exists yet;
  save one next to [Bel26] (`~/TEX/TRIANGLE_LOWER/belovs.pdf`) and record its hash here before
  implementation. Numbering below is that of v2: Definition 1 (adversary bound), Theorem 2
  (`Q = Θ(ADV±)`), Definitions 3–4 and Theorem 5 (learning graphs), Theorem 6 (symmetric flows),
  Theorem 7 (graph collision, `O(√n α^{1/6})`), **Theorem 8 (k-distinctness)**, Lemma 9 (the
  block contributions). Sections: 2 preliminaries, 3 outline, 4 graph collision, 5 first
  (incorrect) attempt, 6 final version.
- **[Bel26]** = arXiv:2604.05133v2, `~/TEX/TRIANGLE_LOWER/belovs.pdf`. Its Theorem 6.16 is stated
  for the search version; it says the decision lower bound follows by the standard reduction
  from search to decision, which is not formalized.
- **Repositories.** `quantum-query-problems` at `main` = `982eae0`, library
  `QuantumQueryComplexity` pinned at `df7f2e8` (the `minimum-cut-upper` branch pins `0214083`;
  the k-distinctness files are identical on both). Lean and Mathlib as in the
  [README](../../README.md). Follow its conventions: one Lake target per problem (`KDistinctness`
  already exists), lower and upper bounds side by side under `Lower/` and `Upper/`, explicit
  constants, a paper correspondence, endpoint restatements and an axiom audit allowing only
  `propext`, `Classical.choice` and `Quot.sound`.

All Lean names below are proposals. Formulas are mathematical contracts, not checked
declarations.

## What exists, and what cannot be reused

**In the library (`df7f2e8`).**

- `LearningGraph/{Defs,Cut,Dual}.lean`: `LGFlow f` with an input-independent half-weight
  `ω : Finset ι × ι → ℝ`, vertices `Finset ι`, a flow per positive input, the cut identity
  `LGFlow.sum_cut` and `LGFlow.hasDual` (cost `√(𝒞₀𝒞₁)`). The dual vectors live on
  `Bool × edges × (ι → Option σ)`; the side bit makes pairs with equal outputs vanish.
- `KD/{Defs,Flow,Count,Cost,Main}.lean` and `Quantum/KDApplications.lean`: `kdFun k`, `kdSink`,
  and Ambainis's exponent through an `LGFlow`, `advPM_kdFun_le : ADV±(kdFun k) ≤ (k+1)·2^{k+1}·n^{k/(k+1)}`
  and `kd_qQuery_upper`. The library's own correspondence says this is not the improved exponent.
- Promise duals: `DualPairOn`, `HasDualOn`, `qQueryOn_third_le_of_hasDualOn_uniform` (uniform
  extraction, constant `8192`).
- Adaptive programs: `Prog` (`ret`, `call` with a realized subroutine; `law`, `budget`, `cutoff`,
  `bad_call_le`), `Realizes.bind`, `Realizes.map`, `Realizes.reindex` (run a subroutine on the
  restriction to an index subset), `Realizes.median`, `amplify_plurality`.

**In this repository.** `exists_alg_of_hasDualOn` and `exists_alg_amplify` in
`MinimumCut/Upper/Enumeration.lean` (dual → algorithm with error `1/16` in `⌊8192(1 + c)⌋`
queries; error `2^{−s}` at `4s` times the queries). They should move to the library (or a shared
module) rather than be imported from `MinimumCut`. The lower bound provides `IsKEqual`,
`IsUniqueKEqual`, `successProbOn` endpoints over `Fin n → ZMod q`.

**Why `LGFlow` does not apply.** Three features of [Bel12] Section 6 fall outside it:

1. the vertices carry structure: each loaded element belongs to a labelled part, and a vertex
   records a partial assignment in which some loaded values are replaced by `⋆`;
2. on stages I.`s` with `s ≥ 2` the block is rank 2 and the arc weight depends on whether the
   loaded value has a match ("Point C" of Section 3);
3. on stages II.`s` the negative entries have signs, and feasibility is the signed
   inclusion–exclusion of Lemma 9, not a flow cut.

So the new generic piece is a dual built from arcs with value-dependent states and small blocks
(KU1). It contains `LGFlow.hasDual` as a special case.

## Required theorem contracts

Write `n = |ι|`, `β = β_k` as above, and

```text
KBounded k x  :⇔  every value occurs at most k times in x.
```

`KBounded k` is the promise for the core construction. It contains every negative input of
`kdFun k` and every input with exactly one `k`-subset of equal elements (`IsUniqueKEqual k x`
implies `KBounded k x`). It is closed under restriction to a subset of indices, which both
reductions need. On `KBounded k` inputs, `kdFun k x = true` iff some value occurs exactly `k`
times.

| Proposed endpoint | Required conclusion |
| --- | --- |
| `Upper.hasDualOn_kBounded` | `k ≥ 2`, any `n`, any finite alphabet `σ`: `kdFun k` has a promise dual on `{x : Fin n → σ // KBounded k x}` of cost at most `C_k·n^β`. ([Bel12] Section 6.) |
| `Upper.theorem_8_kBounded` | One algorithm, chosen before the input, decides `kdFun k` with error at most `1/16` on every `KBounded k` input with `⌊8192(1 + C_k n^β)⌋` value queries; the `qQueryOn` form at error `1/3`. |
| `Upper.search_kBounded`, `Upper.search_uniqueKEqual` | One algorithm outputs a `k`-subset of equal elements with success at least `2/3` on every positive `KBounded k` input, with at most `⌈C″_k n^β⌉` value queries. Specialized to `Fin n → ZMod q` and `IsUniqueKEqual k` with exactly the success notion of `theorem_6_16_std` (`successProbOn A t id (IsKEqual k) x`), for every `q` with `[NeZero q]` (`ZMod 0` is `ℤ`, which is not finite); no `q ≥ n²` is needed. |
| `Upper.theorem_8` | The total function, for any finite index type: one algorithm decides `kdFun k` with error at most `1/3` on **every** input with `⌈C′_k n^β⌉` value queries; `qQuery (kdFun k) (1/3) ≤ 2C′_k n^β` for `n ≥ 1`, absorbing the ceiling (`C′_k n^β ≥ 1`; the integer budget alone does not give the real bound). ([Bel12] Theorem 8 as stated.) |
| `theorem_6_16_tight` (in a top-level `KDistinctness/Tight.lean`) | For `k ≥ 2`, `n ≥ (8k)^{3k}`, `q ≥ n²`, with `D = k·2^{k+3}`. Define, **separately for each oracle**, the set of budgets `t` for which some finite workspace and some algorithm, quantified before the inputs, find the `k`-subset with success `2/3` on every `IsUniqueKEqual k` input. Value oracle: its least element lies between `n^β/(2D^{k+1})` and `⌈C″_k n^β⌉`. Phase oracle (`zqSuccessProbOn`): between `n^β/D^{k+1}` and `2⌈C″_k n^β⌉`, through `A.simStdToZq t` (two phase queries per value query). Prove both sets nonempty from the upper witnesses. The library's `qQueryOn` minimizes a function contract, not this search relation, so it is not the right notion here. |

Constants `C_k, C′_k, C″_k` are explicit functions of `k`, fixed before `n` and the alphabet,
derived from the component bounds; the final theorems discharge every component hypothesis
(sizes, thresholds, positivity of the normalization). The paper allows "rather bad dependence on
`k`"; so can we. Expect `2^{O(k² log k)}`: the number of stage-II branches
`N_k = ∏_{j<k} (2^j − 1)` is already `2^{Θ(k²)}`. See [Constants](#complexity-and-parameters)
for how to avoid a doubly exponential constant.

## The construction to formalize

This section restates [Bel12] Section 6 in the form to formalize, with proposed Lean
representations. Section 5 (the first attempt) is not formalized: the paper shows it is
infeasible, and its complexity analysis is the template for Section 6's.

### The certificate of a positive input

For a positive `KBounded k` input `x`, let `M(x) = {a_1 < ⋯ < a_k}` be the set of **all** copies
of some value occurring exactly `k` times (any fixed choice, ordered by index). No index outside
`M(x)` has the value `x_{a_1}`; this replaces the paper's uniqueness assumption in the fault count
below.

### Labels

A label is `ℓ = (i; d_1, …, d_{i−1}; D)` with `1 ≤ i ≤ k−1` (the level), `d_j ∈ [k−j]`, and
`∅ ≠ D ⊆ [k−i]`. There are `L_i = (k−1)!/(k−i)! · (2^{k−i} − 1)` labels at level `i`. A label at
level `i ≥ 2` **reads from** the labels `(i−1; d_1, …, d_{i−2}; K)` with `d_{i−1} ∈ K`. Let
`μ(D) = min D`.

For `k = 2` there is one label; for `k = 3` there are three labels at level 1 (`D ⊆ [2]`) and two
at level 2 (`d_1 ∈ [2]`, `D = {1}`), matching the paper's example.

*Lean.* Avoid dependent types in the label: use a finite structure with a validity predicate,
for example level `i : Fin k`, prefix `d : Fin k → Fin k` (entries beyond `i−1` fixed to `0` so
that labels are canonical), and `D : Finset (Fin k)`, with the constraints as a `Prop` and
`Label k` the subtype. Prove `card` at each level once.

### Labelled sets, key vertices and the order

A labelled set is a map `S : Fin n → Option (Label k)`: index `t` is loaded into part `S t`, or
not loaded. Parts are disjoint by construction. Write `|S_ℓ|` for the size of part `ℓ`.

- `V_1`: all `S` with `|S_ℓ| = r_{level ℓ}` for every label.
- `V_s(D_1, …, D_{s−1})`, `D_i` nonempty subsets of `[k−i]`: sizes `r_i + 1` at the labels
  `(i; μ(D_1), …, μ(D_{i−1}); D_i)` for `i < s`, and `r_{level ℓ}` elsewhere. `V_s` is their
  union; the size profile determines `(D_1, …, D_{s−1})`.
- `R ∈ V_1` is **consistent** with a positive `x` when no element of `M(x)` is loaded.
  `q = 1/#{R ∈ V_1 consistent with x}`, where the count is `(n−k)_r / ∏_ℓ |R_ℓ|!` (falling
  factorial, `r` the total size of `V_1` vertices), independent of `x`. For a positive input
  (so `k ≤ n`) **the count is positive iff `r + k ≤ n`.** Otherwise a positive input takes no
  arcs and feasibility fails (for example `k = n = 2`, `r_1 = 1`), so every theorem from KU2 on
  carries this hypothesis.
- `R[D_1←a_1, …, D_m←a_m]` adds `a_i` to the part `(i; μ(D_1), …, μ(D_{i−1}); D_i)`.
- The **order** on `R`: by level, then by index. All of level `i` precedes level `i+1`.

### Assignments with `⋆`

The assignment of an input `z` on a labelled set `S` is a map `Fin n → Option (Option σ)`
(not loaded / `⋆` / a value):

- an element at level 1 shows its value `z_t`;
- an element `t` at a label `ℓ` of level `i ≥ 2` shows `z_t` if `z_t` equals the shown value of
  some element in a part that `ℓ` reads from, and `⋆` otherwise.

Define it by recursion on the level. Inputs **agree on `S`** when their assignments on `S` are
equal. An element is **matched** when its value is among the shown values its label reads from
(computed in the assignment of the loaded set before it is added).

### Arcs, blocks and normalization

- **Stage I.`s`** arcs are pairs `(R, j)`, `R ∈ V_1`, `j` in a level-`s` part of `R`. The arc's
  loaded set is the part of `R` preceding `j` in the order.
- **Stage II.`s`** (`1 ≤ s ≤ k`) arcs are pairs `(S, j)`, `S ∈ V_s`, `j` not loaded in `S`.
- For a positive `x` and a consistent `R`, the arcs **taken** are the stage-I arcs `(R, j)` and,
  for each `s` and each `(D_1, …, D_{s−1})`, the stage-II arc
  `(R[D_1←a_1, …, D_{s−1}←a_{s−1}], a_s)`. No arc is taken for two consistent `R`.

The dual vector of an input on an arc is indexed by (arc, the input's assignment on the arc's
loaded set, a component). Its amplitude is `√q` times the table entry:

| Stage | Positive `x` taking the arc | Negative `y` |
| --- | --- | --- |
| I.1 | `1/√w` | `√w` |
| I.`s`, `s ≥ 2` | `(1/√w₁, 0)` if `x_j` matched; `(0, 1/√w₀)` if not | `(√w₁, √w₀)` if `y_j` matched; `(√w₁, 0)` if not |
| II.`s` at `S ∈ V_s(D_1, …, D_{s−1})` | `1/√w` | `ε·√w` with `ε = (−1)^{s+1+Σ_i #D_i}` |

All other amplitudes are `0`. A positive and a negative input with the same assignment on the
loaded set pair to `q` on stage I.1, to `q·[x_j or y_j matched]` on stage I.`s`, and to `±q` on
stage II.`s` (the block tables of Sections 5 and 6, rewritten as Gram vectors). Weights depend
only on the stage.

### Feasibility

Fix a positive `x` and a negative `y`, both `KBounded k`. The dual constraint is

```text
∑_{arcs e loading j with x_j ≠ y_j, x and y agreeing on e's loaded set}  ⟨amp_e(x), amp_e(y)⟩ = 1.
```

Proof outline, which the formalization should follow:

- **(F1)** Only arcs taken by `x` contribute, each for exactly one consistent `R`; it suffices
  that the arcs taken for `(x, R)` contribute `q`, for each consistent `R` ([Bel12] eq. (14)).
- **(F2) Prefix stability.** Adding the next element of `R` in the order does not change the
  assignment of elements already loaded (it is at the top loaded level).
- **(F3) Monotonicity.** If `x` and `y` disagree on `S` and `S'` extends `S` (every element of
  `S` loaded into the same part), they disagree on `S'`. Proof: first, for a fixed input a shown
  value stays shown under extension (induction on the level, or keep its chain of equal-valued
  predecessors down to level 1). At the lowest level where `x` and `y` disagree on `S`, their
  lower assignments agree, so the disagreeing element has different **raw** values and at least
  one of them is shown; that shown value survives every extension. This holds even when
  lower-level insertions uncover old stars. The paper asserts the persistence in Lemma 9 and
  proves the prefix case, but not this general form (see
  [corrections](#source-corrections-to-record-in-the-correspondence)).
- **(F4) Disagreement on `R`.** At the first position in the order where the assignments differ,
  the pairing is `q` (`x_j ≠ y_j`, and at least one is matched); earlier positions contribute `0`
  (equal values, or both `⋆`); later stage-I arcs and every stage-II arc contribute `0` by (F2)
  and (F3).
- **(F5) Agreement on `R`.** Stage-I arcs contribute `0`. Let `s` be least with
  `x_{a_s} ≠ y_{a_s}`; it exists because `y` is negative. Stage-II.`s′` arcs with `s′ < s` are
  excluded (`x_{a_{s′}} = y_{a_{s′}}`); with `s′ > s` the inputs disagree (`a_s` is shown in `x`'s
  assignment, and `y_{a_s}` differs). Stage II.`s` contributes `q` by Lemma 9 at `ℓ = 0`.
- **(F6) Fault lemma.** Suppose `x` and `y` agree on `R[D_1←a_1, …, D_ℓ←a_ℓ]` with `ℓ + 1 < s`.
  Call `b ∈ R` a fault if `y_b = x_{a_1}`. Let `I ⊆ [k−ℓ−1]` be the set of `i` such that no level-`(ℓ+2)`
  part with prefix `(μ(D_1), …, μ(D_ℓ), i)` contains a fault (all of `[k−ℓ−1]` if `ℓ + 2 > k−1`).
  Then `x` and `y` agree on `R[…, D_{ℓ+1}←a_{ℓ+1}]` iff `D_{ℓ+1} ⊆ I`. This uses that `x` has
  no copy of `x_{a_1}` in `R` (choice of `M(x)`). The only newly propagated value is `x_{a_1}`.
  A fault in a directly reading part is exposed at once. If those parts are fault-free, nothing
  changes there and, by induction, nothing changes higher up, so cascades need no separate
  case. Also, `y` has at most `k−1` copies of `x_{a_1}`, of which `a_1, …, a_{s−1}` lie outside
  `R`, so there are at most `k−s < k−ℓ−1` faults and `I ≠ ∅`. The paper writes `R_{ℓ+2}`
  without the boundary convention for `ℓ + 2 > k−1`; state it.
- **(F7) Lemma 9.** By downward induction on `ℓ`, the block on `R[D_1←a_1, …, D_ℓ←a_ℓ]`
  contributes `(−1)^{ℓ+Σ_i #D_i}·q` if `x` and `y` agree there and `0` otherwise, using
  `∑_{∅≠D⊆I} (−1)^{#D} = −1` for `I ≠ ∅` (Mathlib's `Finset.sum_powerset_neg_one_pow_card`).

### Complexity and parameters

The cost of the dual is `max_z ∑_e ‖amp_e(z)‖²`, bounded by the sum over stages of the per-stage
maxima. Let `R̃_i = L_i r_i` be the total size of level `i`, `r = ∑ R̃_i`, and assume
`r + k ≤ n/2`.

Counting with labelled sets is counting maps with prescribed fibre sizes, so every ratio is a
falling-factorial identity followed by a crude bound:

- **(C1)** `#{R ∈ V_1 : R avoids A} = multinomial(n − #A; sizes)`.
- **(C2)** For distinct `b_1, …, b_s` and labels `ℓ_1, …, ℓ_s`, `1 ≤ s ≤ k`:
  `q·#{R ∈ V_1 : R b_i = ℓ_i} = (n−s)_{k−s}/(n−r)_k · ∏_ℓ (|R_ℓ|)_{h_ℓ} ≤ 2^k ∏_i |R_{ℓ_i}| / n^s`,
  with `h_ℓ` the number of prescribed positions labelled `ℓ` and `(a)_b` a falling factorial.
  The same bound holds restricted to `R` consistent with `x`. The range `s ≤ k` matters: as a
  general lemma the bound is false (for `k = 4`, `n = 52`, one element in each of the 22 labels
  and a prescribed position for every label, it would need `1/(48)_{22} ≤ 16/52^{22}`).
- **(C3)** For one `D`-tuple, `q·#V_s(D_1, …, D_{s−1})·(n − r − s + 1) = (n)_k / ((n−r−s)_{k−s} ∏_{i<s}(r_i + 1))`.
  Summed over the `N_s = ∏_{i<s} (2^{k−i} − 1)` tuples this is
  `≤ N_s · 2^{k−s} n^s / ∏_{i<s}(r_i + 1)`, hence `≤ N_s · 2^{k−s} n^s / (r_1 ⋯ r_{s−1})` when every
  `r_i ≥ 1` (keep `r_i + 1` in general: with `r_1 = 0`, `k = s = 2`, `n = 4` the left side is
  `12`). The stage-II weights below also divide by `r_i`, so the cost analysis assumes
  `r_i ≥ 1`, which the capped parameters give for `n ≥ B`; feasibility (KU2) keeps zero sizes.

Both identities come from a counting bijection for maps with prescribed fibre sizes that
includes the unloaded part.
- **(C4)** Under `KBounded k`, the number of injective `s`-tuples with equal values is at most
  `n (k−1)^{s−1}`. This is the paper's "`O(n)` tuples".

Stage costs, with the weights in brackets (the paper's, adapted to `R̃_i`):

| Stage | Weights | Positive and negative cost |
| --- | --- | --- |
| I.1 | `w = 1` | `≤ 2^k R̃_1` |
| I.`s`, `2 ≤ s ≤ k−1` | `w₀ = √(n^{s−1}/(R̃_1⋯R̃_{s−1}))`, `w₁ = 1/w₀` | `≤ c_{k,s} R̃_s √(R̃_1⋯R̃_{s−1}/n^{s−1})` |
| II.`s`, `1 ≤ s ≤ k` | `w = 2^{−(k−s)/2} √(r_1⋯r_{s−1}/n^s)` | `≤ N_s 2^{(k−s)/2} √(n^s/(r_1⋯r_{s−1}))` |

For stage I.`s`, a matched arc costs more than an unmatched one because `w₀ ≥ 1 ≥ w₁`; so
over-counting matches by chains through any labels (C2, C4) is sound. This is the paper's
"this only reduces the complexity".

**Parameters.** `r_i = ⌈n^{ρ_i}⌉` with `ρ_i = 1 − 2^{k−1−i}/(2^k − 1)`, so `ρ_1 = β` and
`ρ_{i+1} = (1 + ρ_i)/2`. Every stage-I term and the stage-II.`k` term is `Θ_k(n^β)`. The exponent
identities are `ρ_s − ½∑_{i<s}(1 − ρ_i) = β` and `½(k − ∑_{i<k} ρ_i) = β`, finite geometric sums
proved by induction, with no need to solve the paper's recurrence. Stages II.`s` with `s < k`
are dominated by II.`k`.

**Small `n` and constants.** The condition `r + k ≤ n/2` needs `n^{1/(2^k−1)} ≳ ∑_i L_i`. Below
that threshold `Upper.hasDualOn_kBounded` still needs a **dual**, not just an algorithm that reads
everything. Restrict the library's cost-`2n` dual `hasDual_two_mul_card` (`HasDual.lean:419`,
already used this way in `KD/Main.lean`) to the promise. With the uncapped `r_i` the threshold
`N` is doubly exponential in `k`, and `2n ≤ 2N^{1−β} n^β` makes `C_k` doubly exponential too.
Instead cap: put `B = 4k r̄` with `r̄ = ∑_i L_i`, and `r_i = min(⌈n^{ρ_i}⌉, ⌊n/B⌋)`. For
`n < B` use the cost-`2n` dual and absorb `2B^{1−β}`. For `n ≥ B` the cap gives
`r + k ≤ n/2`, `r_i ≥ 1` and `r_i ≥ n^{ρ_i}/(2B)` (since `⌊n/B⌋ ≥ n/(2B)`), so rounding included,
stage II.`s` loses at most `(2B)^{(s−1)/2}`. Altogether `C_k = 2^{O(k² log k)}`. At `n = 0` the
dual has cost `0`. Record the final constants in the correspondence.

**Sanity check.** For `k = 2` the construction is Ambainis's element distinctness learning graph
(one label, stages I.1, II.1, II.2, `r_1 = n^{2/3}`); compare constants with the library's
`advPM_edFun_le`.

## Reductions

### Search on the promise (decision → search)

To match the search lower bound, use a search with no randomness beyond the tests: the partition
and the order of the tests are deterministic. Keep an index set `I` with `x|_I` positive, starting
from `I = [n]`. Split `I` deterministically into `k+1` parts `P_0, …, P_k` of nearly equal size. The certificate misses some part, so some `x|_{I∖P_j}` is
positive. Test `j = 0, …, k` with the decision algorithm of `Upper.theorem_8_kBounded` on the
restriction (`Realizes.reindex`, enumerating `I∖P_j` by `Fin m`; restrictions of `KBounded k`
inputs are `KBounded k`), amplified to error `δ_t` in round `t` (rounds numbered from `0`).
Recurse on the first accepted `I∖P_j`. When `#I ≤ k(k+1)`, read `I` and output `k` equal
elements, lifted back through the embedding.

- **Every branch is defined.** `Prog.call` needs a continuation for every outcome, and its budget
  is the maximum over all of them. Return a fixed failure output (the empty finset) when all
  `k+1` tests reject or the final read finds no witness.
- **Worst-case shrinkage.** Deleting a part leaves up to `⌈km/(k+1)⌉`, so the clean factor
  `k/(k+1)` fails with rounding. While `m > k(k+1)`, every branch leaves at most `α m` with
  `α = 1 − 1/(2(k+1))`, which bounds every active branch geometrically.
- **Errors and cost.** With `δ_t = 1/(3(k+1)(t+1)(t+2))`, `(k+1)∑_t δ_t = 1/3`. The cost
  `∑_t (k+1)·O_k(log(t+2))·C_k (α^t n)^β` is `O_k(n^β)`. Compose in `Prog` with `bad_call_le`; the
  call guarantees are conditional on earlier outcomes, so no independence is needed. Convert the
  program's mass on valid finsets to `successProbOn` (`goodProb_eq_sum`).

### The total function (random restriction)

[Bel12] Section 5 only sketches this step and cites Ambainis. Its stated constant `1/2` appears to
be wrong (see [corrections](#source-corrections-to-record-in-the-correspondence)), but any
constant suffices. Proposed version, with explicit constants:

- Sample `T ⊆ [n]` by keeping each index independently with probability `p_i = 2^{−i}`,
  `1 ≤ i ≤ ⌈log₂ n⌉`. Run the promise decision algorithm on `x|_T`. Accept if any run accepts.
  Repeat the whole sweep with fresh samples `J = ⌈64·8^k ln 3⌉` times. Handle `n < k` by
  rejecting outright.
- **Error schedule.** A call at scale `i` gets error `δ_i = 2^{−i}/(3J)`, through the
  amplification helper with `s_i = i + ⌈log₂(3J)⌉`. Its cost is
  `O_k((i + log J)(n 2^{−i})^β)` including the extraction's additive constant (every scheduled
  `n p_i > 1/2` for `n ≥ 2`), and the sum over scales and sweeps is `O_k(n^β)`.
- **Negative `x`**: every restriction is negative and `KBounded k`, so the false-positive
  probabilities sum to at most `1/3`.
- **Realizing the program.** The sampled `T` is a program outcome, so it needs a realized law:
  a zero-query mixture of constant-output algorithms (`Quantum/Mixture.lean`). A restriction
  call uses the extracted algorithm's law on **all** words, off-promise ones included, composed
  with an embedding `Fin |T| → Fin n` (`Realizes.reindex` needs a full-word law). The promise
  error bound is invoked only where the restriction is promised. On a positive `x`, accepting an
  off-promise restriction is still correct.
- **Positive `x`**: let `μ(p) = ∑_v C(c_v, k) p^k` (`c_v` = multiplicity of `v`), the expected
  number of equal `k`-subsets kept. `μ(1) ≥ 1`, `μ(p/2) = 2^{−k}μ(p)` exactly, and
  `μ(1/n) ≤ 1/k!`, so some scale has `μ ∈ (2^{−k−1}, 1/2]`. At that scale, let
  `a_v = P(Bin(c_v,p) = k)` and `b_v = P(Bin(c_v,p) ≥ k+1)`. The event "`x|_T` is a positive
  `KBounded k` input" has probability `∏(1 − b_v) − ∏(1 − a_v − b_v) ≥ (1 − ∑b_v)(1 − e^{−∑a_v})`
  (independence across values). Moreover `∑ b_v ≤ μ ≤ 1/2`, and
  `a_v = C(c_v,k)p^k(1−p)^{c_v−k} ≥ 4^{−k} C(c_v,k)p^k`, because `C(c_v,k)p^k ≤ 1` forces
  `(c_v − k)p ≤ k` and `(1−p)^{1/p} ≥ 1/4` for `p ≤ 1/2`. Hence the probability is at least
  `8^{−k}/8`; call it `H ≥ 8^{−k}/16`.
- **Budget.** Calls are made only when `|T| ≤ p_i n + √(32·8^k·p_i n)` (an over-cap draw is
  skipped). By Chebyshev this cap fails with probability at most `8^{−k}/32 ≤ H/2`, so each
  scale has a fixed budget. A union bound handles the possible correlation between the cap and
  the good event: each sweep accepts with probability at least `H/4`, and `J` fresh sweeps fail
  with probability at most `e^{−JH/4} ≤ 1/3`.

This milestone needs a product-measure lemma for independent sampling (events factor over the
classes of equal values). It is separable from the rest. The tight two-sided statement needs only
the promise and search results; KU5 is in scope (decision 1), and it is what makes the
deliverable [Bel12] Theorem 8.

## Milestones

Each milestone follows the established workflow: statements first, reviewed and frozen, then
lean-loop rounds with an independent audit, strict build, axiom driver and endpoint driver.

### KU0 Statements for review

Freeze the definitions (`KBounded`, `Label`, labelled sets, `V_1`, `V_s`, assignments, arcs,
amplitudes, weights, parameters) and the endpoint statements of
[Required theorem contracts](#required-theorem-contracts), with `sorry` proofs and the decisions
below settled. Restate the endpoints in `Test/KDistinctnessEndpoints.lean`.

**Written 2026-11-20** (reviewed the same day, see below), in `KDistinctness/Upper/` and `KDistinctness/Tight.lean`:

- `Promise.lean`: `KBounded` (stated through indices, so decidable over any alphabet),
  `KEqualSet` (`= IsKEqual` over `Z_q`), restriction, negatives and `IsUniqueKEqual` inputs are
  `KBounded`, positivity on the promise. 5 `sorry`s.
- `Labels.lean`: `RawLabel` (0-based, canonical zeros), `Label k` as a subtype, `ReadsFrom`, `muF`,
  `card_level` (1 `sorry`). Checked by evaluation: level counts `1`; `3, 2`; `7, 9, 6` for
  `k = 2, 3, 4`, and the reads-from pair counts `4` (`k = 3`) and `36, 12` (`k = 4`).
- `Assignment.lean`, `Construction.lean`: labelled sets, the order and `before`, `shownUpTo`,
  `Matched`, `assign`; `IsV1`, `IsDTuple`, `keyLabel`, `IsVs`, `cert`, `certElem`, `Consistent`,
  `insertCert`, `qNorm` (`1/#{R ∈ V_1 avoiding {0, …, k−1}}`, input-independent by relabelling),
  `Weights`, `Arc`, `state`, `amp`. Definitions only.
- `Feasibility.lean`: `feasible` (KU2's acceptance), for all sizes with `r + k ≤ n` and all
  positive weights.
- `Main.lean`, `Search.lean`, `Restriction.lean`, `Tight.lean`: the endpoints of the contracts
  table (`hasDualOn_kBounded`, `theorem_8_kBounded`, `qQueryOn_kBounded_le`, `search_kBounded`,
  `search_uniqueKEqual`, `theorem_8` for any finite index type, `theorem_8_boundedErrorQQuery`,
  `theorem_8_real`, `theorem_6_16_tight`, `theorem_6_16_tight_real`), restated with the constants
  written out in `Test/KDistinctnessEndpoints.lean`. 10 `sorry`s.

Constants, explicit and generous (estimated need in brackets): `C_k = (4k)^{4k²}`
[`O((2k)^{k²+3k})`]; search `C''_k = 2^40 (k+1)^4 C_k` [`2^21 (k+1)^3 C_k`]; total
`C'_k = 2^60 · 128^k · C_k` [`2^30 k 64^k C_k`]. The parameters `r_i` and the weights are not
frozen: no endpoint mentions them, so KU3 fixes them. A numerical mirror of the frozen definitions
(Python, outside the repository) evaluated the feasibility sum on 1,250 random positive/negative
pairs for `k = 2, 3, 4` (12 size profiles with `r + k ≤ n`, random positive weights): all equal
`1`. The same check fails for a wrong stage-II sign or with stage II removed.

**Codex statement review 2026-11-20** (verdict REVISE; kept locally as
`audits/AUDIT-KD-KU0-STATEMENTS-2026-11-20.md` of the main worktree). All findings checked and
applied: `kdFun_eq_true_iff_of_kBounded` was false at `k = 0` on the empty word (now `1 ≤ k`); the
endpoint driver now restates all ten endpoints; (C3) keeps `∏(r_i + 1)` (the simplified form
needs `r_i ≥ 1`); `certElem 0 = none`; docstrings state the validity scope of `keyLabel`, `IsVs`,
`insertCert` and `qNorm`, and both uses of uniqueness in [Bel12]; the plan's real Theorem 8 bound
is `2C′_k n^β`, as in Lean. The review independently confirmed the construction against Section
6, the feasibility argument (including zero sizes and faults; exact integer enumerations at
`k = 2, n = 4`, all 4,320 pairs per admissible size, and targeted `k = 4, 5` cases), the match with
the lower-bound endpoints, and that all three constants fit with margin.

### KU1 Arc-system duals (library)

A structure for a dual built from a finite arc type, over a finite promise `X` with
`read : X → ι → σ` and `f : X → Bool`: `load : A → ι`, a state `state : A → X → K` for a finite
`K`, and amplitudes `amp : A → X → C → ℝ` for a finite component type `C`. The constructor takes
the **feasibility hypothesis** as an argument: for `f x = true`, `f y = false`, the sum over arcs
with `read x (load e) ≠ read y (load e)` (the actual queried letters) and equal states of
`∑_c amp e x c · amp e y c` equals `1`. Without it, zero amplitudes would give a "dual" for any
problem. Use side `!(f x)` for `u` and `f y` for `v`, so that equal-output products vanish and
symmetry gives the reversed constraint. Put the cost hypothesis pointwise on `X` as
`∑_e ∑_c amp(e, z, c)² ≤ b`, written as a sum of squares. The default Lean norm on `C → ℝ` is the
sup norm, which would undercount the two-component matched-negative vector. Add a lemma splitting
the cost over a partition of the arcs into stages.

Re-derive `LGFlow.hasDual` as a check: edges `(S, j)`, load `j`, state `setMask x S`, one
component, amplitude `L.scal λ x e`; the cross-sum is `L.sum_cut`, `λ = (C₀/C₁)^{1/4}` gives
the balanced cost, and `HasDual.of_hasDualOn_id` returns to the total function. Move
`exists_alg_of_hasDualOn` and `exists_alg_amplify` into the library here. Then bump the problems
repository's library revision and manifest before KU2 imports any of it.

Acceptance: `ArcSystem.hasDualOn` and the stage-sum lemma, with `LGFlow` as a corollary.

**Done 2026-11-20** (library loop KD-ARC, approved in round 1; minor findings fixed afterwards):
`LearningGraph/ArcSystem.lean` and `Quantum/DualAlgorithm.lean`, merged as library PR #11
(`05b63bf`). This repository pins `05b63bf` since `32fc269`.

### KU2 The construction and its feasibility

Labels, labelled sets, the order, assignments with `⋆`, the certificate `M(x)`, arcs and
amplitudes; (F1)–(F7) culminating in the dual constraint for every positive/negative pair of
`KBounded k` inputs, for every choice of part sizes with `r + k ≤ n`. Individual sizes may be
zero, and the weights are supplied and positive. Feasibility does not otherwise depend on the
sizes or weights, so it can be proved before any counting.

Acceptance: `Upper.feasible` for all `k ≥ 2`, all sizes with `r + k ≤ n`, all positive weights. This is the main
correctness risk: the paper's argument is short, but the label combinatorics and the recursive
assignment are where formalization effort concentrates. Test on `k = 2` and `k = 3` instances.

**Proved 2026-11-20** (loop KD-U2): `Upper.feasible`, for all `k ≥ 2`, all sizes with `r + k ≤ n`,
all positive weights, every positive `KBounded k` input and every negative input (no promise on
the negative input). The proof follows (F1)–(F7):
- `Upper/Shown.lean`: `shown` as the fixed point "level `1`, or matched by a shown element of a part
  read from" (`mem_shown_iff`); (F2) prefix stability (`mem_shown_before_iff`, `assign_before`);
  the first disagreement has different raw values, one of them shown (`lowest_disagreement`); (F3)
  monotonicity of disagreement under every extension (`disagree_mono`); loading one element that
  shows, with no copy of its value in a part reading from its label (`shown_update`).
- `Upper/Certificate.lean`: the certificate sequence `a_1, …, a_k` of `M(x)` (`exists_certSeq`),
  key labels and the labels reading from them, `R[D_1←a_1, …]` (`insertCert_apply_a`,
  `insertCert_apply_of_ne`), membership in `V_s` (`isVs_insertCert`), and that the inserted
  certificate elements show for an input constant on them (`a_mem_shown`).
- `Upper/Lemma9.lean`: (F6) the fault lemma (`agree_succ_iff`; the set `I` is `goodIdx`, and
  `exists_fault_iff` translates "a fault in a part reading from the new key label" into
  `D_{l+1} ⊄ I`), `I ≠ ∅` by counting copies of `x_{a_1}` in `y` (`goodIdx_nonempty`), and (F7)
  Lemma 9 by downward induction (`block_sum`, `stageII_block`).
- `Upper/PerVertex.lean`: (F4) and (F5), the arcs in the group of one consistent `R` contribute `q`
  (`stageI_add_stageII`).
- `Upper/Normalization.lean`: the number of consistent `R` is `1/q` (relabelling by a permutation
  taking `M(x)` to `{0, …, k − 1}`; positive for `r + k ≤ n`).
- `Upper/Feasibility.lean`: (F1) the arcs grouped by base vertex (`Owns`): no arc is in the groups
  of two consistent `R`, and an arc in none has zero amplitude for `x`; the products of amplitudes
  (`stI_prod`, `stII_prod`), assembly.
The five promise lemmas of `Promise.lean` are proved in the same loop.

### KU3 Complexity, parameters and the promise dual

(C1)–(C4), the stage costs, the parameter choice, the exponent identities, the small-`n` regime,
and `Upper.hasDualOn_kBounded` with its explicit constant; then `Upper.theorem_8_kBounded`
through `exists_alg_of_hasDualOn`.

Acceptance: both endpoints with explicit constants and thresholds, no hypotheses left.

**Proved 2026-11-20** (loop KD-U3): `Upper.hasDualOn_kBounded`, `Upper.theorem_8_kBounded` and
`Upper.qQueryOn_kBounded_le` with `C_k = (4k)^{4k²}`, for every `k ≥ 2`, every `n` and every finite
alphabet, and `Label.card_level`. The route, and where it departs from the outline above:
- `Upper/Counting.lean`: the counts are exact, by symmetry instead of multinomials. For an
  injective tuple `b`, `#{R ∈ V_1 : R ∘ b = p} · (n)_m = ∑_{R ∈ V_1} #{injective b' : R ∘ b' = p}`
  (`card_v1_tuple_mul`: a permutation taking `b` to `b'` preserves `V_1`). The inner count is a
  product of falling factorials of the fibre sizes, one per value with its multiplicity in `p`
  (`tupleCount_cons`, peeling off one entry at a time); for pairwise distinct values it is the
  product of the fibre sizes (`tupleCount_of_injective`), and for unloaded entries only a falling
  factorial (`tupleCount_none`). Consequences: `#avoid · (n)_k = #V_1 (n − r)_k`
  (`card_avoid_mul`), prescribed distinct labels (`card_v1_labels_mul`, replacing (C2)), and the
  stage-II count `#{(S, j)} · ∏_{i<s} (r_i + 1) = #V_1 (n − r)_s` (`sum_vs_fibre_none_mul`, (C3);
  unloading one element of each key part is a bijection onto the vertices of `V_1` unloaded on an
  injective tuple, `exists_reload`). With `card_avoid_mul` this gives the plan's identity
  `q #V_s(D) (n − r − s + 1) = (n)_k / ((n − r − s)_{k−s} ∏_{i<s} (r_i + 1))`.
- `Upper/Chains.lean`: a matched element at level `s` ends a chain of equal values through levels
  `1, …, s`; equal-value `s`-tuples number at most `n k^{s−1}` under `KBounded k`
  (`card_eqTuples_le`, (C4) for all tuples, with `k` in place of `k − 1`).
- `Upper/Cost.lean`: weights are powers of `n` (`w₁ = n^{−e(s)}`, `w₀ = n^{e(s)}`,
  `w_II = n^{−f(s)}`) rather than the `R̃_i`-based weights of the table; the per-arc costs, and the
  per-input cost of a positive and of a negative input stage by stage.
- `Upper/Parameters.lean`: `ρ_i`, `e(s) = ½∑_{i<s}(1 − ρ_i)`, `f(s) = ½ + e(s)`, the identities
  `ρ_s − e(s) = β`, `e(t) + 1 − t + ∑_{i≤t} ρ_i = β`, `s − ∑_{i<s} ρ_i = 2f(s)`, `f(s) ≤ β`;
  `B = 4k(Λ + 1)` with `Λ` the number of labels (bounded crudely by `k^{k+1} 2^k`, so `card_level`
  is not needed for the cost), `r_i = min(⌈n^{ρ_i}⌉, ⌊n/B⌋)`; the stage bounds add up to at most
  `(4k)^{4k²}`. Stage II uses `r_i + 1 ≥ n^{ρ_i}/B`, so no `r_i ≥ 1` is needed.
- `Upper/CostBound.lean`: `q #V_1 ≤ 2^k`, every stage bounded by a constant times `n^β`, and the
  cost of every input at most `stageConst k · n^β` for `n ≥ B`.
- `Upper/Main.lean`: for `n < B` the restricted cost-`2n` dual and `2n ≤ 2B n^β`; for `n ≥ B` the
  arc system, `feasible` and `ArcSystem.hasDualOn`; then `exists_alg_of_hasDualOn`.

### KU4 Search and the two-sided theorem

The decision → search program, `Upper.search_kBounded`, its `ZMod q`/`IsUniqueKEqual`
specialization, and `theorem_6_16_tight`, together with the nonemptiness of the attainable budgets.

**Proved 2026-11-20** (loop KD-U4): `Upper.search_kBounded`, `Upper.search_uniqueKEqual`,
`theorem_6_16_tight` and `theorem_6_16_tight_real`. The route, and where it departs from
[Search on the promise](#search-on-the-promise-decision--search):
- `Upper/SearchProg.lean`: restrictions along the increasing enumeration of an index set; the
  parts by rank modulo `k + 1` (disjoint, each with at least `⌊|I|/(k+1)⌋` elements) and the
  pigeonhole (`exists_posOn_restSet`); the tests are `theorem_8_kBounded` amplified by
  `exists_alg_amplify` to error `2^{−s_t}` with `s_t = 2k + 2t + 4` (instead of
  `δ_t = 1/(3(k+1)(t+1)(t+2))`; `(k+1) 2^{−s_t} ≤ 1/(3(t+1)(t+2)) = (k+1) δ_t`), moved to the full
  input by
  `Realizes.reindex`. The program repeatedly deletes one part until `|I| ≤ k` and returns `I` (each
  deletion keeps at most `(1 − 1/(2(k+1)))|I|` indices; a positive restriction
  to at most `k` indices is itself a set of `k` equal elements), so the final read of `≤ k(k+1)`
  elements is not needed. Errors: `1/(3(t+1))` from round `t` on (`searchProg_bad`, by
  `bad_call_le`). Cost: the potential `c g_t |I|^β`, `c = 4(k+1)·16384 C_k`,
  `g_t = 40(k+1)² + 8(k+1)t`, with `α^β ≤ 1 − 1/(4(k+1))` (`β ≥ 1/2`) and
  `s_t + (1 − 1/(4(k+1))) g_{t+1} = g_t` (`searchProg_budget`); in total
  `2^{16}·40 (k+1)^3 C_k n^β ≤ C''_k n^β`.
- `Upper/Search.lean`: the program compiled by `Prog.realizes` and padded to exactly
  `searchBudget k n`; the `Z_q` specialization by `IsUniqueKEqual.kBounded`/`kdFun_eq_true`.
- `Tight.lean`: the witnesses `searchBudget k n` (value) and `2 · searchBudget k n` (phase, by
  `QAlg.simStdToZq` and `zqSuccessProbOn_simStdToZq`), the lower bounds from
  `Lower.theorem_6_16_std`/`_zq` applied to the least attainable budget (`Nat.sInf_mem`), and
  `⌈C''_k n^β⌉ ≤ 2C''_k n^β` for the real form.

### KU5 The total function (in scope, separable)

The random-restriction program and `Upper.theorem_8`, with the binomial and product-measure
lemmas above.

**Proved 2026-11-21** (loop KD-U5): `Upper.theorem_8`, `Upper.theorem_8_boundedErrorQQuery` and
`Upper.theorem_8_real`, with the frozen constant `C'_k = 2^60 · 128^k C_k`. The route follows the
section above, with these implemented choices:

- `Upper/Sampling.lean`. Binomial expectations `bexp p c G = E[G(Bin(c, p))]`, defined by
  conditioning on the last trial. The product formula `sum_selP_prod`: for independent sampling
  `selP n p T = p^{|T|}(1 − p)^{n−|T|}` and per-value functions of the kept counts, the expectation
  of the product is the product of the binomial expectations (the classes of equal values are
  independent; proved by induction on the index set). The good event (every value kept at most `k`
  times, some value `k` times) has probability at least `½ 4^{−k} μ(p)` at `p = 2^{−i}`, `i ≥ 1`,
  `μ(p) ≤ 1/2` (`goodProb_ge`), through the disjoint events "value `v` kept exactly `k` times, every
  other value fewer than `k` times", the union bound `P(Bin(c, p) ≥ k) ≤ C(c, k) p^k`, and
  `(1 − 2^{−i})^{c−k} ≥ 4^{−k}` (`quarter_pow_le`, from `C(c, k) p^k ≤ 1` and Bernoulli's
  inequality, with integer exponents only). The good scale `1 ≤ i ≤ n` with
  `μ ∈ (2^{−k−1}, 1/2]` exists on every positive input (`exists_good_scale`). **The size cap uses
  Markov, not Chebyshev**: `|T| 2^i ≤ 8^{k+1} n` fails with probability at most `8^{−k−1}`
  (`markov_cap`), so the good event and the cap hold together with probability at least
  `2^{−3k−2} − 2^{−3k−3} = 2^{−3k−3}` (`exists_scale_goodCap`). This is the constant of the
  restriction step: `P(good) ≥ 8^{−k}/4`, and `8^{−k}/8` with the cap.
- `Upper/TotalProg.lean`. The sampling call is a zero-query mixture of constant algorithms
  (`realizes_const_law`, library `mixAlg`). The scales are `p_i = 2^{−i}` for `0 ≤ i ≤ n` (no
  `⌈log₂ n⌉` bound is needed: a sample is tested only when it is nonempty and capped, so scales with
  `8^{k+1} n 2^{−i} < 1` cost nothing). A test at scale `i` is the KU4 test law at round
  `i + k + 1`, error `2^{−(4k+2i+6)}`. `J = 2^{3k+5}` sweeps; no special case for `n < k`.
  Negative inputs: false positives at most `J 2^{−(4k+5)} = 2^{−k}` (`totalProg_true_le`).
  Positive inputs: rejection at most `(1 − 2^{−3k−4})^J ≤ 1/(1 + J 2^{−3k−4}) = 1/3`
  (`totalProg_false_le`, `one_sub_pow_mul_le`), the sweeps being fresh because every call's law is
  conditional on the earlier outcomes. Cost: potential `g_i = 16k + 48 + 8i` with
  `s_i + (3/4) g_{i+1} = g_i` and `(1/2)^β ≤ 3/4`, total at most
  `2^{3k+5} · 65536 · (16k + 48) · 8^{k+1} C_k n^β ≤ 2^{7k+30} C_k n^β` (`totalProg_budget_le`).
- `Upper/Restriction.lean`. `theorem_8_fin` compiles and pads the program on `Fin n`; `theorem_8`
  moves it to any finite index type along `ι ≃ Fin n` (`Realizes.reindex`, `kdFun_comp_equiv`);
  the query-complexity forms follow (`qQueryOn_le`; `⌈y⌉ ≤ 2y` for `y = C'_k n^β ≥ 1`).

### KU6 Documentation and checks

Extend `docs/kdistinctness/PAPER_CORRESPONDENCE.md` with an upper-bound section (classes as for
the lower bound), the README row, the axiom driver (new modules and pins) and the endpoint driver.

**Done 2026-11-21** (loop KD-U6). `PAPER_CORRESPONDENCE.md` now has three parts: the lower bound
after [Bel26] (its checks updated, and two stale statements corrected: the strict inputs are now
described for every block-size profile, and the hypotheses of the uniform and orbit forms of
Theorem 6.16 are given separately), the upper bound after [Bel12] (endpoints with
constants, the correspondence table with classes, the library results used, changes of statement
and of proof, the source corrections of the table below, constants), and the two-sided
`theorem_6_16_tight`. The README row gives the tight bound, Theorem 8 and the promise results. The
axiom driver (all ten `Lower` and twenty-one `Upper` modules and `Tight`, with pins) and the
endpoint driver were extended milestone by milestone in KU2–KU5.

| Milestone | Deliverable | Depends on |
| --- | --- | --- |
| KU0 | Frozen definitions and endpoint statements | this plan, review |
| KU1 | Arc-system duals in the library; dual → algorithm helpers moved | library `HasDualOn` |
| KU2 | Feasibility of the Section 6 dual | KU0, KU1 |
| KU3 | Cost bound, promise dual and promise decision algorithm | KU2 |
| KU4 | Search algorithm and the tight two-sided theorem | KU3, `Prog`, `Realizes.reindex` |
| KU5 | Total-function algorithm (Theorem 8 as stated) | KU3, sampling lemmas |
| KU6 | Correspondence, README, drivers | KU3–KU5 |

Rough size: comparable to the lower bound formalization (about 6,400 lines), most of it in KU2
and KU3. This is an estimate, not a measurement.

## Source corrections to record in the correspondence

| Location in [Bel12] v2 | Issue | Formal treatment |
| --- | --- | --- |
| Section 5, opening paragraph (reduction to a unique `k`-tuple, after Ambainis) | Only sketched. The claim that some scale `T_i` contains a unique `k`-tuple "with probability at least `1/2`" is **false**. Exact counterexample: for `k = 2` and an input of 20 disjoint pairs (`n = 40`), a uniform `m`-subset contains exactly one complete pair with probability `P_m = 20·C(19, m−2)·2^{m−2}/C(40, m)`, maximized at `P_9 = 192/407 ≈ 0.472 < 1/2` over **all** sizes `m`. For fixed `k`, inputs made of disjoint `k`-tuples and sample sizes `m ∼ c n^{1−1/k}`, the count is asymptotically Poisson and the maximum over `c` tends to `1/e`; a simulation gives about `0.38`–`0.41`. Harmless: any constant suffices. | KU5 proves the constant `8^{−k}/4` (with the size cap, `8^{−k}/8`) for a positive `KBounded k` restriction, with independent sampling and an exact product formula across the classes of equal values (`Upper.goodProb_ge`, `Upper.exists_scale_goodCap`). Change of proof. |
| Section 5, footnote "Actually, this is an overkill" | Claims that "at most `O(n)` pairs of equal elements" suffices. **False for `k ≥ 4`:** the stage-I.`s` cost needs `O(n)` equal `s`-tuples for every `s ≤ k−1`. Counterexample: two values of multiplicity `d` among `n = d²` entries give `O(n)` pairs but `Θ(n^{3/2})` ordered equal triples. Hiding one value, as the Section 6 footnote suggests, still leaves `Θ(n^{3/2})` triples from the other. | Not used. `KBounded k` gives (C4) directly. Change of statement. |
| Section 6, footnote on faults ("adjudge that elements in `x` equal to `x_{a_1}` are represented by `⋆`") | Not developed. Input-dependent vectors are allowed in a dual, but this masking breaks the first-disagreement argument when the queried raw letters are equal. Example: `k = 2`, `x = (v, v, v)` with the first two positions marked, `R = {3}`, `y = (u, w, v)`. Then `x` shows `⋆` and `y` shows `v` at position 3, the query there is excluded since `x_3 = y_3`, and the stage-II states already disagree, so the sum is `0`. A different masking rule would need a new feasibility proof and a new cost proof. | Not used; `KBounded k` handles the fault count (choice of `M(x)`). |
| Section 6, Feasibility: "for `i′ > i`, … `x` and `y` disagree before loading `t_{i′}`", and the first sentence of the proof of Lemma 9 | Persistence of disagreement when elements are added to lower-level parts (the `a_i` inserted at stage II) is asserted, not proved. The paper proves only the prefix case. | Lemma (F3) with a supplied proof (shown values persist; lowest disagreeing level). |
| Section 6, proof of Lemma 9 | Uses `R_{ℓ+2}` without a convention for `ℓ + 2 > k−1` (no successor level). | `I` is the whole index range there. |
| Section 6, Figure 2 caption | "The vertex belongs to `V_2({2,3},{1,2})`", but two `D`-arguments mean `s − 1 = 2`, so by the size definition the vertex is in `V_3`. | Typo; use the definition in the `k = 4` example. |
| Section 6, Complexity paragraph | The cost of the final construction is argued by analogy with Section 5.2 (level sizes `O(k!) r_i`, `2^{O(k²)}` arcs per stage-II step). Enough for fixed-`k` order estimates, not for explicit constants. | Proved directly with explicit constants (C1)–(C4). Change of proof. |
| Theorem 8 | `k = O(1)`, constants implicit. | Explicit `C_k`; stated for every `k ≥ 2` and every alphabet. |

The dual is written as Gram vectors with a side bit, as in the library, rather than as the PSD
matrices `X_j`. This is a change of presentation, not of the argument.

## Decisions for review

1. **Scope. Settled 2026-11-20: KU5 (the total function, Theorem 8 as stated) is in scope.**
   Order: KU0–KU4 first, then KU5. Its endpoint `Upper.theorem_8` is frozen in KU0 with the
   others.
2. **Index type.** Recommendation: `Fin n` internally (the order on `R` comes for free), any
   finite alphabet `σ`, plus a general-`ι` corollary through `Realizes.reindex` along an
   equivalence if cheap. The lower bound is over `Fin n → ZMod q`.
3. **Constants.** Accept large explicit `k`-dependent constants. Cap the `r_i` so that `C_k` is
   `2^{O(k² log k)}` rather than doubly exponential (it cannot be `2^{O(k)}` with this
   construction, which has `2^{Θ(k²)}` stage-II branches).
4. **Where the generic code lives.** The arc-system dual in the library (with `LGFlow` as a
   corollary), and `exists_alg_of_hasDualOn` / `exists_alg_amplify` moved there from
   `MinimumCut`.
5. **Decision lower bound.** [Bel26] gets it from the search bound "by the standard reduction".
   The decision → search program of KU4 runs the decision algorithm on shorter inputs; a lower
   bound needs a length-`n` decision algorithm, so it would need a padding argument. Out of scope
   unless requested.

## Suggested modules

```text
QuantumQueryComplexity/LearningGraph/ArcSystem.lean     -- KU1 (library)
QuantumQueryComplexity/Quantum/DualAlgorithm.lean        -- moved helpers (library)
QuantumQueryProblems/KDistinctness/Upper/
  Promise.lean        -- KBounded, restriction, the certificate M(x)
  Labels.lean         -- Label k, levels, reads-from, counts L_i
  Assignment.lean     -- labelled sets, order, assignments with ⋆, (F2), (F3)
  Construction.lean   -- V_1, V_s, R[D←a], arcs, taken arcs, amplitudes
  Feasibility.lean    -- (F1), (F4)–(F7), Upper.feasible
  Counting.lean       -- (C1)–(C4)
  Cost.lean           -- stage costs, parameters, exponent identities, small n
  Main.lean           -- hasDualOn_kBounded, theorem_8_kBounded
  Search.lean         -- decision → search, search_kBounded
  Sampling.lean       -- KU5: binomial expectations, independent sampling, the good scale
  TotalProg.lean      -- KU5: the random-restriction program, errors, cost
  Restriction.lean    -- KU5: theorem_8 (any finite index type)
QuantumQueryProblems/KDistinctness/Tight.lean            -- theorem_6_16_tight
```

## Verification and completion criteria

For each milestone, build its modules and audit every declaration, private helpers included. At
completion run `lake build` and

```sh
lake env lean --trust=0 QuantumQueryProblems/Test/KDistinctnessAxioms.lean
lake env lean --trust=0 QuantumQueryProblems/Test/KDistinctnessEndpoints.lean
```

Endpoint restatements must quantify constants before algorithms and algorithms before inputs,
fix the oracle model, and state the full success contract. Add small examples: the labels for
`k = 2, 3, 4` and their counts; an assignment with `⋆` and a cascade; a fault making two inputs
disagree after adding `a_1`; the inclusion–exclusion identity; `KBounded` under restriction; the
exponent identities for `k = 2, 3`.

The formalization is complete when the promise, search and total-function
endpoints are proved without hypotheses on algorithms or duals, the two-sided theorem is checked
against the existing lower bound, the constants are derived, and the correspondence records every
change of statement or proof.
