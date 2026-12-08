# Lean plan for quantum cut sparsification by random edge sampling

> **Historical working plan.** Written before and during the formalization and kept as a
> record; it is not maintained, so statuses, dates and file names in it may be out of date. For
> what is formalized, see [`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md).

Formalize the forest-packing proof of [CS]. The deliverables are a finite-workspace quantum algorithm for general accuracy and its specialization at $\epsilon=1/100$ for milestone U3. In the version of *Quantum complexity of minimum cut* used with [CS], bounded enumeration is Theorem 11 and sparsification is Theorem 13. [CS] cites a version with different numbering. [Minimum-cut project plan](FORMALIZATION_PLAN.md#u3-a-constant-accuracy-quantum-sparsifier)

## Status

Status (2026-11-20). All six milestones are proved, in this repository rather than upstream
(milestones 1 to 3 depend only on Mathlib and can move unchanged):
[`Upper/Sparsifier/Projection.lean`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Projection.lean)
(`card_cutProjections_le`: at most `k nʲ` projections for cuts with `jk ≤ d < (j+1)k`;
`crossing_eq_empty_of_card_lt`: every cut with `d < k` has empty projection),
[`Upper/Sparsifier/Packing.lean`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Packing.lean)
(Kruskal's forest of a priority list, the packing of `k` forests: disjoint, at most `k(n−1)`
slots, every residual slot spanned by every forest, the packing of a prefix is the packing cut to
the prefix, `packing_threshold_reachable`, `card_cutProjections_packing_le`),
[`Upper/Sparsifier/Sampling.lean`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Sampling.lean)
(milestone 2: `halfSample_allCuts`, [CS, Lemma "One weighted round"] for `k ≥ 4η⁻² ln(4nN²/ρ)`, from the
shell bound `halfSample_allCuts_shell`, the unit-weight bound `coinProb_round_unit_le` and the
threshold identity `sum_mul_eq_sum_gap`; `halfSample_allCuts_packing` for the canonical packing),
[`Upper/Sparsifier/Filter.lean`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Filter.lean)
(milestone 3, second part, for the packing `canonOn` of a set in a global priority order:
`notMem_canonOn_of_subset`, rejection is permanent; `canonOn_eq_of_subset`, deletion outside the
packing; `canonOn_insert`, the filter identity; `canonOn_recover`, exact recovery) and
[`Upper/Sparsifier/LearnPacking.lean`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/LearnPacking.lean)
(milestone 5: `learnPacking`, one algorithm returning the records of the canonical packing `canon`
of a table, ordered by decreasing weight with ties by index, with error `2^{−t}` in
`packBudget N n k t` queries, `packBudget_le`: at most `16 t b s · 8192 (1 + 8 √(N (64 b r + 1)))`
with `b = ⌊log₂ 64N⌋ + 1`, `s = ⌊log₂ 64b⌋ + 1`; independent half-samples by coins,
`coinProb_marks_gt_le` for the marks and `coinProb_lvl_nonempty_le` for the bottom level; caps
`q = min(N, 64br)`, per-call error `2^{−s}`, attempt error `≤ 3/64`, then plurality).
Slots carry unordered endpoint pairs; in milestones 1 and 3 weights enter only through the
priority order, whose weight-`≥ t` slots form a prefix. Milestone 2 uses a uniform coin table
(`coinProb`, the fraction of the `2^N` tables) and proves Hoeffding for fair signs from the finite
moment generating function (`coinProb_sign_tail_le`) instead of Mathlib's subgaussian bounds on a
product measure. Milestone 4 is done by U2: bounded enumeration with records and overflow is
`Upper.enumUpTo` with `Upper.exists_enum_alg` and `Upper.theorem_11`
(`Upper/Enumeration.lean`). Milestone 6:
[`Upper/Sparsifier/Main.lean`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Main.lean)
(`sparsifySlots`: one algorithm returns a `(1 + ε)`-cut sparsifier of a table of slots, endpoints and
weights depending on the slot, as records `(i, s, ℓ)` of weight `2^ℓ · wt i s`, at most
`L k (n − 1)` of them, every cut both ways and zero cuts included, error `δ`, budget
`sparsBudget = L · packBudget N n k t`, `sparsBudget_le`; `L = ⌊log₂⌈4N/δ⌉⌋ + 1`, `η = ε/(2L)`,
`ρ = δ/(4L)`, `k = ⌈4η⁻² ln(4nN²/ρ)⌉`, `2^{−t} < δ/(4L)`; packing calls by `learnPacking_lift`
with the inactive slots blanked),
[`Upper/Sparsifier/Matrix.lean`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Matrix.lean)
(`sparsify_matrix`, slots `Pair n`) and
[`Upper/Sparsifier/Array.lean`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Array.lean)
(`sparsify_array`, public `m`: degrees by bounded enumeration with cap `2m` and error `δ/2`, then the
`2m` list positions numbered by a fixed bijection with `Fin (2m)`, each edge at its smaller
endpoint), both with
`IsSparsifierRecs` and the U3 instances `sparsify_matrix_u3`, `sparsify_array_u3` (`ε = 1/100`,
error `1/16`). Not done: closed polylogarithmic envelopes of the budgets, the paper's additive
oracles for these upper bounds, and the upstream move.

## The theorem to pin

Fix public $n\ge2$, $0<\epsilon\le1$, $0<\delta<1/2$, and a finite weight alphabet with a known decoder. Start with $N$ indexed slots. A slot is blank or gives a positive edge with its endpoints and weight code. Valid tables have no loops and contain each unordered edge at most once. Use nonnegative real weights in the sampling lemma and the project's exact rational weights in the graph-oracle adapters. Quantifying over finite alphabets covers every fixed-point precision. The budgets must be independent of the precision and weight ratio.

For these parameters, exhibit **one algorithm and one finite workspace before quantifying over the input**. Its output is a finite set of records containing the endpoints, original weight code, and doubling exponent. Decoding requires zero graph queries. Require all three properties on the same success event.

1. The decoded graph $H$ is supported on $G$, and each retained weight is its source weight times a power of two.
2. The output has at most $Lk(n-1)$ edges.
3. For every shore $S$, including cuts of weight zero, $c_G(S)/(1+\epsilon)\le c_H(S)\le(1+\epsilon)c_G(S)$.

Prove this relation with `SolvesWithErrorOn` at error $\delta$ and a fixed worst-case budget. Its input type is the finite subtype of valid encoded tables. Decoding such a table gives the mathematical graph. The slot target is $\widetilde O(\sqrt{Nn}/\epsilon)$. Export an adjacency-array version with public edge count $m$, unknown degrees and arbitrary valid neighbour order, and a matrix version on $\binom{n}{2}$ slots. Reuse `WGraph`, `cutWeight_eq_sum_cutEdges`, `matrixRead`, `arrayRead`, and `IsNbrTable`. Require decoding to recover the actual weights on the promise. [Graph definitions](../../QuantumQueryProblems/MinimumCut/Basic.lean) · [Oracle definitions](../../QuantumQueryProblems/MinimumCut/Oracle.lean)

## Milestones in dependency order

The identifiers below are proposed theorem names. The mathematical lemmas may inspect an explicit graph. The algorithm gets unknown records through its input oracle.

| Milestone | Result to check | Needs |
| --- | --- | --- |
| 1. Cut projections | `card_cutProjections_le` for an abstract family of forests | Slot, cut and reachability definitions |
| 2. One sampling round | `halfSample_allCuts` for arbitrary positive weights | 1 and finite fair-sign concentration |
| 3. Canonical forests | `packing_threshold_reachable` and `packing_insert_filter` | Slot definitions and ordered Kruskal |
| 4. Quantum enumeration | `enumerateRecordsUpTo` with a fixed query cap and overflow output | Existing quantum library |
| 5. Learning the packing | `learnPacking` returns the exact canonical packing with controlled error | 3 and 4 |
| 6. Full algorithm | `sparsifySlots`, both oracle adapters, and the U3 corollary | 2, 3 and 5 |

**1. Prove the projection count first.** Assume $k>0$ pairwise disjoint protected edge sets $F_i$, each of size at most $n-1$. The endpoints of every residual edge are connected in each $F_i$. For a cut of size $jk\le d<(j+1)k$, some $F_i$ has at most $j$ crossings. Prove that two shores agreeing on these forest crossings agree on all residual crossings. The Boolean function $1_S\mathbin{\mathrm{xor}}1_T$ is constant along each forest edge and hence along every walk. This proof works independently in every connected component.

Count the image of the cut projection. For each realized projection choose a representative shore and a witnessing forest. Encode its forest crossings as a sorted list padded to length $j$ with `none`. The code is a forest index and a word in an alphabet of size at most $n$, giving $k n^j$ possibilities. For $d<k$ prove that the residual part is empty. This is the first pull-request-sized result.

**2. Prove the weighted one-round theorem.** Use a uniform table of independent Boolean coins indexed by physical slot. For each nonempty projection $P$, apply Mathlib's `ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` to the fair signs and their negatives. `iIndepFun_pi` supplies coordinate independence and `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` gives parameter one for a sign. Prove once that the uniform finite event mass equals the corresponding product-measure probability. The bad-event mass in shell $j\ge1$ is at most $2k n^j\exp(-\eta^2jk/4)$. Sum over the finite shell range. Two cuts with the same projection have the same error even if their total sizes differ.

For weights, assume the connectivity property from milestone 1 holds at each pre-round threshold. Union-bound over the distinct positive weights $0<a_1<\cdots<a_s$, with $s\le N$. Set $a_0=0$ and prove the exact finite identity

$$
\sum_{e\in D} b_e w_e
=\sum_{i=1}^{s}(a_i-a_{i-1})
  \sum_{\substack{e\in D\\w_e\ge a_i}} b_e .
$$

Apply it with $b_e=1$ and with the round's multipliers $b_e\in\{0,1,2\}$. This is the finite identity displayed in [CS, Lemma "Thresholds"], a sum over consecutive weight gaps; `sum_mul_eq_sum_gap` formalizes it. All thresholds use the same coin table.

**3. Define Kruskal once.** Sort by decreasing decoded weight, breaking ties by original slot ID. Prove by prefix induction that the greedy forest preserves the reachability of the processed prefix. An accepted edge joins different components. The pinned Mathlib provides `SimpleGraph.IsAcyclic.sup_edge_of_not_reachable` and `SimpleGraph.IsTree.card_edgeFinset`. Iterate greedy removal $k$ times to get disjointness, the bound $r=k(n-1)$, and the threshold connectivity required by milestone 2.

Write $B(S)$ for the canonical packing union. Prove that rejection by one forest persists on enlarging the input, then induct on the residual inclusions $S\setminus F_1(S)\subseteq A\setminus F_1(A)$. Separately prove that deleting edges outside $B(A)$ preserves each forest. Deduce $B(T\cup\{e\})=B(B(T)\cup\{e\})$ and exact recovery from $B(T)$ together with the outside edges that enter on insertion. Global priority is available in the mathematical specification. The insertion predicate sorts only the known records and the candidate.

**4. Derive bounded enumeration from the pinned prediction-tree theorem.** For a public slot-to-query map and record predicate, scan the $N$ positions. At each node label the answer `none` or `some record`, predict `none`, and stop with `overflow` at the $(q+1)$st marked record. The deterministic function returns the entire marked set with its records when the cap holds. On every input there are at most $N$ visits and $q+1$ incorrect predictions. `PredTree.hasDual_eval_layered'` and `qQueryOn_le_of_hasDualOn_uniform` therefore give error $1/16$ within $8192(1+8\sqrt{N(q+1)})$ queries for $N>0$. Query the original position and apply the public recoding in the node label. Use `exists_computes_qQueryOn_of_det`, padding and `amplify_plurality` for a fixed budget at error $\beta$. Cover $N=0$, $q=0$ and $q\ge N$.

This implements the bounded enumeration primitive of [CS, Lemma "Bounded enumeration"] with the library's prediction-tree quantum algorithm. The reduction from the two tree bounds to the displayed quantum bound was typechecked against the pinned dependency. U2 built the tree and proved both bounds: the tree is `Upper.enumTree` (a scan by `Upper.scanTree`), the bounds are `Upper.scanTree_visits_le` and `Upper.scanTree_unpreds_le`, and the amplified algorithm is `Upper.theorem_11` (`Upper/Enumeration.lean`). [Prediction-tree bound](https://github.com/troyjlee/quantum-query-complexity/blob/0214083a7c0f6909190971b63be2a733a49263a0/QuantumQueryComplexity/PredictionTree.lean#L593) · [Quantum extraction](https://github.com/troyjlee/quantum-query-complexity/blob/0214083a7c0f6909190971b63be2a733a49263a0/QuantumQueryComplexity/Quantum/UniformHasDual.lean#L32)

**5. Prove the recursive half-sample filter.** Given an independent half-sample $T$, mark each outside edge $e$ satisfying $e\in B(B(T)\cup\{e\})$. Toggling its coin pairs the event “outside and marked” with “inside and in $B(T)$”. Summation gives $\mathbb E[|\mathrm{marks}(T)|]=\mathbb E[|B(T)|]\le r$.

Use that expectation to simplify the tail proof. As implemented (`LearnPacking.lean`), one attempt draws a coin table for $b=\lfloor\log_2 64N\rfloor+1$ nested levels and enumerates the marks of each level with cap $q=\min(N,64br)$ and per-call error $2^{-s}$, $s=\lfloor\log_2 64b\rfloor+1$. The bottom contains an original slot with probability at most $N2^{-b}\le1/64$. If $q<N$, Markov bounds overflow by $r/(q+1)\le1/(64b)$ per level. If $q=N$, overflow is impossible. Each enumeration call errs with probability at most $1/(64b)$. Define the mark-count events using the *ideal* packing of each subproblem, and apply correctness on histories with successful deeper calls. A union bound gives an exact packing with probability at least $61/64$ in one attempt. (The original proposal here was $b=\lceil\log_2(16(N+1))\rceil$ levels, cap $q=\min(N,16b(r+1))$, per-level and per-call errors $1/(16b)$, and success $13/16$.)

Amplify the **canonical packing function** by independent attempts and plurality to error $\gamma$. This costs logarithms in $N$ and $1/\gamma$ and gives $\widetilde O(\sqrt{N(r+1)})$ queries. Public caps must also hold on branches with malformed intermediate results. Amplification here has a unique correct output because the tie-breaking is fixed. The final sparsifier has multiple valid outputs.

**6. Compose the rounds and export both models.** Store the frozen output, original slot IDs, and independent sampling masks. An active edge in round $\ell$ has multiplier $2^\ell$. For a fixed classical history, its candidate label inspects one original record. Use `exists_mixture` for finite input-independent random tapes and `Realizes.bind` or `Prog.realizes` for adaptive calls. `Prog.bad_call_le` accounts for error on good histories. Induct on the sum of the frozen graph and the active graph. The one-step factors multiply and at most $Lr$ edges are frozen.

One concrete choice to verify is $L=\lceil\log_2(16n(N+1)/\delta)\rceil$, $\eta=\epsilon/(4L)$, and $k=\lceil32L/\eta^2\rceil$. Read all slots if $r\ge N$. Otherwise $k\le N$ and $n\exp(-\eta^2k/4)\le n\exp(-8L)$ controls the geometric sum even after summing over $N$ thresholds and $L$ rounds. Budget $\delta/4$ for all cut errors, $\delta/4$ for the packing calls, $\delta/8$ for degree preprocessing, and $\delta/8$ for surviving slots. Prove $(1-\eta)^L\ge1/(1+\epsilon)$ and $(1+\eta)^L\le1+\epsilon$. Expose the actual integer query budget. Convenient envelope targets from these caps are $C_1 nL^4/\epsilon^2$ output edges and $C_2\sqrt{nN}\,L^6/\epsilon$ slot queries. Derive numerical constants in Lean.

- **Matrix.** Use the existing non-diagonal `Pair n` indices and decode weight zero as blank. Substitute $N=\binom{n}{2}$.
- **Array.** For public $m>0$, enumerate nonzero degrees with cap $\min(n,2m)$, or read all degrees if $m\ge n/2$. Their prefix sums index $2m$ neighbour entries. Keep the orientation $u<v$ and prove from `IsNbrTable` that every positive edge occurs once. Reject malformed degree transcripts before constructing the flat index. Preprocessing costs $\widetilde O(\sqrt{mn})$, also for $m\ll n$. Public $m=0$ permits an empty output at zero cost.
- **Paper oracles.** First prove the native endpoints. For a reading expressed over the matching finite additive group, `SolvesWithErrorOn.simTransAddAlg` transfers it at twice the query count. Supply the encoding and valid-slot adapters and account for degree acquisition in the array model.

## Repository layout and acceptance

In `quantum-query-complexity` put the graph modules under the proposed `QuantumQueryComplexity/Graph/CutSparsifier/` directory. Start with `Basic.lean` and `Projection.lean`, then add `Sampling.lean`, `Packing.lean`, `LearnPacking.lean` and `Main.lean` as their milestones land. The reusable primitive belongs in `QuantumQueryComplexity/Quantum/BoundedEnumeration.lean`. Instantiate the slot algorithm downstream in `QuantumQueryProblems/MinimumCut/Upper/Sparsifier.lean`. Update the downstream pin and manifest together when the upstream modules build. The inspected pin is `0214083a7c0f6909190971b63be2a733a49263a0` with Lean `v4.35.0-rc2`. The sibling `cut-query-complexity` contains a short `forest_card_le` proof in `Graph/ForestFacts.lean` and geometric-sum arithmetic in `Sparsification/CutTailBound.lean` that can be ported independently.

At milestones 2 and 5, check the exported statements independently. Include a bridge, disconnected components with a zero cut, tied weights, an empty half-sample, cap overflow, and an edge whose endpoints are connected through heavier edges. At the endpoint test one edge plus many isolates, the two array entries for one physical edge, and an integral input with a doubled output weight.

Run the upstream build and axiom audit, then `lake build MinimumCut QuantumQueryProblemsChecks` downstream. Run the minimum-cut endpoint and axiom drivers with `lake env lean --trust=0`, and the full default build. The endpoint driver should restate the algorithm-before-input quantifiers, the explicit output and all-cuts relation, and both budgets. The final axiom audit should allow only `propext`, `Classical.choice` and `Quot.sound`. Register the change of proof in the paper correspondence and derive the $\epsilon=1/100$ specialization directly from the general theorem.
