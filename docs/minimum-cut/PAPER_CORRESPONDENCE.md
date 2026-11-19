# Minimum cut: correspondence with the paper

This document maps the `MinimumCut` library target to Simon Apers and Troy Lee, *Quantum
complexity of minimum cut* [AL]. The lower bounds of Section 6 are complete: Theorem 27
(exact counting), Lemma 28 (support recovery), Lemma 30 (the cuts of the hard graphs),
Theorem 29 (value, shore and approximate cut edges in the ordered adjacency array model) and
Corollary 31 (adjacency arrays and the adjacency matrix), for the library's native value oracle
and for the paper's additive oracles (Section 2.3). Of the upper bounds (Theorem 19,
Proposition 14), Lemma 2 (the weight of the contraction of the near-minimum non-star cuts, with
Claims 15 and 16) is proved; the rest is not formalized yet; see
[`FORMALIZATION_PLAN.md`](FORMALIZATION_PLAN.md).

The counting bounds (Theorem 27, Lemma 28) and the transfer of adversary bounds through local
readings are general. They live in this repository for now (`Lower/Counting.lean`,
`Lower/Transfer.lean`, with no dependency on the minimum-cut files) and can move to the library
unchanged. The endpoints are restated in full in
[`Test/MinimumCutEndpoints.lean`](../../QuantumQueryProblems/Test/MinimumCutEndpoints.lean).

Each row is classed as one of:

- **As in the paper:** same statement, same argument.
- **Explicit constant:** the paper's `Ω(·)` is a number.
- **Change of statement:** the statement differs from the paper's; the difference is explained.
- **Change of proof:** the statement follows the paper, the argument does not.

Unqualified Lean names are in `QuantumQueryProblems.MinimumCut` (modules
[`Basic`](../../QuantumQueryProblems/MinimumCut/Basic.lean),
[`Oracle`](../../QuantumQueryProblems/MinimumCut/Oracle.lean) and
[`Contraction`](../../QuantumQueryProblems/MinimumCut/Contraction.lean)) or
`QuantumQueryProblems.MinimumCut.Lower` (modules
[`Lower/Counting`](../../QuantumQueryProblems/MinimumCut/Lower/Counting.lean),
[`Lower/Transfer`](../../QuantumQueryProblems/MinimumCut/Lower/Transfer.lean),
[`Lower/HardGraph`](../../QuantumQueryProblems/MinimumCut/Lower/HardGraph.lean),
[`Lower/CutClassification`](../../QuantumQueryProblems/MinimumCut/Lower/CutClassification.lean),
[`Lower/OrderedArray`](../../QuantumQueryProblems/MinimumCut/Lower/OrderedArray.lean),
[`Lower/Main`](../../QuantumQueryProblems/MinimumCut/Lower/Main.lean) and
[`Lower/PaperOracles`](../../QuantumQueryProblems/MinimumCut/Lower/PaperOracles.lean)); names
prefixed `Upper.` are in `QuantumQueryProblems.MinimumCut.Upper` (module
[`Upper/NearCuts`](../../QuantumQueryProblems/MinimumCut/Upper/NearCuts.lean)).

## The model

- Graphs: `WGraph V` on a finite vertex type, with symmetric, loopless, nonnegative rational
  weights; weight `0` means no edge. A shore is a set `S` with `∅ ≠ S ≠ V`; `cutWeight G S` is
  `w(Δ(S))`, `cutEdges G S` is `Δ(S)`, and `minCut G` is `λ(G)` (`0` if there is no shore).
- Outputs: the value `minCut G` (a function); a minimum-cut shore in either orientation
  (`IsMinShore`); the edges of an `α`-approximate minimum cut (`IsApproxCutEdges G α E`:
  `E = Δ(S)` for a shore with `w(Δ(S)) ≤ α λ(G)`). The last two are relations, solved with the
  library's `SolvesWithErrorOn`.
- Oracles: the vertex set is `Fin n`. A whole edge weight is read in one query through an
  arbitrary map `code : ℚ → C` to a finite alphabet; every lower bound holds for every `C` and
  `code`. Adjacency matrix: queries are pairs of distinct vertices (`matrixRead`). Adjacency
  array: degree queries and neighbour slots, the slot answering the neighbour and the code of its
  weight, or `none` past the degree (`arrayRead`), for a neighbour table valid for the graph
  (`IsNbrTable`); in the ordered model the table is the unique sorted one (`orderedRead`).
- Queries: the library's native value oracle. An algorithm `A` on a finite workspace computes
  `f` in `q` queries with error `1/3` when `ComputesWithErrorOn A q read f (1/3)`; the endpoints
  hold for every finite workspace, every algorithm and every query count, and the
  query-complexity forms bound `boundedErrorQQueryOn`.
- The paper's oracles add the answer into the answer register: the matrix oracle XORs the
  weight, `|{u, v}⟩|b⟩ ↦ |{u, v}⟩|b ⊕ w(u, v)⟩`, and the array oracle acts on the valid slots
  `(v, i)`, `i < deg v`, by `|(v, i)⟩|x⟩|b⟩ ↦ |(v, i)⟩|x + σ(f_v(i)) mod N⟩|b ⊕ w(v, f_v(i))⟩`
  (`N` vertices, `σ` a bijection onto `{0, …, N − 1}`; the paper calls it `τ`). Both are the
  library's additive oracle over a finite abelian group `H` (`addOracleMat`,
  `AddComputesWithErrorOn`, `AddSolvesWithErrorOn`, `addQQueryOn`): on `matrixRead bin` with
  `H = (Z_2)^M`, and on the slot readings `orderedSlotRead enc G d` / `slotRead enc G nb d`
  (`ArraySlot n d`: the pairs `(v, i)` with `i < d v`, for public degrees `d`) with
  `H = Z_N × (Z_2)^M`, `enc u w = (σ u, bin w)`. The library simulates one additive query by two
  native ones with the same output distribution (`simAddAlg`), so every native bound holds for the
  paper's oracles with the constant doubled. The library's model is at least as strong as the
  paper's: its index and answer registers have an idle state and a blank state that the oracle
  fixes, and an algorithm of the paper's model uses neither.

## The correspondence

| [AL] | Lean | Class |
| --- | --- | --- |
| §2.1, weighted graphs, shores, `w(Δ(S))`, `λ(G)` | `WGraph`, `IsShore`, `cutWeight`, `cutEdges`, `minCut`; `cutWeight_eq_sum_cutEdges`, `cutWeight_compl`, `cutEdges_compl`, `cutWeight_nonneg`, `minCut_le`, `exists_isMinShore` | Change of statement (rational weights; see below) |
| §2.1, minimum and `α`-approximate minimum cuts | `IsMinShore`, `isMinShore_iff`, `isMinShore_compl`, `IsApproxMinShore`, `IsApproxCutEdges`, `IsMinShore.isApproxMinShore` | As in the paper |
| §2.3, the adjacency matrix model | `Pair`, `matrixRead` | Change of statement (value oracle, arbitrary code; see below) |
| §2.3, the adjacency array model | `ArrayQuery`, `ArrayAnswer`, `NbrTable`, `arrayRead`, `IsNbrTable` | Change of statement (value oracle, arbitrary code; see below) |
| §6.1, the ordered adjacency array model | `IsSortedTable`, `sortedTable`, `orderedRead`, `isSortedTable_sortedTable`, `IsSortedTable.eq_sortedTable` | As in the paper |
| Theorem 27 [NW99], exact counting, `Ω(√(Nk))` | `theorem_27` (`√(Nk)/102`); `countGamma`, `countGamma_norm_ge`, `countGamma_mask_le` | Explicit constant; change of proof (see below) |
| Lemma 28 [BBHT98], support recovery, `Ω(√(Nk))` | `lemma_28` (`√(Nk)/278`, `1 ≤ k ≤ N/2`); `johnsonGamma`, `isAdvMatrixOn_johnsonGamma`, `johnsonGamma_norm_ge`, `johnsonGamma_mask_le` | Change of statement (`k ≤ N/2`); explicit constant; change of proof |
| §6.2, the graph `G_M` and its labels | `Block`, `vtx`, `blk`, `idx`, `blk_vtx`, `idx_vtx`, `vtx_blk_idx`, `blockW`, `hardW`, `hardGraph` | Change of statement (the matching; see below) |
| Theorem 29, weights in `{1, τ}` | `hardW_mem` | As in the paper |
| Theorem 29, `m ∈ Ω(n²)` | `card_edges_hardGraph` (`2 binom(3b,2) + binom(b,2) + b/2`) | Explicit constant |
| §6.2, the degrees do not depend on `M` (implicit in the simulation) | `deg_hardGraph_eq` | As in the paper |
| §6.2, the cuts of `L ∪ X ∪ Y`, `K`, `L ∪ X ∪ Y ∪ K` weigh `2\|M\|`, `nτ/2`, `2\|M\| + nτ/2` | `shoreLXY`, `shoreK`, `shoreLXYK`, `cutWeight_shoreLXY`, `cutWeight_shoreK`, `cutWeight_shoreLXYK` | As in the paper |
| Lemma 30, every other cut weighs `≥ (n − 1)τ` | `lemma_30` | Change of statement (complements; see below) |
| §6.2, `\|M\| = nτ/4 ± 1`: the unique minimum cut and its value | `isMinShore_iff_of_hw_succ`, `minCut_of_hw_succ`, `isMinShore_iff_of_hw_pred`, `minCut_of_hw_pred` | Change of statement (up to complement, `4 ∣ b`; see below) |
| §6.2, `\|M\| = ⌊nτ/(4α)⌋ − 1`: the unique `α`-approximate minimum cut | `isApproxMinShore_iff_of_hw` (under `4α\|M\| < bτ`) | Change of statement (weaker hypothesis; see below) |
| §6.2, the cut edges are in correspondence with the ones of `M` | `edgeDecode`, `edgeDecode_cutEdges_shoreLXY` | As in the paper |
| §6.2, one query to `M` per ordered-array query (Figures 5, 6) | `IsLocal`, `isLocal_orderedRead` | Change of proof (see below) |
| §6.1, matrix queries from the ordered array by binary search | `isLocal_matrixRead` | Change of proof (no binary search; see below) |
| §6.2, the reductions to Theorem 27 and Lemma 28 | `rectDOn_of_isLocal`, `advDOn_of_isLocal`, `le_of_computes_rect_local`, `le_of_computes_local`, `computesWithErrorOn_postcomp_of_solves`; `value_lower_of_isLocal`, `shore_lower_of_isLocal`, `edges_lower_of_isLocal` | Change of proof (adversary transfer; see below) |
| Theorem 29, the family | `blockSize`, `CountPromise`, `ApproxPromise`, `theorem_29_family` (`7n ≤ 7b < 7n + 28` vertices, `≥ 6n²` edges, weights `0`, `1`, `τ`) | Change of statement (block size; see below); explicit constant |
| Theorem 29.1, the value, `Ω(n^{3/2} √τ)` | `theorem_29_value` (`n√(nτ)/250`), `theorem_29_value_qQuery` | Explicit constant |
| Theorem 29.2, a shore, `Ω(n^{3/2} √τ)` | `theorem_29_shore` (`n√(nτ)/250`) | Explicit constant |
| Theorem 29.3, the edges of an `α`-approximate minimum cut, `Ω(n^{3/2} √τ)` for constant `α` | `theorem_29_edges` (`n√(nτ/α)/1000`, `α ≥ 1`, `16α ≤ nτ`) | Change of statement (`α` need not be constant); explicit constant |
| Corollary 31, adjacency arrays | `corollary_31_array_value`, `corollary_31_array_shore`, `corollary_31_array_edges` | Explicit constant |
| Corollary 31, adjacency matrix, `Ω(n^{3/2} √τ / log n)` | `matrix_value_lower`, `matrix_shore_lower`, `matrix_edges_lower`, `matrix_value_qQuery` (without `log n`); `corollary_31_matrix_value`, `corollary_31_matrix_shore`, `corollary_31_matrix_edges` (explicit forms of the paper's `/log n`, `L(n) = 1 + ln(n + 1)`) | Change of proof (no `log n` loss); explicit constant |
| §2.3, the paper's array oracle on the valid slots | `ArraySlot`, `slotRead`, `orderedSlotRead` | Change of statement (generalization: answers in any finite abelian group `H`, any encoding `enc`, any public degrees `d`; see below) |
| §6.2, one query to `M` per query of the paper's array oracle | `isLocal_orderedSlotRead` | Change of proof (see below) |
| Theorem 29, the paper's array oracle | `theorem_29_value_add`, `theorem_29_shore_add` (`n√(nτ)/500`), `theorem_29_edges_add` (`n√(nτ/α)/2000`), `theorem_29_value_qQuery_add` | Explicit constant; change of proof (two-query simulation; see below) |
| Corollary 31, adjacency arrays, the paper's array oracle | `corollary_31_array_value_add`, `corollary_31_array_shore_add`, `corollary_31_array_edges_add` | Explicit constant; change of proof |
| Corollary 31, adjacency matrix, the paper's XOR oracle | `matrix_value_lower_add`, `matrix_shore_lower_add`, `matrix_edges_lower_add`, `matrix_value_qQuery_add` (without `log n`); `corollary_31_matrix_value_add`, `corollary_31_matrix_shore_add`, `corollary_31_matrix_edges_add` (`/(500 L(n))`, `/(2000 L(n))`) | Change of proof (no `log n` loss; two-query simulation); explicit constant |
| §2.1–2.2, Definitions 6 and 8, contraction and atoms | `atoms`, `Respects`, `crossingEdges`, `crossingWeight`, `card_crossingEdges_le_crossingWeight` | Change of statement (the contraction as its crossing edges and their weight; see below) |
| Lemma 2, the near-minimum non-star shores `T` and their survival in `Contract(G, atoms(T))` | `IsNonStar`, `minStar`, `nearCuts`; `Upper.respects_atoms_nearCuts` | As in the paper |
| Claim 15, `\|T\| ≤ n/r − 1` for a sequence of splits into pieces of size `≥ r` | `Upper.claim_15` (`(k + 1) r ≤ n` for positive integer `r ≤ n/2`); `Upper.AL.BigSplit`, `Upper.AL.Good`, `Upper.AL.good_step`, `Upper.AL.good_card` (`\|K\| · r ≤ n` for real `r > 0`, the form the proof of Lemma 2 uses), `Upper.AL.exists_maximal_K` | Change of proof (see below) |
| Claim 16, small vertices are saturated | `Upper.ALW.small_side_satW` | As in the paper |
| Lemma 2, `w(E(G')) ≤ 68τn/(1 − ε)²` | `Upper.lemma_2`; `Upper.ALW.ALW_count` (real weights); `Upper.card_crossingEdges_atoms_nearCuts_le` (at most as many crossing edges when every edge weighs at least `1`) | Change of statement (`τ` bounds every pair; see below) |

## Changes of statement

- **Rational weights.** The paper's weights are real numbers given in binary fixed point. Here
  they are rationals, which contain every fixed-point weight exactly; the oracles read a weight
  through an arbitrary code, so the encoding is left open.
- **Oracles.** In `Main`, one query returns a whole weight (matrix) or a neighbour with its
  weight (array) in the library's value oracle; `PaperOracles` restates every endpoint for the
  paper's additive oracles (see the model). Every per-algorithm bound holds for every code and
  every finite alphabet or group. The query-complexity forms assume that the reading determines
  the graph: `matrix_value_qQuery` assumes `code 0 ≠ code τ` (and `matrix_value_qQuery_add`
  assumes `bin 0 ≠ bin τ`); `theorem_29_value_qQuery_add` assumes that the encoding names the
  neighbour and that the public degrees `d` cover the true ones. That suffices, though it is not
  necessary, for some algorithm to succeed; when none succeeds, as for a constant code, the
  complexity is `sInf ∅ = 0`.
- **Degree queries.** The paper's array model also has degree queries; its lower bound grants the
  degrees to the algorithm, which here are a public function `d` (the degrees of `G_M` do not
  depend on `M`, `deg_hardGraph_eq`). The bounds for the paper's array oracle hold for every
  `d`.
- **Contractions.** Definition 6 makes `Contract(G, P)` the weighted graph on the blocks with
  `w'({Sᵢ, Sⱼ}) = w(E(Sᵢ, Sⱼ))`: one weight per unordered pair of distinct blocks, and an edge
  exactly when that weight is positive. Lemma 2 bounds its total weight
  `w(E(G'))`, which is the total weight of the edges of `G` between distinct blocks
  (`crossingWeight`). The upper bound has to learn those edges of `G` themselves
  (`crossingEdges`), and there can be more of them than edges of `G'`: in `K₄` with unit weights,
  split into two pairs, four edges of `G` cross and `G'` has one edge, of weight `4`. When every
  edge weighs at least `1` their number is at most `w(E(G'))`
  (`card_crossingEdges_le_crossingWeight`), which is how the upper bound uses Lemma 2.
- **The weight bound `τ` in Lemma 2.** The paper bounds the weight of every edge by `τ`;
  `Upper.lemma_2` assumes `w(u, v) ≤ τ` for every pair, so `τ ≥ 0` once `V` is nonempty. The two
  agree for `τ ≥ 0`. For `τ < 0` the printed hypothesis holds vacuously on an edgeless graph,
  where the printed bound fails as soon as `n > 0`: four vertices, `τ = −1` and `ε = 0` would
  give `0 ≤ −272`.
- **Lemma 28 for `k ≤ N/2`.** The paper states it for every `k`; it fails at `k = N`, where the
  support is known without queries. The range `k ≤ N/2` is the one Theorem 29 uses.
- **The hard graph.** The vertex set is `Fin (7b)` with the paper's labels shifted to start at
  `0` (`xᵢ = 4i`, `yᵢ = 4i + 1`, `aᵢ = 4i + 2`, `bᵢ = 4i + 3`, then `L`, `R`, `K`). The paper's
  "partial matching of `n/2` edges between `R` and `K`" is fixed as `rᵢkᵢ` for `2i < b`.
- **Block size.** Theorem 29 and Corollary 31 are stated for the paper's `n` with `1 ≤ τ < n`;
  the graphs use the block size `b = blockSize n`, the least multiple of `4` that is at least
  `n` (`n ≤ b < n + 4`), so that `bτ/4` is an integer and the promises `|M| = bτ/4 ± 1` are
  exactly the paper's. The family has `7b` vertices, between `7n` and `7n + 21`.
- **Lemma 30 up to complement.** A cut has two shores; the paper's "shore not equal to
  `L ∪ X ∪ Y`, `K` or `L ∪ X ∪ Y ∪ K`" is read up to complement, so `lemma_30` excludes the
  three shores and their complements. Likewise the minimum cuts are unique as cuts: the
  minimum-cut shores are a shore and its complement.
- **Approximate cuts.** `isApproxMinShore_iff_of_hw` assumes only `4α|M| < bτ`, which the
  promise `|M| = ⌊bτ/(4α)⌋ − 1` implies. Theorem 29.3 holds for every `α ≥ 1` with `16α ≤ nτ`,
  not only constant `α`; the bound is `n√(nτ/α)/1000`, which is `Ω(n^{3/2}√τ)` for constant `α`.

## Changes of proof

- **Theorem 27 and Lemma 28** are proved with the general adversary bound for explicit
  matrices, not by citation. Counting: rows are the `(k+1)`-subsets, columns the
  `(k−1)`-subsets, entry `1` for containment; uniform vectors give
  `‖Γ‖ ≥ √(binom(k+1,2) binom(N−k+1,2))` and the Schur test gives `‖Γ ∘ Δ_u‖ ≤ √(k(N−k))`;
  the library's rectangular Boolean bound (constant `1/36` at error `1/3`) finishes. Support
  recovery: the Johnson matrix on the `k`-subsets, `‖Γ‖ ≥ k(N−k)` and masked norms
  `≤ √(k(N−k))`, with the library's general-output bound (constant `7/1376`).
- **No simulation of the lookup.** The paper simulates each ordered-array query with one query
  to `M`. Here the adversary bound is transferred instead: a reading is local (`IsLocal`) if each
  query is a function of at most one bit, and then each disagreement mask of the reading is zero
  or the mask of one bit (`rectDOn_of_isLocal`, `advDOn_of_isLocal`). So the adversary matrices
  for `M` are adversary matrices for the reading, with the same masked norms
  (`le_of_computes_rect_local`, `le_of_computes_local`), and no constant is lost to a simulation.
- **Shores and edges by postprocessing.** An algorithm returning a valid shore (or valid cut
  edges) yields one computing the Boolean value `|M| = k + 1` (or the support of `M`) after
  classical decoding (`computesWithErrorOn_postcomp_of_solves`).
- **The adjacency matrix directly.** Every matrix query of `G_M` reads at most one entry of `M`
  as well (`isLocal_matrixRead`), so the matrix bounds hold without the paper's binary search and
  its `log n` loss (`matrix_*_lower`); the paper's form follows (`corollary_31_matrix_*`).
- **The paper's oracles by simulation.** An additive algorithm with `q` queries gives a native one
  with `2q` queries and the same output distribution (the library's `simAddAlg`: query, add the
  answer into the answer register, query again to erase), so the native bounds apply at `2q`.
  The ordered slot reading is local because each slot's answer is a function of the
  ordered-array answer over the alphabet `Fin N → H` (`isLocal_orderedSlotRead`).

- **Claim 15 by a potential.** The paper attaches a binary tree to the sequence of refinements.
  Here an auxiliary coarsening of the atoms is kept, split only when both pieces have at least `r`
  elements, with more big blocks than shores once there is a shore (`Upper.AL.Good`,
  `Upper.AL.good_step`). The big blocks are disjoint, so `(k + 1) r ≤ n` (`Upper.claim_15`) and
  `|K| · r ≤ n` (`Upper.AL.good_card`). In place of the paper's greedy sequence, the proof of
  Lemma 2 takes a `Good` subfamily of `T` of largest size; no shore of `T` big-splits one of its
  atoms (`Upper.AL.exists_maximal_K`), which is all the proof uses, though the family need not
  arise from a greedy sequence. The proof of Lemma 2 then follows the paper with
  `α = β = (1 − ε)/4` and `r = βd/τ`; the cases `d = 0` and `τ = 0`, where `r` is not a positive
  threshold, are handled first: then every crossing edge has weight `0`. The proof was first
  formalized for real weights in a separate project and is ported here (`Upper.ALW.RWGraph`,
  transferred to `WGraph` by `Upper.toRW`).

## Constants

- Theorem 27: `(1/36) · √((k+1)(N−k+1))/2 ≥ √(Nk)/102` for `2k + 1 ≤ N`.
- Lemma 28: `(7/1376) · √(k(N−k)) ≥ √(Nk)/278` for `k ≤ N/2`.
- Theorem 29.1–29.2: with `k = bτ/4`, `N = b²`, `(k+1)(N−k+1) ≥ 3b³τ/16`, so
  `(1/36) · √((k+1)(N−k+1))/2 ≥ (√3/288) b√(bτ) ≈ b√(bτ)/166.3`; stated as `b√(bτ)/250` and then
  `n√(nτ)/250`.
- Theorem 29.3: with `k' = ⌊bτ/(4α)⌋ − 1 ≥ bτ/(8α)` and `N − k' ≥ 3N/4`,
  `(7/1376) · √(k'(N−k')) ≥ (7/1376)√(3/32) b√(bτ/α) ≈ b√(bτ/α)/642`; stated as `b√(bτ/α)/1000`
  and `n√(nτ/α)/1000`.
- Corollary 31 (matrix, explicit `/log n` form): the same constants divided by `L(n) = 1 + ln(n + 1) ≥ 1`.
- The paper's oracles: the native constants doubled, `n√(nτ)/500` and `n√(nτ/α)/2000` (and
  divided by `L(n)` in the explicit matrix forms).
- Lemma 2: the paper's `68`, from `(1 + ε)(α + 2)/(αβ) ≤ 68/(1 − ε)²` at `α = β = (1 − ε)/4`.

## Checks

- `Test/MinimumCutAxioms.lean`: every declaration of the eleven modules under
  `QuantumQueryProblems/MinimumCut/` depends only on `propext`, `Classical.choice` and
  `Quot.sound`, with pins of the results above.
- `Test/MinimumCutEndpoints.lean`: the endpoints restated in full (promises expanded), each
  proved by the corresponding theorem.
