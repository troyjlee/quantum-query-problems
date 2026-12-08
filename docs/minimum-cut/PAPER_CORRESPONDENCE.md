# Minimum cut: correspondence with the paper

This document maps the `MinimumCut` library target to Simon Apers and Troy Lee, *Quantum complexity
of minimum cut* [AL], numbered as in [arXiv:2011.09823v4](https://arxiv.org/abs/2011.09823v4) (v2
and v3 number some results differently). The lower bounds of Section 6 are complete: Theorem 27
(exact counting), Lemma 28 (support recovery), Lemma 30 (the cuts of the hard graphs), Theorem 29
(value, shore and approximate cut edges in the ordered adjacency array model) and Corollary 31
(adjacency arrays and the adjacency matrix), for the library's native value oracle and for the
paper's additive oracles (Section 2.3). Of the upper bounds (Theorem 19, Proposition 14), the
following are proved: Lemma 2 (the weight of the contraction of the near-minimum non-star cuts, with
Claims 15 and 16); bounded enumeration (Theorem 11); Proposition 14 in both models; and the
subroutines of Lemma 18 other than the sparsifier (LearnContraction, FindMaxWeight, the smallest
positive weight and FindMinStar, in both models); and the query bounds of the sparsifier (Theorem
13; its running-time bounds are outside this query formalization), by the forest-packing proof of
T. Lee, *Cut Sparsifiers of Weighted Graphs from Õ(√(mn)/ε) Quantum Queries*, manuscript in
progress, 2026 [CS] ([`CUT_SPARSIFIER_PLAN.md`](CUT_SPARSIFIER_PLAN.md)), in place of the cited
spectral algorithm of [AdW20]: one algorithm returns a `(1 + ε)`-cut sparsifier
of a table of slots (`Upper.Sparsifier.sparsifySlots`), of a graph in the adjacency matrix
(`Upper.sparsify_matrix`) and in the adjacency array with a public number of edges
(`Upper.sparsify_array`), with the constant-accuracy instances of U3 (`ε = 1/100`,
`Upper.sparsify_matrix_u3`, `Upper.sparsify_array_u3`). It is assembled from the cut-counting step,
the canonical forest packing, one sampling round, insertion and filtering, and the quantum algorithm
that learns the packing (`Upper.Sparsifier.Projection`, `Upper.Sparsifier.Packing`,
`Upper.Sparsifier.Sampling`, `Upper.Sparsifier.Filter`, `Upper.Sparsifier.LearnPacking`); as in
[CS], learning the packing halves the slots by independent coins (see Changes of proof). Beyond
[AL], and as in [CS, Theorem "A lower bound for learning the packing"], learning the packing is
optimal on tables, up to its logarithmic factors, when `k(n − 1) > 0`: for `2k(n − 1) ≤ N`,
outputting the canonical packing of `k` forests, with or without the letters of its slots, with
error `1/3` needs `√(N k (n − 1))/341` queries (`Upper.Sparsifier.learnPacking_lower`,
`Upper.Sparsifier.learnPacking_lower_slots`).
Theorem 17, with the threshold of Algorithm 6, line 5, corrected to `1 + 3ε`, and Theorem 19 are
proved in both models, for the value with a minimum-cut shore and with its cut edges, within the
smaller of the budget of Algorithm 6 and the read-all cap (`Upper.theorem_19_matrix`,
`Upper.theorem_19_array` and their `_edges` forms), and for the paper's additive oracles, in the
library's additive model, at twice (matrix) and four times (array, public degrees) the native
budgets (`Upper.theorem_19_matrix_add`, `Upper.theorem_19_array_add` and their `_edges` forms). The
budgets of Theorem 19 are bounded by closed polylogarithmic forms with explicit constants
(`Upper.mcBudgetMatrix_le_closed`, `Upper.mcBudgetArray_le_closed`), and Theorem 19 is restated
through them (`Upper.theorem_19_matrix_closed`, `Upper.theorem_19_array_closed` and their `_edges`
and `_add` forms). Not formalized: the running-time bounds, and closed forms of the sparsifier's
budgets for general `ε` and `δ`; see [`FORMALIZATION_PLAN.md`](FORMALIZATION_PLAN.md).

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
prefixed `Upper.` are in `QuantumQueryProblems.MinimumCut.Upper` (modules
[`Upper/NearCuts`](../../QuantumQueryProblems/MinimumCut/Upper/NearCuts.lean),
[`Upper/Enumeration`](../../QuantumQueryProblems/MinimumCut/Upper/Enumeration.lean),
[`Upper/LearnMatrix`](../../QuantumQueryProblems/MinimumCut/Upper/LearnMatrix.lean),
[`Upper/LearnArray`](../../QuantumQueryProblems/MinimumCut/Upper/LearnArray.lean),
[`Upper/Compose`](../../QuantumQueryProblems/MinimumCut/Upper/Compose.lean),
[`Upper/Template`](../../QuantumQueryProblems/MinimumCut/Upper/Template.lean),
[`Upper/ReadAll`](../../QuantumQueryProblems/MinimumCut/Upper/ReadAll.lean),
[`Upper/Main`](../../QuantumQueryProblems/MinimumCut/Upper/Main.lean),
[`Upper/PaperOracles`](../../QuantumQueryProblems/MinimumCut/Upper/PaperOracles.lean) and
[`Upper/Closed`](../../QuantumQueryProblems/MinimumCut/Upper/Closed.lean); the unqualified
`shoreMin`, `IsMinCutAnswer`, `IsMinCutAnswerEdges`, `tmplCuts`, `tmplPart`, `listCut`,
`respShores`, `argMinOn`, `tmplOut` are in `Upper/Template` and `canonAnswer` in `Upper/ReadAll`); names
prefixed `Upper.Sparsifier.` are in modules
[`Upper/Sparsifier/Projection`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Projection.lean),
[`Upper/Sparsifier/Packing`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Packing.lean),
[`Upper/Sparsifier/Sampling`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Sampling.lean),
[`Upper/Sparsifier/Filter`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Filter.lean),
[`Upper/Sparsifier/LearnPacking`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/LearnPacking.lean)
and [`Upper/Sparsifier/Main`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Main.lean)
(which also holds `recWeight` and `IsSparsifierRecs`); `Upper.sparsify_matrix*` and
`Upper.sparsify_array*` are in
[`Upper/Sparsifier/Matrix`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Matrix.lean) and
[`Upper/Sparsifier/Array`](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Array.lean).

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
  `f` in `q` queries with error `ε` when `ComputesWithErrorOn A q read f ε`; the lower-bound
  endpoints hold for every finite workspace, every algorithm and every query count at error
  `1/3`, and their query-complexity forms bound `boundedErrorQQueryOn`. The upper bounds give one
  algorithm with a fixed query count, in the native value oracle and (Theorem 19) in the paper's
  oracles.
- The paper's oracles add the answer into the answer register: the matrix oracle XORs the
  weight, `|{u, v}⟩|b⟩ ↦ |{u, v}⟩|b ⊕ w(u, v)⟩`, and the array oracle acts on the valid slots
  `(v, i)`, `i < deg v`, by `|(v, i)⟩|x⟩|b⟩ ↦ |(v, i)⟩|x + σ(f_v(i)) mod N⟩|b ⊕ w(v, f_v(i))⟩`
  (`N` vertices, `σ` a bijection onto `{0, …, N − 1}`; the paper calls it `τ`). Both are the
  library's additive oracle over a finite abelian group `H` (`addOracleMat`,
  `AddComputesWithErrorOn`, `AddSolvesWithErrorOn`, `addQQueryOn`): on `matrixRead bin` with
  `H = (Z_2)^M`, and on the slot readings `orderedSlotRead enc G d` / `slotRead enc G nb d`
  (`ArraySlot n d`: the pairs `(v, i)` with `i < d v`, for public degrees `d`) with
  `H = Z_N × (Z_2)^M`, `enc u w = (σ u, bin w)`. The library simulates one additive query by two
  native ones with the same output distribution (`simAddAlg`), so every native lower bound holds
  for the paper's oracles with the constant doubled. Conversely the library simulates one native
  query by two additive ones (`simTransAddAlg`), which carries the matrix upper bounds over at twice
  the budget. The array upper bounds are proved for `arrayRead` (degree queries, a sentinel past
  the degree); with public degrees, every native array answer is a known constant or a decoding of
  one slot answer, which carries them over to the slot oracle at four times the budget (see
  Changes of proof). The library's model is at least as strong as the
  paper's: its index and answer registers have an idle state and a blank state that the oracle
  fixes, and an algorithm of the paper's model uses neither. This inclusion transfers lower
  bounds. The upper bounds are machine-checked in the library's additive model. In its algorithms
  built here the physical index may be idle, the physical answer is a group element (the blank
  answer has amplitude zero throughout), and the simulated native blank is a workspace label. Their
  implementation on [AL]'s literal registers at the same cost is described under Changes of proof
  (the gadget is checked, its assembly is not).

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
| Theorem 11 [BBHT98], bounded enumeration, `Õ(√(tN))` at success `9/10` | `Upper.enumUpTo`; `Upper.hasDual_enumUpTo` (dual of cost `8√(N(t+1))`); `Upper.exists_enum_alg` (`⌊8192(1 + 8√(N(t+1)))⌋` queries, error `1/16`); `Upper.theorem_11` (error `2^{-s}`, `4s` times the queries); `Upper.exists_alg_amplify` | Change of statement (stronger; see below) |
| Theorem 12 [DH96], minimum finding | the library's maximum-finding and composition duals (`hasDual_maxMap`, `HasDual.max'`, cost `24√q`), made into algorithms by the library's `exists_alg_of_hasDualOn` | Change of proof (see below) |
| Proposition 14, adjacency matrix, `O(n^{3/2}√τ)` queries, success `3/4` | `Upper.proposition_14_matrix` (`⌊57344 n√(nτ)⌋`, error `1/16`); `Upper.card_cutEdges_le` | Change of proof (no normalization; see below) |
| Proposition 14, adjacency array, `O(√(mnτ))` queries | `Upper.proposition_14_array` (`⌊286720 √(mnτ)⌋`, error `1/16`); `Upper.exists_arcEnum_alg` | Change of proof (see below) |
| Algorithm 4 and Lemma 18, LearnContraction | `learnContraction`; `Upper.learnContraction_matrix` (`⌊8192(1 + 8√(binom(n,2)(M+1)))⌋`), `Upper.learnContraction_array` (`⌊8192(1 + 8(√(n(2m+1)) + √((2m+1)(2M+1))))⌋`) | Change of statement (the cap; see below) |
| Algorithm 5 and Lemma 18, FindMaxWeight; the smallest weight in the proof of Theorem 19 | `maxWeight`, `minWeight`; `Upper.findMaxWeight_matrix`, `Upper.findMinWeight_matrix` (`⌊8192(1 + 24√binom(n,2))⌋`); `Upper.findMaxWeight_array`, `Upper.findMinWeight_array` (`⌊8192(1 + 24n)⌋`) | Explicit constant (matrix); change of statement (array; see below) |
| Algorithm 1 and Lemma 18, FindMinStar | `starMin`, `starMin_spec`, `starMin_least`; `Upper.findMinStar_matrix` (`⌊8192(1 + 48(n − 1)√n)⌋` queries, error `1/16`); `Upper.nzDegMark`, `Upper.decDeg`, `Upper.decDeg_enum`, `Upper.findMinStar_array` (`⌊8192(1 + 40√(n(2m + 1)))⌋` queries, error `1/16`, `m` public). These are query bounds; Lemma 18 also bounds the running time, which is not formalized. For the paper's error `1/20`, `Upper.exists_alg_amplify` with `s = 5` gives error `1/32` with `20` times the queries | Explicit constant (matrix); change of proof (array; see below) |
| Theorem 13 [AdW20], an `ε`-cut sparsifier with `Õ(n/ε²)` edges in `Õ(√(mn)/ε)` array or `Õ(n^{3/2}/ε)` matrix queries; the query part is proved (the running-time bounds are not formalized), by the forest packing of [CS], its Theorem "Learning the packing" (learning the canonical packing in `Õ(√(Nr))` queries, `r = k(n − 1)`) and its Theorems "The sparsifier on a table", "The sparsifier in the adjacency matrix" and "The sparsifier in the adjacency array" | `Upper.Sparsifier.canon`, `Upper.Sparsifier.recs`; `Upper.Sparsifier.learnPacking`, `Upper.Sparsifier.learnPacking_lift` (error `2^{−t}`, `packBudget N n k t` queries), `Upper.Sparsifier.packBudget_le` (`Õ(t√(Nr))` for `N, r ≥ 1`); `Upper.Sparsifier.tableCut`, `Upper.Sparsifier.recCut`, `Upper.Sparsifier.IsSlotSparsifier`, `Upper.Sparsifier.sparsifySlots` (error `δ`, `sparsBudget N n ε δ` queries, at most `sparsSize N n ε δ = L k (n − 1)` records), `Upper.Sparsifier.sparsBudget_le`; `recWeight`, `IsSparsifierRecs`, `Upper.sparsify_matrix` (`N = n(n − 1)/2`), `Upper.sparsify_array` (`sparsArrayBudget n m ε δ`), `Upper.sparsify_matrix_u3`, `Upper.sparsify_array_u3` (`ε = 1/100`, error `1/16`) | Change of statement (stronger lower bound, records, explicit budgets; the array with public `m`; see below); change of proof (see below) |
| Not in [AL]: the optimality, on tables, which may hold parallel edges, of the main result "Learning k maximum spanning forests" of [CS] (formal version Theorem "Learning the packing"), proved in [CS, Theorem "A lower bound for learning the packing"], which leaves simple graphs open for `k ≥ 2`; optimal up to logarithmic factors when `k(n − 1) > 0` | `Upper.Sparsifier.learnPacking_lower`, `Upper.Sparsifier.learnPacking_lower_slots` (`√(N k (n − 1))/341` queries at error `1/3`, for `2k(n − 1) ≤ N`, on every table over an alphabet with a letter of nonpositive weight and, for any two distinct vertices, a letter of positive weight with those endpoints); the hard tables, stars with `k` parallel copies of each edge, one choice of slot per block (`Upper.Sparsifier.hardTab`, `Upper.Sparsifier.canon_hardTab`, from `Upper.Sparsifier.mem_packing_of_star`); the adversary matrix of `k(n − 1)` independent searches among `⌊N/(k(n − 1))⌋` slots (`Upper.Sparsifier.hamGamma`, `Upper.Sparsifier.hamGamma_norm_ge`, `Upper.Sparsifier.hamGamma_mask_le`, `Upper.Sparsifier.learnPacking_lower_core`) | Addition (proved from an explicit adversary matrix, as in [CS]; not stated in [AL]) |
| Algorithm 6, line 5, and Theorem 17: `T = {X : \|X\|, \|X̄\| ≥ 2, w_H(Δ(X)) ≤ (1 + ε)λ(H)}`, `P = atoms(T)` | `shoreMin`, `tmplCuts` (threshold `1 + 3/100`), `tmplPart`; `Upper.mem_tmplCuts_of_isMinShore`, `Upper.tmplCuts_subset_nearCuts` (`T ⊆ nearCuts G (1/10)`), `Upper.crossingEdges_atoms_subset`, `Upper.card_crossingEdges_tmplPart_le` (at most `⌊100τn⌋` crossing edges) | Change of statement (threshold `1 + 3ε`; see below) |
| Algorithm 6, lines 7–8: `λ(G')`, the comparison with the star, the lifted shore | `listCut`, `respShores`, `argMinOn`, `tmplOut`; `Upper.listCut_crossingEdges`, `Upper.tmplOut_correct` | Change of proof (the shores of `G'` as the shores respecting `P`; see below) |
| Theorem 17 | `Upper.theorem_17_exact` (correct subroutine outputs give `λ(G)` and a minimum-cut shore); `Upper.solves_seq`; `Upper.theorem_17` (any oracle; error `1/16` per subroutine, `3/16` in all; the sum of the budgets) | Change of statement (no FindMaxWeight, error `1/16` per subroutine, `n ≥ 2`; see below); change of proof (see below) |
| Theorem 19, the value and the shores, `Õ(n^{3/2}√τ)` matrix and `Õ(√(mnτ))` array queries, success `3/4` | `IsMinCutAnswer`; `Upper.mcBudgetMatrix`, `Upper.mcBudgetArray`; `Upper.theorem_19_matrix` (`min(mcBudgetMatrix n τ, binom(n,2))`, error `1/4`), `Upper.theorem_19_array` (`min(mcBudgetArray n m τ, n + 2m)`, error `1/4`, `m` public; `Õ(√(mnτ))` for `m ≥ 1`), `Upper.theorem_19_array_zero` (`m = 0`: no query, no error) | Change of statement (explicit budgets and read-all caps, `τ` public, `n ≥ 2`; see below); change of proof (no normalization; see below) |
| Theorem 19 and Proposition 14, the cut edges of a minimum cut | `IsMinCutAnswerEdges`, `IsMinCutAnswerEdges.isApproxCutEdges`; `Upper.solves_append_cutEdges`; `Upper.theorem_19_matrix_edges` (adds `⌊57344 n√(nτ)⌋`), `Upper.theorem_19_array_edges` (adds `⌊286720 √(mnτ)⌋`), `Upper.theorem_19_array_edges_zero` (`m = 0`: no query, no error) | Change of statement (as for Theorem 19) |
| §2.3 and Theorem 19, the paper's oracles | `Upper.slotLift`, `Upper.slotPos`, `Upper.arrayRead_eq_slotLift`; `Upper.realizes_posLift`, `Upper.solves_slot_of_solves_array`, `Upper.addSolves_slot_of_solves_array`; `Upper.theorem_19_matrix_add`, `Upper.theorem_19_matrix_edges_add` (twice the native budget), `Upper.theorem_19_array_add`, `Upper.theorem_19_array_edges_add` (public degrees, `m ≥ 1`, four times the native budget), `Upper.theorem_19_array_add_zero`, `Upper.theorem_19_array_edges_add_zero` (`m = 0`: no query); `Upper.isMinCutAnswerEdges_edgeless`; on [AL]'s registers: `Upper.paperQuery`, `Upper.paperControl`, `Upper.paperControl_bijective`, `Upper.paperQuery_gadget` | Change of statement (public degrees; see below); change of proof (see below) |
| Theorem 19, the `Õ` bounds in closed form | `Upper.mcClosedMatrix`, `Upper.mcClosedArray`; `Upper.mcBudgetMatrix_le_closed` (`470000 n^{3/2}√τ + 5.5·10¹⁰ n^{3/2} λ⁴(8 + log₂ λ)²`, `λ = log₂ n + 3`, `n ≥ 2`, `τ ≥ 1`), `Upper.mcBudgetArray_le_closed` (`1.7·10⁶ √(mnτ) + 1.2·10¹¹ √(mn) μ⁴(9 + log₂ μ)²`, `μ = log₂ n + 4`, `1 ≤ m ≤ binom(n,2)`); `Upper.card_edges_le_choose`; `Upper.theorem_19_matrix_closed`, `Upper.theorem_19_array_closed`, their `_edges` forms (plus `57344 n^{3/2}√τ`, `286720 √(mnτ)`) and `_add` forms (times `2` and `4`) | Explicit constants (see Constants) |
| Lemma 18, the trivial cases (`τ ≥ n`, `m < n`): read the whole input | `canonAnswer`, `canonAnswer_spec`; `Upper.readAll_matrix` (`binom(n,2)` queries, no error), `Upper.readAll_array` (`n + 2m` queries, no error) | Change of proof (see below) |

## Changes of statement

- **The sparsifier (Theorem 13, Definition 7).** Definition 7 asks for
  `(1 − ε) w(Δ_G(X)) ≤ w'(Δ_H(X)) ≤ (1 + ε) w(Δ_G(X))` on shores; `IsSparsifierRecs` asks for
  `w(Δ_G(S)) ≤ (1 + ε) w'(Δ_H(S))` and `w'(Δ_H(S)) ≤ (1 + ε) w(Δ_G(S))` for every `S` (zero cuts
  included), which is stronger since `1/(1 + ε) ≥ 1 − ε`. `H` is given explicitly as records
  `(e, c, ℓ)`: an edge `e` of `G`, the code `c` of its weight and an exponent `ℓ`, so `H` gives `e`
  the weight `2^ℓ w(e)`; no edge is recorded twice, and there are at most
  `sparsSize N n ε δ = L k (n − 1)` records, with `L = O(log(N/δ))` and
  `k = O(L² ε⁻² log(nNL/δ))` (the `Õ(n/ε²)` of [CS]). The error is any `0 < δ ≤ 1` and the query
  budgets are explicit functions (`sparsBudget`, `sparsArrayBudget`; `sparsBudget_le` displays the
  factors), with no closed polylogarithmic envelope derived for general `ε` and `δ` (the
  instances used by Theorem 19 are bounded in closed form in `Upper/Closed`). In the adjacency
  array the number of edges `m` is public, as in Proposition 14 and in [CS, Theorem "The sparsifier
  in the adjacency array"] ([CS, Remark "Unknown number of edges"] learns it from the degrees, with
  doubling capacities, a step that is not formalized); with `m = 0` the budget still charges the
  degree stage.

- **Rational weights.** The paper's weights are real numbers given in binary fixed point. Here
  they are rationals, which contain every fixed-point weight exactly; the oracles read a weight
  through an arbitrary code, so the encoding is left open.
- **Oracles.** In `Main`, one query returns a whole weight (matrix) or a neighbour with its
  weight (array) in the library's value oracle; `PaperOracles` restates every lower-bound endpoint
  for the paper's additive oracles (see the model), and `Upper/PaperOracles` restates Theorem 19
  for them. Every per-algorithm bound holds for every code and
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
- **Upper bounds on finite promise families.** Each upper bound is stated for an arbitrary finite
  family `X` of inputs (graphs `G x` on `Fin n`, with valid neighbour tables and a public number
  `m` of edges in the array model). It gives one algorithm on a finite workspace with a fixed
  number of queries and error at most `1/16` on every `x ∈ X` (Theorem 17: `3/16`; Theorem 19:
  `1/4`). The budget depends only on `n`, `m`, `τ` and the caps, not on `X`, the alphabet or the
  code, so taking `X` to be all graphs whose weights satisfy `dec (code w) = w`, with the other
  promises of the theorem, gives one algorithm for all of them. The algorithm knows a decoder
  `dec` with `dec (code w) = w` for every weight of every input.
- **Theorem 11, stronger.** The marked positions are returned with their letters, the marking is
  any predicate of position and letter, and the cost at constant error has no logarithmic
  factor: `⌊8192(1 + 8√(N(t+1)))⌋` queries at error `1/16` against the paper's `Õ(√(tN))` at
  success `9/10`; error `2^{-s}` costs `4s` times as much. Every `t`, including `t = 0` and
  `t ≥ N`, is allowed. Proposition 14 needs the bound without the logarithm.
- **The cap of LearnContraction.** Algorithm 4 returns `G' = Contract(G, P)` when `G'` has at most
  `M` edges. Lemma 18 enumerates the edges of `G` whose endpoints lie in different blocks, so the
  cap has to count those (`crossingEdges`; see "Contractions"), and the marked entries are the
  crossing edges of positive weight, not all edges of `G`. `learnContraction` returns the crossing
  edges with their weights, or `none` beyond `M` of them; `G'` follows without queries.
- **Extreme weights in the adjacency array.** Maximum finding searches over all `n²` neighbour
  slots,
  `⌊8192(1 + 24n)⌋` queries, where Lemma 18 claims `Õ(√m)` (over `m` numbers whose positions the
  algorithm does not know without the degrees). This is `O(√(mn))` when `m ≥ n/2`; when
  `m < n/2` some vertex is isolated and the minimum cut is `0`, which the final algorithm can
  detect without the extremes.
- **The output of FindMinStar.** `starMin` returns `d_min` with the least vertex attaining it, a
  function of the graph; the paper allows any minimizer.
- **The threshold of line 5.** Algorithm 6 takes `T = {X : |X|, |X̄| ≥ 2, w_H(Δ(X)) ≤ (1 + ε)λ(H)}`,
  but the proof of Theorem 17 shows only `w_H(Δ(X)) ≤ (1 + ε)/(1 − ε) · λ(H) ≤ (1 + 3ε)λ(H)` for a
  non-star minimum cut `X` of `G`, which the printed threshold may exclude. `tmplCuts` uses
  `1 + 3ε`, `ε = 1/100`. The sparsifier preserves every cut within `1 + ε` both ways
  (`IsSparsifierRecs`), so a non-star minimum cut is in `T` (`(1 + ε)² ≤ 1 + 3ε`;
  `Upper.mem_tmplCuts_of_isMinShore`), and every `X ∈ T` has
  `w(Δ(X)) ≤ (1 + ε)²(1 + 3ε)λ(G) ≤ λ(G) + d/10` (`Upper.tmplCuts_subset_nearCuts`). Lemma 2 with
  `η = 1/10` then bounds the crossing edges of `P` by `68τn/(9/10)² ≤ 100τn` (as
  `68/(9/10)² < 100`), applied with the weight bound `τa`, `a` the least positive weight (every
  weight is at most `τa`, which need not be the largest weight).
- **Theorems 17 and 19: the subroutines and the error.** The printed Algorithm 6 makes five calls,
  each with error `1/20`: FindMinStar, FindMaxWeight, Cut-Sparsifier and LearnContraction query
  `G`, and LearnCutAtoms (line 5) reads `H`. Here `τ` is a public bound on the ratio of positive
  weights, as in Proposition 14, so the cap `⌊100τn⌋` of LearnContraction is public: Algorithm 6
  runs without FindMaxWeight (line 2) and Theorem 19 without normalizing the weights. The atoms of
  line 5 are computed exactly from `H` (`tmplPart`), with no error. The three remaining calls err
  with probability at most `1/16` each, so Algorithm 6 errs with probability at most `3/16`, and
  `1/4` with Proposition 14 for the cut edges. The results are stated for `n ≥ 2`; with fewer
  vertices there is no shore.
- **Theorem 19: explicit budgets and read-all caps.** The bound is the smaller of the budget of
  Algorithm 6 and the read-all cap. In the matrix,
  `mcBudgetMatrix n τ = ⌊8192(1 + 48(n − 1)√n)⌋ + sparsBudget(binom(n,2), n, 1/100, 1/16) +
  enumBudget(binom(n,2), ⌊100τn⌋)` and the cap is `binom(n,2)`; in the array,
  `mcBudgetArray n m τ = ⌊8192(1 + 40√(n(2m + 1)))⌋ + sparsArrayBudget(n, m, 1/100, 1/16) +
  arrayBudget(n, m, 2⌊100τn⌋)` and the cap is `n + 2m`. These budgets are `Õ(n^{3/2}√τ)` and, for
  `m ≥ 1`, `Õ(√(mnτ))`, with the closed forms of `Upper/Closed` (see Constants). Both array
  budgets are positive for every `m`; for the edgeless case `m = 0`,
  `Upper.theorem_19_array_zero` and `Upper.theorem_19_array_edges_zero` return `(0, {0})` (and no
  edge) with no query, as the plan specifies. The caps replace the trivial cases of Lemma 18 (`τ ≥ n`, and `m < n` in the array).
- **Theorem 19 for the paper's array oracle: public degrees.** The paper models only the slot
  queries quantumly and lets the algorithm read the `n` degrees classically first ("our upper bounds
  are larger than `n`"). The slot oracle's query set `ArraySlot n d` depends on the degrees, so
  `Upper.theorem_19_array_add` takes the degrees `d` as public, as the paper's lower bound does, and
  gives one slot algorithm for every `d`; the `n` classical degree queries are not counted. The
  slot answers are decoded by any `de` with `de (enc u w) = (u, w)` for every weight of every input
  (for the paper's `enc u w = (σ u, bin w)`, `de h = (σ⁻¹ h.1, dec h.2)`), and the native
  algorithm's alphabet is `H` itself with the code `enc v₀`. The theorems for `m ≥ 1` take a slot
  from any input of the family (an empty family is answered by a constant without queries);
  `m = 0` is separate (no query).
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
- **Bounded enumeration by a prediction tree.** The paper repeats quantum search with a
  decreasing schedule and boosts each search by `Θ(log N)` repetitions. Here the classical scan
  that reads the positions in order, predicts every letter to be unmarked and stops at the
  `(t + 1)`-st marked letter (`Upper.scanTree`) has at most `N` visits and at most `t + 1`
  mispredictions, so the library's prediction-tree dual (`PredTree.hasDual_eval_layered'`) gives
  `enumUpTo` an adversary dual of cost `8√(N(t+1))`, and the library's uniform extraction an
  algorithm with `⌊8192(1 + c)⌋` queries at error `1/16`. Plurality amplification, run on the
  finite range of the output, gives error `2^{-s}`. In the adjacency array two scans run as two
  layers: the `n` degrees, predicted `0` and stopped beyond `2m` nonzero ones, and then the at most
  `2m` slots `(v, i)` with `i < deg v`.
- **Proposition 14 without normalization.** The paper first finds the extreme weights to
  normalize them. The count `|Δ(S)| ≤ (n − 1)τ` holds for the ratio `τ` directly
  (`Upper.card_cutEdges_le`): every cut edge weighs at least the lightest one, `a`, and
  `w(Δ(S)) ≤ w(Δ({v})) ≤ (n − 1)τa`. Bounded enumeration with cap `⌊(n − 1)τ⌋` (matrix) or
  `2⌊(n − 1)τ⌋` marked arcs (array, each cut edge seen from both endpoints) returns the cut.
- **Minimum finding and composition.** FindMinStar in the adjacency matrix
  (`Upper.findMinStar_matrix`) and the extreme weights use the library's adversary duals for
  maximum finding (cost `24√q`, over any finite linear order) and for composition with shared
  inputs (`HasDual.max'`). A weighted degree is a function of `n − 1` matrix entries (dual cost
  `2(n − 1)`), so the minimum star has a dual of cost `48(n − 1)√n`. FindMinStar in the adjacency
  array uses the weighted maximum-finding dual instead (`HasWeightedDual.composeShared`, cost
  `16√(∑ c_v²)`); see the next item.
- **FindMinStar in the adjacency array** (`Upper.findMinStar_array`). Lemma 18 reads the degrees
  and runs minimum finding separately in dyadic degree buckets. Here a single adversary dual does
  the whole job, so there is one extraction at error `1/16` and no union bound over buckets.
  - The descriptor is bounded enumeration of the nonzero degrees, cap `2m`, over the `n` degree
    queries (dual cost `8√(n(2m + 1))`), shared with the sparsifier's array adapter
    (`Upper.decDeg`).
  - When every decoded degree `d v` lies in `[1, n]` and they sum to at most `2m`, the branch is one
    maximum finding over the vertices. The order is the dual lexicographic order of (the weighted
    degree read from the slots `i < d v`, the label). It uses the library's weighted
    maximum-finding dual (cost `16√(∑ c_v²)`) with `c_v = 2 d v`, so the cost is
    `32√(∑ d v²) ≤ 32√(2mn)`. Other descriptors get a constant branch.
  - The library's adaptive call (`HasDual.adaptiveCall`) charges `8√(n(2m + 1)) + 32√(2mn)` for
    the joint output.
  - If some degree is `0`, the answer is `(0, least isolated vertex)`, computed without further
    queries.
  - There is no logarithmic factor.
- **Learning the packing with independent coins.** As in [CS, Section "Learning the forests"], a
  table of coins `c : Fin b × ι → Bool` fixes all halvings at once: level `ℓ` keeps the slots
  whose first `ℓ` coins are heads (`Upper.Sparsifier.lvl`).
  Toggling one slot's level-`ℓ` coin pairs "marked at level `ℓ`" with "in the packing of level
  `ℓ + 1`", by the filter identity (`Upper.Sparsifier.canonOn_insert`), so the expected number of
  marks per level is at most `r = k(n − 1)` and Markov bounds overflow
  (`Upper.Sparsifier.coinProb_marks_gt_le`; [CS, Lemma "Few marks"]). Each level's packing is
  rebuilt from the packing of the level below and the marks (`Upper.Sparsifier.canonOn_recover`).
  The constants are those of [CS, Theorem "Learning the packing"]: `b = ⌊log₂ 64N⌋ + 1` levels,
  caps `min(N, 64br)`, per-call error `2^{−s}` with `s = ⌊log₂ 64b⌋ + 1`, so an attempt errs with
  probability at most `3/64`, and `4t` attempts with a plurality vote give error `2^{−t}`.
- **The rounds** ([CS, Section "The sparsifier"], `Upper.Sparsifier.sparsifySlots`).
  As in [CS], the coins of all `L` rounds are drawn in advance (`ξ : Fin L × ι → Bool`, a
  mixture over coin tables), and a slot active in round `ℓ` carries `2^ℓ` times its weight. Each
  round's packing call is `learnPacking_lift` on the table recoded by `(i, s) ↦ (i, s, i ∈ act)`,
  which blanks the inactive slots through their weight. A round fails with probability at most
  `ρ = δ/(4L)` for each fixed history: the active slots depend only on the earlier rows of `ξ`, and
  the map `(ξ, c) ↦ (ξ with row ℓ replaced by c, the old row ℓ of ξ)` is an involution of pairs
  of a coin table and a spare row (a counting form of conditioning: it re-draws row `ℓ` alone), so
  the one-round lemma applies. The potential (records so far plus active slots) moves by a factor in
  `[1 − η, 1 + η]` per round, `η = ε/(2L)`; then `(1 − η)^L ≥ 1 − ε/2 ≥ 1/(1 + ε)` and, by
  `(1 + η)(1 − η) ≤ 1`, `(1 + η)^L ≤ 1/(1 − ε/2) ≤ 1 + ε`. Parameters
  `L = ⌊log₂ ⌈4N/δ⌉⌋ + 1`, `k = ⌈4η⁻² ln(4nN²/ρ)⌉` and packing error
  `2^{−t} < δ/(4L)`, as in [CS]; round failures, packing errors and surviving slots each cost at most
  `δ/4`.
- **The two models.** The matrix slots are the pairs. In the adjacency array the degrees are found
  first by bounded enumeration over the `n` degree queries (cap `2m`, error `δ/2`), the `2m` list
  positions are numbered by a fixed bijection with `Fin (2m)`, and
  each edge is kept at its smaller endpoint (the
  reverse entry is a blank), as in [CS]; the slot algorithm then reads list positions through
  `Realizes.reindex`.

- **Composition (Theorem 17).** The subroutines run in sequence: FindMinStar, the sparsifier, and
  LearnContraction with the partition of line 5 computed from the sparsifier. Each call is selected
  by the earlier outputs (`Upper.solves_seq`: the library's adaptive composition `Realizes.bind`,
  after the first output is corestricted to the finite set of values its readout takes), and its
  guarantee holds conditionally on them, so the errors add. Lines 4–5 and 7–8 are free
  post-processing (`Upper.theorem_17_exact`).
- **The minimum cut of the contraction.** Lines 7–8 compute `λ(G')` as the least cut over the
  shores of `G` that respect `P` (`respShores`), which are exactly the lifts of the shores of `G'`;
  on them the learned crossing edges give the cut weight of `G` (`Upper.listCut_crossingEdges`).
  The star is returned when it is at most this minimum, or when `P` has one block. If
  `λ(G) < d`, every minimum cut is non-star, so it is in `T` and respects `P`; otherwise the star
  is a minimum cut (`Upper.tmplOut_correct`).
- **Read-all caps.** The adjacency matrix determines the graph, so the library's read-all algorithm
  returns the answer exactly with `binom(n,2)` queries. In the adjacency array the degrees are read
  exactly (`n` queries), then the `2m` filled slots of those degrees, numbered by a bijection with
  `Fin (2m)` (`Realizes.reindex`); two graphs with the same degrees and the same filled slots are
  equal, so the slots determine the answer.
- **The cut edges.** Proposition 14 runs on the shore found by Algorithm 6 (applied to the inputs
  for which that shore is a minimum-cut shore), with its error added
  (`Upper.solves_append_cutEdges`).
- **Theorem 19 for the paper's oracles.** The matrix oracle is the additive oracle on
  `matrixRead bin`: the native theorem with the alphabet `H` and the code `bin`, then the library's
  two-query simulation of a native query (`simTransAddAlg`). The array oracle answers only the
  valid slots, `enc u (w(v, u))` at the slot `(v, i)` holding `u`. With the public degrees `d` and a
  decoder `de (enc u w) = (u, w)`, the native array reading with the code `enc v₀` is recovered
  position by position (`Upper.arrayRead_eq_slotLift`): a degree query answers `d v`, an empty
  slot answers `none`, and a filled slot decodes its slot's answer (`Upper.slotLift`,
  `Upper.slotPos`). A
  native algorithm runs on the slots by the library's section lookup with the lookup also
  controlled on the index register, so that the lift may depend on the position (query,
  controlled transposition, query: `Upper.realizes_posLift`; the library's `AlphabetSimulation`
  has a position-independent lift), and a reindexing of the queries (`Realizes.reindex`); then on
  the additive oracle by `simTransAddAlg`: four additive queries per native query
  (`Upper.addSolves_slot_of_solves_array`). With `m = 0` there is no slot, and the answer
  `(0, {0}, ∅)` costs no query.
- **On [AL]'s registers.** These theorems are machine-checked in the library's additive model,
  whose basis has an idle index and a blank answer; the library's simulation keeps the simulated
  native index, which may be idle, in the index register, keeps the physical answer a group
  element, and holds the simulated native blank in the workspace. [AL]'s registers hold a valid
  index and an element of `H` in every basis state (`Upper.paperQuery`). The same budgets hold
  there by the same two queries per native query, applied to the native algorithm: keep the
  simulated native registers in the workspace, set the physical index to the simulated index (a
  fixed valid index when it is idle; for the array a slot, which exists when `m ≥ 1` and the
  promise family is nonempty; an empty family is answered by a constant without queries) and the
  physical answer to `0`; query, negate the physical answer and, unless the simulated index is
  idle, transpose `⊥ ↔ c` in the simulated answer register (`Upper.paperControl`, a basis
  permutation independent of the input, `Upper.paperControl_bijective`), and query again. The
  physical answer returns to `0` and the simulated registers have undergone one native query
  (`Upper.paperQuery_gadget`, checked on every basis state). The assembly of the gadget into a theorem about an algorithm model on [AL]'s
  registers is not formalized.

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
- Theorem 17, line 5: `(1 + 1/100)² = 1.0201 ≤ 1 + 3/100`, `(1 + 1/100)²(1 + 3/100) = 1.050703 ≤
  1 + 1/10`, and Lemma 2 at `η = 1/10`: `68/(9/10)² = 6800/81 < 100`. Errors: `3 · 1/16 = 3/16`
  for Algorithm 6, `4 · 1/16 = 1/4` with Proposition 14.
- Theorem 19 for the paper's oracles: `2 ·` the native budget (matrix), `4 ·` the native budget
  (array: `2` for the section lookup, `2` for the additive simulation), the same errors.
- Theorem 19 in closed form (`Upper/Closed`; for all `n ≥ 2`, `τ ≥ 1`). Matrix, with
  `N = binom(n,2)`, `λ = log₂ n + 3`: the sparsifier's rounds and packing levels `L = b ≤ 2λ`, its
  confidence and amplification `t, s ≤ 8 + log₂ λ`, its forests `k ≤ 2662401 λ³` (from
  `k ≤ 16L²/ε² · ln(256 n N² L) + 1`, `256 n N² L ≤ (8n)⁶` and `6 ln 2 ≤ 4.16`), and
  `√(N(64bk(n − 1) + 1)) ≤ 18461 λ² √(Nn)`, `√(Nn) ≤ 0.7072 n^{3/2}`; FindMinStar
  `≤ 8192 + 393216 n^{3/2}` and LearnContraction `≤ 8192 + 465961 n^{3/2}√τ`. Array, with
  `N = 2m`, error `1/32`, `μ = log₂ n + 4` (`log₂ m ≤ 2 log₂ n − 1` as `m ≤ binom(n,2)`): here the
  rounds exceed the packing levels, `b < L ≤ 2μ` (`L = b + 1`), with `t, s ≤ 9 + log₂ μ`,
  `k ≤ 2662401 μ³` (from `2048 n m² L ≤ (16n)⁶`) and `√(2mn) ≤ 1.41422 √(mn)`; FindMinStar, the
  degree stage and LearnContraction together cost at most
  `212992 + 3405454 √(mn) + 1609565 √(mnτ)`, the last term from LearnContraction's
  `√((2m + 1)(2⌊100τn⌋ + 1))` (its enumeration cap is `2⌊100τn⌋`). So the first summand of each closed form is the `τ`-dependent part of
  LearnContraction, and the rest of LearnContraction is absorbed by the second summand. A
  numerical evaluation of the exact budgets (outside Lean) puts them within `0.99` (matrix) and
  `0.94` (array) of the closed forms at the worst sampled points up to `n ≈ 2²⁰⁰`. At `τ = 1` on
  the grid `n = 2^e`, the matrix budget and its closed form fall below `binom(n,2)` from
  `e = 147`; with `m = binom(n,2)` the array budget falls below `n + 2m` from `e = 146` and its
  closed form from `e = 147`; for sparse arrays the exact budget is much smaller (with `m = 1`
  below `n + 2` from `e = 45`, its closed form from `e = 148`), and with `m = n` neither falls
  below `3n`.
- Uniform extraction: a dual of cost `c` gives `⌊8192(1 + c)⌋` queries at error `1/16` (the
  library's constant `8192`).
- Proposition 14, matrix: with `N = binom(n,2) ≤ n²/2` and `t = ⌊(n − 1)τ⌋`, `t + 1 ≤ nτ`, so
  `8√(N(t + 1)) ≤ 6n√(nτ)`; with `1 ≤ n√(nτ)`, `8192(1 + 8√(N(t + 1))) ≤ 57344 n√(nτ)`.
- Proposition 14, array (`m ≥ 1`; with `m = 0` there is no edge and no query): with
  `t = 2⌊(n − 1)τ⌋`, `n(2m + 1) ≤ 3mn` and `(2m + 1)(t + 1) ≤ 6mnτ`, and `8(√3 + √6) ≤ 34`,
  `8192(1 + 8(√(n(2m + 1)) + √((2m + 1)(t + 1)))) ≤ 286720 √(mnτ)`.

## Checks

- `Test/MinimumCutAxioms.lean`: every declaration of the twenty-nine modules under
  `QuantumQueryProblems/MinimumCut/` depends only on `propext`, `Classical.choice` and
  `Quot.sound`, with pins of the results above.
- `Test/MinimumCutEndpoints.lean`: the endpoints restated in full (promises expanded), each
  proved by the corresponding theorem.
