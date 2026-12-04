# Minimum cut quantum query formalization plan

> **Historical working plan.** Written before and during the formalization and kept as a
> record; it is not maintained, so statuses, dates and file names in it may be out of date. For
> what is formalized, see [`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md).

Prepared 2026-11-18. Status (2026-11-18): the lower bounds (MC0 shared layer, MC1, MC2) are
proved: Theorem 27, Lemma 28, Lemma 30, Theorem 29 and Corollary 31, with the statements approved
at `043f81e` (see [Lower-bound statements](#lower-bound-statements-for-review) for the decisions
they fix, and [`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md)). Status (2026-11-19): the
same endpoints are proved for the paper's XOR and modular-addition oracles (`Lower/PaperOracles.lean`,
statements approved at `d736018`), through the library's additive oracle and its two-query
simulation (library `0214083`). Status (2026-11-19): upper bound started. U1 is done: Lemma 2
with the constant `68`, Claim 15 in its integer form, Claim 16, and the crossing-edge count for
weights at least `1` (`Contraction.lean`, `Upper/NearCuts.lean`), ported from an earlier
real-weighted formalization. Of MC3, the corrected cut-preservation inclusions remain, for U4:
every non-star minimum-cut shore of `G` belongs to `T_H` (the optimum survives), `T_H` is
included in `nearCuts G (1/10)` (the edge budget), crossing edges under refinement of partitions
(refinement of atoms under inclusion of families is `Upper.AL.atomise_refines`), and lifting a
quotient shore with its cut weight, the one-block case separately. Status (2026-11-20): U2 is done:
bounded enumeration (Theorem 11) without a logarithmic factor at constant error, from the library's
prediction-tree dual (`Upper/Enumeration.lean`); Proposition 14, LearnContraction, the extreme
weights and FindMinStar in both models (`Upper/LearnMatrix.lean`, `Upper/LearnArray.lean`).
Status (2026-11-20): U4's MC7 is done: MC3's preservation inclusions (every non-star minimum-cut
shore of `G` is in `T_H`, `T_H ⊆ nearCuts G (1/10)`, crossing edges under refinement, lifting a
quotient shore with its cut weight; `Upper/Template.lean`), Theorem 17 for any oracle and Theorem 19
in both models, for the value with a shore and with its cut edges, with the read-all caps
(`Upper/Compose.lean`, `Upper/ReadAll.lean`, `Upper/Main.lean`). Status (2026-11-20): MC8 is done:
Theorem 19 for the paper's additive oracles, at twice the native budget for the matrix XOR oracle
and four times for the array slot oracle with public degrees (`Upper/PaperOracles.lean`).
Status (2026-11-21): the library is pinned at `aeaa801` (its `main` after PR #12);
`exists_alg_of_hasDualOn` and `exists_alg_amplify`, first proved in `Upper/Enumeration.lean`, now
come from the library (`Quantum/DualAlgorithm.lean`, library PR #11) and the local copies are
deleted. Status (2026-11-21): MC9 is done: the budgets of Theorem 19 in closed polylogarithmic form with
explicit constants, `mcBudgetMatrix n τ ≤ 470000 n^{3/2}√τ + 5.5·10¹⁰ n^{3/2} λ⁴(8 + log₂ λ)²`
(`λ = log₂ n + 3`) and `mcBudgetArray n m τ ≤ 1.7·10⁶ √(mnτ) + 1.2·10¹¹ √(mn) μ⁴(9 + log₂ μ)²`
(`μ = log₂ n + 4`, `1 ≤ m ≤ binom(n,2)`), for all `n ≥ 2`, `τ ≥ 1`, and Theorem 19 restated
through them in both models and for the paper's oracles (`Upper/Closed.lean`).

Formalize the query upper bounds of Theorem 19 and Proposition 14, and the lower
bounds of Theorem 29 and Corollary 31, in Simon Apers and Troy Lee, *Quantum
complexity of minimum cut*. Cover both adjacency matrices and adjacency arrays,
and distinguish computing the value, returning a shore, and listing the cut edges.
The central upper-bound dependency is a quantum algorithm for cut sparsification;
it is not currently provided by `QuantumQueryComplexity`.

The recommended order is to establish the graph and oracle interfaces, finish the
lower bounds, and then complete the upper bound through the weighted contraction
lemma and a constant-accuracy sparsifier. Audit the sparsification dependencies
early: they are the largest part of this project. The time bounds of Theorem 5,
the efficient atom computation in Section 5, and Appendix A are outside this query
formalization. Atoms and minimum cuts of an explicitly learned graph may be
computed by exhaustive finite search without further input queries.

## Source and repository baseline

All paper numbers and pages refer to a 33-page PDF of the paper, whose SHA-256 is
`eea54fe61f29ddc70344dc2b1a75e74ba2d0cae18fa601dc440c6e04bda7169a`.
The [arXiv entry](https://arxiv.org/abs/2011.09823) identifies the paper; that
PDF is the authority for the numbering and statement discrepancies below. Its
result numbers are those of
[arXiv:2011.09823v4](https://arxiv.org/abs/2011.09823v4); v2 and v3 number some
results differently.

The inspected repository is `quantum-query-problems` at
`982eae0b3e5bd8e3c2d7e19b9beac8a6bb97f943`. Its dependency is
`QuantumQueryComplexity` at `df7f2e8199bd845a35a4200e0c74d964ec6b02b8`, with Lean
`v4.35.0-rc2` and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
Follow the [repository conventions](../../README.md): one Lake target per problem,
explicit constants, paper correspondence, full endpoint checks, and an axiom audit
allowing only `propext`, `Classical.choice`, and `Quot.sound`.

All new module and theorem names below are proposals. Formulas are mathematical
contracts, not checked Lean declarations.

## Required theorem contracts

Use a new `MinimumCut` Lake target rooted at `QuantumQueryProblems.MinimumCut`.
Write `n` for the actual vertex count, `m` for the number of positive undirected
edges, `τ ≥ 1` for a promised upper bound on the positive edge-weight ratio, and
`L(n) = 1 + ln(n + 1)`. The upper bounds must use one finite-workspace algorithm
chosen before the unknown graph and, for arrays, before its neighbor orderings.
Initially state the public results for `n ≥ 2`.

| Proposed endpoint | Required conclusion |
| --- | --- |
| `Upper.theorem_19_matrix` | With probability at least `3/4`, return both `λ(G)` and a nontrivial minimum-cut shore, using at most `⌈C n^(3/2) √τ L(n)^K⌉` matrix queries. Also provide the exact read-all cap `binom(n,2)`. |
| `Upper.theorem_19_array` | The same output and success with at most `⌈C √(mnτ) L(n)^K⌉` array queries, counting degree queries. State the initial theorem for a fixed, known edge count `m`; handle sparse inputs as described below. Also provide the read-all cap `n + 2m`. |
| `Upper.proposition_14` | Given a minimum-cut shore, list its positive edges with success at least `3/4` in `C n^(3/2) √τ` matrix queries or `C √(mnτ)` array queries. This query bound has no logarithmic factor. Compose with Theorem 19, reallocating error, for the full edge-output upper bound. |
| `Lower.theorem_29_value` | A dense hard family with weights in `{1,τ}` requires `c n^(3/2) √τ` ordered-array queries to output the value with error at most `1/3` on every input. Here the paper's size parameter is within constant factors of the actual vertex count. |
| `Lower.theorem_29_shore` | The same lower bound for returning any minimum-cut shore, accepting either orientation. This needs its own reduction. |
| `Lower.theorem_29_edges` | For each fixed approximation factor `α ≥ 1`, listing the edges of any `α`-approximate minimum cut requires `c_α n^(3/2) √τ` ordered-array queries, for an explicit parameter threshold. Constants may depend on `α`. |
| `Lower.corollary_31` | Transfer these bounds to ordinary arrays; obtain at least `c n^(3/2) √τ / L(n)` for matrices, as stated in the detailed corollary. The direct matrix reduction below is a proposed strengthening that removes this logarithmic loss. |

The hard family's unweighted instance `τ = 1` is required. The array lower bound
is for dense graphs; it does not establish a matching lower bound for every
individual pair `(n,m)`. The approximation lower bound concerns **listing edges**,
not approximating just the value or returning an approximate shore.

Give operational bounds for every correct algorithm and finite workspace, then
derive `qQueryOn` corollaries for the value function. Use
`SolvesWithErrorOn` for shore and edge relations; do not replace these by the harder
task of returning a particular canonical solution. A relational complexity
abbreviation can be added if useful, with a proof that its set of attainable
budgets is nonempty.

Derive concrete constants, thresholds, ceilings, and logarithmic exponents from
the component bounds. Final theorems must discharge all component assumptions.
The core upper proof should allow an error parameter so that `3/4` success and
high-probability variants follow by allocating error across subroutines.

## Graphs, outputs, and query models

### Weighted graphs and finite encodings

Keep a mathematical graph with nonnegative weights separate from its finite
oracle encoding. An unordered edge slot can be represented by
`{e : Finset V // e.card = 2}`. This counts each undirected edge once. An equivalent
symmetric zero-diagonal matrix is also suitable if its cut-sum conversion is
proved once. Prefer rational weights for encoded graphs and exact computations;
use real casts for inequalities. The structural contraction lemma can be stated
for real weights.

Section 2.3 specifies finite binary encodings, so an infinite `ℝ` answer register
is unnecessary and incompatible with the current `QAlg` API. Use a finite alphabet
with a known nonnegative weight decoder, and specialize to binary fixed-point
weights. Query bounds must be uniform in the alphabet and bit precision. Count
one query for a whole encoded weight, not one query per bit.

Define nontrivial shores, cut edges, cut weight, minimum-cut value, weighted star
degree, non-star shores (`2 ≤ |S|` and `2 ≤ |Sᶜ|`), and the three output predicates.
Prove complement invariance and existence of a minimum for `n ≥ 2`. A disconnected
graph has value zero and still requires a valid shore. For `n < 2`, use a separate
optional-output convention rather than asserting the existence of a nontrivial
shore.

The atoms of a family of shores are the equivalence classes of agreement on
membership in every shore. Prove that every defining shore is a union of atoms,
that adding shores refines the partition, and that lifting a quotient shore
preserves its cut weight. Handle a one-block partition explicitly: its quotient
has no nontrivial cut, so the final algorithm must choose the minimum star.

Maintain two different objects for a contraction:

- the original positive edges whose endpoints lie in different blocks;
- the weighted quotient, which sums their weights between each pair of blocks.

The first object's cardinality is the support size that quantum enumeration must
learn. A bound on the number of aggregated quotient edges alone does not suffice.
Lemma 2 bounds total crossing weight; when every positive input weight is at least
one, it bounds the required original-edge count as well.

### Matrix and array oracles

The matrix oracle reads a weight code at an unordered edge slot. Arrays have a
tagged degree query and a neighbor query `(v,i)` returning both a vertex and a
weight code. Totalize invalid indices with a fixed sentinel. Valid inputs must
have no duplicate neighbors or loops, reciprocal edges, and consistent weights.
Ordered arrays additionally have increasing neighbor labels. The number of valid
oriented neighbor slots is `2m`.

First prove the results in the library's native transposition-oracle model. Then
prove constant-cost bridges to the paper's weight XOR oracle and its array oracle
with modular addition on the neighbor register. Existing Boolean XOR and one-hot
simulations are useful constructions, but neither already identifies the paper's
multibit oracle. State the padding and inverse-query conventions and prove the
bridges on arbitrary superpositions, with clean ancillas.

For arrays in the native model, fixing `m` is part of the public size promise; the degrees and
neighbor orders remain unknown. (The paper's slot oracle of MC8 takes the degrees as public, since
its query set depends on them; supplying them by a classical scan of the degrees costs `n`
further queries, which matters in the sparse case.) The paper's initial `n` degree queries are absorbed when
`m ≥ n/2`. If `0 < m < n/2`, there is an isolated vertex, which quantum search with
degree queries can find in `O(√n)` queries, within `O(√(mnτ))`. For known `m = 0`,
return a singleton shore and value zero without queries. This closes the sparse
case without hiding an `n` term. An interface with unknown `m` needs a separate
budget argument and is not implicit in this contract.

Prove normalized upper bounds first, with positive weights in `[1,τ]`. Extend to
arbitrary positive scales by finding the smallest positive weight, rescaling
through an oracle simulation, and scaling the returned value back. Handle the
edgeless case separately. Include normalization's error in the total and cap every
branch's budget using the promised ratio, including branches with failed estimates.

## Existing foundations and new reusable work

The paths in this table are relative to the pinned library's
`QuantumQueryComplexity/` directory.

| Need | Existing foundation | Remaining work |
| --- | --- | --- |
| Algorithm and output contracts | `Quantum/Algorithm.lean`, `Complexity.lean`, `Relation.lean`: `QAlg`, `ComputesWithErrorOn`, `SolvesWithErrorOn` | Specialize to finite graph promises and the three outputs. |
| Exact fallback and free postprocessing | `Quantum/ReadAll.lean`, `Postcomp.lean` | Read graph slots, decode finite transcripts, and compute cuts and atoms without further queries. |
| Adaptive quantum execution | `Quantum/AdaptiveRun.lean`, `Program.lean`: `Realizes.bind`, `Prog.realizes` | Compile the bounded sequence of graph subroutines, including malformed or failed intermediate outputs. |
| Search | `Quantum/Amplitude/Search.lean`, `Randomized.lean`, `LabelSearch.lean` | Bounded enumeration with an overflow result, corresponding to Theorem 11; this is more than repeated sampling with replacement. |
| Minimum finding | `Quantum/MaxApplications.lean`: `maxMap_qQuery_upper`, `max_qQuery_upper` | Use the dual order and tag each value with its index to recover an argmin. Extract an algorithm witness and compose with a coherent star-degree evaluator. |
| Query recoding | `Quantum/IndexCopy.lean`, `AlphabetSimulation.lean`, `OneHotSimulation.lean`, `Simulation.lean` | Index-dependent lookup, the paper's finite encodings, and coherent substitution of derived graph readings. Recoding may require compute and uncompute queries. |
| Counting lower bounds | `Quantum/LowerBound/Rect.lean`, `MainBool.lean`; `Quantum/Plurality.lean` for finite outputs | Two explicit adversary matrices, described below. `LowerBound/WeightedCounting.lean` is an operator-norm lemma, not the paper's exact-counting lower bound. |
| Quantum graph sparsification | No implementation found in the pinned library | A proved constant-accuracy algorithm in both models; this is a substantial new dependency. |

General enumeration, oracle bridges, and counting bounds belong upstream. A
reusable sparsifier also belongs upstream, together with the minimal weighted
graph and cut definitions needed to state its contract. Keep the minimum-cut
relations, atoms argument, weighted contraction bound, hard family, and final
theorems in this repository. Avoid an upstream import of `QuantumQueryProblems`.

The sibling `cut-query-complexity` repository contains candidate proof material
in `Graph/Weighted.lean`, `Sparsification/CutTailBound.lean`, and
`Sparsification/OutputCorrect.lean`. These are not current dependencies and do not
provide the required quantum adjacency-query algorithm. Audit compatibility and
imports before porting selected graph or concentration lemmas; do not add the
whole repository merely for these facts.

Develop reusable additions in `quantum-query-complexity`, with its own checks,
then update this repository's dependency revision and manifest together. Do not
make permanent edits in `.lake/packages/`.

## Lower bound milestones

### L1 Counting and support recovery

Prove the particular counting bounds needed by Section 6 using the existing
adversary theorem. This avoids formalizing the full Nayak-Wu approximation theorem.

For Theorem 27, take rows and columns indexed by subsets of sizes `k+1` and `k-1`
of an `N`-element universe. The matrix entry is one when the smaller subset is
contained in the larger. Assume `1 ≤ k` and `2k+1 ≤ N`. Its two degrees are
`binom(k+1,2)` and `binom(N-k+1,2)`. A disagreement mask at a fixed coordinate
has nonzero-block degrees `k` and `N-k`. The resulting adversary ratio is

```text
sqrt(binom(k+1,2) * binom(N-k+1,2)) / sqrt(k*(N-k))
  = sqrt((k+1)*(N-k+1)) / 2
  ≥ c * sqrt(N*k).
```

Prove the matrix norm facts through the uniform singular vectors and a
row/column-sum bound, and apply the Boolean promise lower bound.

For Lemma 28, on the domain of `k`-subsets, use the Johnson-graph adjacency matrix:
two subsets are adjacent if one element is exchanged. Its norm is `k*(N-k)`;
each coordinate mask has norm `sqrt(k*(N-k))`. The identity-output problem
therefore has adversary bound at least `sqrt(k*(N-k))`. Apply the library's
cardinality-independent finite-output lower bound from `Plurality.lean`.

State the `Ω(√(Nk))` consequence for `1 ≤ k ≤ N/2`, which is the range used by
the minimum-cut reduction. The unrestricted wording of Lemma 28 cannot hold at
`k=N`, where the support is known without queries. Neither result may be replaced
by an axiom or an unproved direct-product assertion.

Acceptance: operational and complexity forms, explicit constants, valid finite
promise domains, and independent upstream endpoint and axiom checks.

### L2 The hard graph and its cuts

Use a block size `b`, initially `4 ∣ b`, `b ≥ 4`, and integral `1 ≤ τ < b`.
Create seven tagged copies of `Fin b`, named `L,R,K,X,Y,A,B`. Follow Section 6.2:
two weight-`τ` cliques on `L ∪ X ∪ Y` and `R ∪ A ∪ B`, a weight-`τ` clique on
`K`, and a matching of size `b/2` between `R` and `K`.
For each one-bit `M(i,j)`, replace `x_i y_j` and `a_j b_i` by `x_i a_j` and
`y_j b_i`, changing the two replacement edges' weights to one.

Prove all of the following from the graph definition:

- There are exactly `7b` vertices and `2*binom(3b,2)+binom(b,2)+b/2` edges.
  Swaps preserve the ordinary degree sequence, so those degrees can be public in
  the lower bound. Weighted degrees need not be input-independent.
- The three distinguished cuts have weights `2|M|`, `bτ/2`, and `2|M|+bτ/2`.
- Every other cut, **up to complement of its shore**, has weight at least
  `(b-1)τ` (Lemma 30). Split into a cut dividing a block, and a union of whole
  blocks. For a divided block, count the clique edges directly.
- Under `|M| = bτ/4 ± 1`, the two minimum cuts are unique up to complement,
  with the values and shores claimed in Theorem 29.

The divisibility assumptions make the matching and counting promises integral.
Recover the paper's statement for arbitrary sufficiently large size parameter `n`
by taking `b = 4*ceil(n/4)`, so `n ≤ b < n+4` and the graph still has `Θ(n)`
vertices. Record the constants relating `b`, `n`, and the actual vertex count.
An exactly-`n`-vertex corollary needs a separate padding proof; adding isolated
vertices would destroy the lower bound.

### L3 Readings and reductions for all three outputs

Give explicit sorted neighbor tables using the interleaved ordering of
`X,Y,A,B` in the paper. Prove validity and sortedness for all four types, including
the two-position rearrangement in the `Y` and `A` tables. Each queried slot must
be a known constant or a function of one known coordinate of `M`; selecting that
coordinate must not require inspecting `M`.

Prefer a direct adversary transfer: prove that each graph-query disagreement
mask is zero or one input-bit disagreement mask. This works with the library's
promise observation maps and avoids treating a classical one-bit lookup as an
already-proved clean quantum simulation. A compiled simulation, if also exposed,
must account for uncomputation.

Apply L1 to `N=b²`, `k=bτ/4`. Decode a value output by its position relative to
`bτ/2`. Decode a shore output by testing the two possible shores **and their
complements**; no further graph query is needed. This proves the value and shore
parts against every finite workspace and every algorithm correct on the family.

For edge output and fixed `α ≥ 1`, set `k=floor(bτ/(4α))-1` with an explicit
large-enough condition, for example `bτ ≥ 16α`. Prove `1 ≤ k ≤ b²/2` and
`k ≥ bτ/(8α)`. The distinguished left cut is the only `α`-approximate cut, up to
complement; its edges encode exactly the support of `M`. Apply support recovery
from L1. Keep the `α` dependence in the constant and size threshold.

Ordinary-array lower bounds follow by restricting to valid sorted arrays. For
matrices, inspect each edge slot of this same hard graph directly: its weight is
constant or depends on one bit of `M`. Proving the same mask identity should give
`Ω(b^(3/2)√τ)` without binary search. Treat that as a separately named,
checked strengthening of Corollary 31; the paper's weaker bound follows. If using
the paper's general ordered-array-to-matrix simulation instead, include its
`O(log n)` cost and its coherent implementation explicitly.

Acceptance: Theorem 29 for all three output tasks, Corollary 31 in both models,
`τ=1`, dense edge counts, integer parameter cleanup, and standard-oracle bridges.
The hard family and constants are chosen before the algorithm and its workspace.

### Lower-bound statements for review

Written 2026-11-18 in `QuantumQueryProblems/MinimumCut/` (target `MinimumCut`, in the default
build) and restated in `QuantumQueryProblems/Test/MinimumCutEndpoints.lean`; approved by the user
at `043f81e` and proved in loop MC-LOWER without changing them. Decisions fixed by these
statements:

- **Placement (deviation, approved 2026-11-18).** The counting bounds (`Lower/Counting.lean`) and
  the local-encoding adversary transfer (`Lower/Transfer.lean`) are generic but live in this
  repository for now, with no dependency on the minimum-cut files, so that one loop covers the
  whole lower bound. Moving them upstream is a file move with a later library PR.
- **Graphs and readings.** `WGraph V`: symmetric, loopless, nonnegative `ℚ` weights. Oracle
  readings use the vertex type `Fin n`. A weight is read in one query through an arbitrary
  `code : ℚ → C` to a finite alphabet; every lower bound holds for every `C` and `code`.
  Matrix queries are pairs of distinct vertices (`Pair n`). Array queries are degree queries and
  neighbour slots `Fin n`, with the sentinel `none` past the degree; a neighbour table is valid
  if it lists each neighbourhood exactly once (`IsNbrTable`), and the ordered model uses the
  unique sorted table (`sortedTable`).
- **Outputs.** Value: `minCut` (a function, `0` without shores). Shore: `IsMinShore`, either
  orientation. Edges: `IsApproxCutEdges G α`, `α : ℝ`.
- **Hard family.** Vertex set `Fin (7b)` with the paper's labels from `0`; the `R`–`K` matching
  is `rᵢkᵢ` for `2i < b`. Theorem 29 and Corollary 31 are stated for the paper's parameter `n`
  with `1 ≤ τ < n` and block size `b = blockSize n = 4⌈n/4⌉`. Promises are the smallest ones
  used: `|M| = bτ/4 ± 1` (`CountPromise`) and `|M| = ⌊bτ/(4α)⌋ − 1` (`ApproxPromise`), with
  `α ≥ 1` and `nτ ≥ 16α` for part 3.
- **Proof route.** Direct adversary transfer, as recommended above: `IsLocal` encodings
  (`isLocal_orderedRead`, `isLocal_matrixRead`) and generic reductions
  `value/shore/edges_lower_of_isLocal`; no quantum simulation of the classical lookup.
- **Constants.** Theorem 27: `√(Nk)/102`. Lemma 28: `√(Nk)/278` for `1 ≤ k ≤ N/2`.
  Theorem 29 and Corollary 31: `n√(nτ)/250` (value, shore) and `n√(nτ/α)/1000` (edges); the
  derivations give about `/166` and `/642`.
- **Matrix model.** The direct bound without `log n` (`matrix_*_lower`) and the paper's form with
  `L(n) = 1 + ln(n + 1)` (`corollary_31_matrix_*`).
- **The paper's oracles** (done 2026-11-19, `Lower/PaperOracles.lean`). The library's additive
  oracle over any finite abelian group (`addOracleMat`, library `0214083`) is the paper's XOR
  matrix oracle on `matrixRead bin` and its array oracle on the slot readings
  `orderedSlotRead enc G d` / `slotRead enc G nb d` (valid slots `(v, i)`, `i < d v`). One
  additive query is simulated by two native ones (`simAddAlg`), so every endpoint holds with the
  constants doubled: `n√(nτ)/500` and `n√(nτ/α)/2000`. The axiom audit is
  `Test/MinimumCutAxioms.lean`.

## Upper bound milestones

### U1 The weighted contraction lemma

Done 2026-11-19: `Upper.lemma_2` (`68τn/(1 − η)²`), `Upper.card_crossingEdges_atoms_nearCuts_le`,
`Upper.respects_atoms_nearCuts` and `Upper.claim_15` (`(k + 1) r ≤ n`), over the definitions
`nearCuts`, `atoms`, `crossingEdges` and `crossingWeight` of `Contraction.lean`.

Prove Lemma 2 with its explicit constant:

```text
crossingWeight G (atoms nearCuts) ≤ 68 * τ * n / (1-η)^2,
nearCuts = { S : both shores have size ≥ 2 and cutWeight G S ≤ λ(G)+η*d },
d = minimum weighted star degree,  0 ≤ η < 1.
```

This lemma assumes an upper bound `τ` on individual edge weights; it does not
require a positive lower bound. Separate `d=0` and the zero-weight graph before
dividing by `d` or `τ`.

For Claim 15, a finite partition potential can replace the binary-tree argument:

```text
Φ_r(P) = sum over blocks A of max(|A|-r, 0).
```

Every refinement weakly decreases this potential, and splitting a block into two
parts of size at least `r>0` decreases it by at least `r`. This gives the needed
bound on the number of selected shores, and works directly with the real
threshold `r=β*d/τ`. Recover Claim 15's sharper form in its stated integer range.

Choose `α=β=(1-η)/4`. Construct a maximal finite family of shores that split an
atom into two large parts. Prove Claim 16 by removing a small vertex from a
non-star shore and comparing cut weights. Every remaining crossing edge is
incident to a vertex charged to the selected cut edges. Finish with the weighted
handshake identity and the paper's constant `68`.

Acceptance: the entire structural lemma, plus its consequence for original-edge
cardinality when positive weights are at least one. No quantum or sparsifier
assumption is needed for this milestone.

### U2 Enumeration, extrema, and learning a contraction

Done 2026-11-20 (FindMinStar in the adjacency array on 2026-11-20). Bounded enumeration is
`Upper.enumUpTo` with `Upper.exists_enum_alg` (`⌊8192(1 + 8√(N(t+1)))⌋` queries at error `1/16`)
and `Upper.theorem_11` (error `2^{-s}` at `4s` times the queries). It does not follow the schedule
below: the classical scan that predicts every letter unmarked is a prediction tree with at most
`N` visits and at most `t + 1` mispredictions, and the library's prediction-tree dual and uniform extraction
give the bound directly, already without a logarithm, which also covers the constant-success
enumeration Proposition 14 needs. Proposition 14 is `Upper.proposition_14_matrix`
(`⌊57344 n√(nτ)⌋`) and `Upper.proposition_14_array` (`⌊286720 √(mnτ)⌋`), without the paper's
normalization (`Upper.card_cutEdges_le`). LearnContraction is `Upper.learnContraction_matrix` and
`Upper.learnContraction_array`, with the cap on original crossing edges; the extreme weights are
`Upper.findMaxWeight_*` and `Upper.findMinWeight_*` (the array versions search over all `n²`
slots, `O(n)` queries, enough when `m ≥ n/2`); FindMinStar is `Upper.findMinStar_matrix` and
`Upper.findMinStar_array` (`⌊8192(1 + 40√(n(2m + 1)))⌋` array queries). Every result
is one algorithm with a fixed budget for an arbitrary finite promise family, and
`Upper.exists_alg_amplify` lowers any error `1/16` to `2^{-s}`. FindMinStar in the adjacency
array does not use the dyadic degree buckets below. One adversary dual covers both steps. Its
descriptor is bounded enumeration of the nonzero degrees (cap `2m`). The library's adaptive call
(`HasDual.adaptiveCall`) then pays only for the branch taken: one weighted maximum finding over
the vertices, where a vertex of degree `d` costs `2d`, for `32√(∑ d²) ≤ 32√(2mn)`. An isolated
vertex is handled in post-processing.

Prove Theorem 11 as an actual algorithm with a fixed worst-case query budget.
For a support cap `t`, return either the exact marked set or an overflow flag,
with both guarantees holding except with probability `δ`. Use the decreasing
threshold search schedule and the estimate
`sum_{k=1}^t sqrt(N/k) ≤ 2*sqrt(N*t)`, followed by a final search for another mark.
Include verification, already-found exclusions, error amplification, and the
`t=0` case. Fetching the marked values costs at most `t` further queries when
`t ≤ N`; use read-all when a cap exceeds `N`.

For Proposition 14's stronger query statement, also prove constant-success
enumeration in `O(sqrt(N*(t+1)))` queries without a logarithm. A suitable route is
repeated verified unknown-count search with one global query cutoff. On an input
with `k` marks, the expected cost to discover `min(k,t+1)` distinct marks is
`O(sqrt(N*(t+1)))`. Markov's inequality bounds the chance of hitting the cutoff
before these discoveries. Return overflow upon finding `t+1` marks; otherwise
return the collected set at the cutoff. No additional absence certificate is
needed. Prove the expected search bound and compile the global cutoff explicitly;
padding each of `t` searches separately to `O(√N)` would lose the required bound.

Specialize to crossing original edges. The matrix search space has
`binom(n,2)` slots. The array space has `2m` slots, with at most twice as many
marked slots as crossing undirected edges. Deduplicate by endpoint order before
forming the weighted quotient. With `M=ceil(100τn)`, these bounds yield
`Õ(n^(3/2)√τ)` and `Õ(√(mnτ))`, respectively. An overflowing or malformed
partition must still run within the fixed budget.

For minimum stars, instantiate the maximum-finding theorem on the dual order of
the pair `(weighted degree, vertex label)`. Prove the coherent evaluation routine
and the returned-index contract. Matrix evaluation uses `n-1` weight queries,
giving `Õ(n^(3/2))` overall. In arrays, read the degrees and use dyadic degree
buckets: `|B_j| ≤ 2m/2^(j-1)` and evaluating a vertex in `B_j` costs at most
`2^j` queries. The sum of the bucket minimum-finding costs is `Õ(√(mn))`.
Apply the sparse-case treatment above before paying for every degree.

Obtain maximum weight and minimum positive weight by the same finite-order
machinery. Exact arithmetic, sorting of known records, and tie-breaking are free
input-independent computations in the query model.

Acceptance: all of Lemma 18 except cut sparsification, together with Proposition
14, in compiled algorithms with explicit budgets and errors.

### U3 A constant accuracy quantum sparsifier

Status (2026-11-20): done. All milestones of the companion plan are proved (`Upper/Sparsifier/`;
its milestone 4 is U2's bounded enumeration): the sparsifier for every `0 < ε ≤ 1` and error
`0 < δ ≤ 1` on a table of slots (`Upper.Sparsifier.sparsifySlots`) and in both models
(`Upper.sparsify_matrix`, `Upper.sparsify_array`), and U3 itself, `ε₀ = 1/100` at error `1/16`
(`Upper.sparsify_matrix_u3`, `sparsBudget (n choose 2) n …` matrix queries, `Õ(n^(3/2))`;
`Upper.sparsify_array_u3`, `sparsArrayBudget n m …` array queries, `Õ(√(mn))` for `m ≥ 1`), with the
output as explicit records (`IsSparsifierRecs`). The budgets are explicit; closed polylogarithmic
envelopes for general `ε`, `δ` are not derived (MC9 bounds the instances used by Theorem 19).
See [the companion plan's status](CUT_SPARSIFIER_PLAN.md#status).

The only required accuracy is `ε₀=1/100`. Prove an unconditional theorem producing
an explicit finite description of an `ε₀`-cut sparsifier, with controlled failure
probability, in `Õ(n^(3/2))` matrix queries and `Õ(√(mn))` array queries in the
nontrivial density regime. Read all edges in regimes where that is cheaper.
Its simultaneous guarantee must cover **every** cut, including zero cuts.
Sparsifier weights may be reweighted rational values outside the input alphabet.

Use the forest-packing and half-sampling proof for MC5 and MC6. Its Lean plan covers
general `ε`, the weighted cut-counting argument, the quantum algorithm for learning the
packing, and both oracle adapters. U3 follows by setting `ε=1/100`.
[Cut sparsifier formalization plan](CUT_SPARSIFIER_PLAN.md)

The [Apers-de Wolf journal treatment](https://homepages.cwi.nl/~rdewolf/publ/qc/21m1391018.pdf),
Sections 3 and 5, supplies the earlier spectral route. Quantum spanners and iterated
random sparsification already give an `Õ(√(mn)/ε²)` algorithm. At fixed `ε₀`,
this suffices; their improved `1/ε` dependence is unnecessary here.

That spectral route has four components.

1. Weighted paths, shortest-path/spanner certificates, and a quantum spanner
   construction with the required query budget in each model.
2. The sampling preservation theorem used with a bundle of spanners. If following
   the spectral proof, include the required Laplacian, positive-semidefinite
   order, and matrix concentration results; they are genuine dependencies.
3. Bounded iteration, error accumulation, and implicit reweighting. Allocate
   accuracy across the rounds and derive all resulting logarithmic powers.
4. Enumeration of the final retained edges, a finite output encoding, and a
   compiled outcome law with a fixed worst-case budget.

For query complexity, store finite random tables in the workspace and prepare
their distribution independently of the input. This avoids a requirement to
formalize fast pseudorandom generators, QRAM operation costs, or space bounds.
This is a proposed simplification of the implementation, with a proof of the
same output law required. It does not make access to the unknown graph free.

For matrix access, use a proved interface for all possible neighbor slots with
an absent-edge sentinel. Do not assume that the true adjacency lists can first be
constructed for free. For arrays, account for the degree transcript and the
mapping of a flat slot to `(v,i)`.

A useful intermediate theorem may take a *proved algorithm contract* for this
subroutine as a parameter. Label that theorem conditional. The final Theorem 19
must instantiate it with a checked construction, without a sparsifier axiom or an
assumption equivalent to the desired query upper bound.

Acceptance: the constant-accuracy algorithm and both query budgets are proved.
The companion plan also targets the general `ε` query bound of Theorem 13. The
minimum-cut application takes its constant-accuracy corollary.

### U4 Corrected template and final upper bounds

Status (2026-11-20): MC7 and MC8 done. `Upper/Template.lean` defines line 5 (`tmplCuts`,
`tmplPart`, threshold `1 + 3/100`) and lines 7–8 (`tmplOut`: the least cut of the learned crossing
edges over the shores respecting `P`, compared with the star) and proves them correct
(`theorem_17_exact`). `Upper.theorem_17` composes FindMinStar, the U3 sparsifier and
LearnContraction for any oracle (error `3/16`, `Upper.solves_seq`); `Upper.theorem_19_matrix`,
`Upper.theorem_19_array` and their `_edges` forms (Proposition 14 after the shore) have error `1/4`
within `min(budget of Algorithm 6, read-all cap)`, caps `binom(n,2)` and `n + 2m`
(`Upper.readAll_matrix`, `Upper.readAll_array`, exact). Decisions: `τ` is a public bound on the
ratio of positive weights, so neither FindMaxWeight nor normalization is used (Lemma 2 is applied
with the weight bound `τa`, `a` the least positive weight); each subroutine has error `1/16`; for
`m = 0` the array answer `(0, {0})` costs no query (`Upper.theorem_19_array_zero`,
`Upper.theorem_19_array_edges_zero`); the statements are for `n ≥ 2`; closed polylogarithmic
forms of the budgets are MC9's (`Upper/Closed.lean`). MC8 (`Upper/PaperOracles.lean`): the
matrix bounds carry over to the paper's XOR oracle by the library's two-query simulation
(`theorem_19_matrix_add`, `theorem_19_matrix_edges_add`); the array bounds carry over to the
paper's slot oracle with public degrees (the `n` classical degree queries of the paper are not
counted; a classical scan supplying them costs `n` more) at four times the budget, by a section
lookup with a position-dependent lift (`realizes_posLift`) and a reindexing of the queries
(`theorem_19_array_add`, `theorem_19_array_edges_add`; `m = 0` without queries). These are checked
in the library's additive model (idle index, blank answer); the same-cost implementation on [AL]'s
literal registers is the two-query gadget `paperQuery_gadget`, whose assembly into a model-level
theorem is not formalized.

Formalize Theorem 17 using the following corrected threshold:

```text
ε₀ = 1/100
T_H = { S : both shores have size ≥ 2 and cutWeight H S ≤ (1+3ε₀)*λ(H) }
P = atoms(T_H).
```

The printed Algorithm 6, line 5, uses `1+ε₀`; its proof only establishes inclusion
of true minimum-cut shores at `1+3ε₀`. The correction preserves the constants:

```text
(1+ε₀)/(1-ε₀) ≤ 1+3ε₀
(1+3ε₀)*(1+ε₀)/(1-ε₀) = 10403/9900 < 11/10
68/(1-1/10)^2 = 6800/81 < 100.
```

Consequently every non-star minimum-cut shore of `G` belongs to `T_H`, and every
shore of `T_H` belongs to the `η=1/10` family in U1. Monotonicity of atom
refinement bounds the crossing weight of `P` by `100τn` after normalization.
These inclusions must be proved in both directions needed by the algorithm; a
sparsity bound alone is not a preservation proof.

Compute `λ(H)`, the family `T_H`, and `P` exactly from the learned description.
Learn the crossing original edges, aggregate their weights, and compute a
minimum cut of the quotient. Compare its value with the minimum star and lift the
chosen shore. Use the star directly when the quotient has one vertex. Prove the
zero-cut and disconnected cases as well as the positive-cut case.

Allocate error to normalization, extremum finding, sparsification, and edge
enumeration so their total is at most `1/4`. Exact atom computation has zero
error. For the edge-output endpoint, include the extra enumeration failure in the
same allocation. Do not amplify a relation by majority voting on potentially
different valid shores; amplify the component routines instead.

Use `Realizes.bind`/`Prog` to compile the composition. All branch outputs must
have finite encodings and every continuation must have a uniform budget, including
failure branches. When `τ` is large, use the read-all algorithm; the matrix bound
therefore saturates at `binom(n,2)`. The array fallback may be cheaper even for
smaller `τ`, depending on `m`.

Acceptance: unconditional Theorem 19 and Proposition 14, arbitrary positive
scaling, all three output forms, both paper oracle models, explicit finite bounds,
and the read-all caps.

## Source corrections to record in the correspondence

Create `PAPER_CORRESPONDENCE.md` during implementation, separating statement
changes from proof changes. At minimum record these points:

| Location in supplied PDF | Formal treatment |
| --- | --- |
| Algorithm 6 line 5 and Theorem 17, pp. 17-18 | Use the `1+3ε` threshold and recheck the `100τn` budget as above. |
| Algorithm 4 versus Lemma 18, pp. 17-19 | Cap the count of original crossing edges being learned, not merely the aggregated quotient edge count. |
| Lemma 18, matrix enumeration, p. 19 | The marked predicate must be `x(e)>0` for the masked crossing vector, rather than `w(e)>0` on all input edges. |
| Lemma 28, p. 23 | State its support-recovery bound in the valid range `1 ≤ k ≤ N/2`, sufficient for the application. |
| Lemma 30, pp. 25-26 | Include complementary shores among the exceptional cases. |
| Theorem 29, pp. 24-26 | Make divisibility, positivity of the counting parameters, and the approximation-factor threshold explicit. |
| Corollary 31, p. 27, versus the introductory claims | Preserve the detailed `/log(n)` matrix statement; separately record any stronger theorem from direct matrix access. |
| Algorithm 2, p. 16 | Rational reweighted sparsifiers suffice for query complexity; the integer-weighted output wording is not imposed on arbitrary fixed-point input weights. |
| Lemma 18 and Theorem 19, pp. 18-19 | Count degree and normalization queries, handle sparse and edgeless inputs, and include normalization's failure probability. |

The potential proof of Claim 15, adversary proofs of Theorem 27/Lemma 28, exact
free atom computation, and fixed-accuracy sparsification are planned proof
changes. They should not be described as literal translations of all cited
external algorithms.

## Suggested modules and implementation order

Keep the problem-specific modules under:

```text
QuantumQueryProblems/MinimumCut.lean
QuantumQueryProblems/MinimumCut/
  Basic.lean                 -- values, shores, edges, finite input promises
  Oracle.lean                -- graph readings and valid arrays
  Atoms.lean                 -- partitions and refinement
  Contraction.lean           -- crossing edges, quotient weights, lifting
  Lower/
    HardGraph.lean
    CutClassification.lean
    OrderedArray.lean
    Reductions.lean
    Main.lean
  Upper/
    NearCuts.lean             -- Claims 15-16 and Lemma 2
    MinStar.lean
    LearnContraction.lean
    Sparsifier.lean           -- instance of the upstream algorithm
    Template.lean
    Main.lean
QuantumQueryProblems/Test/
  MinimumCutAxioms.lean
  MinimumCutEndpoints.lean
  MinimumCutExamples.lean
```

Upstream additions should be split into generic counting/support-recovery bounds,
bounded enumeration, encoded-oracle simulation, extrema wrappers, and the graph
sparsification development. Split large modules by proof dependency rather than
placing the whole sparsifier in one file.

| Milestone | Deliverable and completion condition | Depends on |
| --- | --- | --- |
| MC0 | Freeze finite encodings, output relations, parameter promises, and literal endpoint specifications; identify the full sparsifier dependency chain. | Source/repository audit |
| MC1 | Checked counting and support-recovery lower bounds. | Existing adversary library |
| MC2 | Hard graph, sorted arrays, all Theorem 29 outputs, and Corollary 31. | MC0, MC1 |
| MC3 | Weighted contraction lemma with constant `68` and corrected cut-preservation inequalities. | MC0 |
| MC4 | Enumeration, extrema wrappers, minimum stars, and contraction learning in both models. | MC0, existing search/composition |
| MC5 | Quantum construction of the canonical forest packing and weighted all-cuts sampling theorem. | MC0, bounded enumeration shared with MC4 |
| MC6 | Unconditional constant-accuracy sparsifier with explicit query budgets. | MC5 |
| MC7 | Compiled Theorem 19 and edge-output bounds, including normalization and error accounting. | MC3, MC4, MC6 |
| MC8 | Public oracle-model corollaries, full checks, correspondence, and README integration. | MC2, MC7 |

MC2, MC3 and MC4 are complete. MC5 and MC6 are complete
(U3 above): the canonical forest packing is learned quantumly, the weighted all-cuts sampling
theorem is proved, and the constant-accuracy sparsifier has explicit query budgets in both models.
MC7 is complete (U4 above): Theorem 17 and Theorem 19 in both models, with the edge outputs and the
read-all caps, unconditionally. MC8 is complete: Theorem 19 for the paper's additive oracles,
with the checks, the correspondence and the README.

## Verification and completion criteria

Add the Lake target and its default build entry when implementation starts.
Register the three check modules in the existing checks target; the CI workflow
already runs every `QuantumQueryProblems/Test/*.lean` file directly.

For each milestone, build its modules and audit all its declarations, including
private helpers. At completion run:

```sh
lake build
lake env lean --trust=0 QuantumQueryProblems/Test/MinimumCutAxioms.lean
lake env lean --trust=0 QuantumQueryProblems/Test/MinimumCutEndpoints.lean
lake env lean --trust=0 QuantumQueryProblems/Test/MinimumCutExamples.lean
```

Endpoint tests should restate the conclusions in full: constants and families
before algorithms; algorithms before inputs; all valid neighbor orderings for the
upper bound; fixed public degrees for the lower bound; valid success probabilities;
and the exact oracle and output contracts. Do not test only that a theorem name
exists or that it proves an abbreviation that could itself be weakened.

Use small graph examples for cut complements, weighted degrees, empty graphs,
star-only minima, non-star minima, and one-atom contractions. Check gadget vertex
and edge counts, all four sorted-array tables, selected swaps, and the three
distinguished cut values. Exercise `τ=1`, small legal counting promises, support
overflow, `m=0`, `0<m<n/2`, zero minimum degree, nonintegral rescaling, and the
read-all regime.

The formalization is complete when both tracks have unconditional checked
endpoints, the quoted constants and logarithmic powers are derived, all oracle
conversion costs are included, and the paper correspondence states every change
of statement or proof. No sparsification, counting, or algorithm-realization
assumption may remain in the final public upper or lower bounds.
