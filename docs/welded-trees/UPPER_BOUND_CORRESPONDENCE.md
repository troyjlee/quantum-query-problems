# Welded trees upper bounds: correspondence with the sources

This document maps the upper bounds of the `WeldedTrees` library target (the modules
`QuantumQueryProblems/WeldedTrees/Upper/`) to their sources. Two algorithms are formalized for the
adjacency-list oracle, each correct with probability at least `2/3` on every valid labelled welded
trees graph of every height `n`: **exit finding** with `10⁴ (n + 1)` queries (`exit_finding`) and
**shortest-path finding** with `⌊10⁴ (n + 1) 2^{n/3}⌋` queries (`path_finding`). Both are carried
to the word-XOR oracle of [WT26] and to the value oracle at six times the queries, and three
tightness statements pair the pathfinding upper bounds with the worst-case lower bounds mapped in
[`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md). Every statement is proved, with no `sorry`,
from the standard axioms only. The plan is [`UPPER_BOUND_PLAN.md`](UPPER_BOUND_PLAN.md); where the
plan and the code differ, this document follows the code.

The sources, with the tags of the plan's §1 table (which also lists the local copies and their
SHA-256 digests):

| Tag | Source | Used for |
| --- | --- | --- |
| [Bel24] | A. Belovs, *Global Phase Helps in Quantum Search: Yet Another Look at the Welded Tree Problem*, arXiv:2404.19476v1 | the walk (§2.2, §2.3) and its transduction (Theorems 6 and 8) |
| [BJY23] | A. Belovs, S. Jeffery, D. Yolcu, *Taming Quantum Time Complexity*, arXiv:2311.15873v3 | transducers and Theorem 5.5 |
| [LLL24] | G. Li, L. Li, J. Luo, *Recovering the original simplicity: succinct and deterministic quantum algorithm for the welded tree problem*, arXiv:2304.08395v2 | Appendix A, the model of the diffusion gadget |
| [WT26] | Carolan, Childs, Coudron, Gilani, Miloschewsky and Podder, *Algorithmic Wave-Particle Duality: Pathfinding in Welded Trees is Hard*, arXiv:2611.05912v1 | §1 (printed p. 2), the `O(n · 2^{n/3})` pathfinding sketch; the oracle models of the lower bound |

[BHT98] (Brassard, Høyer and Tapp, collision finding) is cited only as [WT26, §1] cites it. What is
formalized, by source:

- [Bel24]: the extended graph with its two dangling edges, the star states (2), the walk
  `U = R_B R_A` of Definition 4 and its diffuse-and-shift implementation (§2.2), and Theorem 8
  specialized to welded trees graphs of every positive height `n ≥ 1`, with Theorem 6 as its odd
  case, as an exact catalyst identity with an explicit catalyst of squared norm at most
  `5 (n + 1)`. (At height `0`, which exit finding handles without the walk, the identity fails.)
- [BJY23]: Theorem 5.5 with an arbitrary catalyst, in the library `quantum-query-complexity`
  (milestone UB1).
- [LLL24]: Appendix A is the model of the diffusion gadget, which is the library's read gadget
  (milestone UB2) with one port per query.
- [WT26]: the sketch of §1: find the exit, walk from both roots to the leaves, search for a pair of
  joined leaves, and output the shortest entrance–exit path through them; and the remark that the
  lower bound is tight up to a factor polynomial in `n`.

Each row is classed as one of:

- **As in the source:** same statement, same argument. A fact that a source uses without stating
  it is classed so when the Lean statement is that fact; the note says "implicit".
- **Explicit constant:** the source's `O(·)` is a number.
- **Change of statement:** the statement differs from the source's, or has no counterpart there;
  the difference is explained under [changes of statement](#changes-of-statement).
- **Change of proof:** the statement follows the source, or is a step of an argument that differs
  from the source's; explained under [changes of proof](#changes-of-proof).

Unqualified Lean names are in `QuantumQueryProblems.WeldedTrees.Upper`, except these names of the
lower-bound development, which are in `QuantumQueryProblems.WeldedTrees`: `Label`, `Color`, `Word`,
`Query`, `labelMax`, `labelWord`, `IsWeldedTrees`, `upDeg`, `downDeg`, `IsWalk`, `oracleOf`,
`wordSuccessProb`, `nbrSet`, `adjOf`, `adjPort`, `adjPort_oracleOf`, `adjacency_simulation`,
`value_simulation`, `query_lower_bound_worstCase_explicit`, `query_lower_bound_worstCase_value` and
`query_lower_bound_worstCase_adjacency`. Declarations of the pinned library
`quantum-query-complexity` (revision `194b3f5`) are in the namespace `QuantumQueryComplexity`. The
tables write them in full; the prose writes "the library's `X`" for `QuantumQueryComplexity.X`.
Private declarations are described, not named. Throughout, `σ = (−1)^{n+1}`, `K = clockSize n`,
`a = leftBits n` and `b = searchBits n`.

Contents: [the model](#the-model), [modules](#modules), [the correspondence](#the-correspondence),
[changes of statement](#changes-of-statement), [changes of proof](#changes-of-proof),
[constants](#constants), [not formalized](#not-formalized), [checks](#checks).

## The model

- **Labels and valid instances.** `Label n = Fin (labelMax n + 1)` with `labelMax n = 2^{2n}`, and
  `Color = Fin 3`, as in the lower bound. An instance is a neighbor function
  `F : Label n → Color → Label n` (an absent edge is a fixed point) with an exit label `e`. It is
  valid when `IsWeldedTrees n F 0 e`: every `F(·, α)` is an involution, and a column function
  places the entrance `0` and the exit alone in columns `0` and `2n + 1`, isolates the labels
  outside the columns, joins adjacent columns only, gives a vertex of column `c` exactly
  `upDeg n c` colors leading to column `c + 1` and `downDeg n c` leading to column `c − 1`, and has
  a connected weld between columns `n` and `n + 1`. `IsColumnFn n F entr ext col`
  ([`Upper/Layers.lean`](../../QuantumQueryProblems/WeldedTrees/Upper/Layers.lean)) is the part
  after the existential (`isWeldedTrees_iff`).
- **The adjacency list.** `nbrSet F v = (univ.image (F v)).erase v`, and port `j : Fin 3` of `v` is
  `adjOf F (v, j)`: the `j`-th element of `nbrSet F v` in increasing label order, and `none` past
  the degree. It reveals no colors. At positive height no two colors join the same pair of labels
  (`eq_of_nbLabel_eq`), so the ports are the incident edges.
- **Algorithms and queries.** An algorithm is the library's
  `QAlg (Label n × Fin 3) (Option (Label n)) O W` on a finite workspace `W` (`Fintype`,
  `DecidableEq`): basis `Option (Label n × Fin 3) × Option (Option (Label n)) × W` (idle index and
  blank answer `none`), a normalized initial state, input-independent unitaries and a readout to
  `O`. `A.state x q` is the state after `q` queries to the swap oracle `oracleMap x`, which
  exchanges `|i, ⊥⟩` and `|i, x i⟩` and fixes the idle index. Success for a relation `G` on outputs
  is `goodProb A.readout G (A.state x q)`. Input-independent unitaries cost nothing; only queries
  are counted.
- **Success on every valid instance.** Each endpoint states
  `∃ W A, ∀ F e, IsWeldedTrees n F 0 e → 2/3 ≤ goodProb A.readout G (A.state (adjOf F) q)`: the
  algorithm, its workspace and its query count are fixed before the instance, as in the worst-case
  lower bounds. Exit finding has `G l := l = e`; pathfinding has `G p := IsShortestWalk F 0 p e`.
- **Outputs and shortest walks.** Pathfinding outputs `List (Label n)`, the labels after the
  entrance. `IsWalk F z p e`: each step moves along an edge of some color to a different label, and
  the walk ends at `e`. `IsShortestWalk F z p e`
  ([`Upper/Basic.lean`](../../QuantumQueryProblems/WeldedTrees/Upper/Basic.lean)):
  `IsWalk F z p e ∧ ∀ p', IsWalk F z p' e → p.length ≤ p'.length`. It quantifies over all lists, so
  `goodProb` uses the classical decidability instance (`open scoped Classical`).
- **Every height.** The endpoints hold for every `n`. The construction is for `1 ≤ n`; height `1`
  has no valid instance; at height `0` the exit is always `1` (`eq_one_of_isWeldedTrees_zero`) and
  the outputs are constant.
- **Budgets and padding.** The endpoints carry the headline counts `10 ^ 4 * (n + 1)` and
  `⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊`. The constructions make
  `exitBudget n = 7680 (n + 1) + 6` and `pathBudget n` queries and are padded with idle queries by
  the library's `padAlg`.
- **The word-XOR oracle** (the oracle of [WT26]'s theorems, (26)): algorithms
  `QAlg (Query n) (Word n) O W` with `Query n = Word n × Color`, run by the lower bound's word-XOR
  execution, with success `wordSuccessProb A q (oracleOf F) G`; `oracleOf F` answers the word of
  `F l α` at an address that encodes a label `l`, and the zero word at the other addresses.
- **The value oracle:** algorithms `QAlg (Label n × Color) (Label n) O W` with
  `A.state (Function.uncurry F) q`.
- **The lower bounds paired with the upper bounds.** For every `n ≥ 16`, every finite workspace,
  every algorithm and every `q ≥ 1`: if the output is a walk, `IsWalk F 0 p e`, with probability at
  least `2/3` on every valid instance, then `c (2^n/(n + 1))^{1/3} ≤ q`, with
  `c = 1/(18 · 10¹⁵)` for the word-XOR oracle (`query_lower_bound_worstCase_explicit`),
  `1/(36 · 10¹⁵)` for the value oracle (`query_lower_bound_worstCase_value`) and
  `1/(108 · 10¹⁵)` for the adjacency list (`query_lower_bound_worstCase_adjacency`).

## Modules

This repository, under `QuantumQueryProblems/WeldedTrees/Upper/`, by milestone of the plan:

- [`Basic`](../../QuantumQueryProblems/WeldedTrees/Upper/Basic.lean) (UB0): `IsShortestWalk`.
- [`Layers`](../../QuantumQueryProblems/WeldedTrees/Upper/Layers.lean) (UB3): valid instances as
  layered graphs.
- [`Transduction`](../../QuantumQueryProblems/WeldedTrees/Upper/Transduction.lean) (UB4): Belovs's
  walk on the extended graph of one valid instance, the catalyst and the transduction.
- [`Walk`](../../QuantumQueryProblems/WeldedTrees/Upper/Walk.lean) (UB5): the walk built from the
  adjacency list, and its `6`- and `12`-query routines.
- [`Exit`](../../QuantumQueryProblems/WeldedTrees/Upper/Exit.lean) (UB5): exit finding.
- [`Collision`](../../QuantumQueryProblems/WeldedTrees/Upper/Collision.lean) (UB6): pathfinding.
- [`Main`](../../QuantumQueryProblems/WeldedTrees/Upper/Main.lean) (statements of UB0; proofs from
  UB5–UB7; UB7 adds `valuePort`, `valuePort_uncurry` and `adjacency_value_simulation`).

The library `quantum-query-complexity`, pinned at `194b3f5`; milestones UB1 and UB2 were merged
there as pull request #14:

- `QuantumQueryComplexity/Quantum/Transducer.lean` (UB1): T, [BJY23, Theorem 5.5].
- `QuantumQueryComplexity/Quantum/ReadGadget.lean` (UB2): G0, reads-controlled unitaries.
- `QuantumQueryComplexity/Quantum/DecisionTree.lean` (UB2): G1, decision trees cost what they
  read; G2, derived oracles.
- Earlier library modules used: `Quantum/Algorithm.lean` (`QAlg`), `Quantum/Oracle.lean`
  (`oracleMap`), `Quantum/Relation.lean` (`goodProb`), `Quantum/Control.lean`
  (`QRoutine.control`), `Quantum/Clock.lean` (`embedClock`), `Quantum/Amplitude/Fourier.lean`
  (`fourierMat`), `Quantum/Approximation.lean` (`sqrt_qProb_le_add`), `Quantum/PostQuery.lean`
  (`QAlg.postQuery`), `Quantum/Postcomp.lean` (`QAlg.postcomp`), `Quantum/Padding.lean`
  (`padAlg`), `Quantum/FirstOf.lean` (`OTrial`, `OTrial.firstOf`), `Quantum/ProductRun.lean`
  (`Realizes`), `Quantum/AdaptiveRun.lean` (`Realizes.bind`) and `Quantum/Amplitude/Search.lean`
  (`searchAlg`).

From the lower bound: `Distributions` (`IsWeldedTrees`, `upDeg`, `downDeg`), `Paths` (`IsWalk`),
`Oracle` (`oracleOf`), `WordOracle` (`wordSuccessProb`), `Lower/OracleModels` (`nbrSet`, `adjOf`,
`adjPort`, `adjacency_simulation`, `value_simulation`, the value and adjacency-list lower bounds)
and `Lower/Main` (`query_lower_bound_worstCase_explicit`).

## The correspondence

### The main results

| Source | Lean | Class | Note |
| --- | --- | --- | --- |
| [Bel24, Theorem 1] (informal): `O(n)` iterations of a discrete-time quantum walk on a welded tree graph of depth `n` find the vertex of the opposite tree | `exit_finding`: `10⁴ (n + 1)` adjacency-list queries, success `≥ 2/3` on every valid instance, every `n` | Explicit constant | Also changes of statement: the oracle, every valid instance, every height, success `2/3`. Proved from `exists_exitTrial` (`207/256`), padded |
| [WT26, §1, p. 2]: "an algorithm can find a path in `O(n · 2^{n/3})` queries", and it "produces a shortest entrance-exit path" | `path_finding`: `⌊10⁴ (n + 1) 2^{n/3}⌋` adjacency-list queries, success `IsShortestWalk` with probability `≥ 2/3` on every valid instance, every `n` | Explicit constant | Also changes of statement: as for `exit_finding`, and shortest walks. Proved from `exists_pathAlg` (`pathBudget n` queries), padded |
| none: exit finding with the word-XOR oracle (26) of [WT26] | `exit_finding_word` (`6 · 10⁴ (n + 1)` queries) | Change of statement | `adjacency_simulation` applied to `exit_finding` |
| [WT26, §1, p. 2], pathfinding, in the oracle (26) of the paper's theorems | `path_finding_word` (`6 ⌊10⁴ (n + 1) 2^{n/3}⌋` queries) | Change of statement | `adjacency_simulation` applied to `path_finding` |
| none: the value oracle `Function.uncurry F` | `exit_finding_value`, `path_finding_value` (the same counts as the word-XOR versions) | Change of statement | `adjacency_value_simulation` |
| [WT26, §1, p. 2]: the lower bound "is nearly tight", and "finding any entrance-exit path is just as difficult as finding a shortest one up to factors polynomial in `n`"; [WT26, §1.2, p. 8]: `Ω((2^n/n)^{1/3})` queries against `O(n 2^{n/3})` | `pathfinding_tight_adjacency` (`108 · 10¹⁵`), `pathfinding_tight_value` (`36 · 10¹⁵`), `pathfinding_tight_word` (`18 · 10¹⁵`), each for `n ≥ 16` | Change of statement | The upper bound (shortest walks) and the worst-case lower bound (any walk), side by side |

### Valid instances as layered graphs (UB3)

| Source | Lean | Class | Note |
| --- | --- | --- | --- |
| [Bel24, §2.3]: two complete binary trees of depth `n` whose leaves are joined by a cycle alternating between the trees; [WT26, §3.1]: labels in `[0, M]`, `M = 2^{2n}`, the entrance label fixed to `0` | `IsWeldedTrees` (lower bound), `IsColumnFn`, `isWeldedTrees_iff` | As in the source | The lower bound's definition: every labelled instance with entrance `0` |
| implicit: welded trees graphs are simple | `eq_of_nbLabel_eq` (`1 ≤ n`): two colors leading from `l` to the same other label are equal | As in the source | Implicit. At height `0` the two colors at the entrance both lead to the exit |
| [Bel24, Definition 7] for welded trees: columns `S_0, …, S_{2n+1}` with `\|S_0\| = \|S_{2n+1}\| = 1`, edges between consecutive columns only, degrees constant on each column | `col_of_mem_nbrSet`, `nbrSet_eq_empty`, `card_nbrSet_up`, `card_nbrSet_down` (`1 ≤ n`), `card_column` (column `c` has `2^{min(c, 2n+1−c)}` labels, every height) | As in the source | Assumed in [Bel24]; derived here from `IsWeldedTrees` |
| [Bel24, §5]: `\|S_{i−1}\| d⁺_{i−1} = \|S_i\| d⁻_i = \|L_i\|` and `W_i = \|L_i\|` | `card_layer` (`1 ≤ n`): `2^{min(c+1, 2n+1−c)}` edges between columns `c` and `c + 1`; `card_edgeLayer` (UB4) | As in the source | |
| [Bel24, §2.2]: the algorithm "can test whether `u` is marked"; [Bel24, §5]: "an oracle that can tell whether a vertex `v` equals `t`" | `exitTest_iff` (`1 ≤ n`): `u ≠ 0 ∧ adjOf F (u, 1) ≠ none ∧ adjOf F (u, 2) = none ↔ u = e` | Change of statement | No marking oracle (below) |
| implicit in [WT26, §1] ("a shortest entrance-exit path") | `two_mul_add_one_le_length` (every walk from `0` to `e` has at least `2n + 1` labels, every height), `isShortestWalk_of_length`, `IsShortestWalk.nodup`, `IsShortestWalk.isWalk` | As in the source | Implicit; the success notion is a change of statement (below) |
| [WT26, §1]: "a nonbacktracking walk of length `n` from the entrance finds a leaf on the left side of the weld, and a nonbacktracking walk of length `n` from the exit finds a leaf on the right side" | `nbStep`, `nbPair`, `nbWalkFrom`, `nbWalk`, `nbEnd`, `nbParent`; `length_nbWalk` (one label per bit), `getLastD_nbWalk` (the last label is `nbEnd`), `dropLast_getLastD_nbWalk` (the one before is `nbParent`), `take_nbWalk` (prefixes of the walk are the walks of prefixes of the bits); `isWalk_nbWalk_entrance`, `isWalk_nbWalk_exit` (`1 ≤ n`, at most `n` steps: a walk to its end, in column `bs.length`, resp. `2n + 1 − bs.length`) | As in the source | Bit `false` (`true`) takes the smallest (second smallest) neighbor other than the previous label |
| implicit in [WT26, §1] (the collision search over leaves) | `nbEnd_entrance_injOn`, `exists_nbEnd_entrance`, `nbEnd_exit_injOn`, `exists_nbEnd_exit` (the end is a bijection from bit lists of length `n` onto column `n`, resp. `n + 1`); `nbrSet_erase_nbParent_exit` | As in the source | Implicit |
| none | `card_le_card_weldNbrs` (`\|S\| ≤ \|N(S) ∩ col⁻¹(n + 1)\|` for `S ⊆ col⁻¹(n)`, Hall's condition) | Change of proof | Gives the count of marked strings (below) |
| [WT26, §1]: a shortest entrance–exit path "by joining two root-to-leaf paths across a single weld edge" | `isWalk_reverse`, `isShortestWalk_splice`: `nbWalk F 0 bl ++ (e :: nbWalk F e br).reverse` is a shortest walk for bit lists of length `n` whose ends are adjacent | As in the source | |

### [Bel24]: the walk and its transduction (UB4)

| Source | Lean | Class | Note |
| --- | --- | --- | --- |
| [Bel24, §2.2]: the extended graph `G′` with dangling edges `ss′` and `t′t`, the space `ℂ^{E ∪ E′}`, edges oriented from `A` to `B`; [Bel24, §5]: dangling weights `W_0`, `W_{n+1}` | `WalkReg`, `InA` (even columns), `InB` (odd columns), `edgeLayer`, `srcVec` (`\|0, ⊥⟩`), `tgtVec` (`\|⊥, e⟩`), `exitWeight` | Change of statement | Realized inside the functions on the walk register, the edge `{u, w}` with `u ∈ A` as `\|u, w⟩`; `W_0 = 1`, `W_{2n+2} = exitWeight n` (below) |
| [Bel24, (2)]: `ψ_u = ∑_{e∼u} √w_e \|e⟩` | `starVec` | As in the source | Weight `1` on ordinary edges and on `ss′`, `exitWeight n` on `t′t` |
| [Bel24, Definition 4]: `R_A`, `R_B` (negation on the span of the stars of one part, identity on its orthogonal complement), `U = R_B R_A` | `starProj`, `reflA`, `reflB`, `walkU`; `qInner_starVec_eq_zero`, `refl_mulVec`, `reflA_mulVec_of_mem_span`, `reflA_mulVec_of_orthogonal`, `reflB_mulVec_of_mem_span`, `reflB_mulVec_of_orthogonal` | As in the source | `reflA = 1 − 2 ∑_{u ∈ A} \|ψ_u⟩⟨ψ_u\|/‖ψ_u‖²`, a reflection because the stars of one part are pairwise orthogonal; the laws hold for every `F` and `col` |
| [Bel24, §5]: `W_i = \|L_i\|`, `C_k = ∏_{i=1}^{k} (W_{i−1}/W_i)^{(−1)^i}`, and the choice of `W_{n+1}` with `C_{n+1} = 1` | `layerWeight`, `ratioC`, `ratioC_eq` (the values of `C_k`), `ratioC_two_mul_add_two` (`C_{2n+2} = 1`), `card_edgeLayer` | As in the source | `2n + 1` layers, `W_k = 2^{min(k, 2n+2−k)}`; the plan's table of `C_k` is `ratioC_eq` |
| [Bel24, proof of Theorem 8]: `v₂ = ∑_k (−1)^{⌊k/2⌋} √C_k \|L_k⟩` and `v₃ = ∑_k (−1)^{⌈k/2⌉} (1/√C_k) \|L_k⟩`; (15): the catalyst `(v₂ + v₃)/2` | `amp2`, `amp3` (the values per edge), `catalyst2`, `catalyst3`, `catalyst`, `catalyst_eq_zero_of_none` | As in the source | `amp2 n k = (−1)^{⌊k/2⌋} √(C_k/W_k)`, `amp3 n k = (−1)^{⌈k/2⌉}/√(C_k W_k)`; the catalyst vanishes on every register state with a `⊥` |
| [Bel24, proof of Theorem 8], on the flattened graph `Ḡ′`: `\|s⟩ + v₂ ∈ span{ψ_v : v ∈ Ā}`, `v₂ + (−1)^{(n+1)/2} \|t⟩ ⊥ span{ψ_v : v ∈ B̄}`, `\|s⟩ + v₃ ⊥ span{ψ_v : v ∈ Ā}`, `v₃ + (−1)^{(n+1)/2} \|t⟩ ∈ span{ψ_v : v ∈ B̄}` | `srcVec_add_catalyst2_mem_span`, `catalyst2_add_tgtVec_orthogonal`, `srcVec_add_catalyst3_orthogonal`, `catalyst3_add_tgtVec_mem_span` (`1 ≤ n`, sign `σ`) | Change of proof | On `G′` itself, column by column, without Proposition 9; orthogonality is stated star by star |
| [Bel24, proof of Theorem 8], the coefficient identities behind these four facts | `extDown`, `extUp`, `edgeWeight`, `degree_balance`, `ratioC_succ_of_even`, `ratioC_succ_of_odd`, `amp2_even`, `amp2_odd`, `amp3_even`, `amp3_odd`, `sum_nbrSet_eq` | Change of proof | One scalar identity per column, for every `n ≥ 1` (`sum_nbrSet_eq` uses the degrees of positive height) |
| [Bel24, (13)–(15)]: the actions of `R_A` and `R_B` on the four vectors, and `−U (\|s⟩ + v) = (−1)^{(n+1)/2} \|t⟩ + v` | `neg_mul_mulVec_of_four`, `neg_walkU_mulVec_srcVec_add_catalyst` (`1 ≤ n`): `−U (\|s⟩ + v) = σ \|t⟩ + v` | Change of statement | One valid instance, an exact identity; Belovs's `n` is the number of layers, here `2n + 1` (below) |
| [Bel24, Theorem 8]: transduction complexity at most `(1/2) ∑_k (C_k + 1/C_k)` | `qNormSq_catalyst` (`‖v‖² = (1/4) ∑_{k=1}^{2n+1} W_k (amp2 n k + amp3 n k)²`), `qNormSq_catalyst_le` (`‖v‖² ≤ 5 (n + 1)`) | Change of statement | Below |
| [Bel24, Theorem 6] (odd depth): `−U` transduces `\|s⟩` into `\|t⟩` with transduction complexity at most `3 (n + 1)` | the odd case of `neg_walkU_mulVec_srcVec_add_catalyst` (`σ = 1`) with `qNormSq_catalyst_le` | Change of statement | The bound `5 (n + 1)`, not `3 (n + 1)` (below) |
| none | `qInner_srcVec_walkU_srcVec`: `⟨s\|U\|s⟩ = 1/3` | Change of statement | Fixes the sign convention of the reflections (below) |

### [BJY23, Theorem 5.5] and the walk in the query model (library T and G0, UB5)

| Source | Lean | Class | Note |
| --- | --- | --- | --- |
| [BJY23, (5.1)], with the privacy qubit of (5.4): `S` transduces `ξ` into `τ` with catalyst `v` when `S (ξ ⊕ v) = τ ⊕ v` | `QuantumQueryComplexity.Transduces` | Change of statement | A privacy predicate on basis states; no unitarity, no minimality (below) |
| [BJY23, Theorem 5.5] (restated as [Bel24, Theorem 3]): an algorithm with `K` controlled applications of `S` maps `ξ` to within `2 √(W(S, ξ)/K)` of `τ` | `QuantumQueryComplexity.Transducer.circuit`, `QuantumQueryComplexity.Transducer.ctrlAt`, `QuantumQueryComplexity.Transducer.tick`, `QuantumQueryComplexity.Transducer.prep`, `QuantumQueryComplexity.Transducer.circuit_close` (`≤ 2‖v‖/√K` for every catalyst `v`) | Change of statement | Any catalyst (below) |
| the same, with queries | `QuantumQueryComplexity.exists_transducerRoutine`, `QuantumQueryComplexity.exists_transducerRoutine_encoded`, `QuantumQueryComplexity.exists_transducerRoutine_of_realizes` (`K · R.len` queries), `QuantumQueryComplexity.Transducer.routine` | Change of statement | Routines of the query model (below) |
| [BJY23, Example 5.3] | the library's `Test/Transducer.lean` | As in the source | A library check |
| [Bel24, §2.2]: diffuse and shift: `D` reflects the states `ψ_{(u,0)} = \|u⟩ ⊗ ∑_v √w_{uv} \|v⟩`, the shift swaps the two registers, the dangling edges are `\|s⟩\|⊥⟩` and `\|⊥⟩\|t⟩` | `portAddr`, `ExitPorts`, `portVec`, `diffBlock`, `diffBlocks`, `diffMat`, `swapMat`, `regWalk` (`U_reg = Sw D Sw D`), `diffBlock_mem_unitaryGroup` (each block is unitary, for every `φ`), `diffBlock_mulVec_self`, `diffBlock_mulVec_of_orthogonal`, `portVec_adjOf`, `regWalk_mem_unitaryGroup` | Change of statement | `φ_u` from three port reads; unitary on every table (below) |
| [Bel24, §2.2]: in `G × K₂`, `D = R_{V×{0}}` and `SDS = R_{V×{1}}`, so `U = SDSD` is one step of the walk, which stays in the first component | `Oriented`, `regWalk_mulVec_of_oriented` (`1 ≤ n`): `U_reg ψ = U ψ` for `ψ` supported on oriented states | Change of proof | Below |
| [Bel24, Theorem 8] for the register walk, with public space `ℂ^{E′}` (§2.2) | `walkPriv`, `neg_regWalk_mulVec_srcVec_add_catalyst`, `regWalk_transduces`, `exists_regWalk_transduces` (`‖v‖² ≤ 5 (n + 1)`, `1 ≤ n`) | Change of statement | Every register state with a `⊥` is public (below) |
| none | `qInner_srcVec_regWalk_srcVec`: `⟨s\|U_reg\|s⟩ = 1/3` | Change of statement | The sign test for the register walk |
| [Bel24, §2.3]: the walk can use "the same algorithm as in [16, Appendix A] with minor modification to include the new dangling edges"; [LLL24, Appendix A]: `U_φ : \|u, ⊥⟩ ↦ \|u, φ(u)⟩` with two queries to the oracle (1.2) | `QuantumQueryComplexity.readAnswers`, `QuantumQueryComplexity.readCtrlMat`, `QuantumQueryComplexity.readPark`, `QuantumQueryComplexity.exists_readGadget` (`2k` queries), `QuantumQueryComplexity.readGadget`; `exists_diffRoutine` (`D`, `6` queries), `exists_walkRoutine` (`−U_reg`, `12` queries) | Change of proof | Read, reflect, read again (below) |

### Exit finding (UB5)

| Source | Lean | Class | Note |
| --- | --- | --- | --- |
| [Bel24, Theorems 3 and 8], [Bel24, Theorem 1]: `O(n)` iterations of the walk find `t` | `clockSize` (`K = 320 (n + 1)`), `two_mul_sqrt_div_sqrt_clockSize` (error `1/4`), `walkEnc`, `embedVia_walkEnc`, `clockRead`, `qProb_clockRead_target`, `exists_walkAlg` (`1 ≤ n`: `12 K` queries, `Pr[e] ≥ 9/16`); `QuantumQueryComplexity.sqrt_qProb_le_add` | Explicit constant | The readout is the second walk register |
| none: a verification of the output | `exitCheck`, `exitCheck_adjOf`, `exists_exitTrialOnce` (`trialBudget n = 12 K + 3` queries, `Pr[some e] ≥ 9/16`, `Pr[some u] = 0` for `u ≠ e`); `QuantumQueryComplexity.QAlg.postQuery`, `QuantumQueryComplexity.postQuery_prob_eq_sum` | Change of statement | Success notion (below) |
| none: two trials | `exists_exitTrial_of_pos`, `pr_none_add_pr_some_of_forall_ne`, `exists_exitTrial` (`exitBudget n` queries, `Pr[some e] ≥ 207/256`, no wrong label, every `n`); `QuantumQueryComplexity.OTrial`, `QuantumQueryComplexity.OTrial.firstOf`, `QuantumQueryComplexity.OTrial.pr_firstOf_none` | Change of statement | The option-valued law (below) |
| none: height `0` | `eq_one_of_isWeldedTrees_zero`, `exists_exitTrial_zero` | Change of statement | Every height (below) |
| [Bel24, Theorem 1] | `exit_finding`; `trialBudget`, `exitBudget`, `exitBudget_eq`, `exitBudget_le`; `QuantumQueryComplexity.QAlg.postcomp`, `QuantumQueryComplexity.qProb_comp_ge`, `QuantumQueryComplexity.padAlg`, `QuantumQueryComplexity.padAlg_prob` | Explicit constant | `none` read as `0`, padded from `exitBudget n` to `10⁴ (n + 1)` |

### Pathfinding, after [WT26, §1] (UB6; library G1 and G2)

| Source | Lean | Class | Note |
| --- | --- | --- | --- |
| [WT26, §1]: "First, run the quantum walk algorithm to find the exit." | `exists_exitTrial`, stage 0 of `exists_pathAlg_pos` | Change of proof | Belovs's walk, not the walk of [CCD+03]; the option-valued law (below) |
| [WT26, §1]: nonbacktracking walks of length `n` from the entrance to left leaves | `leftBits`, `leftBits_le`, `bitsOf`, `leftWord`, `length_leftWord`, `leftWord_injective`, `leftWalks`, `walkLeaves`, `realizes_leftWalks` (`3n · 2^a` queries, output with probability one); `PortTree`, `portSet`, `portSet_adjOf`, `portRow`, `relabelTree`, `walkTree`, `eachTree`; `QuantumQueryComplexity.ReadTree`, `QuantumQueryComplexity.ReadTree.realizes` (G1) | Change of proof | `2^a` walks, `a = ⌈n/3⌉` (below) |
| [WT26, §1]: "we can determine with two queries whether a given left leaf is connected to a given right leaf" | `markedBit`, `leafTree`, `markTree`, `markTree_eval` (a decision tree of depth `3 (n + 1)`) | Change of proof | A membership test of a right leaf's ports against all stored leaves (below) |
| [WT26, §1]: "Using the collision algorithm of [BHT98], with each root-to-leaf evaluation costing `O(n)` queries, we can then find a pair of connected leaves in `O(n · 2^{n/3})` queries." | `searchBits`, `one_le_searchRounds`, `bitsFn`, `bitsFn_bijective`, `exists_bitsOf_eq`, `le_markedCount`, `exists_searchOnce`, `exists_searchTrial`, `searchStageBudget`; `QuantumQueryComplexity.searchAlg`, `QuantumQueryComplexity.searchBudget`, `QuantumQueryComplexity.markedCount`, `QuantumQueryComplexity.two_thirds_le_searchReturnProb`, `QuantumQueryComplexity.searchAlg_prob_some_of_unmarked`, `QuantumQueryComplexity.treeInput`, `QuantumQueryComplexity.exists_treeSim` (G2) | Change of proof | Amplitude amplification over the right walks, Hall's condition, a derived oracle (below) |
| [WT26, §1]: the output joins two root-to-leaf paths across a single weld edge | `spliceOut`, `spliceTree`, `realizes_spliceOut` (`3 (n + 1)` queries), `isShortestWalk_spliceOut` | As in the source | `L ++ (e :: R).reverse` with `2n + 1` labels for a marked string; `[]` when the search returns `none` or no stored leaf is adjacent |
| [WT26, §1]: the composed algorithm | `exists_collisionAlg` (`collisionBudget n` queries, success `≥ 8/9` given the exit), `exists_pathAlg_pos` (`≥ 23/32`), `isShortestWalk_zero`, `exists_pathAlg` (`pathBudget n` queries, every `n`); `sum_good_qProb_eq`, `sum_good_qProb_le`, `sum_image_good_qProb`; `QuantumQueryComplexity.Realizes`, `QuantumQueryComplexity.Realizes.bind` | Change of proof | Exact outcome laws (below) |
| [WT26, §1, p. 2]: `O(n · 2^{n/3})` queries | `collisionBudget`, `pathBudget`, `pathBudget_eq`, `pathBudget_le`, `pathBudget_le_floor`, `path_finding`; `QuantumQueryComplexity.padAlg_state` | Explicit constant | Constants below |

### Transfers and tightness (UB7, UB0)

| Source | Lean | Class | Note |
| --- | --- | --- | --- |
| none: the word-XOR oracle (26) | `exit_finding_word`, `path_finding_word`; `adjacency_simulation` (lower bound, milestone WT9) | Change of statement | `6q` word-XOR queries simulate `q` adjacency-list queries, with equal success on every `F` |
| none: the value oracle | `valuePort`, `valuePort_uncurry`, `adjacency_value_simulation`, `exit_finding_value`, `path_finding_value`; `QuantumQueryComplexity.exists_readsSim` | Change of statement | `6q` value queries simulate `q` adjacency-list queries; the decoding is a change of proof (below) |
| [WT26, §1, p. 2] and [WT26, §1.2, p. 8]: near tightness | `pathfinding_tight_adjacency`, `pathfinding_tight_value`, `pathfinding_tight_word` | Change of statement | Below |

## Changes of statement

### The oracle: the adjacency list, one port per query

[Bel24, §2.3] accesses the graph through an oracle that, given a vertex `u`, "outputs a list of its
three neighbours (or two neighbours in the case of `s` and `t`)", and implements the walk with the
algorithm of [LLL24, Appendix A]. That algorithm uses the oracle (1.2) of [LLL24, §1.2], which
XORs the three neighbours `Γ(u, i)` into three registers in one query, a missing neighbour being
`⊥`. [WT26] proves its lower bound for the colored word-XOR oracle (26), and describes the problem
with "an adjacency-list oracle" (§1, p. 1).

The primary model here is the adjacency list `adjOf F : Label n × Fin 3 → Option (Label n)` of the
lower bound's milestone WT9, queried with the library's swap oracle. One query returns one port:
port `j` of `v` holds the `j`-th neighbour of `v` in increasing label order, and `none` past the
degree. The table reveals no colors and is defined for every `F`, valid or not. Neighbours form the
set `nbrSet F v`, so two colors joining the same pair of labels share one port; at positive height
this does not happen (`eq_of_nbLabel_eq`). [LLL24, §1.2] remarks that an oracle returning one
neighbour per query changes the query complexity by at most a constant factor. Here that factor is
explicit: the diffusion reads and unreads three ports (`6` queries), and the verification of exit
finding reads three ports. The increasing order of the ports is what makes the exit test below a
test on two ports. The word-XOR oracle and the value oracle are reached by exact simulations (the
last two subsections).

### No marking oracle: the exit test

[Bel24, §2.2] lists among the primitives that "the algorithm can test whether `u` is marked", and
[Bel24, §5] assumes "an oracle that can tell whether a vertex `v` equals `t`". [LLL24, Remark 2.1]
notes that an oracle preparing the neighbour superposition `|u, φ(u)⟩` directly would need "an
additional oracle to check if `u` is the exit"; its Appendix A (step 2) recognizes the roots as the
vertices with exactly one `⊥` among their three neighbours. Here no marking oracle is assumed. On a
valid instance of positive height the roots are the only labels with exactly two neighbours, the
internal vertices have three and the other labels none, so the exit is the only label `u ≠ 0` whose
port `1` holds a label and whose port `2` is `none` (`exitTest_iff`). The guard `u ≠ 0` costs no
query. The diffusion applies the test to its own port reads (`ExitPorts`, `portVec`), and exit
finding applies it to verify its output (`exitCheck`). At height `0` the exit has one port and fails
the test, which is one reason why height `0` is handled separately.

### Every valid labelled instance, the algorithm fixed first

[Bel24] analyses the walk on "a welded tree graph", and [WT26, §1] sketches the algorithm for a
welded trees graph; neither fixes a quantifier order. Each endpoint here states
`∃ W, ∃ A, ∀ F e, IsWeldedTrees n F 0 e → 2/3 ≤ …`: one algorithm, with its finite workspace and its
query count, depending on `n` only, succeeds on every valid labelled welded trees graph of height
`n`, as in the worst-case lower bounds `query_lower_bound_worstCase_*`. `IsWeldedTrees` is the lower
bound's definition and does not refer to the distributions: any labels in `[0, 2^{2n}]`, any edge
colors with the degrees `upDeg`/`downDeg`, and any connected weld. The entrance label is `0`, as in
[WT26, §3.1] (`σ_label(0) = 0`) and [LLL24, Definition 1.1] (`s = 0^{2n}`); [Bel24] lets the
algorithm know `s`.

### Every height

[Bel24, Theorem 6] is for odd depth, and Theorem 8 for an odd number of layers (footnote 2 reduces
an even number to the odd case); [WT26] assumes `n` even for its lower bound (§3.1) and states the
upper-bound sketch without a parity condition. The endpoints here hold for every `n`.

- **`n ≥ 1`.** The construction. A welded trees graph of height `n` has `2n + 1` layers, always an
  odd number, so [Bel24, Theorem 8] applies at every height without the reduction of its footnote 2.
- **Height `1`** has no valid instance: `Label 1` has `5` elements, and the four columns need
  `1 + 2 + 2 + 1 = 6` labels. This count is not a Lean theorem; no proof needs it, since the
  construction for `n ≥ 1` covers height `1`.
- **Height `0`.** `Label 0 = Fin 2` and the exit of a valid instance is `1`
  (`eq_one_of_isWeldedTrees_zero`). Both colors at the entrance lead to the exit, so each root has a
  single port, and the exit fails the exit test. Exit finding announces `some 1` with no query,
  padded to `exitBudget 0` (`exists_exitTrial_zero`); pathfinding outputs `[1]`, a shortest walk
  (`isShortestWalk_zero`), as a decision tree of depth `0` run for `pathBudget 0` queries (the
  library's `ReadTree.realizes`).

### Explicit headline counts, reached by padding

[Bel24, Theorem 1] gives `O(n)` iterations of the walk (after Theorem 6: "By Theorem 3, it takes
`O(n)` iterations of the quantum walk to find `t`"), and [WT26, §1] `O(n · 2^{n/3})` queries. The
endpoints carry the headline counts `10 ^ 4 * (n + 1)` (`exit_finding`) and
`⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊` (`path_finding`; a real power under the
natural floor). The constructions make fewer queries,
`exitBudget n = 7680 (n + 1) + 6 ≤ 10⁴ (n + 1)` (`exitBudget_eq`, `exitBudget_le`) and
`pathBudget n ≤ ⌊10⁴ (n + 1) 2^{n/3}⌋` (`pathBudget_le`, `pathBudget_le_floor`), and are padded with
idle queries to the headline counts by the library's `padAlg`, which changes no outcome probability
(`padAlg_prob`, `padAlg_state`). The headline statements were frozen in milestone UB0, before the
constructions, so they do not depend on the internal accounting. The word-XOR and value versions
multiply the padded counts by `6`; simulating before padding would give `6 · exitBudget n` and
`6 · pathBudget n`.

### Success 2/3: verification, the option-valued exit law and two trials

[Bel24, Theorem 3] and [BJY23, Theorem 5.5] bound the distance of the final state from the target
state; [WT26, §1] gives no success probability. The endpoints fix the threshold `2/3`.

- **One walk** (`exists_walkAlg`). With `K = 320 (n + 1)` clock values the final state is within
  `1/4` of `|0⟩_K ⊗ σ|⊥, e⟩`, whose readout is `e` (`qProb_clockRead_target`), so the second walk
  register reads `e` with probability at least `(3/4)² = 9/16` (the library's
  `sqrt_qProb_le_add`).
- **Verification** (`exitCheck`, `exists_exitTrialOnce`). After the walk, the output `u` is read
  again classically: three port queries at `u` (the library's `QAlg.postQuery`), and the trial
  announces `some u` if `u ≠ 0` and the answers pass the exit test, `none` otherwise. On a valid
  instance of positive height only the exit passes (`exitCheck_adjOf`), so a trial outputs `some e`
  with probability at least `9/16` and never a wrong label.
- **Two trials** (`exists_exitTrial`). The library's `OTrial.firstOf` runs two trials and returns
  the first output that is not `none`. Its failure probability is the product of the two
  (`OTrial.pr_firstOf_none`), at most `(7/16)² = 49/256`, so it outputs `some e` with probability
  at least `207/256` and `some u` with probability `0` for `u ≠ e`: the **option-valued law**.
  `exit_finding` reads `none` as `0`.
- **Why the option-valued law.** Pathfinding composes exit finding with the collision stages, which
  succeed with probability at least `8/9` given the exit (`exists_collisionAlg`): each search
  returns a string with probability at least `2/3` and never an unmarked one (`exists_searchOnce`),
  and two searches fail with probability at most `1/9` (`exists_searchTrial`). The product
  `(207/256) · (8/9) = 23/32` is at least `2/3` (`exists_pathAlg_pos`); the product
  `(2/3) · (8/9) = 16/27` of the endpoint thresholds is not.

### Shortest walks

[WT26, §1]: "the pathfinding algorithm produces a shortest entrance-exit path by joining two
root-to-leaf paths across a single weld edge". Outputs here are label lists after the entrance, as
in the lower bound's label-only outputs, and success is `IsShortestWalk F 0 p e`: a walk from `0`
to `e` no longer than any walk. It is defined against every walk, so it does not presuppose the
distance. Milestone UB3 proves the distance: every walk from `0` to `e` has at least `2n + 1`
labels (`two_mul_add_one_le_length`), so a walk with `2n + 1` labels is shortest
(`isShortestWalk_of_length`). A shortest walk visits no label twice, the entrance included
(`IsShortestWalk.nodup`), so it is a path in the paper's sense, and it is a walk
(`IsShortestWalk.isWalk`), the success notion of the lower bound. When the search returns a
marked string, the algorithm outputs `L ++ (e :: R).reverse`, exactly `2n + 1` labels (`spliceOut`,
`isShortestWalk_spliceOut`); when it returns `none`, or no stored leaf is adjacent (which has
probability zero on a marked string), it outputs `[]`, which is not a walk.

### Theorems 6 and 8 of [Bel24]: one instance, an explicit catalyst, `‖v‖² ≤ 5 (n + 1)`

[Bel24, Theorem 8]: for an extended 1-dimensional hierarchical graph with `C_{n+1} = 1` (there `n`
is the number of layers), `−U` transduces `|s⟩` into `(−1)^{(n+1)/2} |t⟩` with transduction
complexity at most `(1/2) ∑_{k=1}^{n} (C_k + 1/C_k)`. [Bel24, Theorem 6] is the welded tree graph of
odd depth `n`, with transduction complexity at most `3 (n + 1)`. The transduction complexity is
`‖v(S, ξ)‖²` ([Bel24, §2.1]), for the minimal catalyst of [BJY23, Theorem 5.1(b)].

Here (`Upper/Transduction.lean`), for `F`, `e` and `col` with the involutions,
`IsColumnFn n F 0 e col` and `1 ≤ n`:
`(-walkU F col e) *ᵥ (srcVec n + catalyst F col) = σ • tgtVec e + catalyst F col`
(`neg_walkU_mulVec_srcVec_add_catalyst`) with the explicit catalyst `v = (v₂ + v₃)/2` of
[Bel24, (15)], and `qNormSq (catalyst F col) ≤ 5 (n + 1)` (`qNormSq_catalyst_le`).

- **Welded trees only.** The graph has `2n + 1` layers with `W_k = 2^{min(k, 2n+2−k)}` edges; the
  general hierarchical graph of [Bel24, Definition 7] is not defined.
- **No minimal catalyst.** The transduction complexity `W(S, ξ)` is not defined. The library's
  transducer theorem takes any catalyst, and the bound is on this one.
- **The bound.** The exact norm is `(1/4) ∑_{k=1}^{2n+1} W_k (amp2 n k + amp3 n k)²`
  (`qNormSq_catalyst`). Per layer, `W_k (amp2 + amp3)²/4 ≤ W_k (amp2² + amp3²)/2 = (C_k + 1/C_k)/2`,
  which is Belovs's bound term by term. With `C_k ∈ {1/2, 1, 2}` (odd `n`) or `{1, 2, 4}` (even
  `n`), `C_k + 1/C_k ≤ 17/4`, so `‖v‖² ≤ (17/8)(2n + 1) ≤ 5 (n + 1)`. Belovs's sum is not stated as
  a Lean theorem, and at odd `n` the bound `5 (n + 1)` is weaker than Theorem 6's `3 (n + 1)`.
- **Theorem 6 is the odd case.** [Bel24, §5] says of its example at depth `3`: "This analysis is
  identical to the one done in Section 4", and the caption of its Figure 5 calls the vectors
  "equivalent to the ones in Figure 4", the vectors of Theorem 6. At odd `n`, `exitWeight n = 1` is
  the weight of [Bel24, §2.3].
- **The clock.** The constant enters the clock size: `K = clockSize n = 320 (n + 1)` makes the error
  `2 √(5 (n + 1))/√K = 1/4` (`two_mul_sqrt_div_sqrt_clockSize`).

### The dangling edge of the exit: weight `1` or `4`

[Bel24, §2.2] gives both dangling edges weight `1` ("Each edge in `E′` has weight 1"), and so does
§2.3. [Bel24, §5] lets them have weights `W_0` and `W_{n+1}` ("We do not assume they are equal to 1
here"), and Theorem 8 requires `C_{n+1} = 1`, which fixes `W_{n+1}` once `W_0` is chosen. Here
`W_0 = 1` and `W_{2n+2} = exitWeight n`: `1` for odd `n` and `4` for even `n`, the values with
`C_{2n+2} = 1` (`ratioC_two_mul_add_two`). At odd heights the walk is that of §2.3; at even heights
it is that of §5, as in [Bel24, Figure 6] (depth `2`, `W_0 = 1`, `W_{n+1} = 4`). The weight enters
the star of the exit (`starVec`: `√W_{2n+2}` on `|t⟩`) and the diffusion: `φ_u` has the coefficient
`√W_{2n+2}` on `|⊥⟩` at a label `u ≠ 0` that passes the exit test (`portVec`, `portVec_adjOf`).

### The sign `σ = (−1)^{n+1}`, the phase of `−U`, and the sign of the reflections

- **The target.** [Bel24, Theorem 8] transduces into `(−1)^{(n+1)/2} |t⟩`, its `n` being the number
  of layers. A welded trees graph of height `n` has `2n + 1` layers, so the sign is
  `σ = (−1)^{n+1}`; Theorem 6 (odd depth) has `σ = 1`. The Lean target is `σ • tgtVec e`. The final
  state of a walk is close to `|0⟩_K ⊗ σ|⊥, e⟩`, and the readout does not see `σ`
  (`qProb_clockRead_target`).
- **The phase.** As in [Bel24, Theorems 6 and 8], the transducer is `−U` ("the only difference
  between operators used in Theorems 5 and 6 is the global phase"). The routine of
  `exists_walkRoutine` realizes `−U_reg`.
- **The reflections.** [Bel24, Definition 4] defines `R_A` as negation on the span of the stars
  and the identity on its orthogonal complement: `reflA = 1 − 2 P_A`. The diffusion block is
  `D_u = I − 2 |φ_u⟩⟨φ_u|/‖φ_u‖²` (`diffBlock`), the identity on the row `⊥` and on the rows with
  `φ_u = 0` (`diffBlocks`). The coin of [LLL24, (2.5)–(2.6)], `2|φ(u)⟩⟨φ(u)| − I`, has the opposite
  sign on each vertex row. The module documentation of `Upper/Transduction.lean` records that the
  catalyst identity alone does not fix this sign (with `2P − I` on the active rows, `⟨s|U|s⟩` would
  be `−1/3`; not a Lean theorem), so the sign is pinned by `⟨s|U|s⟩ = 1/3` for Belovs's walk
  (`qInner_srcVec_walkU_srcVec`) and for the register walk (`qInner_srcVec_regWalk_srcVec`). These
  values are not in the sources.

### The register walk and its public space

[Bel24, §2.2] embeds the walk into the span of `|u⟩|v⟩`, where `|u⟩|v⟩` is the edge between
`(u, 0)` and `(v, 1)` of `G × K₂`, represents the dangling edges as `|s⟩|⊥⟩` and `|⊥⟩|t⟩`, and
says that the diffusion "should be modified accordingly". Its public space is `ℂ^{E′}`, spanned by
the dangling edges, and its private space `ℂ^E`.

Here (`Upper/Walk.lean`) the register is `WalkReg n = Option (Label n) × Option (Label n)`. The
diffusion `diffMat x` reflects the second register about `φ_u`, controlled by the label `u` in the
first register, and is the identity on the row `⊥`. `φ_u` is computed from the three port answers
alone (`portVec`): the coefficient of `|w⟩` is the number of ports holding `w`, and the coefficient
of `|⊥⟩` is `1` at `u = 0`, `√W_{2n+2}` at a label `u ≠ 0` that passes the exit test, and `0`
otherwise. The diffusion is defined, and unitary, for every table `x`: every block is unitary
(`diffBlock_mem_unitaryGroup`, `diffBlocks_mem_unitaryGroup`), hence so is the controlled matrix
`diffMat x = readCtrlMat (portAddr n) (diffBlocks n) x` (the library's
`readCtrlMat_mem_unitaryGroup`), and so is the walk (`regWalk_mem_unitaryGroup`). On a valid
instance of positive height `φ_u` is the star of `u` (`portVec_adjOf`). The privacy predicate of
the transduction is `walkPriv` ("both registers hold labels"), so every register state with a `⊥`
is public, not only `|s⟩` and `|t⟩`. This is harmless:
the transducer theorem needs only unitarity and the catalyst identity, and the catalyst vanishes on
every state with a `⊥` (`catalyst_eq_zero_of_none`). `regWalk_transduces` states the transduction
as the library's `Transduces walkPriv`, and `exists_regWalk_transduces` gives a catalyst with
`‖v‖² ≤ 5 (n + 1)` from `IsWeldedTrees` and `1 ≤ n`.

### [BJY23, Theorem 5.5]: any catalyst, a privacy predicate, routines

[BJY23, Theorem 5.5] (restated as [Bel24, Theorem 3]): for spaces `H`, `L` and `K > 0`, an
algorithm that "conditionally executes `S` as a black box `K` times, and uses `O(K)` other
elementary operations" maps `ξ` to `τ′` with `‖τ′ − τ(S, ξ)‖ ≤ 2 √(W(S, ξ)/K)`, for every
transducer `S` and every `ξ ∈ H`. The library (`Quantum/Transducer.lean`, milestone UB1) states:

- **Any catalyst.** `Transducer.circuit_close`: for a unitary `S`, `0 < K` and
  `Transduces priv S ξ τ v`, `‖circuit K S priv (|0⟩ ⊗ ξ) − |0⟩ ⊗ τ‖ ≤ 2‖v‖/√K`. By
  [BJY23, Claim 5.2] (`W(S, ξ) ≤ ‖v‖²` for every catalyst) the paper's bound implies this one, and
  this one at the minimal catalyst is the paper's. The library never needs [BJY23, Theorem 5.1];
  the proof is the paper's two perturbations, (5.5)–(5.6) and (5.8)–(5.9), with any catalyst.
- **Privacy.** A predicate on basis states replaces the privacy qubit `P` of (5.4): public vectors
  vanish on private basis states, private vectors on public ones (`Transduces`), and `S` is a
  unitary on the whole space. `Transduces` assumes neither unitarity nor minimality.
- **The steps.** Step 1 is the fixed unitary `fourierMat K` on the clock, whose column `0` is
  uniform (`Transducer.prep`). Step 2(a) applies `S` on the clock branch `t` (`Transducer.ctrlAt`).
  Step 2(b) is the same permutation in every round, the cyclic advance of the clock on every private
  basis state (`Transducer.tick`); in round `t`, [BJY23] replaces `|t⟩_K` by `|t + 1⟩_K`,
  conditioned on the privacy qubit, with `|K⟩_K = |0⟩_K`. Step 3 is the adjoint of step 1.
- **Routines.** `exists_transducerRoutine` and `exists_transducerRoutine_of_realizes`: for a routine
  `R` with queries and `0 < K`, one routine fixed before the input, with exactly `K · R.len`
  queries, maps the clock-`0` embedding of `ξ` to within `2‖v‖/√K` of that of `τ` on every input
  whose `R.run` transduces `ξ` into `τ`. The controlled applications are the library's
  `QRoutine.control` (no extra queries); the `O(K)` other operations are input-independent unitaries
  and are not counted. The second form is for a walk register embedded injectively into the
  routine's basis (`Transducer.embedVia`), here along `walkEnc` with the query registers idle and
  the scratch blank (`embedVia_walkEnc`).

### Other oracle models: word-XOR and value, at six times the queries

[Bel24] and [WT26, §1] state their upper bounds for adjacency oracles only. The word-XOR oracle
`oracleOf F` is the oracle (26) of [WT26]'s theorems, and the value oracle `Function.uncurry F` is
the lower bound's milestone WT9 model. `adjacency_simulation` (WT9) turns every adjacency-list
algorithm into a word-XOR algorithm with `6q` queries and the same success probability, for every
`q`, every `F` and every relation on outputs: three word reads at `labelWord v`, decoded by
`adjPort`, then three more to unread them. `adjacency_value_simulation` (UB7) does the same with
`6q` value queries (see the decoding by `valuePort` under changes of proof). Both equalities hold
for every `F`, so the worst-case statements transfer verbatim: `exit_finding_word` and
`exit_finding_value` at `6 · 10⁴ (n + 1)` queries, `path_finding_word` and `path_finding_value` at
`6 ⌊10⁴ (n + 1) 2^{n/3}⌋`.

### Tightness: walks against shortest walks, `n ≥ 16`

[WT26, §1, p. 2]: "This lower bound is nearly tight since an algorithm can find a path in
`O(n · 2^{n/3})` queries", and "our lower bound shows that finding any entrance-exit path is just as
difficult as finding a shortest one up to factors polynomial in `n`"; [WT26, §1.2, p. 8]:
`Ω((2^n/n)^{1/3})` queries are required, while the algorithm uses `O(n 2^{n/3})`.

`pathfinding_tight_adjacency`, `pathfinding_tight_value` and `pathfinding_tight_word` state, for
`n ≥ 16`, the conjunction of the upper bound (the statement of `path_finding`, `path_finding_value`
or `path_finding_word`) and the worst-case lower bound for the same oracle: every algorithm that
outputs a walk (`IsWalk`) with probability at least `2/3` on every valid instance from `q ≥ 1`
queries has `q ≥ (2^n/(n + 1))^{1/3}/C`, with `C = 108 · 10¹⁵` (adjacency list), `36 · 10¹⁵`
(value) and `18 · 10¹⁵` (word-XOR). The upper bound outputs shortest walks and the lower bound
holds for any walk; since a shortest walk is a walk (`IsShortestWalk.isWalk`), both bounds apply to
both tasks. The two halves are separate statements: the polynomial factor between them is not
stated as an inequality, and no minimum query complexity is defined. `n ≥ 16` comes from the lower
bound.

## Changes of proof

### [Bel24, Theorem 8]: the four facts column by column, without Proposition 9

**Source.** [Bel24] proves Theorem 8 on the flattened graph `Ḡ′`, a line whose edges are the layer
states `|L_k⟩`, and transfers it to `G′` by Proposition 9 (on the span of `|L_0⟩, …, |L_{n+1}⟩`,
`R_A(G′)` and `R_B(G′)` agree with `R_Ā(Ḡ′)` and `R_B̄(Ḡ′)`), proved through (12).

**Lean.** The four facts are proved on `G′` itself. Each reduces to one scalar identity per
column: every vertex of column `c` meets `extDown n c` edges of layer `c` and `extUp n c` of layer
`c + 1` (counting the dangling edges), and the catalysts are constant on each layer. Membership in
the span says that the coefficients per unit weight on the two layers of a column agree;
orthogonality says that the weighted sum of the coefficients on the edges of a vertex vanishes
(`amp2_even`, `amp2_odd`, `amp3_even`, `amp3_odd`, from `ratioC_succ_of_even`,
`ratioC_succ_of_odd` and `degree_balance`). The sums over the neighbours of a vertex are split by
column with the degrees of UB3 (`sum_nbrSet_eq`), and the layer sizes come from UB3's `card_layer`
(`card_edgeLayer`). The reflection laws use that the stars of one part are pairwise orthogonal
(`qInner_starVec_eq_zero`, `refl_mulVec`). The four actions then combine as in
[Bel24, (13)–(15)] (`neg_mul_mulVec_of_four`). Proposition 9 is not stated.

### [Bel24, §2.2]: the register walk checked on the oriented states

**Source.** "It is easy to see that `D = R_{V×{0}}` and `SDS = R_{V×{1}}`, hence, `U = SDSD` equals
one step of the quantum walk on `G × K₂`", and a walk started in `(s, 0)` stays in the first
component.

**Lean.** A register state is oriented (`Oriented col`) when its first label, if any, is in `A` and
its second, if any, in `B`. On a valid instance of positive height, `U_reg ψ = U ψ` for every `ψ`
supported on oriented states (`regWalk_mulVec_of_oriented`): the stars of UB4 are the vectors
`φ_u` placed in a row (`starVec_eq_rowVec_of_inA`, `starVec_eq_rowVec_of_inB`), so the columns of
`D` at oriented states are those of `R_A` and the columns of `Sw D Sw` those of `R_B`
(`diffMat_apply_eq_refl`), and `R_A` keeps such vectors supported on oriented states
(`starVec_eq_zero_of_not_oriented`). Besides the edges of the first component of `G × K₂` and the
two dangling edges `|0, ⊥⟩` and `|⊥, e⟩`, the oriented states include the non-edges `|u, w⟩`, the
states `|u, ⊥⟩` with `u ≠ 0` and `|⊥, w⟩` with `w ≠ e` (always `u ∈ A`, `w ∈ B`), and `|⊥, ⊥⟩`; no
star has a coefficient there, so both walks fix them.
`|s⟩` and the catalyst are supported on oriented states (`srcVec_eq_zero_of_not_oriented`,
`catalyst_eq_zero_of_not_oriented`), so the transduction of UB4 carries over
(`neg_regWalk_mulVec_srcVec_add_catalyst`).

### [Bel24, §2.3] and [LLL24, Appendix A]: the diffusion by a read gadget, 12 queries per step

**Source.** [LLL24, §2] writes its coin as `C = U_φ Ref_⊥ U_φ†` (2.13) and builds
`U_φ : |u, ⊥⟩ ↦ |u, φ(u)⟩` with two queries to the row oracle (1.2) (Appendix A): query the three
neighbours, distinguish internal vertices, roots and non-vertices by the number of `⊥`, prepare
`φ(u)` from the answers (with a quantum Fourier transform on a qutrit at an internal vertex), and
query again to clean the scratch. [Bel24, §2.3] uses this "with minor modification to include the
new dangling edges".

**Lean.** No state `φ_u` is prepared. The library's read gadget (G0, `exists_readGadget`) realizes
a reads-controlled unitary: for addresses `addr c j` depending on a control value `c` and unitaries
`M c s` on a target register depending on `c` and the answers `s`, one routine with exactly `2k`
swap queries acts as `readCtrlMat addr M x` on the parked sector (`readPark`: query registers
idle, answer and scratch blank), for every input `x`. It reads the `k` addresses into blank scratch
slots, applies `M c s` controlled by `c` and the scratch, and reads the addresses again, which
blanks the scratch. With `k = 3`, the ports `portAddr n` of the first walk register and the blocks
`diffBlocks n`, this is `D` with `6` queries (`exists_diffRoutine`); the reflection about `φ_u` is
one fixed unitary controlled by the scratch, unitary for every scratch content. A walk step
`−U_reg = −(Sw D Sw D)` is two such gadgets with the free unitaries `Sw` and `−Sw` lifted to the
gadget's basis (the library's `readLift`): `12` queries (`exists_walkRoutine`). Its controlled
version in the transducer algorithm also makes `12` (`QRoutine.control`), so one walk makes `12 K`
queries.

### [WT26, §1], stage 0: Belovs's walk for the exit

**Source.** "First, run the quantum walk algorithm to find the exit": the walk of [CCD+03]
([WT26, §1, p. 1]: "a quantum walk finds the other root, the exit, in time polynomial in `n`"), a
continuous-time walk ([Bel24, §1]).

**Lean.** Exit finding is Belovs's discrete-time walk run through [BJY23, Theorem 5.5]
(`exists_exitTrial`), which needs no Hamiltonian simulation. It is used through its option-valued
law.

### [WT26, §1], the collision step: stored leaves, a marked set, amplitude amplification

**Source.** [WT26] cites the collision algorithm of [BHT98] and the cost `O(n)` of each
root-to-leaf evaluation, and tests a left leaf against a right leaf "with two queries". It gives no
parameters.

**Lean** (`Upper/Collision.lean`):

- **Stage 1.** For each `b < 2^a`, `a = ⌈n/3⌉`, the left word `leftWord n b` (the `a` bits of `b`,
  least significant first, then `n − a` zeros), and the nonbacktracking walk from `0` along it
  (`leftWalks`). Each walk reads the three ports of each of its first `n` labels, the entrance
  included, and computes the next label from the answers: `3n · 2^a` queries, with the output
  exact (`realizes_leftWalks`, through the library's `ReadTree.realizes`). The `2^a` leaves are
  distinct labels of column `n`.
- **Stage 2.** A string `r < 2^n` is marked (`markedBit`) when the end `y_r` of the walk from `e`
  along the `n` bits of `r` has a neighbour among the stored leaves. This tests the ports of `y_r`
  against all stored leaves at once, not one pair of leaves; it reads the walk and then the three
  ports of `y_r`, a decision tree of depth `3 (n + 1)` (`leafTree`, `markTree`). The search is the
  library's `searchAlg` on `2^n` indices with `m = 2^b` rounds, `b = ⌈(n − a)/2⌉`. Since
  `2b + a ≥ n`, `m · √(2^a/2^n) ≥ 1` (`one_le_searchRounds`), so with at least `2^a` marked strings
  it returns an index with probability at least `2/3` (`two_thirds_le_searchReturnProb`), and never
  an unmarked one (`searchAlg_prob_some_of_unmarked`). It needs only a lower bound on the number of
  marked strings.
- **Stage 3.** For the returned `r`, recompute the right walk `R` and read the ports of its end
  (`3 (n + 1)` queries), take the first stored walk `L`, in the order of `b`, whose leaf is
  adjacent, and output `L ++ (e :: R).reverse` (`spliceOut`, `realizes_spliceOut`); on a marked `r`
  this is a shortest walk (`isShortestWalk_spliceOut`, from `isShortestWalk_splice`).

[BHT98] itself is not formalized.

### The derived-oracle simulation for the search

**Source.** [WT26]: each root-to-leaf evaluation costs `O(n)` queries.

**Lean.** The library's `searchAlg` queries a Boolean value oracle, here the marked bits, which are
not an oracle of the model. They are a derived input,
`treeInput (markTree e xs) (adjOf F) = markedBit F e xs` (`markTree_eval`), each bit the output of a
decision tree of depth at most `T = 3 (n + 1)` (`leafTree_depth`). The library's `exists_treeSim`
(G2) turns every algorithm on a derived input into one on `adjOf F`, fixed before the input, with
`2T` queries per query and the same success probability for every relation and every input: each
simulated query reads along the path of the tree into scratch (padded to `T` reads), swaps the leaf
value into the answer register, and uncomputes. One search therefore makes
`2 · 3 (n + 1) · searchBudget (2^b)` adjacency-list queries and has the outcome law of `searchAlg`
on the marked bits (`exists_searchOnce`).

### Hall's condition for the marked count

**Source.** [WT26] does not count the pairs of joined leaves.

**Lean.** `le_markedCount`: on a valid instance of positive height at least `2^a` strings are
marked. The stored leaves are `2^a` distinct labels of column `n` (`leftWord_injective`,
`nbEnd_entrance_injOn`, `isWalk_nbWalk_entrance`). By Hall's condition for the weld
(`card_le_card_weldNbrs`: each label of column `n` has two colors to column `n + 1` and each label
of column `n + 1` two colors to column `n`, so a double count gives `|S| ≤ |N(S) ∩ col⁻¹(n + 1)|`)
they have at least `2^a` neighbours in column `n + 1`, and each of these is the end of the right
walk along exactly one string of `n` bits (`exists_nbEnd_exit`, `nbEnd_exit_injOn`,
`exists_bitsOf_eq`).

### Exact outcome laws composed with `Realizes.bind`

**Source.** [WT26] composes the stages informally.

**Lean.** Each stage is the library's `Realizes read q P`: some algorithm has outcome law `P x`
after exactly `q` queries, for every `x` of a finite promise type, here the valid instances (a
subtype). Stages 1 and 3 are decision trees realized as point masses (the library's
`ReadTree.realizes`). The search trial is chosen by the outcome of stage 1, of the finite type
`Fin (2^a) → List.Vector (Label n) n` (the library's `Realizes.bind` selects the next stage by an
outcome of a finite type), and stage 3 by the stored walks and the search outcome. `Realizes.bind`
composes them into product laws (`exists_collisionAlg`: `collisionBudget n` queries, success at
least `8/9` given the exit), and once more on the outcome of stage 0, the option-valued law of
`exists_exitTrial` (`exists_pathAlg_pos`; on `none` it runs the collision stages for the dummy exit
`0`). The output type `List (Label n)` is infinite, so the success probabilities are bounded below
by finite partial sums of the outcome law (`sum_good_qProb_le`, `sum_image_good_qProb`). Every
stage has a length fixed in advance.

### The value-oracle decoding by `valuePort`

`valuePort v j ls` is the `j`-th (from `0`) of the distinct labels `ls α ≠ v`, in increasing order,
and `none` past the last; on the values `F v α` it is `adjOf F (v, j)` (`valuePort_uncurry`, by
`rfl`: both are the `j`-th entry of the sorted `(univ.image (F v)).erase v`). It is the
label-valued analogue of `adjPort`, which decodes the same port from word answers
(`adjPort_oracleOf`). `adjacency_value_simulation` applies the library's `exists_readsSim`, the
non-adaptive case of G2, with the three reads `(v, α)`, `α ∈ Color`, and the decoding
`valuePort v j`, at `2 · 3 · q = 6q` value queries.

## Constants

| Constant | Lean | Where it comes from |
| --- | --- | --- |
| `W_{2n+2} = 1` (odd `n`), `4` (even `n`) | `exitWeight`, `ratioC_two_mul_add_two` | `C_{2n+2} = 1` ([Bel24, Theorem 8]) |
| `C_k ∈ {1/2, 1, 2}` (odd `n`), `{1, 2, 4}` (even `n`), for `k ≤ 2n + 1` | `ratioC_eq` | Belovs's recursion with `W_{k−1}/W_k = 1/2` for `1 ≤ k ≤ n + 1` and `2` for `n + 2 ≤ k ≤ 2n + 1`; the terminal step `W_{2n+1}/W_{2n+2} = 2/exitWeight n` (`2` for odd `n`, `1/2` for even `n`) gives `C_{2n+2} = 1` (`ratioC_two_mul_add_two`) |
| `‖v‖² ≤ 5 (n + 1)` | `qNormSq_catalyst_le` | `(1/2) ∑_{k=1}^{2n+1} (C_k + 1/C_k) ≤ (17/8)(2n + 1)`, since `C_k + 1/C_k ≤ 17/4` |
| `K = 320 (n + 1)` | `clockSize` | `2 √(5 (n + 1))/√K = 1/4` (`two_mul_sqrt_div_sqrt_clockSize`) |
| `6` queries per diffusion, `12` per walk step | `exists_diffRoutine`, `exists_walkRoutine` | Three port reads and three unreads; two diffusions per step |
| `12 K = 3840 (n + 1)` queries per walk | `exists_walkAlg` | `K` controlled walk steps (`exists_transducerRoutine_of_realizes`) |
| `9/16` | `exists_walkAlg`, `exists_exitTrialOnce` | `(1 − 1/4)²` (`sqrt_qProb_le_add`) |
| `trialBudget n = 12 K + 3` | `trialBudget` | The walk, then three port queries to verify |
| `207/256` | `exists_exitTrial` | `1 − (7/16)²`, two trials |
| `exitBudget n = 7680 (n + 1) + 6 ≤ 10⁴ (n + 1)` | `exitBudget`, `exitBudget_eq`, `exitBudget_le` | `2 · trialBudget n` |
| `a = ⌈n/3⌉ = (n + 2)/3` | `leftBits`, `leftBits_le` | `2^a` stored leaves |
| `b = ⌈(n − a)/2⌉ = (n − a + 1)/2` | `searchBits`, `one_le_searchRounds` | `2b + a ≥ n`, so `2^b · √(2^a/2^n) ≥ 1` |
| `3n · 2^a` | `realizes_leftWalks` | Stage 1: three ports at each of `n` labels, `2^a` walks |
| `T = 3 (n + 1)`, `2T` per simulated query | `leafTree_depth`, `exists_searchOnce` | The walk from `e` and the ports of its end; `exists_treeSim` |
| `searchBudget m = 8m`, `m = 2^b` | `QuantumQueryComplexity.searchBudget` | The library's search |
| `2/3` per search, `1/9` failure of two, `8/9` | `exists_searchOnce`, `exists_searchTrial`, `exists_collisionAlg` | `two_thirds_le_searchReturnProb`; `(1/3)²` |
| `searchStageBudget n = 2 · (2 · 3 (n + 1) · 8 · 2^b) = 96 (n + 1) 2^b` | `searchStageBudget`, `pathBudget_eq` | Two searches |
| `3 (n + 1)` | `realizes_spliceOut` | Stage 3 |
| `collisionBudget n = 3n · 2^a + searchStageBudget n + 3 (n + 1)` | `collisionBudget` | Stages 1–3 |
| `pathBudget n = 7680 (n + 1) + 6 + 3n · 2^a + 96 (n + 1) 2^b + 3 (n + 1)` | `pathBudget`, `pathBudget_eq` | `exitBudget n + collisionBudget n` |
| `pathBudget n ≤ 10⁴ (n + 1) 2^{n/3}` | `pathBudget_le`, `pathBudget_le_floor` | `2^a ≤ 2 · 2^{n/3}` and `2^b ≤ 2 · 2^{n/3}` (`3a ≤ n + 3`, `3b ≤ n + 3`), and `2^{n/3} ≥ 1` |
| `23/32` | `exists_pathAlg_pos` | `(207/256) · (8/9)` |
| `10⁴` | `exit_finding`, `path_finding` | The headline counts, above both budgets |
| `6` | `exit_finding_word`, `path_finding_word`, `exit_finding_value`, `path_finding_value` | `adjacency_simulation`, `adjacency_value_simulation` (`2 · 3` per port) |
| `18 · 10¹⁵` | `pathfinding_tight_word` | `query_lower_bound_worstCase_explicit` |
| `36 · 10¹⁵` | `pathfinding_tight_value` | `query_lower_bound_worstCase_value`: `2` word-XOR queries per value query (`value_simulation`) |
| `108 · 10¹⁵` | `pathfinding_tight_adjacency` | `query_lower_bound_worstCase_adjacency`: `6` word-XOR queries per port (`adjacency_simulation`) |

For example, `exitBudget 2 = 23 046` and `exitBudget 3 = 30 726`, and `pathBudget 0 = 7785`,
`pathBudget 2 = 23 643` and `pathBudget 3 = 31 524` (checked in the examples driver). The constants
are explicit but not optimized.

## Not formalized

**[Bel24].**

- §3: Theorem 5, the electric quantum walk, the effective resistance and the re-weighting, and the
  exponential estimate (6) for the standard walk in §4. Only the walk `−U` is used.
- §5 beyond welded trees: Definition 7 and Theorem 8 for general 1-dimensional hierarchical
  graphs, other choices of `W_0`, and the reduction of an even number of layers (footnote 2).
- Proposition 9 and (12): the four facts are proved on `G′` directly.
- Theorem 2 ([BJY23, Theorem 5.1]) and the transduction complexity `W(S, ξ)` as a quantity.
- The bound `3 (n + 1)` of Theorem 6 and its estimate (11): the Lean bound is `5 (n + 1)` at every
  positive height.
- Time and gate counts: the "`O(K)` other elementary operations" of Theorem 3, and the
  implementation details of the primitives beyond queries.

**[BJY23].**

- Theorem 5.1 (existence and uniqueness of `τ`, the minimal catalyst, unitarity of `ξ ↦ τ`),
  Claim 5.2 (not needed), Proposition 5.4, Theorem 3.2, Lemma 4.6 and the time bound `O(K)` of
  Theorem 5.5, and §6 (quantum walks) and the later sections, Theorem 7.1 among them.

**[LLL24].**

- The coined quantum walk `U_walk = SC` with the coin `2|φ(u)⟩⟨φ(u)| − I`, its reduction to an
  invariant subspace and its spectral analysis, the deterministic algorithm, and the
  implementation of `U_φ` with the row oracle (1.2). Only the shape of Appendix A (read, act,
  unread) is used.

**[WT26].**

- The continuous-time walk of [CCD+03] for exit finding (§1).
- The classical query complexity `Θ̃(2^{n/2})` of exit finding and pathfinding (§1, p. 1).
- [BHT98] as a generic collision algorithm, and the two-query test of a pair of leaves.
- §1.2: the space complexity of the collision-based algorithm (`Θ̃(2^{n/3})` bits of coherently
  addressable classical memory) and the time complexity of pathfinding.

**General.**

- A minimum-query-complexity wrapper (the query count as an infimum per oracle model): omitted by
  the owner's decision in UB7. The endpoints are algorithm-level statements.
- Success thresholds other than `2/3` in the endpoints, and amplification beyond the two trials and
  the two searches (internally `207/256` and `23/32`).
- Time complexity and gate counts in general: input-independent unitaries are free in the query
  model.
- The polynomial gap between the upper and lower bounds as a single inequality (the tightness
  statements are pairs).

## Checks

- [`Test/WeldedTreesAxioms.lean`](../../QuantumQueryProblems/Test/WeldedTreesAxioms.lean) audits
  every declaration of the seven `Upper/*` modules, private helpers included: each depends only on
  `propext`, `Classical.choice` and `Quot.sound`. It pins all ninety protected statements of UB0
  and UB3–UB7, next to the lower bound's thirty-nine modules and their pins.
- [`Test/WeldedTreesEndpoints.lean`](../../QuantumQueryProblems/Test/WeldedTreesEndpoints.lean)
  restates in full `exit_finding`, `path_finding`, `exit_finding_word`, `path_finding_word`,
  `exit_finding_value`, `path_finding_value`, `adjacency_value_simulation`, `valuePort_uncurry` and
  the three tightness statements, with `IsShortestWalk` and `valuePort` unfolded.
- [`Test/WeldedTreesExamples.lean`](../../QuantumQueryProblems/Test/WeldedTreesExamples.lean)
  checks the definitions on `cycleInput` (height `2`, exit `7`) and a height-`3` instance `h3F`
  (exit `60`):
  - the layered structure of UB3: the column sizes `1, 2, 4, 4, 2, 1` and `1, 2, 4, 8, 8, 4, 2, 1`,
    the layer sizes `2, 4, 8, 4, 2` and `2, 4, 8, 16, 8, 4, 2`, the exit test over all labels, the
    four nonbacktracking walks from each root at height `2`, and a walk that is not shortest;
  - the transduction of UB4, with the catalyst norms `47/16` and `7/2` and `⟨s|U|s⟩ = 1/3`;
  - the walk and exit finding of UB5: the port reads, `φ_u`, the verification accepting the exit
    and rejecting the entrance, and the budgets;
  - pathfinding of UB6: the parameters, the budgets, the left and right walks, the marked strings
    with counts `3` and `4`, and the splices;
  - `valuePort` of UB7.

All three drivers are compiled by the default build and run directly with
`lake env lean --trust=0`.
