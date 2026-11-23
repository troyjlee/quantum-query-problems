# Welded trees: correspondence with the paper

This document maps the `WeldedTrees` library target to Carolan, Childs, Coudron, Gilani,
Miloschewsky and Podder, *Algorithmic Wave-Particle Duality: Pathfinding in Welded Trees is Hard*
[WT26] (arXiv:2611.05912v1). The lower bound is complete: Theorem 4.1 and Theorem 1.1 with explicit
constants for every height `n ≥ 16`, and in the paper's form (an unnamed constant, even heights);
the query bounds for constant success, on average and in the worst case; and versions of Theorem
1.1 and the query bounds for two further oracle models. The formalization covers:

- Section 2: the operator Lemmas 2.1–2.4 (Lemma 2.4 in the case used), and compressed permutation
  oracles: databases, Observation 2.5, Proposition 2.6, Observation 2.7, (13), (18) and Lemma 2.8,
  for one register and for several registers under coherent control;
- Section 3: the welded trees graphs with their fixed coloring, Lemma 3.2, Observation 3.3, the
  oracle (26), the distributions `D_prod` and `D_sing`; the compressed welded trees oracles
  (Definitions 3.4 and 3.6), Observations 3.5 and 3.7, Lemma 3.8; Algorithm 3.9, Algorithm 3.10,
  Lemma 3.11 and Theorem 3.12;
- Sections 4.1–4.3: the good space, Observation 4.2, Lemmas 4.3–4.5; the assumptions (49), Lemmas
  4.6–4.8 and Theorem 4.9; Lemmas 4.10 and 4.11 and Proposition 4.12;
- Section 4.4: Lemma 4.13, through an explicit coupling of `D_prod` and `D_sing`;
- Section 4.5: the leakage bound (75), the crossing probability, and the assembly of Theorems 4.1 and
  1.1 and of the query bounds;
- two additions: label-only outputs (the paper's outputs carry the color of each edge), and the
  value-oracle and adjacency-list models, reached by exact simulations with word-XOR queries.

Appendix A is not formalized (see [not formalized](#not-formalized)). The upper bounds sketched in
Section 1 are formalized from other sources under a separate plan; their correspondence is
[`UPPER_BOUND_CORRESPONDENCE.md`](UPPER_BOUND_CORRESPONDENCE.md).

[WT26] takes its database notation from [Car26], and from [CM26] the properties (13) of the
isometry `I_s` (Theorem 4.2 and Lemma 4.10 there), the bound (11) (Lemma 4.9) and the swap-query
estimate (16) (Proposition 4.8), from which it derives the estimate (18). Here the databases, the
compression, `I_s` with (13), and (18) itself (proved directly for XOR queries) come from Sunyeop
Kim's Lean formalization (*Improved Soundness for Compressed Permutation Oracles*, IACR ePrint 2026/2135), vendored at
[`vendor/kim-cpo/`](../../vendor/kim-cpo/README.md) (upstream commit `5bf7e7a`, ported to this
toolchain with every change listed in `PORT_CHANGES.md`) and audited by
[`Test/KimOracleAxioms.lean`](../../QuantumQueryProblems/Test/KimOracleAxioms.lean). The
endpoints are restated in full in
[`Test/WeldedTreesEndpoints.lean`](../../QuantumQueryProblems/Test/WeldedTreesEndpoints.lean).

Each row is classed as one of:

- **As in the paper:** same statement, same argument.
- **Explicit constant:** the paper's `O(·)` or "sufficiently large" is a number.
- **Change of statement:** the statement differs from the paper's; the difference is explained.
- **Change of proof:** the statement follows the paper, the argument does not.

Unqualified Lean names are in `QuantumQueryProblems.WeldedTrees`; `Operator.`, `PermOracle.`,
`Compressed.`, `Good.`, `SeqCoupling.` and `WordSim.` abbreviate its sub-namespaces, `SVert.` and
`AbsForest.` are the namespaces of the structural vertices and of abstract forests, and
`QuantumOracle.` names are Kim's. Private declarations are described, not named. Throughout,
`N = 2^n`, `N_ℓ = 2^{n−ℓ}`, `ε_ℓ = 2^{−ℓ}` and `M = labelMax n = 2^{2n}`.

Contents: [the model](#the-model), [modules](#modules), [the correspondence](#the-correspondence),
[changes of statement](#changes-of-statement), [changes of proof](#changes-of-proof),
[constants](#constants), [scope](#scope), [not formalized](#not-formalized), [checks](#checks).

## The model

- **Labels, words, queries.** `Label n = Fin (labelMax n + 1)` with `labelMax n = 2^{2n}` (the paper's
  `[0, M]`); `Word n = Hot (Fin (2n + 1))`, bit strings with the bitwise XOR `hotXor`;
  `Color = Fin 3`; the address space is `Query n = Word n × Color`. `wordLabel? w` is the label of
  value `wordVal w` (least significant bit first) if it is at most `M`, and `none` otherwise;
  `labelWord l` is the binary expansion of `l`.
- **The structural graph.** `SVert n = Fin (2 (2^{n+1} − 1))`: `T₁` in heap order, then `T₂`;
  entrance `0`, exit `2^{n+1} − 1`; `SVert.col`, `SVert.parent?`, `SVert.child`, and `SVert.swapSide`
  (the vertex with the same heap index in the other tree). Parent colors `SVert.parentColor`: `0` at
  the roots, the parent's plus `1` for a left child and plus `2` for a right child.
- **Classes and inputs.** `EdgeClass ℓ = (Fin (2ℓ + 1) × Color) ⊕ Color`: the tree classes
  `(tr, n − ℓ + k, α)` and the weld classes `(wld, α)`; `edgeSet n ℓ b` is the set of tails of the
  edges of `E_b`. `EdgePerm n ℓ = ∀ b, Perm (Edges n ℓ b)`,
  `LabelPerm n = {π : Perm (Label n) // π 0 = 0}` and `WTInput n ℓ = LabelPerm n × EdgePerm n ℓ`.
- **Neighbors and the oracle.** `nbSV σe v α` is `Nb_σ(v, α)` of (25) on structural vertices (`v`
  itself for the missing color `0` at a root); `nbIdx` extends it to the indices `[0, M]`, a non-vertex
  index being its own neighbor; `nbLabel σ l α = σ_label (nbIdx σe (σ_label⁻¹ l) α)` is `F_σ`.
  `oracleInput σ = oracleOf (nbLabel σ) : Query n → Word n` answers `labelWord (F_σ(l, α))` at an
  address `l ≤ M`, hence the queried label's own word at a missing edge or a non-vertex label, and the
  zero word at an address above `M`. `exitLabel σ = σ_label(2^{n+1} − 1)`; the entrance label is `0`.
- **Algorithms and queries.** An algorithm is the library's `QAlg (Query n) (Word n) O W`, on any
  finite workspace `W`: basis `Option (Query n) × Option (Word n) × W` (idle index and blank answer
  `none`), a normalized initial state, input-independent unitaries `step t`, and a readout to `O`.
  A query applies `wordOracleMap x` (`WordOracle.lean`):
  `(some i, some a, w) ↦ (some i, some (a ⊕ x i), w)`, with the idle index and the blank answer
  fixed. `wordState A x t` is the state after `t` queries; `wordSuccessProb A q x Good` is the
  probability that the readout satisfies the relation `Good` (`goodProb`, so `O` need not be finite);
  `avgWordSuccessProb ρ A q read Good` averages it over a finite distribution.
- **Distributions.** `Dprod n ℓ` is uniform on `WTInput n ℓ`. `weldGraph σe` is the simple graph
  joining each `T₁` leaf `u` to `swapSide (σ_{wld,α} u)` for the two colors `α ≠ χ(u)`;
  `IsSingleCycle σe` says that any two leaves are connected in it; `Dsing n ℓ` is `Dprod n ℓ`
  conditioned on `IsSingleCycle`, defined by cases on the positivity of that event.
- **Valid instances.** `IsWeldedTrees n F entr ext`: each `F(·, α)` is an involution, and a column
  function on the labels has the entrance and the exit alone in columns `0` and `2n + 1`, no edges at
  non-vertex labels, edges between adjacent columns only, the degrees `upDeg`/`downDeg` of a welded
  trees graph, and a connected weld.
- **Outputs and success.** Colored outputs are `List (Color × Label n)`, label-only outputs
  `List (Label n)`, the entrance `0` implicit. Success is
  `IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)` or `IsWalk (nbLabel σ) 0 zs (exitLabel σ)`, an
  input-dependent relation on the output, not a readout.
- **The compressed model.** Registers `Compressed.Reg ℓ = Option (EdgeClass ℓ)` of sizes
  `Compressed.regSize n ℓ` (`M` for `none`, `|E_b|` for `some b`); database states
  `DbReg (regSize n ℓ)`, a partial injection per register; states are vectors in
  `EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))`; `I_P = PermOracle.prodIso`; the record count is
  `Compressed.totalSize`; `Compressed.exactRun` runs an algorithm with `cpWT^` from the empty
  databases.
- **The good space (Section 4).** Abstract vertices are `Fin m`; they are placed at the
  label-register points `Good.Pt n = Fin M` (the point `x` is the structural index `x + 1`).
  `Π^{good}_t(B) ⊗ 1` is `Good.goodProjW X ℓ B t` for a finite register `X`, and `Π^{good}_t` is
  `Good.goodProjW (Compressed.QB n W) ℓ (Good.bdPts n ℓ) t` (the query register and any finite
  workspace `W`); `η_t = Good.etaStep n ℓ t = √(ε_ℓ + n (t + 1)/N)`.
- **Other oracle models.** The value oracle and the adjacency list use the library's standard
  model: `QAlg.state` with the swap oracle `oracleMap` (`|i, ⊥⟩ ↔ |i, y i⟩`) on the tables
  `y = Function.uncurry F : Label n × Color → Label n` and `y = adjOf F : Label n × Fin 3 →
  Option (Label n)`; success is the library's `goodProb` and the average its
  `FinDist.avgSuccessProb`.

## Modules

All under `QuantumQueryProblems/WeldedTrees/`, by milestone of the
[formalization plan](FORMALIZATION_PLAN.md):

- Word-XOR queries (milestone P1a, generic): [`WordOracle`](../../QuantumQueryProblems/WeldedTrees/WordOracle.lean),
  the execution of a library `QAlg` with an oracle that XORs a whole answer word, and its
  relational success.
- The model (WT0, WT1): [`Basic`](../../QuantumQueryProblems/WeldedTrees/Basic.lean) (colors,
  words, labels), [`Graph`](../../QuantumQueryProblems/WeldedTrees/Graph.lean) (the structural
  trees, columns and the coloring; Lemma 3.2), [`Heap`](../../QuantumQueryProblems/WeldedTrees/Heap.lean)
  (heap-index geometry), [`Oracle`](../../QuantumQueryProblems/WeldedTrees/Oracle.lean) (edge
  classes, inputs, the neighbor function and the oracle (26); Observation 3.3),
  [`Distributions`](../../QuantumQueryProblems/WeldedTrees/Distributions.lean) (`D_prod`,
  `D_sing`, valid instances), [`Paths`](../../QuantumQueryProblems/WeldedTrees/Paths.lean)
  (colored and label-only walks).
- Section 2 (P1b–P4): [`Operator`](../../QuantumQueryProblems/WeldedTrees/Operator.lean)
  (Lemmas 2.1–2.4), [`PermOracle/Database`](../../QuantumQueryProblems/WeldedTrees/PermOracle/Database.lean)
  (databases and level spaces), [`PermOracle/Single`](../../QuantumQueryProblems/WeldedTrees/PermOracle/Single.lean)
  (one register: Observation 2.5 to Lemma 2.8),
  [`PermOracle/Registers`](../../QuantumQueryProblems/WeldedTrees/PermOracle/Registers.lean)
  (several registers, coherent control, (41), joint levels),
  [`PermOracle/AssignmentTest`](../../QuantumQueryProblems/WeldedTrees/PermOracle/AssignmentTest.lean)
  ((46), Lemma 3.11).
- The compressed welded trees oracles (WT2): [`Compressed/Basic`](../../QuantumQueryProblems/WeldedTrees/Compressed/Basic.lean)
  (registers and encodings), [`Compressed/Ordinary`](../../QuantumQueryProblems/WeldedTrees/Compressed/Ordinary.lean)
  (Definition 3.4), [`Compressed/Exact`](../../QuantumQueryProblems/WeldedTrees/Compressed/Exact.lean)
  (Observation 3.5, Definition 3.6, Observation 3.7),
  [`Compressed/Bridge`](../../QuantumQueryProblems/WeldedTrees/Compressed/Bridge.lean) (Lemma 3.8).
- Verification and the recording bridge (WT3): [`PostQuery`](../../QuantumQueryProblems/WeldedTrees/PostQuery.lean)
  (classical queries after an algorithm, generic), [`Verifier`](../../QuantumQueryProblems/WeldedTrees/Verifier.lean)
  (loop erasure, Algorithm 3.9, the verifiers and the color recovery as algorithms),
  [`Compressed/Recording`](../../QuantumQueryProblems/WeldedTrees/Compressed/Recording.lean)
  (Algorithm 3.10, Theorem 3.12, long outputs).
- The good space (WT4): [`Good/Forest`](../../QuantumQueryProblems/WeldedTrees/Good/Forest.lean),
  [`Good/Space`](../../QuantumQueryProblems/WeldedTrees/Good/Space.lean),
  [`Good/Coefficients`](../../QuantumQueryProblems/WeldedTrees/Good/Coefficients.lean)
  (Lemmas 4.3–4.5).
- Ordinary compressed queries preserve goodness (WT5): [`Good/Sectors`](../../QuantumQueryProblems/WeldedTrees/Good/Sectors.lean),
  [`Good/Transfer`](../../QuantumQueryProblems/WeldedTrees/Good/Transfer.lean),
  [`Good/EdgeBlock`](../../QuantumQueryProblems/WeldedTrees/Good/EdgeBlock.lean),
  [`Good/LabelOps`](../../QuantumQueryProblems/WeldedTrees/Good/LabelOps.lean),
  [`Good/EdgeInsert`](../../QuantumQueryProblems/WeldedTrees/Good/EdgeInsert.lean),
  [`Good/EdgeDelete`](../../QuantumQueryProblems/WeldedTrees/Good/EdgeDelete.lean),
  [`Good/Preservation`](../../QuantumQueryProblems/WeldedTrees/Good/Preservation.lean)
  ((49), Lemmas 4.6–4.8, Theorem 4.9).
- Exact compressed queries preserve goodness (WT6): [`Good/BoundaryAdjust`](../../QuantumQueryProblems/WeldedTrees/Good/BoundaryAdjust.lean),
  [`Good/ClassLocal`](../../QuantumQueryProblems/WeldedTrees/Good/ClassLocal.lean),
  [`Good/ExactQuery`](../../QuantumQueryProblems/WeldedTrees/Good/ExactQuery.lean)
  (Lemmas 4.10 and 4.11, Proposition 4.12).
- Transfer to a single-cycle weld (WT7): [`WordHybrid`](../../QuantumQueryProblems/WeldedTrees/WordHybrid.lean)
  (the hybrid argument along a coupling, generic), [`SeqCoupling`](../../QuantumQueryProblems/WeldedTrees/SeqCoupling.lean)
  (sequential couplings of random bijections, generic),
  [`Lower/SingleCycle`](../../QuantumQueryProblems/WeldedTrees/Lower/SingleCycle.lean) (the
  coupling of `D_prod` and `D_sing`, Lemma 4.13).
- The assembly (WT8, statements of the endpoints WT0): [`Lower/Assembly`](../../QuantumQueryProblems/WeldedTrees/Lower/Assembly.lean)
  (Section 4.5), [`Lower/Main`](../../QuantumQueryProblems/WeldedTrees/Lower/Main.lean)
  (Theorems 4.1 and 1.1, the query bounds).
- Other oracle models (WT9): [`WordSim`](../../QuantumQueryProblems/WeldedTrees/WordSim.lean)
  (value queries simulated by word-XOR queries, generic),
  [`Lower/OracleModels`](../../QuantumQueryProblems/WeldedTrees/Lower/OracleModels.lean) (the
  value oracle and the adjacency list).

## The correspondence

### The main results

| [WT26] | Lean | Class |
| --- | --- | --- |
| Theorem 1.1 (p. 2), `Pr[A outputs an entrance–exit path] = O(q/2^{n/3} + n q³/2^n)` for `q ≥ 1`, the oracle from a distribution over single-cycle welded trees | `theorem_1_1` (`∃ C > 0`, even `n ≥ 16`, `D_sing n ⌊2n/3⌋`, label-only walks) | Change of statement (label-only walks at `ℓ = ⌊2n/3⌋`; see below) |
| Theorem 1.1 with a constant | `theorem_1_1_explicit` (`C = 6 · 10¹⁵`, every `n ≥ 16`) | Change of statement (every `n ≥ 16`; see below) |
| Theorem 4.1 (48), even `n ≥ 16`, `ℓ ∈ [2, n − 4]`, `Pr[A outputs a path from entrance to exit] = O(q/N_ℓ + q² ε_ℓ + n q³/N)` under `D_sing` | `theorem_4_1` (`∃ C > 0`, even `n ≥ 16`, `q ≥ 1`, color-annotated walks `IsColoredWalk`) | Change of statement (walks; see below) |
| Theorem 4.1 with a constant | `theorem_4_1_explicit` (`C = 10¹²`, every `n ≥ 16`) | Change of statement (every `n ≥ 16`; see below) |
| Theorem 4.1 for label-only outputs (not stated in the paper) | `theorem_4_1_labels` (`∃ C > 0`, even `n ≥ 16`), `theorem_4_1_labels_explicit` (`C = 2 · 10¹⁵`, every `n ≥ 16`); success `IsWalk` | Change of statement (label-only outputs; see below) |
| Theorem 4.1, last sentence, and §1 after Theorem 1.1: constant success requires `Ω((N/(n + 1))^{1/3})` (`Ω̃(2^{n/3})`) queries | `query_lower_bound` (`∃ c > 0`, even `n ≥ 16`) | Change of statement (success `2/3`; see below) |
| The same with a constant | `query_lower_bound_explicit` (`c = 1/(18 · 10¹⁵)`, every `n ≥ 16`) | Change of statement (every `n ≥ 16`; see below) |
| Theorem 4.1, "the lower bound for `σ ∼ D_sing` implies a lower bound in the worst case" | `query_lower_bound_worstCase` (`∃ c > 0`, even `n ≥ 16`), `twoThirds_le_avg_of_worstCase` (via `isWeldedTrees_of_mass_pos`) | Change of statement (every valid instance; see below) |
| The same with a constant | `query_lower_bound_worstCase_explicit` (`c = 1/(18 · 10¹⁵)`, every `n ≥ 16`) | Change of statement (every `n ≥ 16`; see below) |

### Section 2: preliminaries (with Lemma 3.11)

| [WT26] | Lean | Class |
| --- | --- | --- |
| §2, the query model: unitaries `A_0, …, A_q` and the XOR oracle `\|x, y⟩ ↦ \|x, y ⊕ f(x)⟩` | `wordOracleMap`, `wordOracleMat`, `wordOracleMat_mem_unitaryGroup`, `wordState`, `wordSuccessProb`, `avgWordSuccessProb` (on the library's `QAlg`) | Change of statement (idle index, blank answer, relational success; see below) |
| Lemma 2.1, `‖O_1 ⊕ ⋯ ⊕ O_k‖ = max_i ‖O_i‖` | `Operator.norm_sum_orthogonal_blocks` | Change of statement (blocks on orthogonal projectors; see below) |
| Lemma 2.2 ([CCL16]), `‖Π_{GS} − Π_{GS'}‖ ≤ c ‖Π_S − Π_{S'}‖` | `Operator.norm_starProjection_map_sub_le`; its two steps `Operator.norm_starProjection_sub_starProjection_le`, `Operator.norm_sub_starProjection_map_le` | Change of statement (`c ≥ 0`; see below) |
| Lemma 2.3 ([Bha96]), `‖[Π, ∑_b T_b]‖ ≤ 2 (∑_b ‖T_b‖² ‖Π − Π_b‖²)^{1/2}` | `Operator.norm_commutator_sum_le` | Change of proof (direct proof; see below) |
| Lemma 2.4 ([Li95]), `‖(T I − I U) Π‖ ≤ ‖δΠ‖/κ^{1/2} + ‖(δ†V − V†δ) Π‖/(2κ^{3/2})` | `Operator.polar_comparison`; its commutator step `Operator.norm_commutator_le_of_mul_mul_eq_one` | Change of statement (only `Π = Π' = 1`; see below) |
| §2, injective databases `I_s`, `Dom(I)`, `Im(I)`, `\|I\|`, the update `I[x → y]` (a conflicting preimage of `y` becomes undefined), `I[x → ⊥]`, `I⁻¹` | `QuantumOracle.Database` (`QuantumOracle.Database.domain`, `QuantumOracle.Database.image`, `QuantumOracle.Database.size`, `QuantumOracle.Database.empty`, `QuantumOracle.Database.set`, `QuantumOracle.Database.erase`, `QuantumOracle.Database.inverse`); `PermOracle.lookup_set` (the three cases), `PermOracle.lookup_erase`, `PermOracle.lookup_inverse` | As in the paper |
| §2, `H(I_s)`, `Π_{≤t,I}` and `‖·‖_{≤t} = ‖· Π_{≤t,I}‖`; operators on one register | `QuantumOracle.Compression.State`; `PermOracle.diagProj`, `PermOracle.SupportedOn`, `QuantumOracle.WorkspaceKnowledge.Supported` | Change of statement (bounds on supported vectors, `Fin s`, workspaces; see below) |
| §2, `J ⪰ I`, `Ext(I)`, `Π_{⪰I,I}` | `PermOracle.ext`, `PermOracle.mem_ext_iff`, `PermOracle.extendsProjD` | As in the paper |
| §2.1, the standard oracle `O_φ \|b, x⟩\|y⟩ = \|b, x⟩\|y ⊕ φ^{1−2b}(x)⟩` | `PermOracle.permQuery` (direction `inv`, answers XORed into `Bits w` through an injective `encode : Fin s ↪ Bits w`), `QuantumOracle.Query.exactOrdinary`; direction and point read from the workspace: `PermOracle.permQueryC` | As in the paper |
| §2.1, `pCF`, `\|+_{x,I}⟩`, `H_{x,I}`, `pC_{x,I}`, `pC_x`, (4)–(7) | `QuantumOracle.orthonormalSwap`, `QuantumOracle.CompressionBlock.compression`, `QuantumOracle.CompressionIndex.Index`, `QuantumOracle.Compression.pC`, `QuantumOracle.CompressedQuery.compression` (with workspace); `PermOracle.plusState`, `PermOracle.compression_plusState_eq`, `PermOracle.pC_single_of_not_mem` (`pC_x \|I⟩ = \|+_{x,I}⟩` for `x ∉ Dom(I)`) | As in the paper |
| §2.1, `P`, `F` and `cpO` (8) | `PermOracle.lookupBasis`, `PermOracle.cpQuery` (`pC P pC`; inverse `F pC P pC F`), `QuantumOracle.CompressedQuery.ordinary`, `QuantumOracle.CompressedQuery.inverseOrdinary`, `QuantumOracle.CompressedQuery.flip`; `PermOracle.cpQuery_involutive` | As in the paper |
| Observation 2.5 | `PermOracle.pC_single_set` | As in the paper |
| Proposition 2.6, `‖(pC_x − 1)\|I⟩‖² = 2/(s − \|I\| + 1)` | `PermOracle.norm_pC_single_sub_sq` | As in the paper |
| Proposition 2.6, `‖(pC_x − 1) ζ‖ ≤ (2/(s − r + 1))^{1/2} ‖ζ‖` for `ζ` with a record of `I(x)` | `PermOracle.norm_compression_sub_le`; without workspace `PermOracle.norm_pC_sub_sq_le_of_lookup`; on register `j` of several, `PermOracle.norm_compressAt_sub_le` | Change of statement (the record is a function of the workspace basis state; see below) |
| §2.1, bounds "with coherent controls", `∑_c \|c⟩⟨c\| ⊗ O_c` | `PermOracle.controlled`, `PermOracle.cpQueryC_sector`, `PermOracle.exactQueryC_sector` | As in the paper |
| §2.1, `\|T_I⟩`, `H_{s,≤r}` and their nesting, `Π_{⪰I,P}`; the `(s − \|I\|)!` completions | `QuantumOracle.ConsistentState.vector`, `QuantumOracle.KnowledgeSpace.K`, `PermOracle.levelLE`, `PermOracle.levelLE_eq_span`, `PermOracle.levelLE_mono`, `PermOracle.extendsProjP`, `PermOracle.card_completions` | Change of statement (`H_{s,≤t}` for every `t`; see below) |
| Observation 2.7, a standard query changes the level by at most 1 | `PermOracle.supported_permQuery_succ` (`H_{s,≤t}` into `H_{s,≤t+1}`), `PermOracle.orthogonal_permQuery` (`H_{s,≤t+1}^⊥` into `H_{s,≤t}^⊥`); several registers: `PermOracle.supportedAt_permQueryC` | As in the paper |
| Observation 2.7, `cpO` changes the database size by at most 1 | `PermOracle.isBanded_cpQuery` (`PermOracle.IsBanded`); several registers: `PermOracle.supportedOn_cpQueryC` | As in the paper |
| Observation 2.7, `Π_{⪰I,P} H_{s,≤t} ⊆ H_{s,≤t+\|I\|}` | `PermOracle.supported_extendsProjP`; on register `j` of several: `PermOracle.supportedAt_extendsProjPAt_self`, `PermOracle.supportedAt_extendsProjPAt_ne` | As in the paper |
| (10) and (12), `Γ_{s,r}`, `G_{s,r}` and `I_s = ⊕_{r<s} Γ†_{s,r} G_{s,r}^{-1/2}` | `PermOracle.iso` (Kim's `QuantumOracle.PolarEmbedding.candidate`, the polar normalization of `QuantumOracle.RawEmbedding.total`, at each workspace basis state) | Change of statement (Kim's polar normalization; see below) |
| (11), `Π_{s,r} ⪯ G_{s,r} ⪯ exp(r/(s − 2r + 1)) Π_{s,r}` ([CM26, Lemma 4.9]) | none | Change of proof (not needed; see below) |
| (13), `I_s†I_s = 1`, `I_s\|T_⊥⟩ = \|⊥⟩`, `Π_{≤r,I} I_s = I_s Π_{s,≤r}`; `Π_{K_s}` commutes with `Π_{≤t,I}` | `PermOracle.iso` (a `LinearIsometry`), `PermOracle.iso_adjoint_iso`, `PermOracle.iso_productState_uniform`, `PermOracle.supportedOn_iso_of_level`, `PermOracle.supportedOn_iso_of_orthogonal`, `PermOracle.supportedOn_iso_iso_adjoint`; Kim's `QuantumOracle.PolarEmbedding.candidate_uniform`, `QuantumOracle.PolarDegree.candidate_intertwines_projection` | Change of statement (support form; see below) |
| (14), `cpÔ_x = I_s O_x I_s† + (1 − Π_{K_s}) cpO_x (1 − Π_{K_s})` | `PermOracle.exactCpQuery`, `PermOracle.exactCpQuery_apply` | As in the paper |
| Lemma 2.8, `cpÔ_x` is a self-adjoint contraction with `cpÔ_x I_s = I_s O_x` that changes the database size by at most 1; inverse queries | `PermOracle.isSelfAdjoint_exactCpQuery`, `PermOracle.norm_exactCpQuery_le`, `PermOracle.exactCpQuery_iso`, `PermOracle.isBanded_exactCpQuery` (each for both directions `inv`) | As in the paper |
| Lemma 2.8, (15), `‖(cpÔ_x − cpO_x) Π_{≤t,I}‖ = O(1/√s)` when `4(t + 4) ≤ s` | `PermOracle.norm_exactCpQuery_sub_le` (`8/√s` when `4(t + 2) ≤ s`) | Change of statement (explicit `8/√s` under `4(t + 2) ≤ s`; see below) |
| Proof of Lemma 2.8: `V_s`, `K`, the swap oracles, (16) ([CM26, Proposition 4.8]), Lemma 2.4 with `κ = e^{-1/2}`, (17), an XOR query from two swap queries | none | Change of proof (bypassed by Kim's (18); see below) |
| (18), `‖(cpO_x I_s − I_s O_x) Π_{s,≤j}‖ = O(s^{-1/2})` | `PermOracle.norm_cpQuery_iso_sub_le` (`4/√s` when `4(t + 1) ≤ s`), `PermOracle.norm_ordinary_iso_sub_le`; Kim's `QuantumOracle.FiniteSoundness.conditioning_bound`, `QuantumOracle.ConditioningLocalBound.ordinary_error_le` | Change of proof (Kim's formalization; see below) |
| Lemma 2.8, "the same holds … under coherent control" | `PermOracle.Instr`, `PermOracle.permQueryC`, `PermOracle.cpQueryC`, `PermOracle.exactQueryAt`, `PermOracle.exactQueryC`; `PermOracle.exactQueryC_prodIso`, `PermOracle.isSelfAdjoint_exactQueryC`, `PermOracle.norm_exactQueryC_le`, `PermOracle.supportedOn_exactQueryC`, `PermOracle.norm_exactQueryC_sub_le` (`8/√s₀`); `PermOracle.norm_cpQueryC`, `PermOracle.cpQueryC_cpQueryC` | Change of statement (several registers, the control selects the register; see below) |
| (41), `I_P = I_M ⊗ ⨂_b I_{\|E_b\|}`, which maps the uniform permutation state to `\|⊥⟩` | `PermOracle.prodIso`, `PermOracle.norm_prodMap`, `PermOracle.prodIso_productState_uniform`, `PermOracle.SupportedAt`, `PermOracle.supportedOn_prodIso` ((13) in one register), `PermOracle.prodIso_split` | Change of statement (any finite family of registers; see below) |
| §3.2, Observation 3.7's record counts `\|L\| ≤ 2q`, `\|C\| ≤ q`: the level of several registers together | `PermOracle.tensorT`, `PermOracle.jointLevelLE`, `PermOracle.supported_productState_uniform`, `PermOracle.supportedOn_prodIso_joint`, `PermOracle.supportedAt_of_joint`, `PermOracle.extendsProjC`, `PermOracle.supported_extendsProjC`, `PermOracle.diagProj_extends_tensorT_mem`, `PermOracle.supported_permQueryC_joint` | Change of proof (joint levels; see Observation 3.7 below) |
| (46) | `PermOracle.norm_assignProj_iso_sub_le` (`4/√s + 2 (2/(s − r))^{1/2}` on `H_{s,≤r}`, `4(r + 1) ≤ s`), `PermOracle.norm_assignProjAt_prodIso_sub_le` (register `j` of `I_P`), `PermOracle.norm_diagProj_sub_compression_le` | Change of proof (from (18) and Proposition 2.6; see below) |
| Lemma 3.11, with the tests `Π_{x→Y,P}`, `Π_{x→Y,I}` | `PermOracle.AssignTest`, `PermOracle.testProjP`, `PermOracle.testProjD`, `PermOracle.lemma_3_11` (constant `10`); steps `PermOracle.norm_sq_sub_diagProj_forall_le`, `PermOracle.norm_sq_sub_testProjD_le` | Change of statement (constant `10`, mixed directions, control sectors; see below) |

### Section 3: welded trees, the compressed oracles, verification

| [WT26] | Lean | Class |
| --- | --- | --- |
| §3.1, standing assumptions: `n` even, `ℓ ∈ [2, n − 4]`, `N = 2^n`, `N_ℓ = 2^{n−ℓ}`, `B_mid = [n − ℓ, n + ℓ]` | the parameters `n ℓ : ℕ` of `WTInput n ℓ` and `EdgeClass ℓ` | Change of statement (hypotheses stated per result, no parity; see below) |
| §3.1, an instance `G_n`: two binary trees of height `n` whose leaves are joined by a bipartite cycle | `IsWeldedTrees`, `upDeg`, `downDeg`, `isWeldedTrees_of_mass_pos` | Change of statement (a predicate on labelled neighbor functions; see below) |
| §3.1, the trees, columns `col(c)`, structural index `w(v)`, parent `p(w)` | `treeSize`, `SVert`, `SVert.InT1`, `SVert.loc`, `SVert.depth`, `SVert.col`, `SVert.IsRoot`, `SVert.IsLeaf`, `SVert.entrance`, `SVert.exit`, `SVert.parent?`, `SVert.child`, `SVert.col_parent`, `SVert.col_entrance`, `SVert.col_exit` | Change of statement (the structural indices are the vertices; see below) |
| §3.1, `\|col(c)\| = 2^{min(c, 2n+1−c)}` | `SVert.card_col` | As in the paper |
| Observation 3.1, a proper edge coloring with three colors; the parent color `χ` | `Color`, `locColor`, `SVert.parentColor`, `locColor_left`, `locColor_right`, `color_add_ne` | Change of statement (one explicit coloring; see below) |
| Lemma 3.2 ([CCG23, Lemma 55]), (19), with `C_{c,α}`, `N_{c,α}` | `SVert.card_parentColor_depth` | Change of statement (the fixed coloring, vertex counts in closed form; see below) |
| §3.1, `head`, `tail`; the classes `E_{tr,c,α}`, `E_{wld,α}` (20)–(22); `\|E_{tr,c,α}\| = N_{c,α}`, `\|E_{wld,α}\| = ∑_{β≠α} N_{n,β}` | `edgeSet`, `Edges`, `SVert.swapSide`, `Compressed.edgeHead` | Change of statement (edges indexed by their tails, a template weld; see below) |
| §3.1 after (22), `\|E_{wld,α}\|` of order `N` (used in §4) | `card_edgeSet_weld` | Explicit constant |
| §3.1, (23): color-preserving permutations, `B_edge`, `σ_b`, `S_edge` | `EdgeClass`, `EdgePerm` | As in the paper |
| §3.1, labels `[0, M]`, `M = 2^{2n}`, and the `(2n + 1)`-bit registers of (26) | `labelMax`, `Label`, `Word`, `Query`, `wordVal`, `labelWord`, `wordLabel?`, `wordLabel?_labelWord` | Change of statement (labels as `Fin (M + 1)`, addressed by binary words; see below) |
| §3.1, `S_M^{(0)}`, inputs `σ = (σ_label, σ_edge)`, entrance label `0`, exit label `σ_label(r(T₂))` | `LabelPerm`, `WTInput`, `exitLabel` | As in the paper |
| (24), `e_α(v)`; the edge-cell indicator `b_edge(e)` | `Compressed.edgeAt`, `tailClass`, `Compressed.edgeClassAt` | As in the paper |
| (25), `Nb_{σ_edge}(v, α)`, an involution for each color | `permApply`, `permApplyInv`, `nbSV`, `svLabel`, `labelSV?`, `nbIdx`, `nbSV_nbSV`, `Compressed.nbVia_perm` | As in the paper |
| (26), `F_σ^{(wt)}`, `O_σ^{(wt)}`, the identity for `l > M` | `nbLabel`, `oracleOf`, `oracleInput`, `nbLabel_nbLabel`, `wordOracleMap`, `wordOracleMat`, `wordOracleMat_mem_unitaryGroup` | Change of statement (a word-XOR input of `QAlg`, the zero word above `M`, idle and blank sectors; see below) |
| §3.1, `D_prod` | `Dprod` | As in the paper |
| §3.1, the event `S` (the weld is one cycle) and `D_sing = D_prod \| S` | `WeldRel`, `weldGraph`, `IsSingleCycle`, `Dsing`, `probOf_isSingleCycle_pos`, `Dsing_mass` | Change of statement (connectivity of the weld, positivity proved; see below) |
| (27), the final pure state of `A` | `wordState` | As in the paper |
| (28), the mixed state over `σ`, and the success probability | `wordSuccessProb`, `avgWordSuccessProb`; on the purification `Compressed.avgWordSuccessProb_Dprod` | Change of statement (success of an input-dependent relation is a joint probability; see below) |
| §3.1, the purification `\|ψ_{A,q}⟩_{AP}` (`P` stores `σ`) | `Compressed.Reg`, `Compressed.regSize`, `Compressed.edgeEquiv`, `Compressed.labelOfPt`, `Compressed.toInput`, `Compressed.toInput_bijective`, `Compressed.owt`, `Compressed.stdRun`, `Compressed.stdRun_apply` | Change of statement (register layout; see below) |
| Observation 3.3 (`n ≥ 16`): `\|E_b\| ≥ N_ℓ/4` | `card_edgeSet_ge` | As in the paper |
| §3.2, databases `L : [M] ⇀ [M]` with `L(0) = 0`, `C_b : E_b ⇀ E_b`, `\|C\| = ∑_b \|C_b\|`, `I = (L, C)` | `Compressed.labelInv`, `Compressed.labelVal`, `Compressed.totalSize`, `Compressed.edgeSize` | Change of statement (points `x ↔ x + 1`, edges in tail order; see below) |
| (29), `Nb_C(v, α)`; it uses `C_b` as `Nb_σ` uses `σ_b` | `Compressed.nbVia`, `Compressed.nbC`, `Compressed.nbC_ofPermutation` | As in the paper |
| (30), `pC^{inv}_{lab}` | `Compressed.compressReg`, `Compressed.invLabelComp`, `Compressed.invLabelComp_invLabelComp`, `Compressed.norm_invLabelComp` | As in the paper |
| (31)–(36), `pC′_{v,α}` and `pC_{edge}` | `Compressed.edgeInstr`, `Compressed.edgeComp`, `Compressed.edgeComp_edgeComp`, `Compressed.norm_edgeComp` | As in the paper |
| (37)–(39), `sF` and `pC^{for}_{lab}`; the XOR operator `P` | `Compressed.sF`, `Compressed.forLabelComp`, `Compressed.answerWord`, `Compressed.answerXor` | As in the paper |
| Definition 3.4, `cpWT` (40) | `Compressed.cpWT`, `Compressed.cpWT_apply`, `Compressed.cpWT_cpWT`, `Compressed.norm_cpWT`, `Compressed.supportedOn_cpWT` | As in the paper |
| §3.2, `O°_{wt}`: the calls `σ_label⁻¹ · σ_b · σ_label · σ_b · σ_label⁻¹` and their conventions | `Compressed.ZReg`, `Compressed.zEnc`, `Compressed.decV`, `Compressed.decF`, `Compressed.nbZ`, `Compressed.instrInv`, `Compressed.instrEdge`, `Compressed.instrFor`, `Compressed.classicalPerm`, `Compressed.onSomeAnswer`, `Compressed.stdCircuit` | Change of statement (encodings of `Z` fixed, no call on idle, blank or out-of-range queries; see below) |
| Observation 3.5 | `Compressed.zEmb`, `Compressed.stdCircuit_zEmb` | As in the paper |
| §3.2, `cpWT°`, with `cpO_{edge} = pC′_{v,α} P_{edge} pC′_{v,α}` | `Compressed.ordInv`, `Compressed.ordEdge`, `Compressed.ordFor`, `Compressed.ordCircuit`, `Compressed.ordInv_eq` | As in the paper |
| Definition 3.6, `cpWT^°`, `I_Z`, `cpWT^ = I_Z† cpWT^° I_Z`; `I_P` (41) | `Compressed.exactInv`, `Compressed.exactEdge`, `Compressed.exactFor`, `Compressed.exactCircuit`, `Compressed.exactWT`, `PermOracle.prodIso`, `PermOracle.prodIso_productState_uniform`, `Compressed.isSelfAdjoint_exactWT`, `Compressed.norm_exactWT_le`, `Compressed.supportedOn_exactWT` | As in the paper |
| Observation 3.7, (42): `cpWT^ I_P = I_P O^{(wt)}` | `Compressed.exactCircuit_prodIso`, `Compressed.exactWT_prodIso`, `Compressed.exactRun`, `Compressed.exactRun_eq` | As in the paper |
| Observation 3.7, `\|L\| ≤ 2q` and `\|C\| ≤ q` after `q` queries | `Compressed.exactRun_supportedOn` | Change of proof (levels read off the answers of `O^{(wt)}`; see below) |
| §3.3, `V_class(b)`, `Π^{src}_b`, the split `I = (I_b, I_{¬b})` | `Compressed.classColor`, `Compressed.classPts`, `Compressed.srcProj`, `Compressed.srcProj_mul_srcProj`, `Compressed.SameIn`, `Compressed.SameOut`, `Compressed.outLabels` | Change of statement (`Π^{src}_b` also asks for a nonblank answer; see below) |
| Lemma 3.8, `T_b^{diff}`: self-adjoint, `T_b^{diff} = Π^{src}_b T_b^{diff} Π^{src}_b`, changes the record count by at most `3` | `Compressed.workProj`, `Compressed.pinvPerm`, `Compressed.deltaOp`, `Compressed.Tdiff`, `Compressed.isSelfAdjoint_Tdiff`, `Compressed.Tdiff_src`, `Compressed.supportedOn_Tdiff` | Change of statement (`T_b^{diff}` explicit; see below) |
| Lemma 3.8, `‖T_b^{diff} Π_{≤t′,I}‖ ≤ C\|E_b\|^{−1/2}` | `Compressed.norm_Tdiff_le` | Explicit constant |
| Lemma 3.8, (43), `‖Err_t‖ ≤ C/N` | `Compressed.bridge_identity`, `Compressed.lemma_3_8` | Change of statement (constant `30`, `4(t + 6) ≤ M`, `ℓ + 2 ≤ n`, no class-size hypothesis; see below) |
| Lemma 3.8, locality of `T_b^{diff}` | `Compressed.Tdiff_inner_eq_zero`, `Compressed.Tdiff_inner_congr` | As in the paper |
| §3.3, the output `x_path` and success, "a path from entrance to exit" | `IsColoredWalk`, `IsWalk` | Change of statement (walks of any length, a label-only form; see below) |
| §3.3, loops "may be removed without making any queries" | `eraseStepL`, `loopEraseL`, `eraseStep`, `loopErase`, `isWalk_loopEraseL`, `isColoredWalk_loopErase` | As in the paper |
| Algorithm 3.9, items 2–4 (candidates with `m ≥ n`, the short and the long test) and footnote 2 | `pathLabels`, `endLabel`, `IsCandidate`, `ShortTest`, `LongTest`, `VerAccept` | Change of statement (candidates need only `m ≥ 1`; see below) |
| Algorithm 3.9 as a procedure with `O(q)` queries (proof of Theorem 4.1) | `exists_postQuery`, `verifierQueries`, `length_verifierQueries_le`, `exists_verifier` | Change of statement (an algorithm with `7q + 3` queries and the exact acceptance probability; see below) |
| §3.3 after Algorithm 3.9, successful outputs are accepted | `exitLabel_ne_zero`, `card_filter_nbLabel_exitLabel`, `verAccept_of_isColoredWalk` | As in the paper |
| §3.3, the recorded graph `Ĝ(I)`, crossings, `Π_Cross` | `Compressed.RecEdge`, `Compressed.recGraph`, `Compressed.HasCrossing`, `Compressed.crossProj` | Change of statement (every structural vertex is a vertex; see below) |
| Algorithm 3.10, `p_cross` | `Compressed.exactRun`, `Compressed.crossProb` | As in the paper |
| Theorem 3.12, (47) | `Compressed.theorem_3_12`; steps `Compressed.avgWordSuccessProb_Dprod`, `Compressed.holdsP_of_shortAccept`, `Compressed.hasCrossing_of_holdsD`, `Compressed.short_le` | Change of statement (constants `2` and `1200`, error `(2q + 1)/N_ℓ`; see below) |
| Proof of Theorem 3.12, long outputs: `p^>_{wt} = O(q/N)` | `LongAccept`, `Compressed.avgLongAccept_le`, `Compressed.longAccept_le` | Change of statement (a relaxed test on label lists, exported, `400(2q + 1)/N`; see below) |
| Label-only outputs (not in [WT26]; plan, milestone WT3) | `longAccept_of_isWalk`, `longQueries`, `exists_longVerifier`, `recoveryQueries`, `exists_colorRecovery` | Change of statement (label-only outputs added; see below) |

### Sections 4.1–4.3: the good space and its preservation

| [WT26] | Lean | Class |
| --- | --- | --- |
| §4.1, the regions `V_mid ∪ V_bd`, `V_bd`, `V_weld`; boundary sets `V_bd ⊆ B ⊆ (V_mid ∪ V_bd) ∖ V_weld` | `Good.Pt`, `Good.regionPts`, `Good.bdPts`, `Good.weldPts`, `Good.IsBdSet`; `Good.card_bdPts` (`\|V_bd\| = 9 · 2^{n−ℓ−1}`) | As in the paper |
| (50), the kernel `κ_α(u, v)`; symmetry, `∑_u κ_β(u, v) ≤ 1`, equality on permuted edges | `Good.slot` (`e_α(x)`), `Good.kappa`, `Good.kappa_symm`, `Good.sum_kappa_le_one`, `Good.sum_kappa_eq_one` | Change of statement (equality proved off `V_bd`; see below) |
| §4.1, abstract forests `H = (U, E(H), Color_H, λ_H)`; records `\|E(H)\| + \|Dom(λ_H)\|` | `Good.AbsForest` (colour-neighbour map `nb`, no parallel edges, acyclic, injective labels, every vertex labelled or on an edge), `Good.AbsForest.records`, `Good.AbsForest.comp` | As in the paper |
| §4.1, `I_ϕ`, weld edges, `C^tree_u`, `S^fix_u`, `W^fix_u(ϕ)` | `Good.IsDbOf`, `Good.dbVec`, `Good.treeGraph`, `Good.treeComp`, `Good.fixSet`, `Good.fixedData`, `Good.fixedData_congr` | As in the paper |
| (51), `μ^ref = ⊗_i μ^ref_i`; the conditionings `μ^ref_{i,F_i}` and `μ = ⊗_i μ^ref_{i,F_i}` | `Good.refWeight`, `Good.refDist`, `Good.bdSet`, `Good.condDist`, `Good.condDist_eq_compWeight` | Change of statement (one global normalization, `0` on impossible events; see below) |
| §4.1, descriptions `D = (B, H, (u_i, w_i))` and (52) | `Good.Desc`, `Good.GoodAsg`, `Good.refDist_pos_of_goodAsg` | Change of statement (fixed data of a reference assignment; see below) |
| §4.1, canonical good vectors `\|g_D⟩`, `G_B(t)`, `Π^good_t(B)`, `Π^good_t = Π^good_t(V_bd)` | `Good.goodVec`, `Good.goodSpace`, `Good.goodProj`; with a register `X`: `Good.goodSpaceW`, `Good.goodProjW`, `Good.goodProjW_slice` (`Π^good_t(B) ⊗ 1`); `Good.goodVec_eq_zero` (an unplaceable forest gives `0`) | As in the paper |
| §4.1, the empty database is good; `t` records need at most `2t` abstract vertices | `Good.empty_mem_goodSpace`, `Good.AbsForest.card_le_two_mul_records`, `Good.goodSpace_mono` | As in the paper |
| §4.1 and proofs of Proposition 4.12 and Theorem 4.1, a canonical good vector has exactly `\|E(H)\| + \|Dom(λ_H)\|` records; good projectors preserve record counts; algorithm unitaries keep the good space | `Good.goodVec_supportedOn`, `Good.goodProjW_comm_size`, `Good.diagProj_size_comp_goodProjW`, `Good.algStep_mem_goodSpaceW` | As in the paper |
| (53), `Π_Cross Π^good_t = 0` | `Good.crossProj_comp_goodProjW` (for `Compressed.crossProj`) | Change of statement (every `B ⊇ V_bd`; see below) |
| (54)–(55), coefficient functions and their norm, `S_{i,∅}`, `S_{i,F}`, `S = ⊗_i S_{i,F_i}`, `Π^inj` | `Good.FixedFun`, `Good.compCoef`, `Good.coefS` (intersection over the components; values in `ℂ^X`), `Good.weightMap` (`f ↦ √μ f`, so `‖·‖ = ‖f‖_μ`), `Good.coefSub`, `Good.injProj`; `Good.coefSub_eq_bot` | As in the paper |
| §4.1, `G_B(t) = Span{∑_{ϕ inj} √μ(ϕ) f(ϕ) \|I_ϕ⟩ : \|E(H)\| + \|Dom(λ_H)\| ≤ t, f ∈ S}` | `Good.dbMap` (`\|ϕ, x⟩ ↦ \|x, I_ϕ⟩` on valid `ϕ`), `Good.goodSpaceW_eq_iSup` | As in the paper |
| Observation 4.2 | `Good.Valid`, `Good.IsIso`, `Good.aut`, `Good.existsUnique_isDbOf`, `Good.totalSize_of_isDbOf`, `Good.isDbOf_iff_isIso`, `Good.observation_4_2`, `Good.rename_mem_coefSub`, `Good.diagProj_shape_mem_goodSpaceW` | Change of statement (split into several facts; see below) |
| (56), `4m\|B\|/N ≤ 1/2` | the hypothesis `8 * m * B.card ≤ 2 ^ n` of `Good.lemma_4_3_point`, …, `Good.lemma_4_5_lift` | As in the paper |
| Lemma 4.3, and the coefficient form after it (`E[1[E] ‖f‖²] ≤ ε ‖f‖²`) | `Good.FixedEv`, `Good.fixedEv_iff`, `Good.freeGraph`, `Good.lemma_4_3_point` (`8/N`), `Good.lemma_4_3_coin_one` (`8/N`), `Good.lemma_4_3_coin` (`32(n + 1)/N`), `Good.sum_ite_le_of_fixedFun`; `Good.card_edgeSet_of_weldPts` (`\|E_c\| ≥ N/4` at the weld) | Change of statement (conditioned also on the rest of the forest; see below) |
| Lemma 4.4 and (57) | `Good.desc`, `Good.IsParent`, `Good.CrossesWeld`, `Good.IsWeldDecomp`, `Good.lemma_4_4`, `Good.weldDecomp_orthogonal`, `Good.weldDecomp_unique` | Change of statement (existence, orthogonality, uniqueness separately; see below) |
| (58)–(60), the coincidence bounds | inside `Good.lemma_4_5`: the private `l45_union` ((58)), `l45_pair_same` ((59)), `l45_pair_diff` ((60)) | Change of proof (weaker per-pair bounds; see below) |
| Lemma 4.5 | `Good.lemma_4_5` (`32(n + 1)m³/N`), `Good.lemma_4_5_lift` (if `64(n + 1)m³ ≤ N`: unique lift, `‖ξ‖² ≤ 2‖η‖²`) | Explicit constant |
| (49) | `Good.Eq49` (`C₀ = 100000`, multiplied out by `2N`) | Explicit constant |
| §4.2, the consequences of (49) at the record counts of one query: class sizes `\|E_b\| ≥ 2(t + 1)`, (56) for `V_bd`, the condition of Lemma 4.5, for `m ≤ 2(t + 1)` | `Good.StepSmall`, `Good.StepSmall.mono`, `Good.stepSmall_of_eq49` (`t ≤ 6q + 6`), `Good.stepSmall_succ_of_eq49` (one record ahead); `card_edgeSet_ge` | Explicit constant |
| (61), `η^step_t` | `Good.etaStep` | As in the paper |
| Proof of Lemma 4.6, `H₀`, `H₁`, `A(I)`, `J`; projecting `\|g_D⟩` on `H₀` or `H₁` gives `\|g_D⟩` or `0`; query inputs and record counts are orthogonal | `Good.EdgeAbsent`, `Good.EdgePresent`, `Good.EdgeAbsentQ`, `Good.EdgePresentQ`, `Good.edgeJ`, `Good.edgeAbsent_const`, `Good.pinned_outside_mid`, `Good.approx_of_sectors` | As in the paper |
| Proof of Lemma 4.6, `½ ≤ J†J ≤ 1` on `H₀` below the record cutoff (`Q₀`, `J₀ = J Q₀`), `V = J₀(J₀†J₀)^{−1/2}`, Lemma 2.4 with `κ = 1/2`, and (64) | `Good.norm_starProjection_comp_sub_comp_starProjection_le` (`‖δ‖ ≤ ε`), `Good.norm_comp_polar_sub_comp_polar_le` (`3√2`), `Good.exists_edgeBlock_approx_of_norm_le`, `Good.norm_edgeComp_goodProjW_le_of_estimates` (`12√2 ε`) | Explicit constant |
| Proof of Lemma 4.6, the coefficient representation `z = ∑_{ϕ inj} √µ_H f \|ϕ⟩`, `‖f‖²_H ≤ 2‖z‖²` | `Good.exists_shape_decomp`, `Good.exists_coef_repr`, `Good.norm_dbMap_sq_le` | Change of statement (on the database side, with `\|Aut(H)\|`; see below) |
| (65)–(67) | `Good.RootFixed`, `Good.rootFixed_split` | Change of statement (an existence statement; (67) for every weight; see below) |
| (63), insertion term | `Good.edge_insert_estimate` (`500 η_t`) | Explicit constant |
| (68), deletion when `y` stays recorded | `Good.del_keep_shape`, `Good.del_keep_estimate` (`45 η_t`) | Explicit constant |
| Proof of Lemma 4.6, deletion of an unlabelled leaf `y` (`H⁻ = H − y`, `h(ϕ⁻)`, collisions of `y` with each `v ∈ U⁻`) | `Good.del_leaf_coef`, `Good.del_leaf_shape`, `Good.del_leaf_estimate` (`100 η_t`) | Change of proof (zero-survival placements; see below) |
| (63), deletion term | `Good.edge_delete_estimate` (`500 η_t`) | Explicit constant |
| Lemma 4.6, (62) | `Good.lemma_4_6` (`10⁴ η_t` under `StepSmall n ℓ (t + 1)`, which `Good.stepSmall_succ_of_eq49` gives for `t ≤ 6q + 6` under (49)) | Change of statement (hypothesis `StepSmall`, explicit constant; see below) |
| Lemma 4.7 | `Good.lemma_4_7` (`8 √(t/M)` under `StepSmall n ℓ (t + 1)`, so for `t ≤ 6q + 6` under (49) as for Lemma 4.6), `Good.invLabelComp_approx_goodSpaceW` | Change of statement (hypothesis `StepSmall`, explicit constant; see below) |
| Lemma 4.8 | `Good.lemma_4_8_forLabel`, `Good.lemma_4_8_answer`; `Good.forLabelComp_mem_goodSpaceW`, `Good.answerXor_mem_goodSpaceW`, `Good.relabel_mem_goodSpace`, `Good.addIso_mem_goodSpace`, `Good.removeIso_mem_goodSpace` | Change of statement (without (49), every `t`; see below) |
| Theorem 4.9 | `Good.theorem_4_9` (`40000 η_t` under `StepSmall n ℓ (t + 6)`), `Good.theorem_4_9_of_eq49` (the range, (49), `t ≤ 6q`) | Explicit constant |
| §4.3, `V_class(b)` and `B_b = V_bd ∪ V_class(b)` | `Compressed.classPts`, `Good.classBd`, `Good.card_classPts_le_two_mul` (`\|V_class(b)\| ≤ 2\|E_b\|`), `Good.classPts_subset_regionPts_sdiff` | As in the paper |
| Lemma 4.10 | `Good.lemma_4_10` (`128 √(t\|R\|/N)`), `Good.norm_goodProjW_sub_union_le` | Change of statement (the lifting condition is a hypothesis; see below) |
| (69) | `Good.sum_hit_off_treeComp_le` (`8\|R\|/N` per vertex), `Good.sum_exists_hit_off_treeComp_le` (`8 m_i \|R\|/N`) | Change of statement (probability of a hit; see below) |
| Proof of Lemma 4.10, `K`, `Π₀`, and (70) | `Good.hitCoef`, `Good.noHitProj`, `Good.norm_sub_noHitProj_sq_le` (`ε = 8 m_i \|R\|/N`) | Explicit constant |
| (71), `Π₁` | `Good.oneHitProj`, `Good.norm_sub_oneHitProj_sq_le` (`4ε`) | Change of statement (`4ε` for `2ε/(1 − ε)`; see below) |
| Proof of Lemma 4.10, `S′ = Π₀ S ⊕ Π₁ K`, `‖P_i − P′_i‖ = O(√ε)`, `‖P − P′‖² ≤ ∑_i ‖P_i − P′_i‖²`, (72), Observation 4.2 | `Good.noHitProj_add_oneHitProj_mem`, `Good.exists_eq_noHitProj_add_oneHitProj`, `Good.exists_near_union_of_nonempty`, `Good.exists_near_union_of_empty`, `Good.bdCompSpace`, `Good.exists_near_bdCompSpace_union`, `Good.exists_near_bdCompSpace_of_union`, `Good.exists_forall_mem_near`, `Good.exists_near_iSup_coefSub_union`, `Good.exists_near_iSup_coefSub_of_union`, `Good.exists_near_shape`, `Good.exists_near_goodSpaceW`, `Good.norm_starProjection_sub_le_of_near` | Change of proof (sector-wise comparison, quadrature, lifting before comparing; see below) |
| Lemma 4.11 | `Good.lemma_4_11`, `Good.Tdiff_mem_goodSpaceW_of_classPts_subset` (any admissible `B ⊇ V_class(b)`); `Good.goodVec_support_const`, `Good.classRepl`, `Good.classRepl_goodVec_mem` | Change of statement (a map `G_{B_b}(t) → G_{B_b}(t + 3)`; see below) |
| Proposition 4.12, the consequences of (49) used | `Good.ExactSmall`, `Good.ExactSmall.mono`, `Good.exactSmall_of_eq49` (`t ≤ 6q`) | Explicit constant |
| Proof of Proposition 4.12, the truncated `T_b`, `‖T‖ = O(1)` (Lemma 2.1), `[Π_b, T_b] = 0`, small and large classes, `‖[Π^good_{t′}, T]‖ = O(√(n t′/N))` (Lemma 2.3), the chain through Theorem 4.9, Lemma 3.8 and Lemma 4.7 | `Good.truncTdiff`, `Good.norm_truncTdiff_le`, `Good.norm_sum_truncTdiff_le` (`4`), `Good.commute_diagProj_size_conj_goodProjW`, `Good.disjoint_classPts_weldPts_of_small`, `Good.card_edgeClass`, `Good.norm_commutator_sum_truncTdiff_le` (`40000 η_t`), `Good.sqrt_labelMax_le_etaStep` | Change of proof (truncation at `t + 4`, commutation from self-adjointness; see below) |
| Proposition 4.12 | `Good.proposition_4_12` (`10⁵ η_t` under `ExactSmall n ℓ t`), `Good.proposition_4_12_of_eq49` (the range, (49), `t ≤ 6q`) | Explicit constant |

### Sections 4.4–4.5: transfer to `D_sing` and the assembly

| [WT26] | Lean | Class |
| --- | --- | --- |
| Lemma 4.13, `p_{D_sing}(A) = O(p_{D_prod}(A) + n q²/N)` for `q ≥ 1` | `lemma_4_13` (`≤ 2 p_{D_prod} + 32 n q²/2^n`, every `n ≥ 2`, every `q` including `0`, every acceptance predicate on outputs) | Change of statement (every `q`, explicit constants; see below) |
| Proof of Lemma 4.13, `L_η`, `R_η`, `m_η = Θ(N)` | `card_edgeSet_weld` (`N ≤ 2 m_η`); `m_η ≤ N` from `SVert.card_col` | Explicit constant |
| (73), `Pr[h_η(u) = v \| B] ≤ 1/(r_η − 1)` for single-cycle welds | `SeqCoupling.CondMarginalBound` (hereditary, without division); proved for single-cycle welds by a private theorem of `Lower/SingleCycle` | Change of proof (moves in the weld graph; see below) |
| Proof of Lemma 4.13, the correction `t^η_B` and the sequential process; `g` follows `D_prod` | `SeqCoupling.Extends`, `SeqCoupling.unrev`, `SeqCoupling.recW`, `SeqCoupling.exists_seqKernel` (a kernel with uniform mixture) | Change of proof (a generic kernel; see below) |
| (74), `Pr[g_η(x) ≠ h_η(x) \| h] ≤ ∑_{r ∈ [2, m_η]} (r/m_η)(2/r²) = O(n/N)`, the inverse by symmetry | `SeqCoupling.seqBound` (`b(m) = (2/m) ∑_{s=2}^m 1/s`), `SeqCoupling.exists_seqKernel` (forward disagreement `≤ b(m)`), `SeqCoupling.seqBound_le` (`b(m) ≤ 2n/m` for `m ≤ 2^n`) | Change of proof (a generic kernel; see below) |
| Proof of Lemma 4.13, `σ ∼ D_prod`, `σ' ∼ D_sing` with shared labels and tree classes, `Pr[F_σ(l, η) ≠ F_σ'(l, η) \| σ'] = O(n/N)` | `IsCoupling`, `exists_coupling_Dprod_Dsing` (`≤ 4n/2^n`, for every `σ'`, stated without division) | Explicit constant |
| Proof of Lemma 4.13, the hybrid argument [BBBV97] averaged over `(σ, σ')` with Cauchy–Schwarz | `sum_mass_qNormSq_wordState_sub_le` (`E_π ‖ψ_q(ω) − ψ_q(ω')‖² ≤ 4 q² ε`, any coupling, disagreement conditioned on the second coordinate) | Explicit constant |
| Proof of Lemma 4.13, "by the triangle inequality and projecting on the accepting output" | `avgWordSuccessProb_le_of_coupling` (`p_{ρ'}(Acc) ≤ 2 p_ρ(Acc) + 8 q² ε`) | Explicit constant |
| §4.5, "We may assume Eq. (49) as otherwise the statement is trivial" | `Good.Eq49` (`C₀ = 10⁵`), `one_le_bound_of_not_eq49` (the `10¹²` bound is `≥ 1`), `avgWordSuccessProb_le_one` | Explicit constant |
| §4.5, the empty database is good (52); unit norm | `exactRun_zero_mem_goodSpaceW`, `norm_exactRun` | As in the paper |
| §4.5, algorithm unitaries preserve goodness; telescoping Proposition 4.12 | `norm_leak_exactRun_succ_le` (`leak_{k+1} ≤ leak_k + 10⁵ η_{6k}`, from `Good.proposition_4_12_of_eq49` at `t = 6k`), `norm_leak_exactRun_le_sum` | Explicit constant |
| (75), `‖(1 − Π^{good}_{6q}) ψ_{A,q}‖ = O(q √ε_ℓ + q √(nq/N))` | `sum_etaStep_le`, `eq_75` (`≤ 10⁵ (q √ε_ℓ + √(6 n q³/N))`) | Explicit constant |
| §4.5, `Pr[A succeeds] ≤ p_{D_sing}(A_ver) = O(p_wt + n q²/N)` (Algorithm 3.9, Lemma 4.13) | `coloredSuccess_le_verAccept` (`≤ 2 p_wt + 32 n (7q + 3)²/N`, `p_wt` for `A.postcomp loopErase`); uses `isColoredWalk_loopErase`, `verAccept_of_isColoredWalk`, `exists_verifier`, `lemma_4_13` | Explicit constant |
| §4.5, by Theorem 3.12 and (53), `p_cross = O(‖(1 − Π^{good}_{6q}) ψ‖²)` | `crossProb_le_of_eq49` (`p_cross ≤ 2 · 10¹⁰ (q² ε_ℓ + 6 n q³/N)`) | Explicit constant |
| §4.5, the chain under (49) | `coloredSuccess_le_of_eq49` (`≤ 8 · 10¹⁰ (q² ε_ℓ + 6 n q³/N) + 2400 (2q + 1)/N_ℓ + 32 n (7q + 3)²/N`) | Explicit constant |
| Label-only outputs, after loop erasure: short walks and long outputs (not in the paper) | `labelSuccess_le_split`, `labelSuccess_short_le` (recolored at `7q + 3` queries), `labelSuccess_long_le` (`≤ 800 (2q + 1)/N + 32 n (7q + 3)²/N`) | Change of statement (label-only outputs; see below) |
| §4.5, `ℓ = ⌊2n/3⌋` gives `N_ℓ = Θ(N^{1/3})`, `ε_ℓ = Θ(N^{−2/3})` | `bound_4_1_le_bound_1_1` (`q/N_ℓ + q² ε_ℓ + n q³/N ≤ 3 (q/2^{n/3} + n q³/N)`, every `n ≥ 1`) | Explicit constant |
| §4.5, "constant success probability requires `Ω((N/(n + 1))^{1/3})` queries" (arithmetic) | `queries_ge_of_two_thirds_le` (`2/3 ≤ C (q/2^{n/3} + n q³/N)` and `3C ≥ 1` give `q ≥ (2^n/(n + 1))^{1/3}/(3C)`) | Explicit constant |

### Other oracle models and their exact simulations

| [WT26] | Lean | Class |
| --- | --- | --- |
| §1.1 (a lower bound for colors implies one for adjacency lists; not stated as a theorem), other oracle models: value queries simulated by word-XOR queries | `exists_wordSim` (`2k` word queries per value query that reads `k` words, `0 < k`) | Change of statement (other oracle models; see below) |
| §1, other oracle models: the value oracle on `Label n × Color → Label n` | `value_simulation` (`2` word-XOR queries per value query) | Change of statement (other oracle models; see below) |
| §1, other oracle models: the adjacency list on `Label n × Fin 3 → Option (Label n)` | `nbrSet`, `adjOf`, `adjPort`, `adjPort_oracleOf`, `adjacency_simulation` (`6` word-XOR queries per query) | Change of statement (other oracle models; see below) |
| §1, other oracle models: Theorem 1.1, value oracle | `theorem_1_1_value` (`C = 48 · 10¹⁵`) | Change of statement (other oracle models; see below) |
| §1, other oracle models: query bounds, value oracle | `query_lower_bound_value`, `query_lower_bound_worstCase_value` (`c = 1/(36 · 10¹⁵)`) | Change of statement (other oracle models; see below) |
| §1, other oracle models: Theorem 1.1, adjacency list | `theorem_1_1_adjacency` (`C = 1296 · 10¹⁵`) | Change of statement (other oracle models; see below) |
| §1, other oracle models: query bounds, adjacency list | `query_lower_bound_adjacency`, `query_lower_bound_worstCase_adjacency` (`c = 1/(108 · 10¹⁵)`) | Change of statement (other oracle models; see below) |

## Changes of statement

### Theorem 4.1: walks

[WT26] states, for even `n ≥ 16` and `ℓ ∈ [2, n − 4]`, that an algorithm making `q` queries to
`O^{(wt)}_σ` with `σ ∼ D_sing` outputs a path from the entrance to the exit with probability
`O(q/N_ℓ + q² ε_ℓ + n q³/N)`. Algorithms make at least one query (the convention of §2). A
candidate path is a list `(z₀, α₁, z₁, …, α_m, z_m)` with `z₀ = 0` and pairwise distinct labels
(§3.3, "without loss of generality … loops may be removed without making any queries").

`theorem_4_1` states: there is `C > 0` such that for all `n`, `ℓ` with `Even n`, `16 ≤ n`,
`2 ≤ ℓ ≤ n − 4`, every finite workspace `W`, every algorithm
`A : QAlg (Query n) (Word n) (List (Color × Label n)) W` and every `q ≥ 1`,
`avgWordSuccessProb (Dsing n ℓ) A q oracleInput (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ))
≤ C (q/2^{n−ℓ} + q²/2^ℓ + n q³/2^n)`. The output lists the steps `(α_i, z_i)` after the
entrance, of any length.

- **Walks, not paths.** Success is a colored walk from `0` to `exitLabel σ` in the hidden graph,
  which may repeat labels. This is a larger event than the paper's, so the bound is stronger. The
  paper's "without loss of generality" is loop erasure (`loopErase`, `isColoredWalk_loopErase`),
  which the proof applies to the algorithm before Algorithm 3.9 (`coloredSuccess_le_verAccept`).
- **Quantifiers.** One constant serves every `n`, `ℓ`, workspace, algorithm and `q`, which is the
  paper's `O(·)`. The distribution depends on `n` and `ℓ` only and is fixed before `W` and `A`,
  whose initial state, unitaries and readout do not depend on `σ`.
- **`q ≥ 1`** is the paper's convention, and it is needed: at `q = 0` the bound is `0`, while an
  algorithm that always outputs a fixed walk of one positive-mass instance succeeds with positive
  probability.

### Theorem 4.1, Theorem 1.1 and the query bounds: every `n ≥ 16`

The paper assumes `n` even throughout (§3.1) and in Theorem 4.1. No step of the formalized
argument uses evenness, so the explicit endpoints hold for every `n ≥ 16`, with the other
hypotheses unchanged (`2 ≤ ℓ ≤ n − 4` where `ℓ` is free, `q ≥ 1`, every finite workspace):
`theorem_4_1_explicit` (`10¹²`), `theorem_4_1_labels_explicit` (`2 · 10¹⁵`),
`theorem_1_1_explicit` (`6 · 10¹⁵`), `query_lower_bound_explicit` and
`query_lower_bound_worstCase_explicit` (`c = 1/(18 · 10¹⁵)`). These are stronger than the paper's
statements; otherwise each says what its existential version says (and carries that version's
other changes, below). The five existential endpoints of milestone WT0 keep the paper's `Even n`
and are proved by instantiating the explicit ones (`⟨10¹², by norm_num, …⟩`), so `Even n` is
unused in their proofs. Odd heights need no separate reduction. The WT9 endpoints also hold for
every `n ≥ 16`.

### Theorem 4.1: label-only outputs

The outputs of [WT26] carry the edge colors. `theorem_4_1_labels` and
`theorem_4_1_labels_explicit` state Theorem 4.1 (constant `2 · 10¹⁵` in the explicit version)
for algorithms `A : QAlg (Query n) (Word n) (List (Label n)) W`, which output only the labels
after the entrance, with success `IsWalk (nbLabel σ) 0 p (exitLabel σ)` (consecutive labels
joined by an edge of some color, no self-loop steps). Forgetting the colors of a colored walk
gives a walk, so a label-only bound implies the colored one with the same constant (the existential
label-only theorem implies the existential colored one); it is the stronger form, and the reading
of Theorem 1.1's "entrance–exit path" used below. The explicit colored theorem has the smaller
constant `10¹²`, and the explicit label-only theorem is derived from it at `7q + 3` queries. The proof (plan, milestones WT3 and
WT8) never pays for the colors of a long output:

- loop erasure `loopEraseL` (`isWalk_loopEraseL`), then `labelSuccess_le_split`: under every
  distribution, a successful output is a walk with at most `2q + 1` steps, or it passes the
  relaxed long-output test `LongAccept` of Algorithm 3.9, item 4 (`longAccept_of_isWalk`);
- short walks: `exists_colorRecovery` queries the three colors at each of the at most `2q + 1`
  labels, which gives a color-annotated algorithm with `7q + 3` queries that succeeds at least as
  often (`labelSuccess_short_le`); the colored bound applies at `7q + 3` queries;
- long outputs: `exists_longVerifier` runs the relaxed test as a Boolean algorithm with
  `7q + 3` queries, and Lemma 4.13 transfers `Compressed.longAccept_le` (`≤ 400 (2q + 1)/N` under
  `D_prod` when `4 (4q + 5) ≤ M`) to `D_sing` (`labelSuccess_long_le`);
- if `4 (4q + 5) > M`, (49) fails, and the colored bound is already at least `1`.

### Theorem 1.1: label-only walks at `ℓ = ⌊2n/3⌋`

Theorem 1.1 is the informal version of Theorem 4.1: for any algorithm making `q ≥ 1` queries,
with the oracle from a distribution over single-cycle welded trees graphs, the success
probability is `O(q/2^{n/3} + n q³/2^n)`. `theorem_1_1` states: there is `C > 0` such that for
every even `n ≥ 16`, every finite workspace, every algorithm
`A : QAlg (Query n) (Word n) (List (Label n)) W` and every `q ≥ 1`,
`avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ))
≤ C (q/2^{n/3} + n q³/2^n)`, with `2^{n/3}` a real power. `theorem_1_1_explicit` has
`C = 6 · 10¹⁵` and every `n ≥ 16`. The distribution is `D_sing` at the `ℓ = ⌊2n/3⌋` chosen at
the end of §4.5 (`⌊2n/3⌋ ∈ [2, n − 4]` for `n ≥ 16`), the heights are those of Theorem 4.1, and
the outputs are label-only walks (the stronger form, above).

### Theorem 4.1, last sentence: success `2/3`

[WT26] ends Theorem 4.1 with "for a suitable choice of `ℓ`, constant success probability
requires `Ω((N/(n + 1))^{1/3})` queries" (and §1 with `Ω̃(2^{n/3})`). `query_lower_bound`
states: there is `c > 0` such that for every even `n ≥ 16`, every finite workspace, every
label-only algorithm and every `q ≥ 1`, average success at least `2/3` under
`D_sing n ⌊2n/3⌋` implies `c (2^n/(n + 1))^{1/3} ≤ q` (a real cube root).
`query_lower_bound_explicit` has `c = 1/(18 · 10¹⁵)` and every `n ≥ 16`. The constant success
probability is fixed at `2/3`, and the outputs are label-only walks. It is a statement about
algorithms with `q ≥ 1` queries, not about a minimum query complexity (see Not formalized).

### Theorem 4.1, the worst case: every valid instance

[WT26], after Theorem 4.1: "the lower bound for `σ ∼ D_sing` implies a lower bound in the worst
case." `query_lower_bound_worstCase` states: there is `c > 0` such that for every even `n ≥ 16`,
every finite workspace, every label-only algorithm `A` and every `q ≥ 1`, if
`2/3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)` for every neighbor function
`F` and label `e` with `IsWeldedTrees n F 0 e`, then `c (2^n/(n + 1))^{1/3} ≤ q`.
`query_lower_bound_worstCase_explicit` has `c = 1/(18 · 10¹⁵)` and every `n ≥ 16`.

- The worst case is over every valid labelled welded trees graph of height `n` with entrance `0`,
  defined independently of the construction (`IsWeldedTrees`), not only over the support of
  `D_sing`. It is stated for constant success, the form in which the paper draws the conclusion.
- The proof is the paper's: an algorithm that succeeds with probability at least `2/3` on every
  valid instance does so on average under `D_sing n ⌊2n/3⌋`, whose support consists of valid
  instances (`twoThirds_le_avg_of_worstCase`, `isWeldedTrees_of_mass_pos`). The hard
  distribution is fixed independently of the algorithm. Nothing is claimed about other
  distributions over single-cycle graphs.

### §2, the query model: word-XOR execution

**Paper.** An algorithm is a sequence of oracle-independent unitaries `A_0, …, A_q` on its
workspace, with final state `A_q O ⋯ A_1 O A_0 |0⟩`; the oracle is `|x, y⟩ ↦ |x, y ⊕ f(x)⟩`.

**Lean.** Algorithms are the library's `QAlg ι (Hot κ) O W`: basis `Option ι × Option (Hot κ) × W`
(query index, answer word `Hot κ = κ → Bool`, finite workspace), an initial unit vector, unitaries
`step 0, …, step q`, and a readout map into an output type `O`. `wordOracleMap x` sends
`|some i, some a, w⟩` to `|some i, some (a ⊕ x i), w⟩` and fixes the idle index `none` and the
blank answer `none`; `wordOracleMat x` is its permutation matrix (unitary,
`wordOracleMat_mem_unitaryGroup`). `wordState A x t` is `step_t O_x ⋯ O_x step_0 |init⟩`;
`wordSuccessProb A q x Good` is the probability that the readout of `wordState A x q` satisfies the
relation `Good` (the library's `goodProb`; the output type needs no `Fintype`); and
`avgWordSuccessProb ρ A q read Good` is its average over a finite distribution `ρ` of inputs, each
read as a word oracle by `read`.

**Why.** The library's oracles are the swap oracle and the Boolean XOR oracle; the welded trees
oracle answers with words. The idle index and the blank answer are the library's conventions. An
algorithm that never uses them is exactly an algorithm of [WT26] (an initial state other than
`|0⟩` is absorbed into `A_0`), so the Lean model contains the paper's algorithms and a lower bound
over all `QAlg` is at least as strong. Relational success expresses path outputs. Used by every
success statement from Section 3 on, and by the endpoints. The permutation oracle modules below use
their own register layout (workspace, answer `Bits w`, oracle register); `Hot (Fin w)` is `Bits w`,
and the bridge to `wordOracleMat` is in Section 3 (`Compressed`).

### §2, `Π_{≤t,I}` and `‖·‖_{≤t}`: registers, and bounds on supported vectors

**Paper.** Databases on `[s] = {1, …, s}`, `H(I_s)` spanned by the `|I⟩`,
`Π_{≤t,I} = ∑_{|I|≤t} |I⟩⟨I|` and `‖X‖_{≤t} = ‖X Π_{≤t,I}‖`; operators act on the oracle register,
with the identity on the other registers implicit.

**Lean.** `[s]` is `Fin s`, `I_s` is Kim's `QuantumOracle.Database s`, `H(I_s)` is
`EuclideanSpace ℂ (Database s)` (`QuantumOracle.Compression.State s`), and the permutation register
is `EuclideanSpace ℂ (Equiv.Perm (Fin s))`. Every operator is stated with an arbitrary finite
workspace (`Aux` or `W`), the oracle register last. Answers are XORed into `Bits w` through an
injective `encode : Fin s ↪ Bits w` (the paper's `y ∈ {0,1}^d`). A database projector is
`diagProj p` for a predicate `p` on basis states. `SupportedOn p ψ` says that `ψ` vanishes off `p`,
and `QuantumOracle.WorkspaceKnowledge.Supported K ψ` that every workspace slice of `ψ` lies in `K`.
A bound `‖X Π‖ ≤ c` is stated as `‖X ψ‖ ≤ c ‖ψ‖` for every `ψ` with `Π ψ = ψ` in one of these two
forms, and "changes the level (database size) by at most one" as a map between such supports.
Lemmas 2.1–2.4 use the operator norm of `E →L[ℂ] E` on finite-dimensional complex inner product
spaces.

**Why.** These are equivalent formulations; the support form composes through workspaces and
control sectors without operator algebra.

### Lemma 2.1: blocks on orthogonal projectors

**Paper.** `H = H_1 ⊕ ⋯ ⊕ H_k` and `O = O_1 ⊕ ⋯ ⊕ O_k` give `‖O‖ = max_i ‖O_i‖`.

**Lean.** `Operator.norm_sum_orthogonal_blocks`: for mutually orthogonal orthogonal projectors
`P i` (`P i P k = 0` for `i ≠ k`) and operators with `O i = P i O i P i`,
`‖∑_i O i‖ = ⨆_i ‖O i‖` (`0` for an empty family). The ranges need not cover the space.

**Why.** It is the paper's lemma with a zero block on the complement. The use in
Proposition 4.12 (`Good/ExactQuery`, the bound `‖∑_b Π_{≤r} T_b Π_{≤r}‖ ≤ 4`) has blocks on source
projectors that do not cover the space. The paper's other use, coherent control in Lemma 2.8, is
done in Lean by Pythagoras over the control sectors.

### Lemma 2.2: `c ≥ 0`

**Paper.** [CCL16, Theorem 1.1], for a constant `c > 0`.

**Lean.** `Operator.norm_starProjection_map_sub_le`: for `G : E →L[ℂ] F` with `‖G‖ ≤ 1`, subspaces
`S, S'` and `c ≥ 0`, if every `z ∈ G S` is `G f` for some `f ∈ S` with `‖f‖ ≤ c ‖z‖`, and likewise
for `S'`, then `‖Π_{GS} − Π_{GS'}‖ ≤ c ‖Π_S − Π_{S'}‖`. The proof is elementary, not [CCL16]:
if every `z ∈ K` satisfies `‖z − Π_{K'} z‖ ≤ a ‖z‖`, then `‖Π_K (1 − Π_{K'})‖ ≤ a`
(`Operator.norm_starProjection_sub_starProjection_le`); a vector `z = G f ∈ G S` satisfies
`‖z − Π_{GS'} z‖ ≤ ‖G (Π_S − Π_{S'}) f‖ ≤ c ‖Π_S − Π_{S'}‖ ‖z‖`
(`Operator.norm_sub_starProjection_map_le`); and `(Π_K − Π_{K'}) v` splits into the orthogonal
pieces `Π_K (1 − Π_{K'}) v` and `−(1 − Π_K) Π_{K'} v`.

**Why.** `c = 0` is allowed (a slight generalization); `c < 0` would be false (take `G = 0`). The
paper uses Lemma 2.2 in Lemma 4.10. The formal proof of Lemma 4.10 (`Good/BoundaryAdjust`) orders
the steps differently (each pattern is lifted separately) and uses the first step, through
`Good.norm_starProjection_sub_le_of_near`; `Operator.norm_starProjection_map_sub_le` itself is
proved but not used.

### Lemma 2.4: only `Π = Π' = 1`

**Paper.** A contraction `V : H → L` with `K = V†V ≻ 0`, self-adjoint `U`, `T`, `δ = T V − V U` and
`I = V K^{-1/2}`; orthogonal projectors `Π`, `Π'` commuting with `K`, with
`[K, U] Π = Π' [K, U] Π` and `K ⪰ κ` on their ranges. Then `I` is an isometry and
`‖(T I − I U) Π‖ ≤ ‖δΠ‖/κ^{1/2} + ‖(δ†V − V†δ) Π‖/(2κ^{3/2})`.

**Lean.** `Operator.polar_comparison`, the case `Π = Π' = 1`: `‖V‖ ≤ 1`, `κ > 0`,
`κ ‖v‖² ≤ ‖V v‖²` for every `v` (that is, `K ⪰ κ`), `S` positive with `S (V†V) S = 1` (so
`S = K^{-1/2}`, positive square roots being unique), and `T`, `U` self-adjoint. Then
`(V S)†(V S) = 1` and `‖T (V S) − (V S) U‖ ≤ ‖δ‖/√κ + ‖δ†V − V†δ‖/(2κ^{3/2})`. The proof is
direct, not [Li95]: `T I − I U = δ S + V [U, S]`; with `A = K S = K^{1/2}` and `X = [U, S]`,
`S [K, U] S = A X + X A`, and testing this on a unit eigenvector of the skew-adjoint `X` whose
eigenvalue has modulus `‖X‖` gives `‖X‖ ≤ ‖[K, U]‖/(2κ^{3/2})`
(`Operator.norm_commutator_le_of_mul_mul_eq_one`); finally `[K, U] = δ†V − V†δ`.

**Why.** The paper uses Lemma 2.4 twice: in the proof of Lemma 2.8, which Lean replaces by Kim's
(18), and in Lemma 4.6, with `Π = Π' = 1` and `κ = 1/2`. The formal Lemma 4.6 (`Good/EdgeBlock`,
`Good.norm_comp_polar_sub_comp_polar_le`) applies the commutator step to
`K = J₀†J₀ + (1 − Q₀)` with `‖S‖ ≤ √2`, that is `K ⪰ 1/2` on the whole space; here `Q₀` projects
onto `H₀` with at most `t` records and `J₀ = J Q₀` (the full `J` vanishes, for instance, on the idle
query index). The general form, with
`K` bounded below only on the ranges of `Π`, `Π'`, is not needed.

### Proposition 2.6, second part: the record as a function

**Paper.** For `ζ` supported on databases `I` with `x ∈ Dom(I)` and `|I| ≤ r`, "with an orthogonal
record `|I(x)⟩` in a subregister of the algorithm register",
`‖(pC_x − 1) ζ‖ ≤ (2/(s − r + 1))^{1/2} ‖ζ‖`.

**Lean.** `PermOracle.norm_compression_sub_le`: `ζ` on `W × Database s` and a function
`val : W → Fin s` with `ζ (a, I) ≠ 0 → I(x) = val a ∧ |I| ≤ r`; the same bound, `pC_x` acting on
the database register, where `s − r` is natural subtraction (truncated at `0`), so the denominator
is `max(s − r, 0) + 1`: the paper's for `r ≤ s`, and `1` for `r > s`, where the bound still holds. `PermOracle.norm_pC_sub_sq_le_of_lookup` is the squared form without
workspace (a fixed value `y`), and `PermOracle.norm_compressAt_sub_le` the form on register `j` of
several (the other registers in the workspace).

**Why.** A subregister holding `I(x)` is the case where `val` reads that subregister; the function
form is what the uses supply. Used in Lemma 3.8 (`Compressed/Bridge`) and in (46).

### §2.1, `H_{s,≤r}`: every `t`

**Paper.** For `r ∈ [0, s]`, `H_{s,≤r} = Span{|T_I⟩ : |I| = r}`, nested by
`|T_I⟩ = (s − r)^{-1/2} ∑_{y ∉ Im(I)} |T_{I[x→y]}⟩`; level `r` is
`H_{s,r} = H_{s,≤r} ⊖ H_{s,≤r−1}`.

**Lean.** `PermOracle.levelLE s t` is Kim's `QuantumOracle.KnowledgeSpace.K s (min t s)`, the span
of the `|T_I⟩` (`QuantumOracle.ConsistentState.vector I`) with `|I| = min(t, s)`; it is defined for
every `t` and is the whole space for `t ≥ s`. `PermOracle.levelLE_eq_span` gives
`H_{s,≤t} = Span{|T_I⟩ : |I| ≤ t}` (the consequence of the nesting) and `PermOracle.levelLE_mono`
the monotonicity; the nesting identity, `H_{s,r}` and `Π_{s,r}` are not stated outside Kim's files.
`PermOracle.card_completions`: `(s − |I|)!` permutations extend `I` (the normalization of
`|T_I⟩`). `PermOracle.extendsProjP I` is `Π_{⪰I,P}` with a workspace.

**Why.** Level bounds such as `t + |I|` or `t + m` may exceed `s`; saturation keeps them
meaningful. Only the spaces `H_{s,≤t}` enter the uses.

### (10) and (12): Kim's polar normalization

**Paper.** `Γ_{s,r}|I⟩ = Π_{s,r}|T_I⟩` on databases of size `r`, `G_{s,r} = Γ_{s,r} Γ†_{s,r}`,
and `I_s = ⊕_{r<s} Γ†_{s,r} G_{s,r}^{-1/2}`.

**Lean.** `PermOracle.iso W s` is Kim's `QuantumOracle.PolarEmbedding.candidate s` applied at each
workspace basis state (`QuantumOracle.HiddenIsometry.onOracle`). `candidate` is the polar
normalization `A (A†A)^{-1/2}` of Kim's raw embedding `A = QuantumOracle.RawEmbedding.total s`,
the sum over `r` of the raw maps on `H_{s,r}`, whose level-`r` part is `Γ†_{s,r}`. On `H_{s,r}`,
`A†A` is Kim's Gram operator of level `r` (`QuantumOracle.RawDegree.total_adjoint_total_of_mem_H`),
which is `G_{s,r}` there; so `candidate` is the paper's `I_s`. No Lean statement names `Γ`, `G` or
the formula (12).

**Why.** Every use of `I_s` goes through (13), (18), the uniform state and the inversion symmetry,
all proved for `candidate`.

### (13): support form

**Paper.** `I_s†I_s = 1`, `I_s|T_⊥⟩ = |⊥⟩`, `Π_{≤r,I} I_s = I_s Π_{s,≤r}`; hence
`Π_{K_s} = I_s I_s†` commutes with `Π_{≤t,I}`.

**Lean.** `PermOracle.iso W s` is a `LinearIsometry` (`PermOracle.iso_adjoint_iso`:
`I_s† I_s ψ = ψ`). `PermOracle.iso_productState_uniform`: `I_s (φ ⊗ |T_⊥⟩) = φ ⊗ |⊥⟩` for every
workspace state `φ`. The commutation is split in support form: `PermOracle.supportedOn_iso_of_level`
(every slice of `ψ` in `H_{s,≤t}` ⇒ `I_s ψ` supported on sizes `≤ t`) and
`PermOracle.supportedOn_iso_of_orthogonal` (every slice in `H_{s,≤t}^⊥` ⇒ sizes `> t`), which
together are equivalent to `Π_{≤t,I} I_s = I_s Π_{s,≤t}`; and `PermOracle.supportedOn_iso_iso_adjoint`:
`Π_{K_s}` preserves support on every band `a ≤ |I| ≤ b`. Kim's
`QuantumOracle.PolarDegree.candidate_intertwines_projection` is the operator form at one exact level,
without workspace.

**Why.** The support form is what the bookkeeping uses (Lemma 2.8, Observation 3.7, Lemma 3.11).

### Lemma 2.8, (15): `8/√s` under `4(t + 2) ≤ s`

**Paper.** If `4(t + 4) ≤ s`, then `‖(cpÔ_x − cpO_x) Π_{≤t,I}‖ = O(1/√s)`.

**Lean.** `PermOracle.norm_exactCpQuery_sub_le`: for every workspace and direction, if
`4(t + 2) ≤ s` and `ψ` is supported on databases of size `≤ t`, then
`‖(cpÔ_x − cpO_x) ψ‖ ≤ (8/√s) ‖ψ‖`.

**Why.** The proof is the paper's last display: `cpÔ_x − cpO_x = −D I_s† − I_s D†(1 − Π_{K_s})`
with `D = cpO_x I_s − I_s O_x`. On sizes `≤ t`, `I_s† ψ ∈ H_{s,≤t}`
(`PermOracle.supported_iso_adjoint_of_le`), and `D†(1 − Π_{K_s}) ψ` is controlled by `D` on
`H_{s,≤t+1}` (Observation 2.7 in both directions and (13)). (18) at levels `t` and `t + 1`, which
needs `4(t + 2) ≤ s`, bounds each term by `4/√s`. The paper's stronger range comes from its
derivation of (18), which Lean does not use. Used through the controlled form in Lemma 3.8.

### Lemma 2.8 under coherent control: several registers

**Paper.** "The same holds for inverse queries and under coherent control", where a bound on `O_c`
holds with coherent controls if it holds for `∑_c |c⟩⟨c| ⊗ O_c`; this follows from Lemma 2.1. The
welded trees oracle has several permutation registers, and Definition 3.6 replaces each permutation
query by its exact query.

**Lean.** Registers are indexed by a finite type `κ`; register `j` holds a permutation of, or a
database on, `Fin (s j)`. An instruction `PermOracle.Instr s` is `none` (no query) or a register
`j`, a direction and a point `x : Fin (s j)`, and `q : Aux → Instr s` reads it from the workspace.
`PermOracle.permQueryC`, `PermOracle.cpQueryC` and `PermOracle.exactQueryC` act in each workspace
sector `a` as the standard, ordinary compressed and exact compressed query selected by `q a`
(`PermOracle.controlled`). The exact query on register `j`, `PermOracle.exactQueryAt`, is the
one-register `cpÔ_x` with the other database registers moved into the workspace: it uses `I_{s_j}`
and `Π_{K_{s_j}}` of register `j` only. Proved: `PermOracle.exactQueryC_prodIso`
(`cpÔ I_P = I_P O`), `PermOracle.isSelfAdjoint_exactQueryC`, `PermOracle.norm_exactQueryC_le`,
`PermOracle.supportedOn_exactQueryC` (the sector is kept and only the selected register changes,
by at most one record), and `PermOracle.norm_exactQueryC_sub_le`: `‖(cpÔ − cpO) ψ‖ ≤ (8/√s₀) ‖ψ‖`
if every queried register has size `≥ s₀`, `4(t + 2) ≤ s₀`, and every database register holds
`≤ t` records. The ordinary query is a unitary involution (`PermOracle.norm_cpQueryC`,
`PermOracle.cpQueryC_cpQueryC`).

**Why.** The welded trees edge query chooses the edge class from the queried vertex, so the control
must select the register. Locality matters: an exact query built from the full `I_P` would be a
different, nonlocal operator, and the locality used in Lemma 3.8 would fail. Sector bounds combine
by Pythagoras, with no factor for the number of sectors. Used in Observation 3.7 (`Compressed/Exact`)
and Lemma 3.8 (`Compressed/Bridge`).

### (41): any finite family of registers

**Paper.** `I_P = I_M ⊗ ⨂_{b ∈ B_edge} I_{|E_b|}`, the identity on the algorithm registers, which
maps the uniform initial permutation state to `|⊥⟩`.

**Lean.** `PermOracle.prodIso s W`, for registers indexed by any finite `κ` with sizes
`s : κ → ℕ` and an arbitrary workspace `W`, given by its product kernel
`⟨D|I_P|π⟩ = ∏_j ⟨D_j|I_{s_j}|π_j⟩`. `PermOracle.norm_prodMap`: it is an isometry.
`PermOracle.prodIso_productState_uniform`: `φ ⊗ ⨂_j |T_⊥⟩ ↦ φ ⊗ |⊥, …, ⊥⟩`.
`PermOracle.supportedOn_prodIso`: register `j` at level `≤ t` (`PermOracle.SupportedAt`) gives at
most `t` records in register `j`. `PermOracle.prodIso_split`: `I_P` is `I_{s_j}` composed with the
product over the other registers.

**Why.** The paper's `I_P` is the instance `κ = Compressed.Reg ℓ` (the label register and the
permuted edge classes) with sizes `Compressed.regSize n ℓ` (`M` and `|E_b|`), used in Section 3.

### Lemma 3.11: constant `10`, mixed directions, control sectors

**Paper.** For `j ∈ [m]`, a register `P_j` of size `s_j` (not necessarily distinct), a point `x_j`
and a set `Y_j`; `Π_{x→Y,P} = ∏_j ∑_{y ∈ Y_j} Π_{⪰{(x_j,y)},P_j}`, and `Π_{x→Y,I}` likewise on
databases. If `(Π_{s_j,≤t})_{P_j} ξ = ξ` for every `j` and `4(t + m + 4) ≤ s ≤ min_j s_j`, then
`‖Π_{x→Y,P} ξ‖ ≤ ‖Π_{x→Y,I} I_P ξ‖ + C (∑_j |Y_j|/s)^{1/2} ‖ξ‖` for some constant `C`. The same holds
for tests controlled by a register (hypotheses and bound uniform over the control values) and for
inverse tests `∏_j ∑_{x ∈ X_j} Π_{⪰{(x,y_j)}}`.

**Lean.** A test `PermOracle.AssignTest s` is a register `reg`, a direction `inv`, a point `pt` and
a finite set `vals`. It holds on permutations when `π_reg^{±1}(pt) ∈ vals`, and on databases when
`D_reg^{±1}(pt)` is defined and lies in `vals`. For `tests : C → Fin m → AssignTest s`,
`PermOracle.testProjP tests` and `PermOracle.testProjD tests` are the products of the tests in each
sector `c` of a control register `C`. `PermOracle.lemma_3_11`: if `4(t + m + 4) ≤ s₀`, every tested
register has size `≥ s₀`, `∑_i |vals_i| ≤ Y` in every control sector, and in every sector `c` each
register tested there is at level `≤ t` in that sector of `ξ`, then
`‖Π_{x→Y,P} ξ‖ ≤ ‖Π_{x→Y,I} I_P ξ‖ + 10 (Y/s₀)^{1/2} ‖ξ‖`.

**Why.** With one control value, forward tests and `Y = ∑_j |Y_j|`, this is the paper's statement
with `C = 10` (the proof gives `8`). Mixing forward and inverse tests in one family, and imposing
the level hypothesis only in the sector that selects the test, are generalizations; `I_P` is the
product isometry of any family. The proof is the paper's: (46) for each value
(`PermOracle.norm_assignProjAt_prodIso_sub_le`), the squared union bound for commuting diagonal
projectors (`PermOracle.norm_sq_sub_diagProj_forall_le`), Cauchy–Schwarz over the values of each
test, Pythagoras over the control sectors (`PermOracle.norm_sq_sub_testProjD_le`: squared error
`≤ 64 Y/s₀`), and `‖η‖² = ⟨I_P η, I_P ξ⟩`. Used in Theorem 3.12 (`Compressed/Recording`).

### §3.1 standing assumptions: hypotheses stated per result

The paper fixes, for the rest of the paper, an even `n`, `ℓ ∈ [2, n − 4]`, `N = 2^n`,
`N_ℓ = 2^{n−ℓ}` and `B_mid = [n − ℓ, n + ℓ]`; Observation 3.3 adds `n ≥ 16`. Here `n` and `ℓ` are
any natural numbers (the middle column `n − ℓ + k` is indexed by `k : Fin (2ℓ + 1)`), no result of
Section 3 assumes `n` even, and each theorem carries only what its proof uses: `16 ≤ n` and
`2 ≤ ℓ ≤ n − 4` for `card_edgeSet_ge` and `Compressed.theorem_3_12`; `ℓ + 2 ≤ n` for
`Compressed.lemma_3_8`; `2 ≤ n` for `nbLabel_nbLabel`, `probOf_isSingleCycle_pos`, `Dsing_mass`,
`isWeldedTrees_of_mass_pos`, `verAccept_of_isColoredWalk`, `longAccept_of_isWalk`,
`Compressed.longAccept_le` and the locality statements (where it is unused); `1 ≤ n` for
`card_edgeSet_weld`; nothing for the rest. The endpoints of Section 4 assume `16 ≤ n` and
`2 ≤ ℓ ≤ n − 4` (only the existential ones assume `n` even), which imply these range conditions.
The size conditions on the number of records or queries come from inside the proofs: those of
`Compressed.lemma_3_8` and `Compressed.theorem_3_12` from (49) in the proof of the colored bound
(when (49) fails, the bound is at least `1`); the condition `4(4q + 5) ≤ M` of
`Compressed.longAccept_le` is tested directly in the proof of the label-only bound
(`theorem_4_1_labels_explicit`; it can hold while (49) fails, for example at `n = 16`, `ℓ = 2`,
`q = 1`), and when it fails, (49) fails too and the colored bound is at least `1`.

### §3.1 an instance `G_n`: validity as a predicate on neighbor functions

The paper describes an instance as two binary trees of height `n` whose leaves are joined by a
bipartite cycle, labelled and colored, and says the bound for `σ ∼ D_sing` "implies a lower bound in
the worst case". Here `IsWeldedTrees n F entr ext` is defined on any `F : Label n → Color → Label n`
(an absent edge is a fixed point): every `F(·, α)` is an involution, and some
`col : Label n → Option ℕ` makes `entr` the only label of column `0` and `ext` the only one of column
`2n + 1`, bounds all columns by `2n + 1`, gives no edges to labels with `col = none`, joins only
adjacent columns, gives each vertex of column `c` exactly `upDeg n c` colors leading to `c + 1` and
`downDeg n c` leading to `c − 1` (two children and one parent in `T₁`, the reverse in `T₂`, two weld
edges on each side), and makes the weld edges between columns `n` and `n + 1` a connected graph.
`isWeldedTrees_of_mass_pos` (`n ≥ 2`): every `σ` with positive `D_sing` mass gives
`IsWeldedTrees n (nbLabel σ) 0 (exitLabel σ)`. The worst-case endpoint quantifies over all valid
instances, so validity is defined without the construction. The WT0 statement review checked both
directions at the endpoint heights: the involution and degree conditions force one parent and two
distinct children, and connectivity of the 2-regular weld forces one simple cycle. Only the
worst-case endpoint uses it.

### §3.1 the trees: the structural indices are the vertices

The paper starts from an abstract instance and assigns each vertex a structural index
`w(v) ∈ [0, 2^{n+2} − 3]`, then uses `v` and `w(v)` interchangeably, with `p(w)` given by formulas.
Here there is one template, `SVert n = Fin (2 · treeSize n)` with `treeSize n = 2^{n+1} − 1`: the
indices below `treeSize n` are `T₁` in heap order (root `0`, children `2u + 1` and `2u + 2`), and
`treeSize n + u` is the vertex of heap index `u` of `T₂`. This is the paper's `w`: its `T₂` recursion
`2w − 2^{n+1} + 2`, `+ 3` is `treeSize n + (2u + 1)`, `+ (2u + 2)` for `w = treeSize n + u`.
`SVert.parent?` is `none` at the roots and the vertex of heap index `⌊(loc − 1)/2⌋` of the same tree
otherwise (the paper's `p`); `SVert.col` is the depth in `T₁` and `2n + 1` minus the depth in `T₂`;
the entrance is `0` and the exit `2^{n+1} − 1`. The weld is not part of `SVert`: it comes from the
template pairing `SVert.swapSide` and the weld permutations (row (20)–(22)). All trees of height `n`
are isomorphic, and a concrete index set makes the inputs and the distributions finite types.

### Observation 3.1: one explicit coloring

The paper shows that every `G_n` has a proper 3-edge-coloring (Kőnig's theorem) and fixes one. Here
the coloring is defined: `locColor 0 = 0`, a left child (heap index `2u + 1`) has `locColor u + 1`
and a right child `locColor u + 2` in `Fin 3`, and `SVert.parentColor v = locColor v.loc` is `χ(v)`,
with the value `0` at both roots (the missing color, the paper's `α₁`). At every vertex the parent,
left-child and right-child edges have colors `χ`, `χ + 1`, `χ + 2` (`locColor_left`,
`locColor_right`), which are distinct (`color_add_ne`); a leaf's two weld edges have the two colors
other than `χ`, and `swapSide` keeps `χ`, so every weld permutation gives a proper coloring. The
proofs use properness through `nbSV_nbSV` (each color class is a matching). The paper's arguments use
only that some proper coloring is fixed, and its class sizes (Lemma 3.2).

### Lemma 3.2: the fixed coloring, vertex counts in closed form

The paper states, for the fixed coloring and `α₁` the color missing at `r(T₁)`, that the number
`γ(α′, c)` of edges of color `α′` in edge-column `c ∈ [n]` of `T₁` is `⌊2^c/3⌋` if `c` is odd and
`α′ = α₁` or `c` is even and `α′ ≠ α₁`, and `⌈2^c/3⌉` otherwise, and likewise in `T₂` with `c`
replaced by `2n − c + 2`; it cites [CCG23, Lemma 55] and sketches the induction.
`SVert.card_parentColor_depth side c α` (`1 ≤ c ≤ n`) counts the vertices of the tree `side` (`T₁`
for `true`) at depth `c` with parent color `α`: `(2^c + 2)/3` (`α = 0`, `c` even), `(2^c − 2)/3`
(`α = 0`, `c` odd), `(2^c − 1)/3` (`α ≠ 0`, `c` even), `(2^c + 1)/3` (`α ≠ 0`, `c` odd). A vertex at
depth `c` is the tail of exactly one edge of its edge-column, of color `χ(v)`, and since
`2^c ≡ 1` or `2 (mod 3)` the closed forms are the paper's floors and ceilings. So this is (19) on
both trees for the coloring of Observation 3.1, with `α₁ = 0`. It is computed directly from the
recursion of `locColor` on heap indices rather than taken from [CCG23]. Observation 3.3 and
`card_edgeSet_weld` use it.

### §3.1 (20)–(22): edges indexed by their tails, a template weld

In the paper a tree edge points from the child (tail) to the parent (head) and a weld edge from
column `n` to column `n + 1`; `E_{tr,c,α} = {{v, p(v)} : v ∈ C_{c,α}}`, and `E_{wld,α}` is the set of
`α`-colored edges of the instance's weld cycle. Here an edge is its tail: `edgeSet n ℓ (.inl (k, α))`
is the set of non-root vertices of column `n − ℓ + k` with parent color `α` (`C_{c,α}`), and
`edgeSet n ℓ (.inr α)` the set of `T₁` leaves whose parent color is not `α`. The head of the edge
with tail `t` and color `α` is the parent of `t` for a tree edge and the partner leaf `swapSide t`
(same heap index in `T₂`) for a weld edge (`Compressed.edgeHead`). The weld of color `α` under `σ` is
therefore `u ↦ swapSide (σ_{wld,α} u)`, a bijection between the leaves of parent color `≠ α` of the
two trees. The template itself (`σ = 1`) is not a cycle: each leaf is joined to its partner by two
edges. For uniform `σ_{wld,α}` this bijection is uniform whatever the template, so `D_prod` and
`D_sing` induce the paper's distributions on graphs (changing the template composes each uniform
weld permutation with a fixed bijection); that the single-cycle event is nonempty is
`probOf_isSingleCycle_pos`. The counts `|E_{tr,c,α}| = N_{c,α}` and
`|E_{wld,α}| = ∑_{β≠α} N_{n,β}` hold by definition.

### §3.1 labels and words: `Fin (M + 1)`, addressed by binary words

The paper's labels are `[0, M]`, `M = 2^{2n}`, and the registers of (26) hold `(2n + 1)`-bit
strings, a label being identified with the string of its value. Here `Label n = Fin (labelMax n + 1)`
(exactly `[0, M]`) and `Word n = Hot (Fin (2n + 1))` (bit strings with the bitwise XOR `hotXor`, not
addition modulo `2^{2n+1}`). `wordVal w = ∑ᵢ wᵢ 2^i`, `labelWord l` is the binary expansion of `l`,
and `wordLabel? w` is the label of value `wordVal w` if that value is at most `M`, and `none` (an
address above `M`) otherwise; `wordLabel?_labelWord` says a label is addressed by its own word. The
address space is `Query n = Word n × Color`. Since `M < 2^{2n+1}`, every label has exactly one word.

### (26): the oracle as a word-XOR input, with idle and blank sectors

The paper sets `O_σ^{(wt)} |l, α, l′⟩ = |l, α, l′ ⊕ F_σ(l, α)⟩` with
`F_σ(l, α) = σ_label(Nb_σ(σ_label⁻¹(l), α))`, `Nb_σ(v, α) = v` for `v ∉ V_n` or a missing color, and
the identity for `l > M`. Here `nbLabel σ l α = σ_label (nbIdx σ_edge (σ_label⁻¹ l) α)`, and
`oracleOf F (w, α)` is `labelWord (F l α)` if `wordLabel? w = some l` and the zero word otherwise;
`oracleInput σ = oracleOf (nbLabel σ)`. So a non-vertex label or a missing color is answered by the
word of the queried label, and an address above `M` by the zero word. The algorithm applies
`wordOracleMap (oracleInput σ)` on the library basis `Option (Query n) × Option (Word n) × W`:
`(some i, some a, w) ↦ (some i, some (a ⊕ x i), w)`, and the idle index `none` and the blank answer
`none` are fixed. `nbLabel_nbLabel` needs `n ≥ 2` (for `n ≤ 1` some structural indices exceed `M`).
The idle and blank sectors belong to the library's `QAlg`. An algorithm that never uses them is an
algorithm of the paper's model, and both can be simulated in that model (an address above `M` acts
as an idle query), so bounds over all `QAlg`s are at least as strong.

### (28): success as a joint probability over input and output

The paper defines the final mixed state `ρ_A = E_σ ρ(|ψ_{A,q}(σ)⟩)` on the algorithm register (28)
and speaks of the probability that `A` outputs a path. Success of a relation that depends on the
input (a walk to the exit of the hidden graph) is not a function of `ρ_A`, which forgets `σ`: an
algorithm outputting a uniform hidden bit and one outputting its complement have the same `ρ_A` but
succeed with probabilities `1` and `0` at "output = input". Here success is the joint probability:
`wordSuccessProb A q x Good` is the probability that the readout of `wordState A x q` satisfies
`Good`, and `avgWordSuccessProb ρ A q read G = ∑_σ ρ(σ) wordSuccessProb A q (read σ) (G σ)`.
On the purification it is the squared norm of the projection onto the successful pairs (basis state,
register state) (`Compressed.avgWordSuccessProb_Dprod`), which is how the paper's proofs use it. For
a fixed output predicate, such as the verifier's acceptance bit, it is measured on `ρ_A`.

### §3.1 the event `S` and `D_sing`: connectivity of the weld, positivity proved

The paper lets `S` be the event that the weld edges form one cycle and sets `D_sing = D_prod | S`,
without checking `Pr[S] > 0`. Here `WeldRel σe u v` joins a `T₁` leaf `u` to
`swapSide (σ_{wld,α} u)` for each color `α ≠ χ(u)`, `weldGraph σe` is the simple graph of these edges
(parallel edges collapsed), and `IsSingleCycle σe` says that any two leaves are connected in it.
`Dsing n ℓ` is `Dprod n ℓ` conditioned on `IsSingleCycle` if that event has positive probability, and
`Dprod n ℓ` otherwise, so that no definition depends on a proof. `probOf_isSingleCycle_pos`
(`n ≥ 2`): the event has positive probability, so the first case holds; `Dsing_mass` (`n ≥ 2`):
`D_sing` gives mass `1/#{τ : IsSingleCycle τ.2}` to each single-cycle input and `0` to the others.
The weld is a 2-regular bipartite multigraph on the `2N` leaves, so it is one cycle exactly when it
is connected (a double edge would be a whole component). Positivity is proved by an explicit cycle,
built from blocks of leaves of equal parent color; it needs the three parent-color classes of leaves
to be nonempty, which holds for `n ≥ 2`. So `D_sing` is the paper's conditional distribution.

### §3.1 the purification: permutation registers

The paper purifies with a register `P` holding `σ`, as in its Section 2.1. Here the registers are
indexed by `Compressed.Reg ℓ = Option (EdgeClass ℓ)`. Register `none` holds a permutation of
`Fin M`, the point `x` standing for the nonzero label `x + 1` (`Compressed.labelOfPt`; `σ_label`
fixes `0`); register `some b` holds a permutation of `Fin |E_b|`, the edges enumerated by increasing
tail (`Compressed.edgeEquiv`). `Compressed.toInput` reads a register state as `σ`, a bijection onto
`S_M^{(0)} × S_edge` (`Compressed.toInput_bijective`), so the uniform register state is `D_prod`.
`Compressed.owt` is `O^{(wt)}` controlled by the registers, `Compressed.stdRun` starts from
`⨂_j |T_⊥⟩`, and `Compressed.stdRun_apply` says its slice at `π` is the uniform amplitude times
`wordState A (oracleInput (toInput π))`. The permutation-oracle package works on `Fin s`.

### §3.2 databases: points `x ↔ x + 1`, edges in tail order

The paper's databases are `L : [M] ⇀ [M]` (with `L(0) = 0`, not counted), `C_b : E_b ⇀ E_b`,
`|C| = ∑_b |C_b|` and `I = (L, C)`. Here a database state `D` has `L = D none`, a partial injection
on `Fin M` (labels `x + 1`), and `C_b = D (some b)` on `Fin |E_b|`; `L(0) = 0` is built into
`Compressed.labelInv` (`L⁻¹(l)`, which is `0` at `l = 0`) and `Compressed.labelVal`, and is not a
record. `Compressed.totalSize D = |L| + ∑_b |C_b|` and `Compressed.edgeSize D = ∑_b |C_b|`. The layout
is that of the permutation registers, so `I_P` is the package's product isometry `PermOracle.prodIso`.

### §3.2 `O°_{wt}`: encodings fixed, no call on idle, blank or out-of-range queries

The paper's five calls write `v = σ_label⁻¹(l)` and `f = σ_b^{±1}(e)` into `Z` (`⊥` encoded by `0`,
valid values by nonzero strings), XOR `σ_label(w)` into the answer and uncompute; at `l = 0` the
inverse-label calls are skipped and `v = 0`; otherwise, at `v = 0`, the middle computation is skipped
and only `v` is uncomputed; if an edge-permutation query returns `f = ⊥`, the forward call is
skipped (for an unpermuted edge no edge-permutation query is made: the template gives the neighbor
directly, and the forward call is made when it is needed); `w = v` XORs `l` directly, and `w = 0`
does nothing. Here `Compressed.ZReg n` has two words of `2n + 2` bits, a value `x` being written as the binary expansion of `x + 1`
(`Compressed.zEnc`), so the zero word is `⊥`; `Compressed.decV` (which gives `v = 0` at `l = 0`),
`Compressed.decF` and `Compressed.nbZ` decode; `Compressed.instrInv`, `Compressed.instrEdge` and
`Compressed.instrFor` are the instructions of the coherently controlled calls,
`Compressed.classicalPerm` is the direct XOR of `l` at `w = v`, and `Compressed.stdCircuit` is the
five calls with the paper's skip conventions. In addition, no call is made on the idle index, at an
address above `M` or on a blank answer (the third call acts on nonblank answers only,
`Compressed.onSomeAnswer`), where `O^{(wt)}` is the identity. The paper leaves the widths and the
encoding open; Observation 3.5 holds exactly with these choices (`Compressed.stdCircuit_zEmb`).

### §3.3 `Π^{src}_b`: also a nonblank answer

The paper's `Π^{src}_b` tests `l ≠ 0`, `l ∈ Im(L)` and `e_α(L⁻¹(l)) ∈ E_b`. `Compressed.srcProj b`
tests the same and, in addition, that the answer register is nonblank (and `l ≤ M`, since the query
is read through `Compressed.queryOf`). `V_class(b)` is `Compressed.classPts b`, the label-register
points of the tails and template heads of the edges of `E_b`; `Compressed.SameIn b I J`
(`I_b = J_b`: the same `C_b` and the same label records on `V_class(b)`), `Compressed.SameOut b I J`
(`I_{¬b} = J_{¬b}`) and `Compressed.outLabels b I` (the labels used by `L` outside `V_class(b)`)
express the split. On blank answers `T_b^{diff}` vanishes, since
`Tdiff b = srcProj b ∘ Tdiff b ∘ srcProj b` (`Compressed.Tdiff_src`) and `srcProj b` asks for a
nonblank answer. There the answer operator `Compressed.answerXor` is the identity, so the recording
operators around it cancel in `cpWT`; a single recording operator need not fix a blank answer (the
inverse-label compression changes a database state at a nonzero queried label). On the paper's
sectors the projectors agree.

### Lemma 3.8: the explicit `T_b^{diff}`

The paper states that self-adjoint `T_b^{diff}` exist that change the record count by at most `3`
and satisfy `T_b^{diff} = Π^{src}_b T_b^{diff} Π^{src}_b`; its proof takes
`T_b^{diff} = I_Z† P^{inv}_{lab} Δ_b P^{inv}_{lab} I_Z`. It first replaces the exact label calls
by ordinary ones (the error `Err_lab = O(1/N)`), then removes the two inner inverse-label
compressions after the XORs (Proposition 2.6, on the sector `v ≠ 0`), which gives (44), and sets
`Δ_b = Π^{work}_b (cpÔ_edge cpO^{for}_{lab} cpÔ_edge − pC′_{v,α} P_edge cpO^{for}_{lab} P_edge pC′_{v,α}) Π^{work}_b`:
the exact edge calls and the ordinary ones, minus their inner compressions, around the ordinary
forward-label call. Here `Compressed.Tdiff b = I_Z† ∘ P^{inv} ∘ Compressed.deltaOp b ∘ P^{inv} ∘ I_Z`
with `deltaOp b = Π^{work}_b (exactEdge ∘ ordFor ∘ exactEdge − ordEdge ∘ ordFor ∘ ordEdge) Π^{work}_b`
(`Compressed.workProj`, `Compressed.pinvPerm`). This is the paper's operator: `ordEdge` is
`pC′_{v,α} P_edge pC′_{v,α}`, and its inner compressions commute with the forward-label call
(`Compressed.ordFor_edgeCall_comm`) and cancel. Proved: `T_b^{diff}` is self-adjoint (`Compressed.isSelfAdjoint_Tdiff`),
`Tdiff b = srcProj b ∘ Tdiff b ∘ srcProj b` (`Compressed.Tdiff_src`), `srcProj b ∘ srcProj c = 0` for
`b ≠ c`, and a state with exactly `r` records is mapped to records in `[r − 3, r + 3]`
(`Compressed.supportedOn_Tdiff`). The replacement of the exact label calls, `8/√M = 8/N` for each,
belongs to the error of (43), as in the paper. Section 4 (Lemma 4.11) uses this explicit operator.

### Lemma 3.8, (43): the constant `30` and the hypotheses

The paper assumes, with `t` the record bound, `N_ℓ ≥ C(t + 1)` large enough that
`4(t + 16) ≤ |E_b|` for every `b` and `4(t + 16) ≤ M`, and states
`(cpWT^ − cpWT − pC^{inv}_{lab} (∑_b T_b^{diff}) pC^{inv}_{lab}) Π_{≤t,I} = Err_t` with
`‖Err_t‖ ≤ C/N`. `Compressed.lemma_3_8`: if `ℓ + 2 ≤ n`, `4(t + 6) ≤ M` and `ψ` has at most `t`
records in total, then
`‖cpWT^ ψ − cpWT ψ − pC^{inv}_{lab} (∑_b T_b^{diff} (pC^{inv}_{lab} ψ))‖ ≤ (30/2^n) ‖ψ‖`. There is no
class-size hypothesis, since every edge difference is inside a `T_b^{diff}`. `ℓ + 2 ≤ n` keeps the
entrance's edges unpermuted, which the paper uses ("at `l = 0` no edges are permuted"); otherwise an
`O(|E_b|^{−1/2})` term at `l = 0` is covered by no `T_b^{diff}`. `Compressed.bridge_identity` is the
paper's (45): once the label calls are ordinary and the inner pair of inverse-label compressions is
removed, the five calls with ordinary edge calls are exactly `cpWT`. The size hypotheses are weaker
than the paper's. They do not follow from the endpoint assumptions alone (for `n = 16`, `ℓ = 2` and
`q = 2³⁰ + 1` queries, `4(6(q − 1) + 6) > M`): in the proof of Theorem 4.1 they come from
`Good.ExactSmall`, which (49) implies (`Good.exactSmall_of_eq49`), in the branch that uses
Lemma 3.8; when (49) fails, the bound is at least `1` (`one_le_bound_of_not_eq49`).

### §3.3 the output: walks of any length, colored or label-only

The paper's output is a candidate path `x_path = (z₀, α₁, z₁, …, α_m, z_m)`, `z₀ = 0`, and success is
"`A` outputs a path from entrance to exit". Here a colored output is a list
`[(α₁, z₁), …, (α_m, z_m)]` (`z₀ = 0` implicit) and a label-only output a list `[z₁, …, z_m]`.
`IsColoredWalk F z p e`: each step has `F(z_{i−1}, α_i) = z_i ≠ z_{i−1}`, and the walk ends at `e`;
`IsWalk F z zs e`: some color leads from `z_{i−1}` to `z_i ≠ z_{i−1}`. Success is
`IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)` (or `IsWalk`), a relation judged through the library's
`goodProb`, not a readout. Labels may repeat, no length bound is imposed, and `z_i ≠ z_{i−1}`
excludes the fixed points of `F` (missing colors, non-vertex labels). Success for walks is a larger
event than for paths, so bounds on it are stronger; loop erasure (next row) recovers distinct labels
without queries; and forgetting the colors of a colored walk gives a walk, so a label-only bound
implies the colored one with the same constant.

### §3.3 the recorded graph: every structural vertex

The paper's recorded graph `Ĝ(I)` has the recorded edges `Ê(I)` and, as vertices, their endpoints.
`Compressed.recGraph D` is the simple graph on all structural vertices with the recorded edges
(`Compressed.RecEdge`), so a vertex without recorded edges is isolated (for the empty database at
height `2`, `14` isolated vertices against none). `Compressed.HasCrossing D` asks for a path in it
from a vertex of column `n − ℓ − 1` to a vertex of column `n + ℓ + 1`. Such a path joins two distinct
vertices, so it uses at least one edge and all its vertices are endpoints of recorded edges: the
crossings, and `Π_Cross`, are the paper's.

### Algorithm 3.9: candidates with `m ≥ 1`

In the paper a candidate has pairwise distinct labels and `m ≥ n`; item 3 (`m ≤ 2q + 1`) checks every
step and that exactly two of the three answers at `z_m` differ from `z_m` (footnote 2: edges are
counted, not neighbors), and item 4 (`m > 2q + 1`) checks that each of `z₁, …, z_{2q+1}` has an answer
different from itself. Here `IsCandidate zs = zs ≠ [] ∧ (0 :: zs).Nodup` (`m ≥ 1`); `ShortTest F p`
asks `F(z_{i−1}, α_i) = z_i` for every step and `#{α : F(z_m, α) ≠ z_m} = 2` (colors are counted);
`LongTest F q zs` asks `∀ z ∈ zs.take (2q + 1), ∃ α, F z α ≠ z`; and
`VerAccept F q p = IsCandidate ∧ (m ≤ 2q + 1 → ShortTest) ∧ (2q + 1 < m → LongTest)` is a predicate
on the output for a given oracle function `F`. With `m ≥ 1` more outputs are accepted, so the bound
of Theorem 3.12 on `Pr[VerAccept]` is the stronger statement. `m ≥ 1` is what makes `z_m ≠ 0`, so
that a root reached by an accepted short output is the exit; neither proof uses `m ≥ n`.

### Algorithm 3.9 as an algorithm: `7q + 3` queries, the exact acceptance probability

The paper runs `A` and then queries, and the proof of Theorem 4.1 uses that the verifier "uses
`O(q)` queries". Here `exists_postQuery` is generic: for `A` with `q` word-XOR queries, at most `K`
further queries `qs o` chosen from the output `o`, and an output map `out`, there are a finite
workspace `W′` and an algorithm `A′`, independent of the input, with `q + K` queries, such that for
every input `x` and relation `G`, `Pr[G(output of A′)] = Pr_A[G(out o (x(qs o)))]`. `exists_verifier`
(`q ≥ 1`) gives `V : QAlg (Query n) (Word n) Bool W′` with
`wordSuccessProb V (7q + 3) (oracleOf F) (· = true) = wordSuccessProb A q (oracleOf F) (VerAccept F q)`
for every `F`, `V` being chosen before `F`. Item 3 makes `m + 3 ≤ 2q + 4` queries and item 4 makes
`3(2q + 1)`, both at most `6q + 3` for `q ≥ 1` (`length_verifierQueries_le`). Section 4 transfers
acceptance from `D_prod` to `D_sing` with Lemma 4.13, which applies to algorithms; the equality makes
the transfer lossless.

### Theorem 3.12: constants `2` and `1200`, error `(2q + 1)/N_ℓ`

The paper: for any `A` with `q` queries and `N_ℓ ≥ 80(q + 1)`, `p_wt = O(p_cross + q/N_ℓ)`.
`Compressed.theorem_3_12` (`16 ≤ n`, `2 ≤ ℓ ≤ n − 4`, `80(q + 1) ≤ 2^{n−ℓ}`): for every finite
workspace and colored `A`,
`E_{σ∼D_prod} Pr[VerAccept (nbLabel σ) q (output of A)] ≤ 2 crossProb ℓ A q + 1200 (2q + 1)/2^{n−ℓ}`.
`p_wt` is the acceptance probability on the raw output of `A` (the verifier's own queries are charged
by `exists_verifier`), with candidates `m ≥ 1`; `p_cross` charges no queries. The error is
`(2q + 1)/N_ℓ` so that `q = 0` is allowed; for `q ≥ 1` it is at most `3q/N_ℓ`. The proof is the
paper's: `Compressed.avgWordSuccessProb_Dprod` writes `p_wt` as a squared norm of the purified run.
For short outputs (`Compressed.short_le`), `σ_label` is kept as a control, an accepted short output
passes at most `2q + 1` edge assignments (`Compressed.holdsP_of_shortAccept`), padded by repetition
to exactly `2q + 1` one-value tests, and Lemma 3.11 (edge level `≤ q`, `s₀ = N_ℓ/4 ≥ 4(3q + 5)`)
bounds the square root of the short contribution by `√p_cross + 10 √(4(2q + 1)/N_ℓ)`; the recorded
assignments form a crossing (`Compressed.hasCrossing_of_holdsD`, taking the first visit to column
`n + ℓ + 1` and the last earlier visit to column `n − ℓ − 1`). Long outputs are bounded by
`Compressed.longAccept_le`.

### Proof of Theorem 3.12, long outputs: an exported bound

Inside its proof the paper bounds `p^>_{wt} = O(q/N)`: the `2q + 1` inverse-label tests
`σ_label⁻¹(z_i) ∈ V_n ∖ {0}` annihilate the database side (`|L| ≤ 2q`), and Lemma 3.11 applies when
`M ≥ 4(4q + 5)`. `Compressed.longAccept_le` (`n ≥ 2`, `4(4q + 5) ≤ M`): for every label-only `A`,
`E_{σ∼D_prod} Pr[LongAccept (nbLabel σ) q (output of A)] ≤ 400 (2q + 1)/2^n`, where
`LongAccept F q zs = IsCandidate zs ∧ 2q + 1 < |zs| ∧ LongTest F q zs`. Theorem 3.12 applies it to the
colored output with its colors dropped. The label-only endpoint needs this bound on its own: it is
transferred to `D_sing` at `7q + 3` queries through `exists_longVerifier`, without paying for colors
along a long output.

### Label-only outputs (not in [WT26])

[WT26] treats color-annotated outputs only. `longAccept_of_isWalk` (`n ≥ 2`): a label walk from `0`
to the exit with distinct labels and more than `2q + 1` steps passes `LongAccept`.
`exists_longVerifier`: an algorithm with `7q + 3` queries (the three colors at each of the first
`2q + 1` labels, `longQueries`) accepts with probability exactly `Pr[LongAccept F q]`, for every `F`.
`exists_colorRecovery`: a colored algorithm `A′` with `7q + 3` queries (the three colors at each of
`z₀, …, z_{m−1}`, `recoveryQueries`) such that for every `F` and `e`,
`Pr_A[IsWalk F 0 zs e ∧ |zs| ≤ 2q + 1] ≤ Pr_{A′}[IsColoredWalk F 0 p e]`. The final theorems cover
label-only outputs, the stronger form; colors are recovered only on short outputs, and long outputs
go through the relaxed test.

### (50): row sums of `κ`

The paper states `κ_β(u, v) = κ_β(v, u)` and `∑_u κ_β(u, v) ≤ 1`, with equality whenever the edge
`e_β(v)` is permuted. Lean proves symmetry (`kappa_symm`) and `∑_y κ_α(x, y) ≤ 1` at every point
(`sum_kappa_le_one`), but the equality (`sum_kappa_eq_one`) only in the range, at the points of
`V_mid ∪ V_bd` outside `V_bd`, where every edge is permuted. Equality is used only where a
placement continues, and the proofs stop a placement once it enters a boundary set `B ⊇ V_bd`, so
the interior points are the only ones needed.

### (51): the reference distributions

The paper defines `μ^ref_i` for each component: the root is uniform on `V_mid ∪ V_bd`, the children
follow the kernel, the result is normalized by `Z^ref_i`, an isolated vertex is uniform on `[M]`,
and `μ^ref` is the product of the `μ^ref_i`. Lean has one weight
`refWeight ℓ H ϕ = ∏_{uv ∈ E(H)} κ(ϕ(u), ϕ(v))` and one normalization,
`refDist = refWeight / ∑_ψ refWeight`, over all `ψ : Fin m → Pt n`. This is the paper's product:
`κ` vanishes off `V_mid ∪ V_bd`, the normalization factorizes over the components, and an isolated
vertex contributes the factor `1`, hence is uniform on the `M` points. `condDist ℓ H B F` is
`refDist` conditioned on `{u : ϕ(u) ∈ B} = F`, and `condDist_eq_compWeight` gives its product form
over a union of components and its complement. When the forest cannot be placed (zero total
weight), `refDist` and `condDist` are both `0` (Lean's `x/0 = 0`), and the good vectors of the
description vanish (`goodVec_eq_zero`, under `∀ ϕ, refWeight ℓ H ϕ = 0`). When only the boundary
pattern `F` is impossible, `condDist ℓ H B F` is `0` but `refDist` need not be (for a one-vertex
forest at height `2`, `B = ∅` and `F = {0}`: `refDist = 1/16` and `condDist = 0` at every
assignment), and the coefficient space of that pattern is `0` (`coefSub_eq_bot`, under
`∀ ϕ, condDist ℓ H B F ϕ = 0`). The paper leaves these cases undefined.

### §4.1: descriptions

In the paper a description is `D = (B, H, (u_i, w_i)_i)` with `w_i` a value of the fixed data.
`Desc n` carries `m`, the forest `H : AbsForest n m`, the representatives `reps` (exactly one per
component) and a reference assignment `ϕ₀`. The fixed data are `w_i = fixedData H ϕ₀ u_i`, and the
boundary set is a separate argument of `GoodAsg` and `goodVec`. `GoodAsg ℓ B D ϕ` is (52)
literally: `0 < refWeight ℓ H ϕ`, `W^fix_{u_i}(ϕ) = w_i`, `ϕ(U_i ∖ C^tree_{u_i}) ∩ B = ∅`, `ϕ`
injective. Fixed data that no assignment has give no good assignment, so their good vector is
`0`. The span `G_B(t)` is therefore the paper's, and no type of admissible fixed-data values is
needed.

### (53): crossings

The paper states `Π_Cross Π^good_t = 0` for the standard boundary `V_bd`.
`crossProj_comp_goodProjW` states `crossProj n ℓ W ∘L goodProjW (QB n W) ℓ B t = 0` for every
`B ⊇ V_bd`, every `t` and every workspace. The paper's argument needs only `V_bd ⊆ B`: both ends
of a crossing lie in columns `n − ℓ − 1` and `n + ℓ + 1`, hence in `B`, hence in one chosen tree
component, which lies in a single tree. The proof of Theorem 4.1 uses the case `B = V_bd`.

### Observation 4.2: assignments and databases

The paper states one isometry: the `Aut(H)`-invariant good assignment vectors are isometric to
the good database space, through `(1/√|Aut(H)|) ∑_γ |γϕ⟩ ↦ |I_ϕ⟩`. Lean splits it into the facts
its proof uses:

- a valid assignment (positive weight, injective) has exactly one database, with `records H`
  records (`existsUnique_isDbOf`, `totalSize_of_isDbOf`);
- valid assignments of `H` and `H′` give the same database iff they differ by an isomorphism of
  forests (`isDbOf_iff_isIso`);
- `‖dbMap ℓ H X ξ‖² = |Aut(H)| ‖ξ‖²` for `ξ` supported on valid assignments and `Aut(H)`-invariant
  (`observation_4_2`), so `dbMap/√|Aut(H)|` is the paper's isometry;
- automorphisms map `coefSub(F)` onto `coefSub(γF)` (`rename_mem_coefSub`);
- the good space splits along the databases of non-isomorphic forests
  (`diagProj_shape_mem_goodSpaceW`).

With `goodSpaceW_eq_iSup`, these identify the two good spaces. The norm identity needs both
hypotheses, since `dbMap` vanishes on invalid assignments. The later proofs use the parts
separately (shape splitting, symmetrization, norm transfer), so the split is the useful form.

### Lemma 4.3: conditioning on the fixed data and the rest of the forest

The paper fixes `W^fix_u` and assumes that all boundary vertices lie in `C^tree_u`. It bounds
`Pr[X_a = x | W^fix_u] = O(1/N)` for a free `a`, and `Pr[X_a = X_b | W^fix_u] = O(n/N)` for
distinct `a, b`, not both fixed. The bound improves to `O(1/N)` if one vertex is fixed or the two
lie in different components of `H ∖ C^tree_u`. Lean conditions on `FixedEv H ϕ₀ u`: the fixed data
of `u` are those of `ϕ₀`, and `ϕ = ϕ₀` outside the component of `u` (`fixedEv_iff`). The
statements are for `condDist ℓ H B F` with `F ∩ U_u ⊆ C^tree_u`, in the range, with `IsBdSet B`
and (56). They have the homogeneous form
`∑_ϕ 1[FixedEv ∧ E] μ(ϕ) ≤ c · ∑_ϕ 1[FixedEv] μ(ϕ)`, so an impossible conditioning gives `0 ≤ 0`:

- `lemma_4_3_point`: `a ∈ U_u ∖ S^fix_u`, `E = {X_a = x}`, `c = 8/N`;
- `lemma_4_3_coin_one`: `a` as before, `b ∈ S^fix_u` or not joined to `a` in `H ∖ C^tree_u`
  (`freeGraph`), `E = {X_a = X_b}`, `c = 8/N`;
- `lemma_4_3_coin`: distinct `a, b ∈ U_u`, not both in `S^fix_u`, `c = 32(n + 1)/N`.

`sum_ite_le_of_fixedFun` is the paper's coefficient form `E[1[E] ‖f‖²] ≤ ε ‖f‖²`, for `f` a
function of `W^fix_u` and of the assignment outside the component. Under `condDist` the components
are independent, so fixing the outside does not change the conditional law. Fixing it lets the
coefficients depend on the other components, which the vector-valued arguments need (Lemma 4.5
across components, the root splits of Lemma 4.6, Lemma 4.10). The vertices covered are those of
the component of `u`. Every use bounds a free vertex of the component whose fixed data are
conditioned on, and the Lean proofs do the same, conditioning in each component in turn.

### Lemma 4.4: the decomposition across welds

The paper states that every `f ∈ S_{i,∅}` (root `a`, `F_i = ∅`) has a unique decomposition
`f = ∑_v f_v`. Each `f_v` depends only on `W^fix_v`, and for `v ≠ a` it vanishes unless
`(par(v), v)` is a weld and satisfies both identities of (57). The terms are orthogonal, also after
multiplication by any function of `W^fix_a`. Lean defines `IsWeldDecomp ℓ H B F a f fv`:

- `f = ∑_{v ∈ U_i} f_v` on the support of `μ = condDist ℓ H B F`;
- `f_v` is a function of `W^fix_v` and of the assignment outside `U_i` (`FixedFun`);
- for `v ≠ a`, `f_v(ϕ) ≠ 0` implies that `(par(v), v)` is a weld (`CrossesWeld`);
- for `v ≠ a`, the `μ`-weighted sum of `f_v` over every fibre of the assignment outside the
  strict descendants of `v` is `0`. This is the second identity of (57), which implies the first.

`lemma_4_4` gives existence when `F ∩ U_a = ∅` and `f ∈ compCoef H F a X`. Each `f_v` also lies in
every coefficient space `compCoef H F c X` of another component that contains `f`. For the
existence proof, a linear right inverse of `(h_u) ↦ ∑_u h_u(W^fix_u)`, acting on the component
only, splits `f`; a given representation `∑_u h_u` could lose the other components'
constraints. `weldDecomp_orthogonal` proves orthogonality for every such decomposition, after
multiplication by any `ψ(W^fix_a, outside)`, and `weldDecomp_unique` proves uniqueness on the
support of `μ`. Off the support the values do not matter, since every norm is `μ`-weighted. Every
later use takes some decomposition and uses its orthogonality, as the paper does.

### Proof of Lemma 4.6: the coefficient representation

The paper writes a vector `z` on the databases of one forest `H`, through Observation 4.2, as
`z = ∑_{ϕ inj} √µ_H(ϕ) f(ϕ) |ϕ⟩` with `µ_H` the unnormalized weight. Here `f` is the sum of the
Lemma 4.5 lifts over the boundary patterns, and `‖f‖²_H ≤ 2 ‖z‖²`. `exists_coef_repr` states this
on the database side. Take `ψ ∈ goodSpaceW X ℓ V_bd t`, a forest `H` satisfying (56) and the
lifting condition, and let `Π_H` be the projection onto the databases of `H`. Then there are
`f_F ∈ coefS H F X` with `√μ_F f_F ⊥ coefSub ∩ ker Π^inj` (`μ_F = condDist ℓ H V_bd F`) such that

- `Π_H ψ = ∑_F dbMap(Π^inj √μ_F f_F)`, and
- `|Aut(H)| ∑_F ‖√μ_F f_F‖² ≤ 2 ‖Π_H ψ‖²`.

`exists_shape_decomp` splits a good vector into its forests. `norm_dbMap_sq_le` states
`‖dbMap ζ‖² ≤ |Aut(H)| ‖ζ‖²` for every `ζ`, since at most `|Aut(H)|` valid assignments share a
database. The factor `|Aut(H)|` replaces the passage to invariant vectors, and the per-pattern
normalization replaces `µ_H`. Dividing by `|Aut(H)|` gives the paper's `‖f‖²_H ≤ 2‖z‖²`. The
insertion and deletion estimates bound the errors on coefficients and map back with
`norm_dbMap_sq_le`.

### (65)–(67): the split at the queried vertex

The paper sets `f_a = E[f | W^fix_a, X_{U∖U_i}]` if `F_i = ∅` (the root term of Lemma 4.4) and
`f_a = 1[a ∈ C^tree_c] f` otherwise, with `g = f − f_a`. It states (66) `‖f_a‖² + ‖g‖² = ‖f‖²` and
(67) `‖√p(X_a) g‖² = O(η²_t) ‖g‖²`. `rootFixed_split` (for `f ∈ coefS H F X`, `μ =
condDist ℓ H V_bd F`, in the range with (56)) gives `f_r, g` with:

- `RootFixed H F r f_r`: `f_r` is a function of `W^fix_r` and the outside, vanishes unless
  `F ∩ U_r ⊆ C^tree_r`, and lies in the other components' coefficient spaces;
- `f = f_r + g` on the support of `μ`, and `‖f_r‖²_μ + ‖g‖²_μ ≤ ‖f‖²_μ`;
- for every weight `Q(x, outside) ≥ 0` with `∑_x Q ≤ S` and `Q ≤ c₀` on `V_weld`:
  `∑_ϕ μ Q(ϕ(r), outside) ‖g‖² ≤ (8S/N + c₀) ‖g‖²_μ`;
- `RootFixed` at a vertex of another component passes from `f` to `f_r`.

The paper's (67) is the case `Q = p`: `∑_x p(x) ≤ |V_bd| + 2(t + 1) ∑_x 1/s(x)`, and at a weld
endpoint `p ≤ (|V_bd| + 2(t + 1))/(N/4)`. Only these properties are used downstream, and an
inequality in (66) suffices. The insertion estimate applies `rootFixed_split` at the queried
vertex and again at the vertex of another component that an inserted tree edge reaches (the
merged components). The deletion estimate proves the same split in `Good/EdgeDelete`, with the
weight `κ_α(X_a, X_y) ≤ 1/s(X_a)` for (68) (`del_keep_shape`).

### Lemmas 4.6 and 4.7: the hypothesis `StepSmall`

The paper states Lemmas 4.6 and 4.7 for `t ≤ 6q + 6` under (49). `Good.lemma_4_6` and
`Good.lemma_4_7` assume instead `Good.StepSmall n ℓ (t + 1)`: the range `16 ≤ n`,
`2 ≤ ℓ ≤ n − 4`, and `8(t + 2) ≤ N_ℓ`, `16(t + 2)|V_bd| ≤ N`, `512(n + 1)(t + 2)³ ≤ N` (the record
count enters only through these inequalities), with the explicit constants `10⁴ η_t` and
`8 √(t/M)`. Under (49) and `t ≤ 6q + 6` the hypothesis holds (`Good.stepSmall_succ_of_eq49`), so the
paper's statements are corollaries; Theorem 4.9 under (49) (`Good.theorem_4_9_of_eq49`) and
Proposition 4.12 (through `Good.ExactSmall`) obtain the hypothesis from (49) in this way.

### Lemma 4.8: no smallness assumption

The paper states both identities for `t ≤ 6q + 6` under (49). `lemma_4_8_forLabel` and
`lemma_4_8_answer` hold in the range, for every `t` and every workspace. The paper's proof does not
use (49): a vertex placed outside `V_mid` is pinned by the description (`pinned_outside_mid`), and
relabelling, adding or removing an isolated vertex there keeps goodness
(`relabel_mem_goodSpace`, `addIso_mem_goodSpace`, `removeIso_mem_goodSpace`). Theorem 4.9 applies
them at record counts `t + 2` and `t + 3` without any condition.

### Lemma 4.10: the lifting condition is a hypothesis

The paper assumes `R ⊆ (V_mid ∪ V_bd) ∖ V_weld` and (56) for `B ∪ R`, and concludes
`‖Π^good_t(B) − Π^good_t(B ∪ R)‖ = O(√(t|R|/N))`. `lemma_4_10` assumes, in the range,
`IsBdSet n ℓ B`, `R ⊆ regionPts n ℓ \ weldPts n`, (56) for `B ∪ R` at `2t` vertices
(`16 t |B ∪ R| ≤ N`) and the condition of Lemma 4.5 at `2t` vertices (`512(n + 1) t³ ≤ N`). It
concludes `‖goodProjW X ℓ B t − goodProjW X ℓ (B ∪ R) t‖ ≤ 128 √(t|R|/N)` for every finite
register `X`. The paper's proof lifts through `Π^inj` with Lemma 4.5 for both boundaries, which
needs that condition (the paper gets it from (49)). Proposition 4.12 uses the lemma with
`B = V_bd`, `R = V_class(b)`, `t = r = t₀ + 4` for the small classes. There `ExactSmall` gives
both hypotheses: (56) from `32(t₀ + 7)|V_bd| ≤ N`, `64 r |E_b| ≤ N` and `|V_class(b)| ≤ 2|E_b|`, and
the lifting condition from `StepSmall n ℓ (t₀ + 7)`.

### (69): the probability of a hit

The paper's (69) bounds the expected number of tree components other than `C^tree_u` that meet
`R`, given `W^fix_u`, by `ε = C m_i |R|/N`. It sums the per-vertex bound
`Pr[X_a ∈ R | W^fix_u] = O(|R|/N)` over the `m_i` vertices. Lean states the per-vertex bound in
coefficient form. For `k` a function of `W^fix_u` (and the outside) vanishing unless
`F ∩ U_u ⊆ C^tree_u`, the `μ`-mass of `‖k‖²` where a given `a ∈ U_u` lies outside `C^tree_u` and
in `R` is at most `8|R|/N` of the total (`sum_hit_off_treeComp_le`). The union bound over `a`
gives `8 |U_c| |R|/N` for the event that some vertex outside `C^tree_u` lies in `R`
(`sum_exists_hit_off_treeComp_le`). This is the probability of a hit rather than an expected
count. The proof of (71) uses the per-vertex form directly (`k − 1` is at most the number of
vertices outside `C^tree_v` placed in `R`), and the indicator cut for `F_i ≠ ∅` uses the union
bound.

### (71): the bound `4ε`

The paper states `‖h − Π₁h‖² ≤ 2ε/(1 − ε) ‖h‖²` for `h ∈ K`. `norm_sub_oneHitProj_sq_le` states
`‖h − Π₁h‖² ≤ 4ε_c ‖h‖²` for `h` in the weighted `K`, on a pattern with `F ∩ U_c = ∅`, where
`ε_c = 8|U_c||R|/N`, with no hypothesis on `ε_c`. For `ε ≤ 1/2`, `2ε/(1 − ε) ≤ 4ε`, and the paper
assumes `ε ≤ 1/16`. For `ε_c ≥ 1/4` the bound is trivial, so the statement holds for every `ε_c`
and no case split is needed later.

### Lemma 4.11: a map with an explicit record bound

The paper states that `T^diff_b` preserves the good space with boundary `B_b` when
`V_class(b) ∩ V_weld = ∅`. Its proof shows `⟨a′|T^diff_b|a⟩ |g_D⟩ ∈ Span{|g_{D′}⟩ : D′ has
boundary B_b}`, a span with no record bound. `lemma_4_11` states, in the range, with
`Disjoint (classPts b) (weldPts n)`: `ψ ∈ goodSpaceW (QB n W) ℓ (classBd n ℓ b) t` implies
`Tdiff n W b ψ ∈ goodSpaceW (QB n W) ℓ (classBd n ℓ b) (t + 3)`. This is a vector statement on the
whole register; on slices it is the paper's matrix-entry statement. The record bound `t + 3`
comes from `T_b` changing at most three records. `Tdiff_mem_goodSpaceW_of_classPts_subset` is the
same for any admissible `B ⊇ V_class(b)`. Proposition 4.12 needs `[Π_b, T_b] = 0` for the
truncated `T_b`, and `commute_diagProj_size_conj_goodProjW` derives it from this map, the
self-adjointness of `T_b` and the record-count compatibility of the good projectors. Without the
explicit `t + 3`, that step could not be stated.

### Lemma 4.13: every `q`, explicit constants

[WT26] states Lemma 4.13 for algorithms making `q ≥ 1` queries, with `O(·)`. `lemma_4_13` holds for
every `q`, including `q = 0` (then the output distribution does not depend on the input, so
`p_{D_sing} = p_{D_prod}` and the bound is immediate), for every `n ≥ 2` and every acceptance predicate on outputs, with the constants `2`
and `32` (derived under constants below). The uses (`coloredSuccess_le_verAccept`,
`labelSuccess_long_le`) apply it to the verifiers with `7q + 3` queries.

### §1, other oracle models: the simulations and the endpoints

[WT26] proves its bounds for the word-XOR neighbor oracle (25)–(26), where one query XORs a whole
neighbor label into a `(2n + 1)`-bit answer word, and remarks (§1.1) that a lower bound in this
colored model implies one for the standard adjacency-list model, since the colored oracle reveals
more. Milestone WT9 makes this quantitative, with conventions chosen by the owner: two models, exact
simulations with stated overheads, and explicit constants. Both use the library's standard query `|i, ⊥⟩ ↔ |i, y i⟩` (`QAlg.state` with the swap
oracle `oracleMap`) on a table indexed by labels, with no addresses above `M` and no bit encoding:

- **value oracle:** `y = Function.uncurry F : Label n × Color → Label n`;
- **adjacency list:** `y = adjOf F : Label n × Fin 3 → Option (Label n)`. Port `j` of `v` is the
  `j`-th element, in increasing label order, of `nbrSet F v = (univ.image (F v)).erase v` (the
  labels `F v α ≠ v`; an absent edge is the fixed point `F v α = v`), and `none` past the degree.
  The table reveals no colors.

**The simulations.** `exists_wordSim` is generic: for `0 < k`, word addresses `e i j` (`j < k`)
and a decoding `d i`, every value-query algorithm `A` has one simulation `B` on a larger finite
workspace, built from `A`, `e` and `d` before any input is fixed, with
`wordSuccessProb B (2kq) x G = goodProb A.readout G (A.state (fun i => d i fun j => x (e i j)) q)`
for every `q`, every word input `x` and every relation `G` on outputs. `B` computes the `k`
answers into zeroed scratch words, swaps the decoded value into `A`'s answer register by a basis
permutation, and uncomputes with `k` more queries. `value_simulation` is the case `k = 1`
(address `(labelWord l, α)`, two queries), `adjacency_simulation` the case `k = 3` (the three
colors at `labelWord v`, decoded by `adjPort`, `adjPort_oracleOf`; six queries). Both hold for
every neighbor function `F`. A word query is never replaced by Boolean queries. The adjacency list
uses the neighbor set: on valid instances of positive height no two colors at a vertex lead to
the same label (checked in the WT9 statement review, and proved later as
`Upper.eq_of_nbLabel_eq` in milestone UB3 of the upper bounds), so there is one port per incident
edge; on arbitrary tables a repeated label occupies one port.

**The endpoints.** Per model, Theorem 1.1 and the two query bounds, not Theorem 4.1 at general
`ℓ` (owner decision): `theorem_1_1_value` (`48 · 10¹⁵`), `query_lower_bound_value` and
`query_lower_bound_worstCase_value` (`c = 1/(36 · 10¹⁵)`); `theorem_1_1_adjacency`
(`1296 · 10¹⁵`), `query_lower_bound_adjacency` and `query_lower_bound_worstCase_adjacency`
(`c = 1/(108 · 10¹⁵)`). The setup is that of the explicit word-XOR endpoints: every `n ≥ 16`,
`q ≥ 1`, every finite workspace, label-only walks, `D_sing n ⌊2n/3⌋` fixed first. The average is
the library's `FinDist.avgSuccessProb` of `goodProb A.readout (fun p => IsWalk F 0 p e) (A.state y q)`;
the worst case is over every `IsWeldedTrees n F 0 e`, which the algorithm sees through
`Function.uncurry F` or `adjOf F`. Only explicit constants are stated. The simulations preserve
the success probability exactly on every input, so the word-XOR endpoints apply to `B` at `2q`
or `6q` queries.

## Changes of proof

### Lemma 2.3: a direct proof

**Paper.** A consequence of [Bha96, Theorem IX.5.11].

**Lean.** `Operator.norm_commutator_sum_le`, the same statement for a finite family. With
`Y = ∑_b T_b (Π − Π_b)`, `[Π, ∑_b T_b] = Y† − Y` (since `[T_b, Π_b] = 0` and all are self-adjoint).
The `T_b` have mutually orthogonal ranges (`T_b T_c = 0`, self-adjoint), so
`‖Y v‖² = ∑_b ‖T_b (Π − Π_b) v‖² ≤ ∑_b ‖T_b‖² ‖Π − Π_b‖² ‖v‖²`, and `‖Y† − Y‖ ≤ 2 ‖Y‖`. Used in
Proposition 4.12 (`Good/ExactQuery`).

### (11): not needed

**Paper.** The Gram bounds (11), from [CM26, Lemma 4.9], give `0 ≺ K ⪯ 1` and `K ⪰ e^{-1/2}` on
`H_{s,≤t+3}` in the proof of Lemma 2.8.

**Lean.** Not stated. Its only use is the derivation of (18), which Lean takes from Kim's
formalization (below).

### Proof of Lemma 2.8: (16)–(17) bypassed

**Paper.** [CM26, Proposition 4.8] gives (16) for swap queries,
`‖(cpO^swap_x V_s − V_s O^swap_x) Π_{s,≤j}‖ ≤ 60/√(s − j)`; Lemma 2.4 with `V = V_s`,
`K = V_s†V_s`, `κ = e^{-1/2}` and (11) transfers it to `I_s = V_s K^{-1/2}`, giving (17); an XOR
query is two swap queries around an auxiliary register, giving (18); (15) follows.

**Lean.** None of `V_s`, `K`, `S_y`, `O^swap_x`, `cpO^swap_x`, (16), (17) is formalized: (18) is
Kim's theorem for XOR queries, and (15) follows from (18) by the paper's last display (see (15)
above).

### (18): Kim's formalization

**Paper.** (18) for `j ∈ [0, t + 1]` under `4(t + 4) ≤ s`, with constant `O(s^{-1/2})`, derived
from [CM26] as above.

**Lean.** `PermOracle.norm_cpQuery_iso_sub_le`: for every finite workspace `Aux`, direction and
point, if `4(t + 1) ≤ s` and every workspace slice of `ψ` lies in `H_{s,≤t}`, then
`‖cpO_x I_s ψ − I_s O_x ψ‖ ≤ (4/√s) ‖ψ‖`. Kim's `QuantumOracle.FiniteSoundness.conditioning_bound`
(the local conditioning bound at level `t + 1` with `ε = 2/√s`, valid when `4(t + 1) ≤ s`) and
`QuantumOracle.ConditioningLocalBound.ordinary_error_le` (one forward or inverse query with an
answer register, error `2ε`) give `PermOracle.norm_ordinary_iso_sub_le`, which is applied to every
workspace slice and summed by Pythagoras. Kim's proof (S. Kim, *Improved Soundness for Compressed
Permutation Oracles*, IACR ePrint 2026/2135, vendored in `vendor/kim-cpo/`) uses the representation
theory of the symmetric group (through a vendored part of the Etingof formalization). It replaces
the paper's route to (18) through [CM26]: the bound (11) ([CM26, Lemma 4.9]), the swap-query
estimate (16) ([CM26, Proposition 4.8]) and (17). The properties (13) of `I_s`, which [WT26] takes
from [CM26, Theorem 4.2 and Lemma 4.10], are Kim's as well (row (13)). Its coherently controlled form,
`QuantumOracle.ConditioningSoundness.lifted_query_error_le`, is vendored and audited but not needed.
The range is weaker than the paper's and the constant explicit; (15) and (46) use (18) at levels
`t`, `t + 1` and `t + m + 1`.

### (46): from (18) and Proposition 2.6

**Paper.** `‖(Π_{⪰{(x_j,y)},I_j} I_{s'} − I_{s'} Π_{⪰{(x_j,y)},P_j}) Π_{s',≤t+m}‖ ≤ C/√s`, from (13),
Lemma 2.8 and the compression estimate in the proof of [CM26, Lemma 5.1]; inverse tests through the
inversion symmetry of `I_s`.

**Lean.** `PermOracle.norm_assignProj_iso_sub_le`: for `χ` with every slice in `H_{s,≤r}` and
`4(r + 1) ≤ s`, any workspace and either direction,
`‖[D^{±1}(x) = y] I_s χ − I_s [π^{±1}(x) = y] χ‖ ≤ (4/√s + 2 (2/(s − r))^{1/2}) ‖χ‖`;
`PermOracle.norm_assignProjAt_prodIso_sub_le` is the same for register `j` of `I_P`. The proof
appends an answer register in `|0⟩` with a one-hot encoding (no value is encoded by the zero word),
applies (18), and reads the answer coordinate `e_y`. The standard query gives `[π^{±1}(x) = y] χ`; the
ordinary compressed query gives `pC [D(x) = y] pC I_s χ` (conjugated by the flip `F` for an inverse
test, `PermOracle.diagProj_inverse_lookup`). (18) costs `4/√s`, and
`PermOracle.norm_diagProj_sub_compression_le` bounds `‖[D(x) = y] ζ − pC [D(x) = y] pC ζ‖` by
`2 (2/(s − r))^{1/2} ‖ζ‖` on sizes `≤ r` (Proposition 2.6 for `(pC − 1) [D(x) = y] pC ζ`, and for
`[D(x) = y] (pC − 1) ζ` by duality). Neither Lemma 2.8 nor [CM26] is used; the inversion symmetry
enters through the inverse case of Kim's (18) (`QuantumOracle.PolarInversion.candidate_intertwines`).

### Observation 3.7, `|L| ≤ 2q` and `|C| ≤ q`: levels read off the answers

The paper argues on the five calls of `O°_{wt}`: repeated calls hit the same register entry, so by
Observation 2.7 each query raises the label level by at most `2` and the edge level by at most `1`,
and (13) with (42) turns levels into database sizes. `Compressed.exactRun_supportedOn` states the
same: after `q` queries the exact run is supported on databases with `(D none).size ≤ 2q` and
`edgeSize D ≤ q`. The proof works on `O^{(wt)}` itself: by `Compressed.exactRun_eq` the run is `I_P`
of the purified standard run, the answer `F_σ(l, α)` of a query is a function of `σ` determined by
two label values and one edge value (`Compressed.extMeasurable_nbLabel`,
`Compressed.extMeasurable_wordOracleMap`), so each query raises the joint level by at most `(2, 1)`
(`Compressed.supported_stdRun`), and `PermOracle.supportedOn_prodIso_joint` turns joint levels into
database sizes. The count is the paper's; bandedness of the compressed calls is not used. Levels of single registers would not suffice for `|C| = ∑_b |C_b| ≤ q` (two registers each at level `1` can carry two records together), hence the joint levels of `PermOracle/Registers` (`PermOracle.jointLevelLE`, spanned by the product states `⨂_j |T_{D_j}⟩` with `∑_{j ∈ B} |D_j| ≤ t`), which start at `0` (`PermOracle.supported_productState_uniform`) and bound each register (`PermOracle.supportedAt_of_joint`).

### (58)–(60): the coincidence bounds in Lemma 4.5

The paper sums (59), `O((n + 1)m_i/N)` for a pair in one component, and (60), `O(1/N)` for a pair
across components, over the pairs, by (58). The Lean proof of `lemma_4_5` keeps (58) (private
`l45_union`, over ordered pairs) but uses weaker per-pair factors. A pair in one component costs
`32(n + 1)m/N` (private `l45_pair_same`): Cauchy–Schwarz over at most `m` orthogonal Lemma 4.4
terms, with `m` for `m_i`. A pair across components costs `32m/N` (private `l45_pair_diff`): it
decomposes in the component of `a`, splits the part where `a` is fixed by the value `ϕ(a)`, and
decomposes that part in the component of `b`. Summing `32(n + 1)m/N` over the `m(m − 1)` ordered
pairs gives `32(n + 1)m³/N`, the paper's order. Where an individual collision bound matters (the
leaf deletion of Lemma 4.6), the proof proves per-vertex bounds separately.

### Proof of Lemma 4.6: deleting an unlabelled leaf

The paper treats the deletion of an unlabelled leaf `y` by averaging over the reduced forest
`H⁻ = H − y`. It writes `g(ϕ) = 1[X_y ∉ V_bd] g⁻(ϕ⁻)` and sets
`h(ϕ⁻) = g⁻(ϕ⁻) + ∑_x κ_α(X_a, x) f_a(ϕ⁻ ∪ {y ↦ x})`. It bounds the error by (67) for `g⁻` and by a
per-vertex collision bound `‖Π^coin_{yv} f_a‖² = O(1/N) ‖f_a‖²`. At a placement of `a` all of
whose `α`-neighbours lie in `B` (zero survival), no boundary-avoiding extension of `y` exists. On
such fibres `g⁻` need not be orthogonal to the functions fixed at `a`, so (67) in `H⁻` does not
follow for `g⁻` (statement review of WT5, MINOR 1). The Lean proof (`del_leaf_coef`,
`del_leaf_shape`) replaces `g⁻` by `G = g⁻ − r`. Here `r` is the `ν`-orthogonal projection of `g⁻`
onto the coefficients fixed at `a` in `H⁻` (a re-decomposition by Lemma 4.4 with the root term
removed). `G = g⁻` wherever the survival is positive, and (67) holds for `G`. The collision of `y`
with each remaining vertex is bounded separately: `8/N` in the same component and `16/N` in
another, using a conditional expectation that keeps the Lemma 4.4 decomposition at `a`. The
coefficient error is `2000 η²_t` (`del_leaf_coef`), `10⁴ η²_t` per forest, and the errors of
different forests are orthogonal (`del_leaf_estimate`, `100 η_t`).

### Proof of Lemma 4.10

The paper compares, per component, the coefficient spaces `S` (for `B`) and `S′` (for `B ∪ R`)
through `K`, `Π₀`, `Π₁` and `S′ = Π₀ S ⊕ Π₁ K`. It passes to the forest by
`‖P − P′‖² ≤ ∑_i ‖P_i − P′_i‖²` (an eigenvalue bound on `⊗ P_i P′_i P_i`) and to databases by
Lemma 2.2 with `G = Π^inj` ((72)) and Observation 4.2. The Lean proof orders the steps
differently:

1. **One component** (`exists_near_bdCompSpace_union`, `exists_near_bdCompSpace_of_union`).
   The constraint spaces `bdCompSpace ℓ H B c X` and `bdCompSpace ℓ H (B ∪ R) c X`, glued over the
   boundary patterns with the unnormalized weight, are compared inside the sector of each fixed
   `B`-pattern `F` (`approx_of_sectors`). A `(B ∪ R)`-pattern sector is cut down to its
   intersection with it. If `F ∩ U_c ≠ ∅`, an indicator cut with Lemma 4.3 replaces `K`
   (`exists_near_union_of_nonempty`, squared error `ε_c`). If `F ∩ U_c = ∅`, the paper's `K`,
   `Π₀`, `Π₁`, (70), (71) and both inclusions of `S′ = Π₀ S ⊕ Π₁ K` apply
   (`exists_near_union_of_empty`). The squared distance is at most `64 ε_c` in both directions.
2. **One forest** (`exists_near_iSup_coefSub_union`, `exists_near_iSup_coefSub_of_union`). The quadrature bound
   `exists_forall_mem_near`, `‖(1 − P₁ ⋯ P_k) x‖² ≤ ∑ ‖(1 − P_i) x‖²` for projections preserving
   each other's ranges, is applied to the one-component constraint spaces, whose intersection is
   `⨆_F coefSub`. The squared distance is at most `512 m |R|/N`.
3. **One forest on databases** (`exists_near_shape`). A good vector on the databases of `H` is
   symmetrized over `Aut(H)`. Lemma 4.5 lifts each pattern term separately, and the lifts (with
   disjoint supports) are summed, compared by step 2 and mapped back with `norm_dbMap_sq_le`, at
   the cost of the factor `2` of the lift. Lemma 2.2 is not used.
4. **All forests** (`exists_near_goodSpaceW`, `norm_starProjection_sub_le_of_near`). The forests
   are orthogonal and `m ≤ 2t`. The two directional distances bound `‖Π − Π′‖`, giving
   `√2048 √(t|R|/N) < 46 √(t|R|/N)`.

The two coefficient spaces live on different pattern decompositions, so they must be compared in
a common space (statement review of WT6, MINOR 2). Lifting per pattern uses Lemma 4.5 as stated,
and the directional-distance bound replaces both the eigenvalue argument and Lemma 2.2.

### Proof of Proposition 4.12

The paper truncates the local terms at `t′ = t + 6` records, calls a class small if
`t′ |E_b| ≤ cN`, and takes `[Π_b, T_b] = 0` from Lemmas 4.10 and 4.11. The Lean proof truncates at
`r = t + 4` (`truncTdiff n W b r = Π_{≤r} T_b Π_{≤r}`). This suffices: from at most `t` records,
`pC^inv_lab`, the local terms and `pC^inv_lab` reach at most `t + 1`, `t + 4` and `t + 5` records,
so the truncation does not change `pC^inv_lab (∑_b T_b) pC^inv_lab` on the input. A class is small
if `64 r |E_b| ≤ N`. Such a class misses the weld (`disjoint_classPts_weldPts_of_small`, since every
class with a slot at a point of `V_weld`, a tree class or a weld class, has `|E_b| ≥ N/4`,
`Good.card_edgeSet_of_weldPts`), and its comparison projector is `Π^good_r(B_b)`. A large class is
compared with `0`. `[Π^good_r(B_b), T^{≤r}_b] = 0` follows from Lemma 4.11 alone, through the
self-adjointness of `T_b` and the record compatibilities
(`commute_diagProj_size_conj_goodProjW`); Lemma 4.10 enters only the distance
`‖Π^good_r − Π^good_r(B_b)‖`. The operator chain (private `p412_assemble`) carries
`‖T‖ ≤ 4` (Lemma 2.1, `norm_sum_truncTdiff_le`) through the two applications of Lemma 4.7, at `t`
and at `r`. Each class costs `‖T_b‖² ‖Π − Π_b‖² ≤ 9 · 10⁶ r/N`, and Lemma 2.3 over the
`6(ℓ + 1)` classes gives `‖[Π^good_r, T]‖ ≤ 40000 η_t` (`norm_commutator_sum_truncTdiff_le`).
`ExactSmall` keeps margin up to `t + 7` records, so the paper's truncation at `t + 6` would also
fit.

### Lemma 4.13: the sequential coupling as a generic kernel

[WT26] builds `g` from the single-cycle weld `h` by a process: one color at a time, reveal a
uniform unrevealed point `u` and `y = h_η(u)`; set `z = y` with probability `1 − 1/r_η`, and
otherwise draw `z` from `t^η_B(u, ·) = 1 − (r_η − 1) p^η_B(u, ·)`; exchange `φ_η(y)` and `φ_η(z)`.
It argues that each value of `g_η = φ_η ∘ h_η` is uniform over the unused values, proves (74) by
a union bound over the step at which `x` is revealed, and gets the inverse bound by symmetry. The
Lean proof splits this differently.

- **One bijection.** `SeqCoupling.exists_seqKernel` is a generic lemma: for any nonnegative weight
  `w` on bijections `α ≃ β` satisfying the hereditary form of (73)
  (`SeqCoupling.CondMarginalBound`, without division), there is a Markov kernel `K` whose mixture
  `∑_h w(h) K(h, g)` is `(∑ w)/|α ≃ β|` at every `g`, with `K(h, {g : g x ≠ h x}) ≤ b(|α|)` for
  every `h` of positive weight and every `x`. It is proved by induction on the number of
  unrevealed points, with the paper's step (`r = 1` moves nothing), through the exact recursion
  `b(1) = 0`, `b(r) = 2/r² + ((r − 1)/r) b(r − 1)`. Its solution
  `b(m) = (2/m) ∑_{s=2}^m 1/s` (`SeqCoupling.seqBound`) is the paper's sum in (74).
- **The inverse bound** needs no symmetry: for fixed `h`, `g⁻¹(y) ≠ h⁻¹(y)` iff
  `g(h⁻¹ y) ≠ h(h⁻¹ y)`, so the forward bound at `h⁻¹(y)` gives it.
- **Three colors.** The kernel is applied to the conditional law of each weld class in a fixed
  order: color `2` under its law with colors `0`, `1` summed out, color `1` given color `2`, color
  `0` given both. The three kernels are multiplied, and the label permutation and the tree classes
  are copied. (73) passes to the summed laws because it is preserved by sums; this is the
  paper's "by averaging". The coupling is `π(σ, σ') = D_sing(σ') K(σ', σ)`, whose first marginal
  is `D_prod`. Its disagreement bound (`exists_coupling_Dprod_Dsing`) holds pointwise for every
  `σ'`, the direction the hybrid argument needs (the intermediate states are those of the run on
  `σ'`).

### (73): moves in the weld graph

[WT26] conditions on complete assignments of the other two colors, contracts the fixed edges
into `r_η` paths, and argues by cases. For an end of a path joining opposite sides, deleting the
path and reinserting it in one of `r_η − 1` places gives probability exactly `1/(r_η − 1)` (or `0`
for the path's other end). The remaining ends have equal probabilities by symmetry, and the sum
constraint bounds them. The Lean proof (private, in `Lower/SingleCycle`) follows the same case
analysis, but stays in the actual weld graph without contracting. The fixed graph is the other
two weld classes plus the revealed edges. Closure: choosing the partner closes a cycle, which is
impossible when `r ≥ 2`. Four moves, each a bijection of the single-cycle completions extending
the record, preserve connectivity by a reachability transfer along an explicit vertex map:
rotations of the path of `u` and of the path of `v` replace the reinsertion; a reversal of a path
joining two value leaves and an exchange of two such paths replace the symmetry. Parallel weld
edges are handled by "a double edge is a whole component". The statement proved is the
hereditary form, for every record of the class, given the other two classes.

## Constants

### The endpoints and Sections 4.4–4.5

**Lemma 4.13: `2` and `32`.** For each weld color, `b(m_η) ≤ 2n/m_η` (`SeqCoupling.seqBound_le`:
`m_η ≤ 2^n`, and `∑_{s=2}^{2^n} 1/s ≤ n` by dyadic blocks), and `N/2 ≤ m_η` (`card_edgeSet_weld`),
so `ε = 4n/N` (`exists_coupling_Dprod_Dsing`). A value `F_σ(l, α)` can differ from `F_σ'(l, α)`
only at a leaf and one of its weld colors, forward from `T₁` and inverse from `T₂`; addresses
above `M` answer the zero word under both inputs. The hybrid: `‖(O_x − O_x')φ‖² ≤ 4 ∑_{i : x i ≠ x' i} ‖Π_i φ‖²`,
and Cauchy–Schwarz over the `q` steps gives `4 q² ε` (`sum_mass_qNormSq_wordState_sub_le`;
the hypothesis `0 ≤ ε` is needed for an empty query type). Acceptance:
`‖Πψ'‖² ≤ 2 ‖Πψ‖² + 2 ‖ψ − ψ'‖²` gives `2 p + 8 q² ε` (`avgWordSuccessProb_le_of_coupling`), so
`2 p_{D_prod} + 32 n q²/N` (`lemma_4_13`). The bound is trivial for `n ≤ 4`.

**(75): `10⁵`.** Proposition 4.12 (`Good.proposition_4_12_of_eq49`):
`‖(1 − Π_{t+6}) cpWT^ Π_t‖ ≤ 10⁵ η_t` for `t ≤ 6q` under (49), with
`η_t = Good.etaStep n ℓ t = √(ε_ℓ + n (t + 1)/N)`. The run starts good, so `leak_0 = 0`
(`exactRun_zero_mem_goodSpaceW`). Algorithm unitaries preserve goodness, the exact oracle is a
contraction and the run is a unit vector, so `leak_{k+1} ≤ leak_k + 10⁵ η_{6k}`
(`norm_leak_exactRun_succ_le`). For `k < q`, `η_{6k} ≤ √ε_ℓ + √(6 n q/N)`, so the sum is at most
`q √ε_ℓ + √(6 n q³/N)` (`sum_etaStep_le`, `eq_75`).

**The crossing probability: `2 · 10¹⁰`.** By (53), `Π_Cross ψ = Π_Cross (1 − Π_{6q}) ψ`, and
`‖Π_Cross‖ ≤ 1`, so `p_cross ≤ 10¹⁰ (a + b)² ≤ 2 · 10¹⁰ (a² + b²)` with `a = q √ε_ℓ`,
`b = √(6 n q³/N)` (`crossProb_le_of_eq49`).

**(49): `C₀ = 10⁵`.** `Good.Eq49 n ℓ q` is `10⁵ (q + 1) ≤ N_ℓ` and
`2 · 10⁵ ((q + 1) N_ℓ + (n + 1)(q + 1)³) ≤ N`, the paper's (49) multiplied by `2N`
(`N ε_ℓ = N_ℓ`). Its first conjunct gives the hypothesis `80 (q + 1) ≤ N_ℓ` of Theorem 3.12.

**Theorem 4.1, color-annotated outputs: `C = 10¹²`.** Under (49), Algorithm 3.9 with
`7q + 3` queries, Lemma 4.13 and Theorem 3.12 (`Compressed.theorem_3_12`,
`p_wt ≤ 2 p_cross + 1200 (2q + 1)/N_ℓ`) give `2 (2 p_cross + 1200 (2q + 1)/N_ℓ) + 32 n (7q + 3)²/N`
(`coloredSuccess_le_of_eq49`). For `q ≥ 1` this is at most
`7200 q/N_ℓ + 8 · 10¹⁰ q² ε_ℓ + (4.8 · 10¹¹ + 3200) n q³/N ≤ 10¹² (q/N_ℓ + q² ε_ℓ + n q³/N)`.
Without (49), either `N_ℓ < 10⁵ (q + 1) ≤ 2 · 10⁵ q`, so `10¹² q/N_ℓ > 1`, or
`N < 2 · 10⁵ ((q + 1) N_ℓ + (n + 1)(q + 1)³) ≤ 3.2 · 10⁶ (q² N_ℓ + n q³)`; either way the bound
is at least `1` (`one_le_bound_of_not_eq49`), and a probability is at most `1`.

**Label-only outputs: `2 · 10¹⁵`.** Short walks: the colored bound at `7q + 3 ≤ 10q` queries is at
most `10¹² (10 q/N_ℓ + 100 q² ε_ℓ + 1000 n q³/N) ≤ 10¹⁵ (…)`. Long outputs: `labelSuccess_long_le`
gives `800 (2q + 1)/N + 32 n (7q + 3)²/N ≤ 2400 q/N_ℓ + 3200 n q³/N` (as `N ≥ N_ℓ`). The sum is at
most `2 · 10¹⁵ (…)`. If `4 (4q + 5) > M`, the first conjunct of (49) fails (`N_ℓ ≤ M`), and the
colored bound with `10¹²` is already at least `1`.

**Theorem 1.1: `6 · 10¹⁵`.** With `ℓ = ⌊2n/3⌋`: `n − ℓ ≥ n/3` and `ℓ ≥ (2n − 2)/3`. With
`x = q/2^{n/3}`, `q/N_ℓ ≤ x`, `q² ε_ℓ ≤ 2^{2/3} x² ≤ 2x²`, `x² ≤ x + x³` and `x³ = q³/N ≤ n q³/N`,
so the bound of Theorem 4.1 is at most `3 (x + n q³/N)` (`bound_4_1_le_bound_1_1`). Then
`3 · 2 · 10¹⁵ = 6 · 10¹⁵`.

**The query bounds: `c = 1/(18 · 10¹⁵)`.** If `2/3 ≤ C (x + y)` with `y = n q³/N`, then
`x ≥ 1/(3C)` or `y ≥ 1/(3C)`. The first gives `q ≥ 2^{n/3}/(3C)`, the second
`q ≥ (3C)^{−1/3} (N/(n + 1))^{1/3}`; both are at least `(N/(n + 1))^{1/3}/(3C)` when `3C ≥ 1`
(`queries_ge_of_two_thirds_le`). With `C = 6 · 10¹⁵`, `c = 1/(18 · 10¹⁵)`. The worst case has the
same constant, through the average.

**Other oracle models.** A simulation with `k` word-XOR queries per model query turns `q` queries
into `kq ≥ 1`. Theorem 1.1 at `kq` queries gives
`C (kq/2^{n/3} + n (kq)³/N) ≤ k³ C (q/2^{n/3} + n q³/N)`, and the word-model query bound applied to
`B` gives `c₀ X ≤ kq`, so `q ≥ (c₀/k) X`:

| Model | Word-XOR queries per query | Theorem 1.1 | Query bounds (average, worst case) |
|---|---|---|---|
| word-XOR (`Lower/Main`) | `1` | `6 · 10¹⁵` | `c = 1/(18 · 10¹⁵)` |
| value (`value_simulation`) | `2` | `8 · 6 · 10¹⁵ = 48 · 10¹⁵` | `c = 1/(36 · 10¹⁵)` |
| adjacency list (`adjacency_simulation`) | `6` | `216 · 6 · 10¹⁵ = 1296 · 10¹⁵` | `c = 1/(108 · 10¹⁵)` |

**Size of the constants.** The constants are far from optimal; they inherit `C₀ = 10⁵` in (49) and
`10⁵` in Proposition 4.12. The word-XOR query bound exceeds `1` only from height `n = 170`
(value oracle `173`, adjacency list `178`). The statement reviews computed that at `n = 192`,
`ℓ = 128`, `q = 1` the three word-XOR success bounds are below `1/1000` (both WT9 success bounds
below `1/10`), and success `2/3` at `n = 192` needs at least `178` word-XOR queries.

### Section 2

- **(15).** `O(1/√s)` under `4(t + 4) ≤ s` becomes `8/√s` under `4(t + 2) ≤ s`
  (`PermOracle.norm_exactCpQuery_sub_le`): `8 = 4 + 4`, (18) at levels `t` and `t + 1`. With several
  registers and coherent control, `8/√s₀` under `4(t + 2) ≤ s₀`, where `s₀` bounds the size of
  every queried register from below (`PermOracle.norm_exactQueryC_sub_le`).
- **(18).** `O(s^{-1/2})` (for `j ≤ t + 1` under `4(t + 4) ≤ s`) becomes `4/√s` on `H_{s,≤t}` under
  `4(t + 1) ≤ s` (`PermOracle.norm_cpQuery_iso_sub_le`): Kim's `ε = 2/√s`
  (`QuantumOracle.FiniteSoundness.conditioning_bound`, hypothesis `4q ≤ s` at level `q = t + 1`)
  times the factor `2` of `QuantumOracle.ConditioningLocalBound.ordinary_error_le`.
- **(11), (16), (17).** `exp(r/(s − 2r + 1))`, `60/√(s − j)`, `O(s^{-1/2})`, and `κ = e^{-1/2}` in
  the proof of Lemma 2.8: not formalized.
- **(46).** `C/√s` becomes `4/√s + 2 (2/(s − r))^{1/2}` on `H_{s,≤r}` under `4(r + 1) ≤ s`
  (`PermOracle.norm_assignProj_iso_sub_le`, `PermOracle.norm_assignProjAt_prodIso_sub_le`): `4/√s`
  from (18), `2 (2/(s − r))^{1/2}` from the compression (`PermOracle.norm_diagProj_sub_compression_le`).
  For `2r ≤ s` this is at most `8/√s`.
- **Lemma 3.11.** `C` becomes `10` (`PermOracle.lemma_3_11`). The proof gives `8`: the pieces are at
  level `r ≤ t + m + 1`, and `4(t + m + 4) ≤ s₀ ≤ s_j` gives `2r ≤ s_j`, so the per-value error is at
  most `8/√s₀` and the squared error at most `64 Y/s₀` (`PermOracle.norm_sq_sub_testProjD_le`). The
  range `4(t + m + 4) ≤ s₀ ≤ min_j s_j` is the paper's.
- **Explicit in the paper, unchanged.** Lemma 2.2's `c`, Lemma 2.3's `2`, Lemma 2.4's `κ^{-1/2}` and
  `(2κ^{3/2})^{-1}`, and Proposition 2.6's `2/(s − |I| + 1)` and `(2/(s − r + 1))^{1/2}` (with `s − r`
truncated at `0` in Lean, which is the paper's for `r ≤ s`).

### Section 3

| [WT26] | Lean | Name |
| --- | --- | --- |
| Observation 3.3: `\|E_b\| ≥ N_ℓ/4` for `n ≥ 16` | the same, `2^{n−ℓ} ≤ 4\|E_b\|`, for `16 ≤ n`, `2 ≤ ℓ ≤ n − 4` | `card_edgeSet_ge` |
| `\|E_{wld,α}\| = Ω(N)` (§4, from Lemma 3.2 and (22)) | `2^n ≤ 2\|E_{wld,α}\|` for `n ≥ 1` | `card_edgeSet_weld` |
| Lemma 3.2: `⌊2^c/3⌋`, `⌈2^c/3⌉` | `(2^c ± 2)/3` (`α = 0`), `(2^c ∓ 1)/3` (`α ≠ 0`), by the parity of `c` | `SVert.card_parentColor_depth` |
| `t′ = t + 6`, the record growth of one oracle call | `+6` for `cpWT`, `+5` for `cpWT^` | `Compressed.supportedOn_cpWT`, `Compressed.supportedOn_exactWT` |
| Lemma 3.8: `T_b^{diff}` changes records by at most `3` | `3` | `Compressed.supportedOn_Tdiff` |
| Lemma 3.8: `‖T_b^{diff} Π_{≤t′,I}‖ ≤ C\|E_b\|^{−1/2}`, under `4(t + 16) ≤ \|E_b\|` | `16/√\|E_b\|` on states with at most `r` records, under `4(r + 4) ≤ \|E_b\|` | `Compressed.norm_Tdiff_le` |
| Lemma 3.8: `‖Err_t‖ ≤ C/N`, under `4(t + 16) ≤ M` and `4(t + 16) ≤ \|E_b\|` | `30/N`, under `4(t + 6) ≤ M` and `ℓ + 2 ≤ n` | `Compressed.lemma_3_8` |
| Algorithm 3.9: `O(q)` queries | `7q + 3` in total, `6q + 3` after `A` (`q ≥ 1`) | `exists_verifier`, `length_verifierQueries_le` |
| relaxed long test, color recovery (not in [WT26]) | `7q + 3` in total, `6q + 3` after `A` | `exists_longVerifier`, `exists_colorRecovery` |
| Theorem 3.12: `O(p_cross + q/N_ℓ)`, for `N_ℓ ≥ 80(q + 1)` | `2 p_cross + 1200 (2q + 1)/N_ℓ`, the same `80` | `Compressed.theorem_3_12` |
| proof of Theorem 3.12, short outputs: `O(√(q/N_ℓ))` | `10 √(4(2q + 1)/N_ℓ)` (Lemma 3.11's constant `10`) | `Compressed.short_le` |
| proof of Theorem 3.12, long outputs: `O(q/N)`, for `M ≥ 4(4q + 5)` | `400 (2q + 1)/N`, the same hypothesis | `Compressed.longAccept_le` |

- **(43):** the three label calls are made ordinary at `8/√M` each (Lemma 2.8, (15)), `24/√M` in
  all. [WT26] removes the inner pair of inverse-label compressions at `2 √(2/(M − t − 1))`; the Lean
  proof applies Proposition 2.6 at record count `t + 4` (`Compressed.norm_pC_M0_pC_sub_le` at
  `r = t + 1`), which gives `2 √(2/(M − t − 3)) ≤ 6/√M`, since `2M ≤ 9(M − t − 3)` when
  `4(t + 6) ≤ M`. With `√M = N` the total is `24/N + 6/N = 30/N`. The rest is an identity
  (`Compressed.bridge_identity`).
- **`T_b^{diff}`:** two edge calls made ordinary at `8/√|E_b|` each, at record counts at most `r + 2`.
- **Theorem 3.12:** with `s₀ = N_ℓ/4 = 2^{n−ℓ−2}`, the size condition of Lemma 3.11 is
  `4(q + (2q + 1) + 4) = 4(3q + 5) ≤ s₀`, which follows from `N_ℓ ≥ 80(q + 1)`, and `s₀ ≤ |E_b|` is
  Observation 3.3. Then `(√p_cross + 10 √(4(2q + 1)/N_ℓ))² ≤ 2 p_cross + 800 (2q + 1)/N_ℓ`, and the
  long outputs add `400 (2q + 1)/N ≤ 400 (2q + 1)/N_ℓ`.
- **Long outputs:** `2q + 1` inverse-label tests with `|V_n ∖ {0}| = 2^{n+2} − 3` values each, label
  level `2q`; Lemma 3.11 gives `100 (2q + 1)(2^{n+2} − 3)/M ≤ 400 (2q + 1)/N`.

### Sections 4.1–4.3

| [WT26] | Paper | Lean | Lean name |
| --- | --- | --- | --- |
| (49) | `C₀` | `100000`: `100000(q + 1) ≤ N_ℓ`, `200000((q + 1)N_ℓ + (n + 1)(q + 1)³) ≤ N` | `Good.Eq49` |
| (49) at a record count `t` | "sufficiently large `C₀`" | `8(t + 1) ≤ N_ℓ`, `16(t + 1)\|V_bd\| ≤ N`, `512(n + 1)(t + 1)³ ≤ N`; from (49) via `t + 1 ≤ 7(q + 1)`: `56(q + 1)`, `504(q + 1)N_ℓ`, `175616(n + 1)(q + 1)³` | `Good.StepSmall`, `Good.stepSmall_of_eq49`, `Good.stepSmall_succ_of_eq49` |
| (49) for Proposition 4.12 | — | `StepSmall n ℓ (t + 7)`, `16(t + 11) ≤ N_ℓ`, `32(t + 7)\|V_bd\| ≤ N`; from (49): `176(q + 1) ≤ N_ℓ`, `1008(q + 1)N_ℓ ≤ N` | `Good.ExactSmall`, `Good.exactSmall_of_eq49` |
| (56) | `4m\|B\|/N ≤ 1/2` | `8m\|B\| ≤ N` (the same) | hypothesis of Lemmas 4.3 and 4.5 |
| Lemma 4.3, point | `O(1/N)` | `8/N` (`4/N` before conditioning, survival `≥ 1/2` by (56)) | `Good.lemma_4_3_point` |
| Lemma 4.3, one vertex fixed or other component | `O(1/N)` | `8/N` | `Good.lemma_4_3_coin_one` |
| Lemma 4.3, coincidence | `O(n/N)` | `32(n + 1)/N` (proof: `2 · (4/N) · 2 · (2ℓ + 2) = 32(ℓ + 1)/N`) | `Good.lemma_4_3_coin` |
| (59), (60) | `O((n + 1)m_i/N)`, `O(1/N)` | `32(n + 1)m/N`, `32m/N` | private `l45_pair_same`, `l45_pair_diff` |
| Lemma 4.5 | `O((n + 1)m³/N)` | `32(n + 1)m³/N` | `Good.lemma_4_5` |
| Lemma 4.5, "`≤ ½‖f‖²` for sufficiently large `n`" | via (49) | hypothesis `64(n + 1)m³ ≤ N`; lift `‖ξ‖² ≤ 2‖η‖²` as in the paper | `Good.lemma_4_5_lift` |
| Lemma 2.4 in Lemma 4.6 | `3√2` | `3√2` | `Good.norm_comp_polar_sub_comp_polar_le` |
| (64) | `2(δ₊ + δ₋)` | with (63) `≤ ε`: `12√2 ε` | `Good.norm_edgeComp_goodProjW_le_of_estimates` |
| (63) | `O(η_t)` | `500 η_t` each (deletion: `45 η_t` with `y` kept, `100 η_t` for a leaf) | `Good.edge_insert_estimate`, `Good.edge_delete_estimate`, `Good.del_keep_estimate`, `Good.del_leaf_estimate` |
| (67) | `O(η²_t)` | `8S/N + c₀` for a weight with `∑_x Q ≤ S`, `Q ≤ c₀` on `V_weld` | `Good.rootFixed_split` |
| Lemma 4.6 | `O(η_t)` | `10⁴ η_t` (proof: `12√2 · 500 η_t ≤ 9000 η_t`) | `Good.lemma_4_6` |
| Lemma 4.7 | `O(√(t/M))` | `8 √(t/M)` (proof: squared error `64t/M`) | `Good.lemma_4_7` |
| Theorem 4.9 | `O(η_t)` | `40000 η_t`; errors along (40) `8√(t/M)`, `10⁴η_{t+1}`, `0`, `0`, `0`, `10⁴η_{t+4}`, `8√((t+5)/M)`, total `(10⁴(√2 + √5) + 8(1 + √5)) η_t ≈ 36529 η_t` | `Good.theorem_4_9` |
| Lemma 4.10, `ε = C m_i\|R\|/N` | `C` | `8` (`8\|R\|/N` per vertex) | `Good.sum_hit_off_treeComp_le`, `Good.norm_sub_noHitProj_sq_le` |
| (71) | `2ε/(1 − ε)` | `4ε` | `Good.norm_sub_oneHitProj_sq_le` |
| `‖P_i − P′_i‖ = O(√ε)` | — | squared distance `64 ε_c` in each direction | `Good.exists_near_bdCompSpace_union`, `Good.exists_near_bdCompSpace_of_union` |
| `‖P − P′‖² = O(t\|R\|/N)` | — | `512 m\|R\|/N` | `Good.exists_near_iSup_coefSub_union` |
| (72) | `√2` | factor `2` in squared norm, so `2048 t\|R\|/N` over all forests | `Good.exists_near_shape`, `Good.exists_near_goodSpaceW` |
| Lemma 4.10 | `O(√(t\|R\|/N))` | `128 √(t\|R\|/N)` (proof: `√2048 ≈ 45.3`) | `Good.lemma_4_10` |
| Proposition 4.12, `‖T‖ = O(1)` | — | `4` | `Good.norm_sum_truncTdiff_le` |
| Proposition 4.12, small classes `t′\|E_b\| ≤ cN` | `c` | `64 r \|E_b\| ≤ N`, `r = t + 4` | `Good.norm_commutator_sum_truncTdiff_le`, `Good.disjoint_classPts_weldPts_of_small` |
| Proposition 4.12, `O(n)` classes | — | `6(ℓ + 1)` | `Good.card_edgeClass` |
| Proposition 4.12, commutator `O(√(n t′/N))` | — | `9 · 10⁶ r/N` per class (squared), total `40000 η_t` | `Good.norm_commutator_sum_truncTdiff_le` |
| Proposition 4.12, the Lemma 4.7 terms `O(√((t + 1)/M))` | — | `8‖T‖(√(t/M) + √((t + 4)/M)) ≤ 64 √((t + 4)/M) ≤ η_t` | `Good.sqrt_labelMax_le_etaStep` |
| Proposition 4.12 | `O(√ε_ℓ + √(n(t + 1)/N))` | `10⁵ η_t` (proof: `(40000 + 40000 + 1 + 1) η_t`, with Lemma 3.8's `30/N ≤ η_t`); `η_t ≤ √ε_ℓ + √(n(t + 1)/N)` gives the paper's form | `Good.proposition_4_12` |

## Scope

- **Heights.** The existential endpoints `theorem_4_1`, `theorem_4_1_labels`, `theorem_1_1`,
  `query_lower_bound` and `query_lower_bound_worstCase` are for even `n ≥ 16`, as in the paper.
  Their explicit versions and the six WT9 endpoints are for every `n ≥ 16`. Lemma 4.13, the
  coupling, the label-only split and the worst-case reduction need only `n ≥ 2`.
- **`ℓ`.** Theorem 4.1 and its label-only form hold for `2 ≤ ℓ ≤ n − 4` (natural subtraction,
  exact here). Theorem 1.1, the query bounds and the WT9 endpoints fix `ℓ = ⌊2n/3⌋`
  (`2 * n / 3`), admissible for `n ≥ 16`. Lemma 4.13 and the coupling hold for every `ℓ`.
- **`q ≥ 1`** in every endpoint, as in the paper; `coloredSuccess_le_verAccept` needs it for the
  verifier. Lemma 4.13, the hybrid bounds and the label-only split hold for every `q`.
- **Outputs.** Color-annotated outputs are `List (Color × Label n)` with success
  `IsColoredWalk`; label-only outputs are `List (Label n)` with success `IsWalk`. Outputs have any
  length, and walks may repeat labels. Inside the proofs: loop erasure costs no queries
  (`loopErase`, `loopEraseL`); Algorithm 3.9, the color recovery of short walks and the relaxed
  long-output test each add at most `6q + 3` queries (`7q + 3` in all). Their cost in the
  constants: the colored bound at `7q + 3 ≤ 10q` queries (factor `10³` for label-only outputs),
  and Lemma 4.13 at `7q + 3` queries (`32 n (7q + 3)²/N ≤ 3200 n q³/N`).
- **Oracle models.** The endpoints of `Lower/Main` use the paper's word-XOR neighbor oracle,
  one query per answer word. The value oracle and the adjacency list are reached by exact
  simulations with overheads `2` and `6`.
- **The worst case** is over every `F`, `e` with `IsWeldedTrees n F 0 e`, seen through
  `oracleOf F` (word-XOR), `Function.uncurry F` (value) or `adjOf F` (adjacency list).
- **What is quantified.** Every finite workspace `W` (`Fintype`, `DecidableEq`), every algorithm
  (`QAlg`: initial state, unitaries and readout independent of the input) and every `q ≥ 1`. The
  hard distribution `D_sing n ℓ` depends only on `n` and `ℓ` and is fixed before the workspace and
  the algorithm. In the existential forms the constant is quantified first.

## Not formalized

**Section 2.**

- **(11)** ([CM26, Lemma 4.9]): its only use is the derivation of (18), taken from Kim.
- **The swap-query route in the proof of Lemma 2.8**: `V_s`, `K`, `S_y`, `O^swap_x`, `P^swap_x`,
  `cpO^swap_x`, (16) ([CM26, Proposition 4.8]), (17), and the simulation of an XOR query by two swap
  queries. Kim proves (18) directly for XOR queries.
- **Lemma 2.4 for general `Π`, `Π'`**: only `Π = Π' = 1` is used.
- **`Γ_{s,r}`, `G_{s,r}`, `H_{s,r}`, `Π_{s,r}`, the formula (12) and the nesting identity as
  statements**: `I_s` is Kim's polar normalization, used only through (13) and (18), and the levels
  only through `H_{s,≤t}`. These objects exist inside Kim's files.
- **The fiber decomposition `H(I_s) = ⊕_I H_{x,I}` as a theorem**: it is built into Kim's
  `QuantumOracle.Compression.pC`, a block operator over `QuantumOracle.CompressionIndex.Index`.
- **The mixed state `ρ_A^{(O_φ)}`, the purification `|ψ_q^{(O)}⟩_{AP}`, the compressed oracle
  experiment `|ψ_q^{(cpO)}⟩_{AI}` and `ρ_A^{(cpO)}` for one permutation**: the lower bound needs the
  purification and the compressed run only for the welded trees oracle, where they are formalized
  in Section 3 (`Compressed.stdRun`, `Compressed.exactRun`); success is measured jointly on input
  and output (`Compressed.avgWordSuccessProb_Dprod`), not on a mixed state (see (28)).
- **The standing assumption `s ≥ 3`**: not needed; every estimate carries its own size hypothesis.

**Section 3.**

- **Observation 3.1 for an arbitrary `G_n`** (Kőnig's theorem): only the template's coloring is
  constructed, and the lower bound is for that coloring.
- **`Nb_C(Nb_C(v, α), α) = v` when defined** (after (29)): `cpWT` is an involution by the block
  structure of its components (`Compressed.cpWT_cpWT`), which does not use it.
- **The final states `|ψ^{(cpWT)}_{A,q}⟩` and `ρ^{(cpWT)}_{A,q}` of Definition 3.4** (a run with the
  ordinary oracle): the lower bound uses only the exact run `Compressed.exactRun`; `cpWT` enters
  through Lemma 3.8 and the operator estimates of Section 4.
- **`|V_class(b)| = 2|E_b|`** (before Lemma 3.8): not in these modules; Section 4 uses the inequality
  `|V_class(b)| ≤ 2|E_b|` (`Good.card_classPts_le_two_mul`, for `ℓ + 2 ≤ n`).
- **The mixed state (28) as a density matrix:** the success of an input-dependent relation is not a
  function of it; success is the joint probability over input and output (`avgWordSuccessProb`; see
  (28) under changes of statement).
- **`ε_ℓ = 2^{−ℓ}`**: not used in Section 3.

**Sections 4.1–4.3.**

- **§4.1, "any database `I` with `|I| ≤ t` and no cycle or parallel edge is represented by an
  abstract forest with `|U| ≤ 2t`".** Only the forward direction is formalized: a valid
  assignment gives exactly one database, with `records H` records (`existsUnique_isDbOf`,
  `totalSize_of_isDbOf`), and `m ≤ 2 · records` (`AbsForest.card_le_two_mul_records`). The
  converse is not needed. Goodness is propagated forward from the empty database, and every state
  the proof handles is a combination of canonical good vectors plus bounded errors.
- **The first identity of (57)**, `E[f_v | X_{par(v)}, X_v] = 0`. It follows from the second
  identity, which `IsWeldDecomp` states, and no proof uses it.
- **The remark after (55)** that `S_{i,F}` does not depend on the choice of `c ∈ F`. `compCoef`
  fixes `c` as the least element of `F ∩ U_i`.
- **(50), equality of the row sums of `κ` at boundary points with a permuted edge.** It is proved
  only off `V_bd` (see above), the only case used.

**Sections 1, 4.4–4.5 and Appendix A.**

- **Appendix A, Proposition A.1.** It describes the database of the exit-finding quantum walk
  [CCD+03]: at every time `t`, the purified compressed state of `e^{−iH_σ t}|0⟩` is supported on
  databases with an empty edge database and at most one label record, and is within
  `√(2|V_n|/M) = O(N^{−1/2})` of the current-record state `Φ(t)`. It explains why the walk keeps
  its position but no path. No proof of Sections 3–4 uses it, and the lower bound does not need
  it; the plan puts it out of scope.
- **The upper bounds of §1**: the exit-finding quantum walk and the `O(n 2^{n/3})`-query
  pathfinding algorithm through collision finding [BHT98]. They are not part of this
  correspondence: after the lower bound, they were formalized under the plan
  `UPPER_BOUND_PLAN.md`, exit finding from Belovs's discrete-time walk and the transducer theorem of
  Belovs, Jeffery and Yolcu, pathfinding from the sketch of §1, and are mapped in
  [`UPPER_BOUND_CORRESPONDENCE.md`](UPPER_BOUND_CORRESPONDENCE.md).
- **A minimum-query-complexity wrapper** (the query count as an infimum, per oracle model).
  Omitted by the owner's decision in WT9. It would need nonemptiness (an algorithm reading the
  whole table) and an exclusion of zero-query worst-case success `2/3` (two valid instances with
  different exits); it adds a complexity definition per model and nothing new mathematically.
  The endpoints are the algorithm-level statements with `q ≥ 1`.
- **Success thresholds other than `2/3`** in the query bounds; the paper says "constant success".
- **Theorem 4.1 at general `ℓ`, and existential forms, in the value and adjacency-list models**
  (owner decision in WT9; they would follow from the simulations in the same way).
- **The average-case bound for the original distribution of [CCD+03]**, sketched in §1.1 and
  omitted by the paper itself.

## Checks

- [`Test/WeldedTreesAxioms.lean`](../../QuantumQueryProblems/Test/WeldedTreesAxioms.lean):
  every declaration of the thirty-nine lower-bound modules, private helpers included, depends
  only on `propext`, `Classical.choice` and `Quot.sound`, with pins on the results above;
  [`Test/KimOracleAxioms.lean`](../../QuantumQueryProblems/Test/KimOracleAxioms.lean) does the
  same for the vendored Kim formalization.
- [`Test/WeldedTreesEndpoints.lean`](../../QuantumQueryProblems/Test/WeldedTreesEndpoints.lean):
  the model unfolded (the average and the success probability, the state recursion, one word-XOR
  query on the basis, the oracle at label addresses and above `M`, the walk predicates, `D_sing`
  uniform on single-cycle inputs, valid support); Theorem 4.1 (both output forms), Theorem 1.1 and
  the two query bounds restated in full, with explicit constants for every `n ≥ 16` and in the
  paper's existential form for even `n`; and the value-oracle and adjacency-list models (the swap
  query on the basis, `adjOf` on examples), the three simulations and the six endpoints.
- [`Test/WeldedTreesExamples.lean`](../../QuantumQueryProblems/Test/WeldedTreesExamples.lean):
  the definitions on small instances, mostly at height `2`; most graph, walk and verifier checks
  are evaluated by the kernel, and the mass, validity and database checks apply the corresponding
  theorems to the checked fixtures:
  - the permuted tree class of column `n` that remains at `ℓ = 0`;
  - addresses: a missing color, a label that is not a vertex, an address above `M`;
  - roots: the entrance label `0`, the exit, the roots' two neighbors, relabeling;
  - the weld: parallel weld edges under the identity edge permutation, which is not a single cycle
    and has `D_sing` mass `0`; a single-cycle weld, with positive mass and a valid graph;
  - outputs: colored against label-only walks, parallel colors, steps that do not move;
  - Algorithm 3.9: both branches (short and long outputs), accepting and rejecting (a terminal with
    three active colors, a wrong step to a valid terminal, an invalid label beyond the tested prefix
    of a long output), candidates, and loop erasure;
  - databases (through the database lemmas): the update `I[x → y]` evicting a preimage, the
    inverse, the erasure, the `3!` completions of the empty database on three points, the
    completion state of `{0 ↦ 1}` (amplitude `1/√2` on its two completions, `0` elsewhere), and
    normalized completion states.

All three are compiled by the default build and run directly with `lake env lean --trust=0`. They
also hold the checks of the upper bounds (the seven `Upper/*` modules, their endpoints and their
small instances), described in [`UPPER_BOUND_CORRESPONDENCE.md`](UPPER_BOUND_CORRESPONDENCE.md).
