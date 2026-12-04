# Welded trees lower bound formalization plan

> **Historical working plan.** Written before and during the formalization and kept as a
> record; it is not maintained, so statuses, dates and file names in it may be out of date. For
> what is formalized, see [`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md).

Formalize the quantum query lower bound for finding an entrance–exit path in a welded trees graph from Joseph Carolan, Andrew M. Childs, Matthew Coudron, Amin Shiraz Gilani, David Miloschewsky, and Supartha Podder, *Algorithmic Wave-Particle Duality: Pathfinding in Welded Trees is Hard*. The principal endpoint is Theorem 4.1, with Theorem 1.1 and the constant-success query lower bound as corollaries.

The problem-specific development belongs in `quantum-query-problems`, with target `WeldedTrees` and namespace `QuantumQueryProblems.WeldedTrees`. Reusable word-oracle, compressed-permutation, and operator results belong in `quantum-query-complexity`. This is a plan only; no implementation or theorem statement has been committed or frozen.

The proposed repository destination for this document is `docs/welded-trees/FORMALIZATION_PLAN.md`. The scope is the lower bound. The matching upper bound, the exit-finding algorithm, and Appendix A are outside this project.

## 1. Sources and baseline

The source for this plan was a PDF of the paper, 49 PDF pages. Page references below use its printed page numbers; PDF page numbers are one larger. Its SHA-256 is:

```text
b31400a0b1170c6bf496a911e0fcaf4a9e25ccee3bbb7d870f8bc9acc8328b9b
```

The public reference is [arXiv:2611.05912v1](https://arxiv.org/abs/2611.05912v1), abbreviated **[WT26]** below. That PDF was the version pinned for statement review; it matches the arXiv entry bibliographically, which does not establish byte identity with the arXiv PDF.

The main imported mathematical dependencies are:

- **[Car26]** Joseph Carolan, *Compressed permutation oracles*, STOC 2026, DOI `10.1145/3798129.3800736`: ordinary compressed permutation queries and partial-injection databases.
- **[CM26]** Carolan and Christian Majenz, [*Compressed Permutation Oracles Revisited*](https://arxiv.org/abs/2609.28469v1): the permutation-level decomposition, Gram bounds, compression isometry, and one-query comparison used in [WT26, Section 2.1]. Its representation-theoretic prerequisites are part of the dependency work, not assumptions to add to the final theorem.
- **[WT26, Lemmas 2.1–2.4]**: operator estimates, including perturbation of projected subspaces and a quantitative polar-normalization bound. Prove the needed finite-dimensional versions, reusing Mathlib where available.

Starting package versions, inspected on 2026-11-15:

| Component | Revision |
| --- | --- |
| Problems repository | `982eae0`, after graph-collision U7 integration |
| Pinned quantum library | `df7f2e8199bd845a35a4200e0c74d964ec6b02b8` |
| Lean | `leanprover/lean4:v4.35.0-rc2` |

Keep the existing manifest and toolchain. Library additions should be audited and pinned before dependent problems milestones are accepted.

## 2. The required endpoints

Write

\[
N=2^n,\qquad N_\ell=2^{n-\ell},\qquad \epsilon_\ell=2^{-\ell},
\]

with even `n ≥ 16`, `2 ≤ ℓ ≤ n − 4`, and `q ≥ 1`. Here `n` is the height of each binary tree; the graph has `2^(n+2) − 2` vertices. The paper's `N` counts leaves on one side, not total vertices.

### Theorem 4.1 with a uniform constant

Construct the paper's distribution `Dsing n ℓ` before quantifying over algorithms. Prove that there is an absolute `C > 0` such that every algorithm on every finite workspace satisfies

\[
\mathbb E_{\sigma\sim D_{\rm sing}(n,\ell)}
  \Pr[A^{O_\sigma}_{q}\text{ outputs a valid entrance–exit path}]
\le C\left(\frac q{N_\ell}+q^2\epsilon_\ell+\frac{nq^3}{N}\right).
\]

The quantifier order is `∃ C > 0, ∀ n ℓ, ∀ finite workspaces W, ∀ A, ∀ q ≥ 1, …`. The graph distribution, initial state, unitaries, and readout must not be chosen after the hidden input. The algorithm may know the public parameters and the construction of the distribution.

Use an actual oracle execution and relational success probability. An abstract leakage estimate or a theorem conditional on an unproved compressed-oracle contract is an intermediate lemma, not this endpoint. Once all local constants are available, provide explicit numerical constants in the quantitative theorem, together with the existential-constant form matching the paper. Do not guess a large numerical constant before checking the imported estimates.

### Theorem 1.1 and constant success

Choose `ℓ = ⌊2n/3⌋` and prove its admissibility and rounding inequalities. Derive the informal bound

\[
p_{\rm succ}\le C'\left(\frac{q}{2^{n/3}}+\frac{nq^3}{2^n}\right).
\]

The intermediate quadratic term is absorbed by writing `x = q / N^(1/3)` and using `x² ≤ x + x³`. This step should be a separate arithmetic lemma.

For success at least `2/3`, derive an absolute `c > 0` such that

\[
c\left(\frac{2^n}{n+1}\right)^{1/3}\le q.
\]

Export both the distributional statement and its worst-case consequence: an algorithm succeeding on every valid input also succeeds on average under the hard distribution. The hard distribution is fixed independently of that algorithm. This does not assert that every possible distribution over single-cycle welded trees is hard.

Retain the paper's even-height hypothesis in the existential endpoints. Odd heights were expected to need a separate oracle reduction; the WT8 proof needs none. The explicit-constant endpoints in `Lower/Main.lean` (`theorem_4_1_explicit` and the four others) hold for every height `n ≥ 16`, and the even-height existential endpoints are derived from them (recorded 2026-11-20). The paper assumes at least one query throughout. Either retain `q ≥ 1` in the algorithm-level endpoints or prove a zero-query exclusion before exporting a minimum-query-complexity statement. A query-count infimum also requires a concrete successful algorithm witnessing nonemptiness; exhaustive exploration is enough.

### Oracle and output corollaries

The primary theorem uses the paper's word-XOR neighbor oracle, with one full neighbor-label response costing one query. The value-oracle and adjacency-list corollaries are milestone WT9. Add a value-oracle corollary only through a proved simulation with its overhead stated. Add the conventional adjacency-list formulation through an explicit simulation of the selected port/sentinel convention. Neither corollary should introduce a factor of the label length by replacing a word query with separate Boolean queries.

The final pathfinding result should cover label-only paths as well as the paper's color-annotated paths. Loop removal is query-free. Recovering edge colors from labels alone is not: use at most three color queries per tested edge for short outputs, and bound long outputs separately. The precise reduction is an obligation of WT3 and WT8.

## 3. Fix the mathematical model first

### Structural graph and the two distributions

Represent the two complete binary trees with explicit structural vertices, roots, columns, and parent maps. An indexed representation equivalent to the paper's `[0, 2^(n+2) − 3]` is suitable; prove the correspondence with binary words, the column sizes, and the root indices. Choose a definite single-cycle weld and proper three-edge-coloring for each admissible height, with their existence proved. This gives a nonvacuous canonical family for the endpoint distributions.

Use a colored incidence or port representation as the primary graph model. Independent permutations of the weld's color classes can produce parallel edges under `Dprod`. A `SimpleGraph` alone would identify those edges and lose information needed by the oracle and the exit test. The single-cycle promise is a property of the colored weld edges. Establish a simple-graph interpretation where justified by that promise.

Following Section 3.1, define:

- Three colors, parent colors, tree-edge classes and weld-edge classes.
- Permutations of each middle tree-edge class and each weld-color class; all other tree edges stay fixed.
- A label permutation of `[0,M]` fixing `0`, where `M = 2^(2n)`. Equivalently, permute the `M` nonzero labels and extend by fixing the entrance.
- `Dprod`: independent uniform permutations of these finite sets.
- `Dsing`: `Dprod` conditioned on the weld being a single cycle.

Prove positivity of the conditioning event, for example from the original template and identity edge permutations. Prove that every input in the support of `Dsing` is a valid welded trees instance. Do not substitute the uniform distribution over all abstract single-cycle graphs without proving that it is the same distribution.

The class-size estimates of Lemma 3.2 and Observation 3.3 are required quantitatively: in particular `|E_b| ≥ N_ℓ/4` for every permuted class, and the weld classes have size of order `N`.

### Word oracle and query semantics

Use `2n+1`-bit words for query labels and answers, and a three-element color type. Define bitwise XOR directly, for example on `BitVec (2*n+1)` or a vector of elements of `ZMod 2`. Addition in `ZMod (2^(2*n+1))` is not bitwise XOR.

For labels in `[0,M]`, implement

\[
F_\sigma(l,\alpha)
=\sigma_{\rm label}\bigl(Nb_{\sigma_{\rm edge}}
  (\sigma_{\rm label}^{-1}(l),\alpha)\bigr),
\quad
|l,\alpha,a\rangle\mapsto|l,\alpha,a\mathbin\oplus F_\sigma(l,\alpha)\rangle.
\]

Preserve all totalization conventions. Invalid structural vertices and missing colors return the queried label. For word addresses `l > M`, the paper's oracle is the identity, so its XOR response is the zero word. These are different cases. The entrance label is `0`; the exit label is hidden. Prove unitarity of the word oracle and the relation between its run and the existing algorithm model, including idle/blank sectors if they are retained.

Quantify over arbitrary finite workspaces with input-independent unitaries and initial states. The current `xorState`/`avgXorSuccessProb` interfaces are Boolean; extend or adapt the generic run semantics rather than applying those interfaces to a word-valued oracle by name alone.

### Path outputs and verification

A candidate contains a finite list of labels beginning at the entrance, and optionally a color for each proposed step. Its validity checks the actual hidden graph and the actual exit. This input-dependent predicate is used to define success; it is not an input-dependent algorithm readout.

Use the library's relational semantics, which can describe list outputs without requiring all lists to form a finite type. Alternatively, prove query-free loop removal and then use a finite encoding bounded by the number of vertices. Never impose `path length ≤ 2q+1` on arbitrary algorithms.

Algorithm 3.9 deliberately has two branches:

- For at most `2q+1` edges, verify the path and test that the last vertex has exactly two incident colored edges. Count colors, not distinct neighboring labels.
- For longer outputs, test only that the first `2q+1` noninitial labels are valid. This relaxed test accepts every successful path but need not reject every unsuccessful output.

The color-annotated verifier adds at most `6q+3` queries, hence its total is at most `7q+3`; derive and track the corresponding bound for label-only verification. Theorem 3.12 relates verification success to the database after the original algorithm, not after silently charging an arbitrarily long output verification. The single-cycle comparison is applied to the actual verifier, with its enlarged query count.

## 4. Existing foundations and new library work

Reuse these existing library components where their hypotheses fit:

| Existing component | Role |
| --- | --- |
| `QAlg`, `QRoutine`, basis-permutation operators | Actual algorithms and reversible word-oracle implementations |
| `Relation.lean`, `goodProb` | Success for a relation on outputs |
| `JointState/Basic`, `JointState/Oracle`, `JointState/Success` | Finite weighted joint states, workspace lifting, and average success |
| `JointState/Conditioning`, `FinDist.uniform` | Finite distributions and conditioning |
| `Transfer/Lemma`, `jRun`, `jNorm_jRun_sub_mul_le` | Hybrid and telescoping estimates, including contractive comparison operators |
| `Records/CondExp` and related finite-distribution results | Conditional expectations where their precise assumptions apply |

`Records/Compressed.lean` is the existing product-distribution/function compression development. Random permutations have correlated entries and coherent inverse queries. Build their partial-injection database calculus separately; existing function-compression results do not supply the required permutation theorem.

Use one consistent Euclidean operator norm. Matrix coordinates can be retained, but do not mistake a default matrix norm for the induced Hilbert-space norm used in the paper. Prove that the chosen operator estimates lift to arbitrary workspaces and coherent control registers.

Proposed generic module group: `Quantum/Permutation/`. The precise file split can follow the proofs, but it should separate partial injections, ordinary compression, permutation levels, the Gram estimates, exact compression, and assignment tests. Word-XOR and general operator perturbation results should live outside the permutation-specific group when reusable.

The exact compressed query in Lemma 2.8 is a self-adjoint contraction on the full database space. It need not be unitary there. It intertwines the genuine unitary oracle exactly on the image of the compression isometry. Keep those two assertions separate instead of forcing every comparison operator into `QAlg`.

## 5. Implementation milestones

Each milestone ends with reviewed public statements, proved prerequisites, an axiom audit, and a paper-correspondence entry. The names below are proposed organizational names, not existing APIs.

### WT0. Freeze the model and endpoint contracts

**Destination:** problems and library specifications.

Fix the colored graph representation, label/address conventions, word-XOR execution, output relation, and both hard distributions. Write complete proposed endpoint signatures with the constant quantified first. Specify the generic library interfaces needed by the problems development. Establish the canonical template and distribution nonemptiness obligations before treating the endpoint type as settled.

**Acceptance:** the mathematical statement matches Theorem 4.1, including even `n`, `q ≥ 1`, averaging over `Dsing`, arbitrary finite workspaces, and the intended path output model. No proof loop should freeze a vague oracle-cost or good-space assumption as the final theorem.

### P1. Word queries and partial-injection databases

**Destination:** quantum library. **Depends on:** WT0.

Implement a generic finite word-XOR oracle/run adapter and its relational average-success semantics. Prove unitarity, purification, coherent controls, and the required value-oracle simulations.

Define partial injections on a finite set, their domains, images, size, inverse, extension relation, and the paper's update operation, including eviction of a conflicting image. Count permutation completions: a size-`r` database on `s` points has `(s-r)!` completions. Prove inversion, extension, and update identities.

**Acceptance:** every database construction preserves injectivity, and forward/inverse word queries have an actual algorithm-level interpretation at the claimed cost.

### P2. Ordinary compressed permutation queries and operator estimates

**Destination:** quantum library. **Depends on:** P1.

Construct the compression primitive, the fibers `H_(x,I)`, their orthogonal decomposition, the local swap with the uniform noncolliding extensions, and the database inversion operator. Define the ordinary forward/inverse compressed query. Prove Observation 2.5, Proposition 2.6, unitarity, and database-size change by at most one.

In a separate generic module, establish the finite-dimensional forms of Lemmas 2.1–2.4. Quantitative polar normalization must specify the subspaces on which inverse square roots and lower spectral bounds are used.

**Acceptance:** controlled ordinary queries and the operator tools are proved without a welded-tree assumption.

### P3. Permutation levels and the compression isometry

**Destination:** quantum library. **Depends on:** P1–P2.

Construct the normalized completion states, nested level spaces, their orthogonal differences, assignment projectors, and the maps `Γ_(s,r)` and `G_(s,r)`. Prove Observation 2.7, the Gram bounds (11), and the normalization/isometry identities (12)–(13). Inverse square roots act on the level spaces; any extension to the ambient space must have its kernel behavior proved.

This milestone includes the needed parts of [CM26], particularly the Gram estimates and the swap-query estimate used in [WT26, (16)]. First inventory their representation-theoretic prerequisites against Mathlib. Prove missing symmetric-group facts or give a separate proved argument for exactly the required estimates. Do not assume those estimates as new axioms.

**Acceptance:** the isometry maps the uniform permutation state to the empty database, converts levels into database sizes, and has the quantitative comparison needed in P4. Treat this as an early feasibility checkpoint: it is a substantial dependency, not a short wrapper around product records.

### P4. Exact compression and simultaneous assignment tests

**Destination:** quantum library. **Depends on:** P2–P3.

Define the exact compressed query by (14). Prove Lemma 2.8: contraction, self-adjointness, exact intertwining, size growth, and the `C/√s` difference bound when `4(t+4) ≤ s`, including inverse queries and coherent controls.

Prove the reusable content of Lemma 3.11: transferring simultaneous assignment tests to the database with error

\[
C\sqrt{\frac{\sum_j |Y_j|}{s}},
\qquad 4(t+m+4)\le s\le\min_j s_j.
\]

Allow repeated tests against the same permutation register, inverse assignments, and output-controlled tests. These are not independent samples.

**Acceptance:** retain the square-root dependence on the total tested set size. A bound linear in the number of tests is not a sufficient substitute for the final exponent.

### WT1. Structural graph, colored oracle, and distributions

**Destination:** problems. **Depends on:** WT0 and the basic finite-distribution/query interfaces.

Implement Section 3.1 as specified in Section 3 of this plan: template trees and weld, coloring, edge classes, label and edge permutations, the neighbor involutions, and `Dprod`/`Dsing`. Prove Lemma 3.2, Observation 3.3, all root/column cardinalities, and support validity.

**Acceptance:** an actual finite family of legal colored oracles, a positive single-cycle conditioning event, and structural correspondence with the paper. This work can proceed independently of the difficult P3 estimates once the interfaces are settled.

### WT2. Ordinary and exact welded-tree oracles

**Destination:** problems. **Depends on:** WT1 and P4.

Define the label and edge databases and the ordinary oracle of Definition 3.4. Implement the five-permutation-call computation, including all off-support/default branches, and prove Observation 3.5. Define the exact oracle of Definition 3.6 and prove Observation 3.7: exact intertwining and the reachable-state bounds `|L| ≤ 2q`, `|C| ≤ q`.

Prove Lemma 3.8 with its full locality statement: the class-local self-adjoint terms `T_b`, source support, size growth, `C/√|E_b|` norm bound, and `C/N` remainder. Outside a class, coefficients may depend on the used-label set and its cardinality; do not replace this with a stronger tensor-independence assertion.

**Acceptance:** the genuine graph oracle is connected to the exact compressed run. Distinguish the sharp reachable-state record bounds from the larger record allowances needed when operators act on arbitrary truncated states.

### WT3. Path verification and the recording bridge

**Destination:** problems. **Depends on:** WT2 and the assignment-test theorem in P4.

Formalize Algorithm 3.9, including both output-length branches, and its one-sided guarantee. Define the recorded-edge graph, the crossing event between columns `n-ℓ-1` and `n+ℓ+1`, and Algorithm 3.10. Prove Theorem 3.12 under `N_ℓ ≥ 80(q+1)`:

\[
p_{\rm verifier}\le C\left(p_{\rm crossing}+q/N_\ell\right).
\]

Prove the short-branch transfer using edge assignments and the long-branch transfer using inverse-label assignments. Export the latter separately as an `O(q/N)` bound on the relaxed long-output verifier under `Dprod`.

For label-only outputs, split according to the original algorithm's `q`. On short outputs, construct a new algorithm that discovers the colors in at most `3(2q+1)` extra queries, and use the colored-path lower bound at that larger budget in WT8. On long outputs, use the relaxed verifier bound and WT7 directly. Do not compare the augmented algorithm's database against the original `2q` label-record limit, or assume that output labels already have records.

**Acceptance:** the color-annotated recording bridge has the correct query accounting and `q/N_ℓ` error; the separate long-output bound and short-output color-recovery adapter support the label-only corollary.

### WT4. Good space and coefficient geometry

**Destination:** problems; general conditional-expectation lemmas in the library. **Depends on:** WT1, P2, and the database definitions.

Define finite abstract colored forests, partial labels, tree components obtained by cutting weld edges, fixed data `W_u`, the reference distributions, boundary sets, and good descriptions. Index abstract vertices by `Fin m` with `m ≤ 2t`; exclude unrecorded isolated components as in the paper.

Construct canonical good vectors and their linear span, the orthogonal projector, and the coefficient-space description. Prove the empty database is good, monotonicity in the record bound, compatibility with size projectors, and `ΠCross Πgood_t = 0`.

Prove Observation 4.2 with the automorphism normalization; several injective assignments can encode the same database. Establish Lemmas 4.3–4.5: free-vertex estimates, the conditional orthogonal decomposition, and bounded lifting through the injectivity projector on the orthogonal complement of its kernel. The decomposition must work with vector-valued coefficients and remain orthogonal after the specified fixed-data multiplication.

All reference and conditional distributions need their positivity conditions. For an impossible description, use a proved zero-vector case or exclude it from the index set. A default conditional distribution must not manufacture a nonzero good vector.

**Acceptance:** estimates hold for arbitrary linear combinations in the good space, uniformly in workspace dimension. Checking individual generators is insufficient because the generators are not orthogonal.

### WT5. Preservation under ordinary compressed queries

**Destination:** problems. **Depends on:** WT2 and WT4.

Prove Lemmas 4.6–4.8 separately for edge compression, inverse-label compression, forward-label compression, and the answer operation. Include insertion and deletion/uncomputation cases. Combine them into Theorem 4.9.

Package the small-parameter assumptions explicitly, including (49) and the boundary hypotheses needed by the coefficient estimates. Prove each invocation satisfies them at record counts through `6q+6`; do not use a bound established only at `6q` at an intermediate step.

**Acceptance:** ordinary queries preserve goodness to the paper's one-step error, with a fixed six-record allowance and no assumption that the algorithm keeps a rooted classical exploration.

### WT6. Boundary adjustment and exact-query leakage

**Destination:** problems. **Depends on:** WT2, WT4–WT5, and the operator estimates of P2.

Prove Lemma 4.10 for enlarged boundaries and Lemma 4.11 for class-local preservation. Combine the local terms from Lemma 3.8 by the orthogonal-operator commutator bound, rather than summing their norms linearly. Prove Proposition 4.12:

\[
\|(1-\Pi^{\rm good}_{t+6})\widehat{\rm cpWT}\Pi^{\rm good}_t\|
\le C\left(\sqrt{\epsilon_\ell}
          +\sqrt{n(t+1)/N}\right).
\]

Handle the large edge classes separately as in the paper; boundary enlargement must not include weld vertices. Retain the `√n` contribution arising from combining classes.

**Acceptance:** this estimate applies to the exact compressed oracle, not merely to its ordinary approximation. A global replacement error accumulated using the smallest edge class would not suffice.

### WT7. Transfer to a single-cycle weld

**Destination:** problems, with a reusable coupling/hybrid lemma in the library if needed. **Depends on:** WT1 and the word-oracle run semantics.

Prove Lemma 4.13 directly. Construct the sequential coupling of conditioned single-cycle color matchings with independent uniform matchings. Establish the conditional marginal estimate (73), positivity and normalization of the correction distribution, the correct product marginal, and the forward/inverse disagreement bounds (74).

Prove that these yield an average quantum hybrid bound and

\[
p_{D_{\rm sing}}(B)\le C\left(p_{D_{\rm prod}}(B)+nQ^2/N\right)
\]

for any `Q`-query accepting algorithm `B`. Apply it later to the verifier, not just to the pathfinder. Keep the conditioning direction in the disagreement estimate: it must control an algorithm whose state depends on the conditioned oracle.

**Acceptance:** the transfer avoids division by the possibly small probability of a single cycle. This milestone is logically independent of the good-space analysis.

### WT8. Assemble and export the lower bound

**Destination:** problems. **Depends on:** WT3, WT6, WT7.

Start from the empty database, use preservation by algorithm unitaries and contraction of the comparison oracle, and telescope the exact-query estimate to obtain

\[
\|(1-\Pi^{\rm good}_{6q})\Psi_q\|
\le C\left(q\sqrt{\epsilon_\ell}+\sqrt{nq^3/N}\right).
\]

Combine noncrossing of the good space, WT3, and WT7. Absorb the verifier's constant query overhead explicitly. In the complementary parameter regime, use probability at most one and prove that failure of the smallness assumptions makes the target right-hand side large enough. Thus (49) remains an internal proof condition, not an extra endpoint hypothesis.

Derive the label-only endpoint from the short/long split in WT3. The short branch uses the colored endpoint at `q' ≤ 7q+3`. For the long branch, WT7 applied to the relaxed verifier gives an error of order `q/N + nq²/N`, which fits the target bound for `q ≥ 1`. This avoids paying for colors along an arbitrarily long output.

Choose `ℓ = ⌊2n/3⌋`, prove the optimized success and constant-success bounds, and export the worst-case corollary.

**Acceptance:** Theorems 4.1 and 1.1 are unconditional apart from their stated parameter/model assumptions, with concrete graph distributions and actual algorithms. No assumed oracle, spectral, coupling, or good-space estimate remains.

The oracle-model corollaries and the optional complexity wrapper moved to WT9 (owner decision, 2026-11-20).

### WT9. Oracle-model corollaries

**Destination:** problems. **Depends on:** WT8. Added 2026-11-20 by owner decision; its own statement review. Project completion requires it.

Conventions chosen by the owner (2026-11-20):

- **Value oracle:** the library's standard query `|i, ⊥⟩ ↔ |i, x(i)⟩` on the label table `Label n × Color → Label n`, `x(l, α) = F_σ(l, α)` (no out-of-range addresses, no bit encoding). Simulation: one value query by two word-XOR queries, with the same success probability on every input.
- **Adjacency-list oracle:** a value query on `Label n × Fin 3 → Option (Label n)`. Port `j` gives the `j`-th neighbor in increasing label order; `none` for a missing neighbor (the third port at the roots, every port of a label that is not a vertex), sorted after the real neighbors. Simulation: six word-XOR queries per adjacency query (compute the three colored neighbors, sort in the workspace, swap the `j`-th into the output, uncompute). Needs: valid instances have no self-loops, so a missing color is detected by `F(v, α) = v`.
- **Endpoints, each model:** Theorem 1.1 (label-only walk output `IsWalk`, `D_sing` at `ℓ = ⌊2n/3⌋`), the average-case query bound and the worst-case query bound over valid colored instances, with explicit constants from the overheads (`k = 2`: constant `×8`, `c/2`; `k = 6`: constant `×216`, `c/6`). Plus the two simulation theorems with their overheads.
- **Optional:** a minimum-query-complexity wrapper (nonemptiness by exhaustive table reading; exclude zero-query worst-case success using two valid instances with different exits: a fixed output distribution gives their disjoint sets of accepted walks total probability at most one. Padding with a dummy query is not enough: it gives only `cX ≤ 1`).

**Acceptance:** both corollaries proved through explicit simulations with stated overhead, without replacing a word query by Boolean queries; endpoint driver restates them.

## 6. Dependency order and repository layout

The critical dependencies are:

```text
WT0 -> P1 -> P2 -> P3 -> P4
WT0 -> WT1
(WT1, P4) -> WT2 -> WT3
(WT1, P2, database definitions) -> WT4
(WT2, WT4) -> WT5
(WT2, WT4, WT5, operator estimates) -> WT6
(WT1, word-oracle semantics) -> WT7
(WT3, WT6, WT7) -> WT8
```

Do the P3 prerequisite inventory early, before committing to a large downstream implementation. WT1 and the single-cycle argument provide useful independent progress once the model is fixed. The most important review checkpoints are the endpoint/model contract, the P3/P4 quantitative interfaces, the WT3 recording bridge, and the WT4 coefficient geometry.

Proposed problems layout:

```text
QuantumQueryProblems/WeldedTrees.lean
QuantumQueryProblems/WeldedTrees/Basic.lean
QuantumQueryProblems/WeldedTrees/Graph.lean
QuantumQueryProblems/WeldedTrees/Coloring.lean
QuantumQueryProblems/WeldedTrees/Oracle.lean
QuantumQueryProblems/WeldedTrees/Distributions.lean
QuantumQueryProblems/WeldedTrees/Lower/Compressed.lean
QuantumQueryProblems/WeldedTrees/Lower/Bridge.lean
QuantumQueryProblems/WeldedTrees/Lower/Verifier.lean
QuantumQueryProblems/WeldedTrees/Lower/GoodSpace.lean
QuantumQueryProblems/WeldedTrees/Lower/Coefficients.lean
QuantumQueryProblems/WeldedTrees/Lower/Preservation.lean
QuantumQueryProblems/WeldedTrees/Lower/Boundary.lean
QuantumQueryProblems/WeldedTrees/Lower/SingleCycle.lean
QuantumQueryProblems/WeldedTrees/Lower/Parameters.lean
QuantumQueryProblems/WeldedTrees/Lower/Main.lean
QuantumQueryProblems/Test/WeldedTreesAxioms.lean
QuantumQueryProblems/Test/WeldedTreesEndpoints.lean
QuantumQueryProblems/Test/WeldedTreesExamples.lean
docs/welded-trees/FORMALIZATION_PLAN.md
docs/welded-trees/PAPER_CORRESPONDENCE.md
```

Register the target and checks when implementation begins. Existing problem targets and their dependency pins should remain reproducible as library work is integrated. Module names and splits can change without changing reviewed mathematical contracts.

## 7. Verification and completion

Use the existing problems workflow: statement review, proof milestone, strict package build, direct test drivers with `--trust=0`, and a transitive axiom audit. Audit every new declaration, including private helpers, allowing only `propext`, `Classical.choice`, and `Quot.sound`. Audit generic library additions separately and pin their accepted revision. Temporary `sorry` statements belong only to explicitly identified statement-review branches; completed milestones contain none.

The endpoint driver should restate the complete formulas and hypotheses, including the existential-constant forms, finite-workspace quantifiers, the canonical hard distribution, the even-height restriction, the query convention, and each claimed output/oracle variant. Do not restate an endpoint only through an opaque project-specific budget or correctness predicate.

Small finite checks should exercise the definitions where modeling errors are likely: missing colors versus out-of-range addresses; root labels; parallel weld edges; conditioning on a single cycle; partial-injection updates and inverses; normalization of completion states; both verifier branches; and the distinction between colored and label-only outputs. These checks support the proofs and do not replace asymptotic estimates.

The correspondence document should record the exact source for each result, numerical constants extracted from every `O(·)`, the height scope (even heights for the existential endpoints, every height `n ≥ 16` for the explicit ones), output normalizations and their query costs, oracle simulations, and any replacement proof of an imported lemma. Keep construction, correctness, and parameter arithmetic separately reviewable.

The project is complete when WT8 and the requested model/output corollaries (WT9) pass those checks on the pinned library, the README accurately states the proved scope, and the audit records identify the accepted commits. Starting implementation should begin with WT0 and the P3 dependency inventory, not with an assumed version of Theorem 4.1.
