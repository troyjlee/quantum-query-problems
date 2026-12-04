# Graph collision: Lean formalization plan

> **Historical working plan.** Written before and during the formalization and kept as a
> record; it is not maintained, so statuses, dates and file names in it may be out of date. For
> what is formalized, see [`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md).

Status (2026-11-15): the lower-bound track L1–L6 is complete and audited in
`e514f5b` (milestones GC-1–GC-5), including Theorems 6.1 and 1.2 in the value and
XOR oracle models. On the upper-bound track, U1's primitives are in the library
(PR #9), U2's three collision tests are complete and audited (`a4a9933`), and U3
(marked-neighbourhood sampling and degree reduction, Lemmas 4.1–4.2) is complete and
audited (`1a69323`; decisions recorded under U3 below). U4 (the graph partition and
the least-squares comparison, Lemmas C.1–C.2, 3.2, 3.3 and 4.3) is complete and
audited (`a92d478`; decisions recorded under U4 below). U5 (extraction and the
simultaneous estimates, Lemmas 4.5–4.6) is complete and audited (`4e23009`;
decisions recorded under U5 below). U6 (piece reduction and iterated volume
reduction; statements `917aae0`, documentation `79a8bc9`) is complete and audited
in two loops: U6a, the sharp Lemma 4.6 and Lemmas 4.4 and 4.7 (`5c0bc9c`), and U6b,
Lemma 4.8 (`3da2caa`); decisions recorded under U6 below. U7 (Theorem 1.1;
statements `19029fb`, documentation `855e380`) is complete and audited (`510edcc`,
loop GC-U7, approved in round 1; decisions recorded under U7 below). A separate
commit, `409c5dd`, then added the endpoint restatement of the ceiling-form `Q₂` bound
`theorem_1_1_boundedErrorQQuery`, closing the audit's one minor finding (F1). So both
tracks are complete: Theorem 1.1, the upper bound
`⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉` for every known graph, is formalized
in the value and XOR oracle models, with error `n^{-a}` for high probability.

The sections below preserve the original plan and proposed names. The
[paper correspondence](PAPER_CORRESPONDENCE.md) records the implemented theorem
names, constants, thresholds, and changes of proof.

Originally prepared on 2026-11-06 against this repository at
`90d25739b9204163f52ed5b6f66c7c2626481e53`.

Source: Arjan Cornelissen, Amin Shiraz Gilani, Shiva Kintali, François Le Gall,
Subhasree Patro, and Xingyu Zhou, *Breaking the quantum barriers for Graph Collision*,
[arXiv:2611.05356v1](https://arxiv.org/pdf/2611.05356v1), 3 November 2026.
All theorem, lemma, algorithm, and page references below refer to this version.
PDF SHA-256: `8dfcfd968c6aa6e80edb0dd6ea9bc133c1298bfe17ad88775705d75e034da98f`.

The required endpoints are Theorem 1.1, the upper bound
`Q₂(gc_G) = Õ(n^(11/17))` for every known n-vertex graph, and Theorem 6.1 / 1.2,
the existence of graphs requiring `Ω(sqrt(n * log n))` queries. The logarithm is
**inside** the square root. The finite-field lower bound is
`Ω(q * sqrt(log q))` on `2q²` vertices.

## 1. Scope and theorem contracts

Use one new Lake library target, `GraphCollision`, rooted at
`QuantumQueryProblems.GraphCollision`, with namespaces
`QuantumQueryProblems.GraphCollision.Lower` and `.Upper`. Shared graph definitions
belong directly under `.GraphCollision`. Follow the existing convention of putting
general query-method results in `QuantumQueryComplexity`.

The problem is a **decision problem**. The graph is known; only vertex marks are
queried. Define, for a finite vertex type `V`, a `SimpleGraph V`, and
`x : V → Bool`:

```text
HasCollision G x := ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true
graphCollision G x : Bool := decide (HasCollision G x)
Q₂(G) := boundedErrorQQuery (graphCollision G)
```

These are specification sketches, not checked Lean declarations. All new names in
this plan are proposed names. The initial operational endpoints should use the
library's native value oracle and then expose Boolean XOR versions through the
proved simulations, recording their constant factors and padded-register convention.

| Proposed endpoint | Required statement |
| --- | --- |
| `Upper.theorem_1_1` | Explicit constants `C > 0` and `K : ℕ`, independent of `G` and `n`, such that for every `n ≥ 2` and `G : SimpleGraph (Fin n)`, `Q₂(G) ≤ C * n^(11/17) * L(n)^K`, where `L(n) = 1 + log(2n)` and `log` here is the natural logarithm. Also exhibit a finite-workspace algorithm with the corresponding integer query budget and error at most `1/3` on every input. |
| `Upper.theorem_1_1_high_probability` | For each fixed positive integer `a`, an algorithm with error at most `n^(-a)` and the same polynomial exponent `11/17`, with explicit additional logarithmic cost. This recovers the paper's high-probability formulation. |
| `Lower.theorem_6_1` | For every finite field `F` of cardinality `q ≥ q₀`, the incidence graph defined below satisfies `c * q * sqrt(log q) ≤ Q₂(G_F)`, for explicit `c > 0` and `q₀`. Also state the bound for every finite workspace, every algorithm, and every query count satisfying the two-sided correctness hypothesis. |
| `Lower.theorem_1_2` | Explicit `c' > 0` and `n₀` such that for every `n ≥ n₀` there exists `G : SimpleGraph (Fin n)` with `c' * sqrt(n * log n) ≤ Q₂(G)`. The same graph must work against all correct algorithms and workspaces. |

Prove finite inequalities before deriving asymptotic corollaries. Internal constants
may initially be parameters with proved sufficient conditions, but the final
endpoints must discharge those conditions and give concrete constants, thresholds,
and logarithmic exponents. Do not interpret the paper's `log^10(2n)` choice for an
internal parameter as the final logarithmic overhead: count all other overheads.
Use `Real.rpow` with explicitly real rational exponents; account for ceilings and
changes of logarithm base. Handle bounded `n`, including `n = 0, 1`, separately.

The elementary `Õ(n^(92/139))` bound of Theorem 3.1 and the certificate-complexity
extension in Section 5 are useful optional follow-ups. Completing either does not
replace the required `11/17` upper bound.

## 2. Existing foundations and work to add upstream

The inspected dependency is `QuantumQueryComplexity` at
`1395977275f8bd8a8aaea2c371b53d9fbe781c7a`, with Lean `v4.35.0-rc2` and Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. The source paths below are relative to
that library's `QuantumQueryComplexity/` directory. Availability of a related API
does not mean that it already proves the paper's required subroutine contract.

| Need | Available foundation | Integration or extension to prove |
| --- | --- | --- |
| Query model and complexity | `Quantum/Algorithm.lean`, `Quantum/Complexity.lean`; `QAlg`, `ComputesWithErrorOn`, `boundedErrorQQuery` | Specialize to known graphs and Boolean vertex inputs; expose both algorithm and complexity endpoints. Use the library's nonemptiness results when reasoning about the infimum defining query complexity. |
| General adversary lower bound | `Quantum/LowerBound/MainBool.lean`; `advPMOn_le_of_computes_bool`, `mul_advPMOn_le_qQueryOn_of_error_third` | A rectangular-matrix wrapper for Lemma 2.10, via a symmetric off-diagonal block matrix and a promise observation map; check whether existing norm helpers cover each step. |
| Finite probability and weighted coordinates | `Quantum/JointState/Basic.lean`, `Conditioning.lean`; `FinDist`, support types, weighted-vector identities; Bernoulli helpers in `Quantum/Records/` | Two-stage point/line distributions and their independent-set bases. The paper's negative distribution is not the existing `CondBern` distribution obtained by conditioning identically biased bits to avoid forbidden patterns. |
| Oracle changes and restrictions | `Quantum/Simulation.lean`, `Quantum/JointState/Restrict.lean` | Graph relabeling, copied vertices, promise restriction, and isolated-vertex padding. The existing `xorQQueryOn_le_of_padRead` is specifically in the XOR model; track simulations for native-model corollaries. |
| Counting and marked samples | `Quantum/Amplitude/Counting.lean`, `Search.lean`, `Amplification.lean` | Lemma 2.4: rounded count estimates with relative factor two and additive `O(sqrt r)` accuracy; independent uniform samples with a fixed budget and failure output; coherent preparation to specified precision. The existing `markedCount_mul_searchAlg_prob_some` supplies conditional uniformity for verified search. |
| Combining tests | `Quantum/RobustSearch/Public.lean`; `robustSearch`, `robustOr_computes` | Lemma 2.5 with unequal known costs and promises needed only on negative inputs. The current robust-search contract requires a correct Boolean predicate for every child; it cannot be applied unchanged to arbitrary invalid child promises. Use dyadic cost groups and an acceptance-probability gap as in Appendix A. |
| Quantum walk | `Quantum/Walk/MNRS.lean`; `WalkSetup`, `WalkOK`, `WalkSetup.walkSearch_q_le_real` | Ordered-list refresh chain, coherent marked sampling, approximate checking, and an error-transfer theorem. This is a substantive integration task, not just substitution into MNRS. |
| Adaptive execution | `Quantum/AdaptiveRun.lean`; `Realizes.bind`, plus routine control and padding | Bounded loops, transcript-selected subroutines, branch-dependent query costs, early termination, and fixed global cutoffs with the paper's specified timeout outputs. Repeatedly padding every branch to a loose per-call maximum can destroy the claimed cost. |
| Finite fields | Mathlib `FieldTheory/Finite/GaloisField.lean` | Work first over an arbitrary finite field; specialize to `GaloisField 2 k` for padding to every large `n`. Do not model an arbitrary prime-power field as `ZMod q`. |

Prove reusable extensions in the upstream library, add its own axiom/endpoint
checks, then update this repository's dependency pin and manifest together. Do not
make permanent changes in `.lake/packages/`, and do not copy the general framework
into the graph-collision project. Record any proof changes in the correspondence.

## 3. Shared graph layer

Suggested modules: `Basic.lean`, `Volume.lean`, `Reductions.lean`.

1. Define the collision predicate, marked set, marked-neighbor counts,
   `commonNeighbors G u v`, marked volume on a cover, and total marked volume.
   Keep natural-number counts separate from their real casts.
2. Prove Lemma 2.2 by double counting: volume equals the sum of marked-neighbor
   counts, and volume is additive over exact edge partitions. Count undirected
   edges once, and incidences once per marked endpoint.
3. Prove that a negative input is exactly an independent marked set. Establish
   monotonicity under edge deletion and partition a collision between retained
   and removed edges.
4. Keep vertex labels and the input oracle fixed under deletion. Represent pieces
   by subgraphs/edge lists, with explicit active side sets when degree lower bounds
   are required. Prove transfer lemmas to finite subtype or `Fin` encodings.
5. Prove the bipartite double-cover reduction of Lemma 2.3, preserving maximum
   degree, collision existence, and query cost. Prove the cover-copy variant used
   in Lemma 2.9 and the isolated-padding reduction used by the lower bound.

Use tiny graphs to check the definitions: no edge, one edge, a path, a triangle,
isolated vertices, and the double cover. In particular, `commonNeighbors G u u`
must be the degree of `u`, not zero.

## 4. Lower-bound track

Primary source: [Section 6, pp. 33-43](https://arxiv.org/pdf/2611.05356v1#page=33).
The proof is a direct negative-weight adversary construction. The existing
k-distinctness record machinery is useful background, but its product-distribution
basis does not directly supply the dependent-distribution basis required here.

### L1. Incidence graph and parameter conditions

Suggested modules: `Lower/Incidence.lean`, `Lower/Parameters.lean`.

Use disjoint copies `Point F = F × F` and `Line F = F × F`. A point `(a,b)`
is incident to a nonvertical line `(s,t)` exactly when `b = s*a + t`.
Prove bipartiteness, `2q²` vertices, degree `q`, `q³` edges, and both incidence
uniqueness statements. Two distinct points have **at most** one such line; vertical
pairs have none. Two distinct lines meet in at most one point.

Set

```text
r = log(q)/(8q)
p = r/(1-r)^(q-1)
k = ceil(1/(q*p²))
```

First prove downstream estimates assuming the explicit conditions in (6.1):
`0 < r < 1`, `4r ≤ p < 1/4`, `1 ≤ q*p`, and `q*p² ≤ 1`, together with the
identity `p*(1-r)^(q-1) = r`. Later discharge them for all `q ≥ q₀`.
Also prove `k ≥ 1`, `k*q*p² ≤ 2`, and positivity of every denominator.

Acceptance: all graph counts and incidence multiplicity bounds are proved over
any finite field; parameter lemmas have no unproved asymptotic side conditions.

### L2. Distributions and orthonormal bases

Suggested modules: `Lower/Distributions.lean`, `Lower/Basis.lean`.

- Construct the negative distribution by independent Bernoulli-`r` line bits,
  followed by independent Bernoulli-`p` marks on uncovered points. Prove total
  mass one and identify its support with independent sets.
- For each incident pair `(a,ℓ)`, construct the positive distribution with unique
  marked edge `aℓ`. Prove the exact fixed bits, normalization, and disjointness of
  the supports for distinct planted edges.
- Implement the centered point and line functions and the normalization factors
  of Section 6.1. Index the negative basis by pairs `(S,T)` with
  `T ∩ N(S) = ∅`, and the positive basis by the additional planted-edge exclusions.
- Prove Lemma 6.2: orthogonality by conditioning on line bits, unit norms, then
  completeness by a cardinality bijection. Construct the weighted coordinate
  changes `U⁻`, `U⁺` and their isometry identities.

Use real matrices with the L2 operator norm (`Matrix.Norms.L2Operator`) for the
adversary calculation. Explicitly connect weighted function norms to ordinary
Euclidean norms on support coordinates. The positive space is an orthogonal
direct sum over planted edges, not a normalized mixture; inserting a uniform
mixture factor would change the numerator.

Acceptance: both coordinate changes are proved orthogonal, with precisely the
support and dimension conventions required for the adversary matrix.

### L3. Planting map, corrections, and numerator

Suggested modules: `Lower/Planting.lean`, `Lower/Adversary.lean`.

Formalize the subset vector `z_F` and its unit norm/product identity (6.2).
Define the planting map `B`, the line-removal correction `C`, and the diagonal
weight `D(S,T) = k/(k + |S| + |T|)`. Follow the paper's signs exactly:

```text
Γ̃ = (B + C) D
Γ  = U⁺ Γ̃ (U⁻)*
```

Prove Lemma 6.3 as an identity of maps on functions, including all preserved-bit
intertwining identities. Prove `C e∅ = 0`, `D e∅ = e∅`, and Lemma 6.4:

```text
‖Γ‖ = ‖Γ̃‖ ≥ sqrt(q³ * r * (1-r)).
```

Acceptance: a concrete nonzero rectangular adversary matrix with the correct
positive and negative input indexing, and its numerator bound.

### L4. Query projections and the weight commutator

Suggested modules: `Lower/QueryProjections.lean`, `Lower/IndexCount.lean`.

Prove the free-line two-dimensional blocks and point rank-one blocks of Lemma
6.5, including fixed-zero and fixed-one cases in positive spaces. The block
decompositions must be proved exhaustive and orthogonal.

Let `N(S,T) = |S| + |T|`. Prove Lemma 6.6 with an explicit constant:

```text
‖Π⁻_v N - N Π⁻_v‖ ≤ C_index * sqrt(p) * (1 + q*r).
```

Use the binomial second moment of the subset coefficients of `z_F`. Prove the
resolvent identity for `D = (I + N/k)⁻¹`, then derive (6.5)-(6.6), with
`E_v = Π⁺_v(B+C) - (B+C)Π⁻_v`:

```text
‖Γ ∘ Δ_v‖ / ‖Γ‖ ≤ ‖E_v D‖ / ‖Γ‖ + ‖Π⁻_v N - N Π⁻_v‖ / k.
```

Acceptance: the denominator is reduced to the weighted counting estimate, without
an unnecessary bound on `‖B+C‖` that would lose the exponent.

### L5. Cancellation and weighted counting

Suggested modules: `Lower/Cancellation.lean`, `Lower/QueryBound.lean`.

Prove the generic weighted-counting inequality of Lemma 6.7 upstream: local maps
with orthogonal targets and source-coordinate supports yield a per-coordinate
sum of squared local norms. Then prove the exact cancellation identities
(6.8)-(6.9) of Lemma 6.8.

Split Lemma 6.9 into separately named cases: queries at the planted point, at the
planted line, at other points on that line, at other lines through the planted
point, and outside these neighborhoods. Keep each local operator estimate separate
from its incidence multiplicity count. Prove the zero contributions as well.
Use partial-matching contractions for endpoint terms.

The target is a concrete `C_count` such that, for every vector `f`,

```text
‖E_v f‖² ≤ C_count * Σ_(S,T) (1 + q*p²*(|S|+|T|))² * |f(S,T)|².
```

The bound `D(S,T)*(1 + q*p²*(|S|+|T|)) ≤ 2` then gives a uniform bound on
`‖E_v D‖`. This is the largest problem-specific proof obligation in the lower
bound. Test the exact local identities on a small finite field during development;
numerical tests are diagnostics, not substitutes for the norm and counting proofs.

### L6. Operational bound and every sufficiently large vertex count

Suggested module: `Lower/Main.lean`.

1. Prove the rectangular adversary wrapper for Lemma 2.10 and apply it to `Γ`.
   Connect the positive/negative promise to the total graph-collision function.
   Do not stop at a lower bound on an abstract matrix ratio.
2. Replace the paper's `p = q^(-7/8+o(1))` shortcut with explicit estimates proving
   `q*p^(5/2)*(1+q*r) ≤ C/(q*sqrt(log q))`. A coarser eventual bound such as
   `p ≤ q^(-5/6)` suffices once the remaining logarithmic inequality is proved.
   Extract a concrete threshold and combine all constants.
3. Obtain the finite-field endpoint, quantified over all finite workspaces and
   correct decision algorithms, and its `Q₂` corollary.
4. For every large `n`, choose a power of two `q` with `2q² ≤ n < 8q²`, use a
   field of that order, add isolated vertices, and relabel to `Fin n`. Prove the
   comparison of `q*sqrt(log q)` and `sqrt(n*log n)` explicitly.

Acceptance: Theorem 6.1 and the all-large-`n` Theorem 1.2, with actual quantum-query
statements, positive constants, and no restriction to a subsequence of `n`.

## 5. Upper-bound track

Primary sources: [Section 4, pp. 21-31](https://arxiv.org/pdf/2611.05356v1#page=21)
and [Appendices A-C, pp. 46-49](https://arxiv.org/pdf/2611.05356v1#page=46).
Also use the algebraic comparison and thresholding lemmas from Section 3.

### U1. Executable subroutine contracts and quantum primitives

Suggested problem module: `Upper/Contracts.lean`; reusable primitive extensions
belong upstream.

Give each test a fixed integer budget and an error parameter. It must accept
positive inputs with the stated probability even when a supplied volume/count
bound fails; rejection is promised only for negative inputs satisfying that bound.
An acceptance caused by an excessive count or a timeout need not return an edge.
For reductions, represent termination with a decision or return of a residual
subgraph, and prove that a collision is detected or preserved.

Implement Lemmas 2.4 and 2.5, with empty sets and zero counts handled explicitly.
For conditional sampling claims, prove correctness conditional on the prior
transcript, with fresh randomness for each call. Derive unconditional error bounds
afterwards; do not assume independence between an earlier random graph and later
statistics without conditioning.

Address the MNRS interface early. In the pinned library, `WalkSetup` stores a fixed
stationary vector and discriminant, and `WalkOK` requires exact preparation and
marking. Appendix B uses an input-dependent marked-list space and approximate
implementations. Either separate the analytical chain data from the compiled
routines, or prove that changing those analytical fields leaves the compiled
algorithm unchanged. Embed the analysis in a workspace on known labels and prove
the relevant invariant subspace. Add the hybrid argument transferring ideal
preparation, update, and check guarantees to their implementations, with explicit
precision and error accumulation. Choosing a walk algorithm from the unknown
marked set would be an invalid query-model shortcut.

Acceptance: usable, proved APIs for counting, classical marked samples, coherent
marked preparation, combining promise tests, and adaptive fixed-budget execution.

### U2. The three collision tests

Suggested modules: `Upper/CoverTest.lean`, `Upper/BipartiteTest.lean`.

| Paper result | Construction and proof obligations | Query scale before logarithmic factors |
| --- | --- | --- |
| Lemma 2.7 / Algorithm 11 | Group cover vertices by degree, count marked vertices, apply the excess-count test, then amplify marked-vertex sampling followed by neighbor search. Include `b = 0` and an empty cover. | `sqrt(|U|) + sqrt(b)` |
| Lemma 2.8 / Algorithm 12 | Walk on ordered lists of marked vertices with replacement; prove refresh-chain gap `1/s`, accepting mass at least `s/(3*rhat)`, setup/update costs, and the coherent error analysis. Treat `r = 0`, `r = 1`, and both clamped choices of `s` separately. | `sqrt(a) + sqrt(b) + (a²*b*k)^(1/6)` |
| Lemma 2.9 | Copy all vertices to one side and the cover to the other, then apply the bipartite test and query simulation. | `sqrt(n) * (1+k)^(1/6)` |

The list walk is a product refresh chain, not a Johnson walk on distinct subsets.
This permits a direct product-space spectral-gap proof. Prove that every routine
uses only known graph data, recorded estimates, and the oracle queries charged to
its budget.

Acceptance: concrete algorithms and all-positive / promised-negative correctness
theorems for the three tests, including their explicit query bounds.

### U3. Marked-neighborhood sampling and degree reduction

Suggested modules: `Upper/MarkedSampling.lean`, `Upper/DegreeReduction.lean`.

Prove Lemma 4.1 / Algorithm 5 using independent marked samples, a miss-probability
bound and a union bound. After the neighborhood search, deletion must preserve a
collision unless it was detected. Condition the sampling cost on a good count
estimate and account for failure globally.

Prove Lemma 4.2 / Algorithm 6 with a deterministic upper-bound variable `R`,
`k = ceil((n/d)^(3/2))`, and threshold `R*d/(8n)`. Establish the marked high-degree
count invariant and its contraction, then sum the geometrically changing costs.
The target is `Õ(n^(3/4)/d^(1/4))` and a returned graph of maximum degree at most
`d`. The global cutoff returns **No**, as in the paper: its probability must be
small on positive as well as negative inputs when the internal guarantees hold.

Acceptance: a degree-reduction routine with a worst-case query budget and proved
collision preservation, including the branch where the loop is skipped.

**Decisions (2026-11-12; statements approved at `722ab58`).** Implemented in
`Upper/MarkedSampling.lean` and `Upper/DegreeReduction.lean`; the paper
correspondence records the names and constants.
- Algorithm 5 takes a **declared count bound** `R`, and an estimate above `2R`
  deletes nothing. This replaces conditioning the sampling cost on a good
  estimate: preservation holds even when `R` is wrong, only the neighbour
  guarantee uses it, and the budget holds on every execution.
- Algorithm 6 has **no global cutoff**, superseding "the global cutoff returns
  **No**, as in the paper" above. Each round passes its invariant bound
  `R_i = n/2^i` as the declared count bound, so every call has a fixed budget.
  Algorithm 9's timeout remains a separate U6 obligation.
- Outputs are `Option (Finset V)`: `none` reports a collision (**Yes**), and
  `some D` returns `isolate G D`, the graph with every edge at `D` deleted.
  Isolation composes by union and keeps the vertex labels. The degree guarantee
  is unconditional: it holds for every returned graph on every input, including
  the trivial branches `d ≥ n` and `ε ≥ 1`.
- Constants: `10⁵` for Lemma 4.1, and `10¹⁴` with `(1 + ln(n + 1))³` for
  Lemma 4.2. Neither statement assumes `ε ≤ 1`.
- **Lemma 4.4 moves to U6**, next to Algorithm 9. U4 still establishes the
  marked-count bounds from the degrees before deletions. For piece-sized
  budgets, apply the sampling on the piece's vertex type and transfer the
  queries with `Realizes.reindex`.
- Both modules stay in the problems repository.

### U4. Graph partition and least-squares comparison

Suggested modules: `Upper/Partition.lean`, `Upper/LeastSquares.lean`.

- Prove Lemmas C.1-C.2 / Algorithm 13: exact disjoint edge lists, comparable degrees
  on both sides, `γ = 32*(log₂ n)²`, and `O((log n)³)` nonempty pieces. Formalize
  trimming charges and termination by a decreasing edge count. Edges trimmed from
  a candidate remain available for later pieces.
- Derive marked-count bounds from the degree lower bounds **before** deletions.
  Fix the side labels thereafter; their marks do not change even though their
  degrees can decrease. Do not assert that a minimum-degree bound survives deletion.
- Prove the double-counting identity and Lemma 3.3 for the objective
  `ψ_z(S) = Σ_u ℓ_u(S)² - 2 Σ_(v∈S) z_v`. Choose a minimizer over a finite feasible
  family, with deterministic tie-breaking if needed. The marked set is a proof
  witness for feasibility, not data available to the algorithm.
- Prove the deterministic threshold bounds of Lemma 3.2, then prove Lemma 4.3 by
  replacing one side of the minimizer at a time. Its retained
  volume bound is `a*τA + b*τB + 4*sqrt(a*b*p*η)` and its outside-cover bound on
  negative inputs is `4*p*η*(dA*b/τA² + dB*a/τB²)`.

Acceptance: query-free graph operations and deterministic inequalities are proved
separately from the sampling and quantum realization proofs.

**Decisions (2026-11-12).** The user approved the eight U4 statements (`6d25b41`,
with the docstring correction `fd48475`; review `GRAPHCOLLISION-U4-REVIEW.md`):

- Pieces are **exact edge lists** `Fin j → Finset (Sym2 V)` with graph `edgeGraph`,
  nonempty, pairwise disjoint, with union exactly the edge set; the sides are
  disjoint, and the recorded degree bounds are attained maxima (`IsPiece`).
- Constants: `γ = 8 (⌊log₂ n⌋ + 1)²` (at most `32 (log₂ n)²` for `n ≥ 2`) and at
  most `4 (⌊log₂ n⌋ + 1)³` pieces, superseding `γ = 32*(log₂ n)²` above.
- Lemma C.1 is stated on `pieceSide F A` (the vertices of positive degree), with
  `m ≤ a d_A ≤ γ m` and counts `|M ∩ pieceSide F A| ≤ a · min(1, γℓ/m)`; it
  assumes a loopless edge list. Later steps capture `pieceSide` when a piece is
  created and keep those labels after deletions.
- The minimizer `psiMin` is a fixed choice over the sets `S ⊆ A ∪ B` within the
  count bounds, a function of known data and the estimates only.
- Lemma 4.3 assumes `|e_v| ≤ η` only on `A ∪ B` and drops the edge count `m`;
  no nonnegativity hypotheses on `p`, `η`.
- Lemma 3.2 stays; both modules stay in the problems repository.

### U5. Extraction and simultaneous estimates

Suggested modules: `Upper/Extraction.lean`, `Upper/Estimation.lean`.

Prove Lemma 4.5 / Algorithm 7 in two parts. The combinatorial part specifies the
sorted row, longest eligible prefix, recorded edge list, and exceptional set `E_u`.
Use the harmonic-sum estimate to prove

```text
Σ_(w∈M∩E_u) c_uw ≤ δ
Σ_(w∈M\E_u) c_uw² ≤ 2*sA*θA*dA = vA.
```

The algorithmic part applies the bipartite test to each recorded graph and combines
their **squared** costs using Lemma 2.5 and disjointness of extracted edges. Prove
monotonicity of the coefficient bounds under all subsequent edge deletions,
including extraction on the opposite side.

Prove Lemma 4.6 / Algorithm 8 using fresh batches of marked samples: Chebyshev for
the nonexceptional part, Markov for the nonnegative exceptional contribution, and
median amplification followed by a union bound over rows. The exceptional sets
are analysis objects; the algorithm does not compute them. Include the count
normalization error and the required hypothesis `0 < v ≤ δ²`.

Acceptance: simultaneous `O(δ)` accuracy and its query cost, with explicit
constants and all independence/error assumptions discharged.

**Decisions (2026-11-13).** The user approved the four U5 statements (`4d69d59`,
with the docstring corrections `980d42b`; review `GRAPHCOLLISION-U5-REVIEW.md`):

- Algorithm 7 is known-data graph surgery (`extractOut`, rows of `A` in a fixed
  order, edge lists with `edgeGraph`) plus one test. The test's positive promise is
  "`G` has a collision and the retained graph has none", which suffices for
  "detected or survives"; it is the library's promise OR of bipartite tests on the
  recorded graphs, and its budget holds on every execution.
- The invariant `SparseRow` is stated over all sets of large columns (equivalent to
  the paper's prefixes) and survives arbitrary edge deletion (`SparseRow.mono`);
  (4.2) is the separate deterministic lemma `rowSplit_of_sparseRow`, the interface
  U6 needs.
- Lemma 4.6 has an abstract finite outcome type with an estimate map, both fixed
  before the input, and a declared count bound `R` (an estimate above `2R` returns
  zero); U6 uses `R = a·p`.
- Constants: `T = s_A θ_A d_A/(1 + ln n)`, `s_A > 0`, accuracy `26 δ` (U6 uses
  `η = 26 δ` and absorbs the factor into its parameter constants), `10²²` with
  `(1 + ln(n + 1))⁵` for extraction, `10⁵` for estimation.
- Both modules stay in the problems repository; no library change.

### U6. Piece reduction and repeated volume reduction

Suggested modules: `Upper/PieceReduction.lean`, `Upper/VolumeReduction.lean`.

Compose U2-U5 to prove Lemma 4.7 / Algorithm 9. Keep all parameters symbolic at
first, and preserve the exact cost expression from the lemma. This routine returns
**Yes** on timeout: its promised budget is justified only on negative inputs
satisfying the current count bounds. This is a different contract from Algorithm 6.

For Lemma 4.8 / Algorithm 10 use

```text
T = max(n^(13/22)*d^(3/22), n^(1/2)*d^(1/3))
t = K0 * log₂(2n)^10 * T
s = (n*d)^(3/2) / t³
```

First handle `t ≥ sqrt(n*d)` by the direct cover test. In the iterative branch,
start with `ℓ = n*d`, directly search pieces with at most `t²` edges, and use (4.4)
on each other piece:

```text
p = min(1, γ*ℓ/m)
τA = ℓ/(32*j*a)             τB = ℓ/(32*j*b)
δ = c0*ℓ*t²/(j²*γ²*a*b)
θA = a*sqrt(p)/t            θB = b*sqrt(p)/t
sA = s*sqrt(b/a)            sB = s*sqrt(a/b)
```

Here `c0 > 0` is chosen sufficiently small; it is unrelated to the lower-bound
constants. Prove all call preconditions, especially `sA,sB ≥ 1` and
`vA,vB ≤ δ²`, before invoking the reduction theorem. Prove retained volume at most
`ℓ/(4j)` per piece, total volume at most `ℓ/4`, and validity of the next declared
bound `ℓ/2`. Use an explicit bounded recursion for the number of rounds.

Reduce the cost calculation to

```text
t + sqrt(n*d)*s^(-1/3) + sqrt(n*d/s) + n^(3/2)*d/t² + s*n⁵/t⁷.
```

Prove each term is within the final budget, including all logarithmic factors and
integer rounding. Allocate error over every possible call using a deterministic
upper bound on the number of rounds, pieces, samples, and quantum operations.

Acceptance: the full low-degree bound
`Õ(min(sqrt(n*d), max(n^(13/22)*d^(3/22), n^(1/2)*d^(1/3))))`, with bounded error
on all inputs and a worst-case query limit.

**Decisions (2026-11-13).** The user approved the four U6 statements (`917aae0`,
with the documentation corrections `79a8bc9`, after two statement reviews that
are not part of this repository):

- **The sharp (4.3).** The rendered (4.3) has `√(a|M ∩ A|)·v/δ²`. U5's
  `estimateBudget` (`√(aRv/δ²)`) is valid but too weak for Lemma 4.8, so
  `sharpEstimateBudget` and `exists_estimateSums_sharp` are added to
  `Upper/Estimation.lean`, reusing U5's program and accuracy proof with a sharper
  budget argument; the audited definition and theorem are unchanged.
- **No timeouts** in Algorithms 9 and 10, replacing the plan above: every call has a
  fixed budget on every execution. Round counts and round budgets are fixed from
  known data and hold even when the marked-volume invariant fails.
- **Lemma 4.4 with declared counts** (`exists_sampleSides`), obtained for pieces from
  `piece_bounds` on the original active side sets, before deletions; instantiated in
  Algorithm 9 with total error `2ε/7`.
- **Ambient `√n`** in the sampling terms and in the outside-cover test (cover padded to
  size `n`), absorbed by `t ≥ √n`; no reindexing.
- **Lemma 4.7** (`exists_reduceVolume`): output `Option (Finset (Sym2 V))` with the
  subset guarantee on the support, "detected or survives" on every positive input,
  the retained-volume bound `a τ_A + b τ_B + 4 √(26 a b p δ)` on negative inputs within
  the count bounds, `reduceBudget` the exact seven-call sum, `η = 26 δ`,
  `c_0 = 104`; hypotheses `d_A, d_B ≥ 1`, `p ≥ 0`, positive parameters,
  `v_A, v_B ≤ δ²`.
- **Lemma 4.8** (`exists_lowDegree`): `lowDegBudget = ⌈10³² min(√(nd), T)
  (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉`, disjoint sides, no `d ≤ n` or `ε ≤ 1` hypothesis;
  internally `t = 64 (1 + ln(n + 1))³ T`, `c = 1/2000`. Empty graphs, `d = 0` and
  `ε ≥ 1` are handled separately.
- **Two loops**, GC-U6A then GC-U6B; the axiom audit is extended as each finishes
  (`Upper/PieceReduction` and its results after GC-U6A, `Upper/VolumeReduction` after
  GC-U6B).
- Both modules stay in the problems repository; no library change.

### U7. Balance parameters and export Theorem 1.1

Suggested modules: `Upper/Parameters.lean`, `Upper/Main.lean`.

Compose degree reduction, the bipartite reduction to `2n` labels, and low-degree
collision testing. Choose `d = ceil(n^(7/17))` and prove its admissibility and
constant-factor rounding bounds. The exponent checks are

```text
3/4 - (7/17)/4         = 11/17
13/22 + (7/17)*(3/22) = 11/17
1/2 + (7/17)/3        = 65/102 < 11/17.
```

Charge the copied-label reduction correctly, use error at most `1/6` for each main
stage, and obtain error at most `1/3` overall. Add finite repetition/majority for
the high-probability endpoint and expose the oracle-model corollaries.

Acceptance: an actual finite-workspace algorithm and the uniform upper bound for
all known graphs. No hypothetical sampler, walk, reduction, or algorithm-cost
contract remains as an endpoint hypothesis.

**Decisions (2026-11-14).** The user approved the seven U7 statements (`19029fb`,
with the documentation correction `855e380`, after two statement reviews that
are not part of this repository):

- **The statement set:** `exists_upper` (the outcome law), `theorem_1_1` (an
  algorithm on a finite workspace with error `ε` on every input),
  `theorem_1_1_boundedErrorQQuery` and `theorem_1_1_real` (`Q₂`, also with the
  explicit constant `3·10³⁹` and no threshold on `n`), `theorem_1_1_xor` and
  `theorem_1_1_xorQQuery` (twice the budget), `theorem_1_1_high_probability`
  (error `n^{-a}`).
- **Constants:** `upperBudget n ε = ⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉`,
  `highProbBudget n a = ⌈10³⁹ (a + 1) n^{11/17} (1 + ln(n + 1))²¹⌉`; no optimization.
- **Any finite vertex type**, with the `Fin n` form restated in the endpoint checks.
- **High probability through `ε`**, replacing the repetition and majority vote above:
  every subroutine already costs `1 + ln(1/ε)`. `n ≤ 1` is exact (no edge), and
  `ε ≥ 1` is handled before any logarithmic estimate.
- **One module**, `Upper/Main.lean` (not `Upper/Parameters.lean` + `Upper/Main.lean`),
  with separate private lemmas for correctness and cost.
- **The construction:** `d = ⌈n^{7/17}⌉` and error `ε/2` per stage (instead of `1/6`);
  the low-degree stage runs on the sanitized residual graph
  `isolate G (D ∪ highDegree (isolate G D) d)`, which has every degree at most `d` on
  every branch and equals `isolate G D` on the support of degree reduction, through the
  double cover and `Realizes.reindex Prod.fst`.
- **One loop**, GC-U7, which also extends the axiom audit to `Upper/Main` (seven pins),
  restates the endpoints, and updates the correspondence, this plan and the README.

## 6. Order of implementation and dependencies

Start with common definitions and small integration proofs, then prioritize the
lower bound as the first complete endpoint: its generic adversary theorem is
already available, while the upper bound needs more execution machinery.
Exercise the upper-bound walk and
promise-test interfaces early, because they can require upstream API changes.
The two proof tracks share definitions and validation infrastructure but neither
depends on completion of the other.

```mermaid
flowchart TD
  G[Shared graph definitions and reductions] --> L1[L1: Incidence and parameters]
  L1 --> L2[L2: Distributions and bases]
  L2 --> L3[L3: Adversary and numerator]
  L3 --> L4[L4: Query blocks and commutator]
  L4 --> L5[L5: Cancellation and counting]
  L5 --> L6[L6: Query lower bounds and padding]
  G --> U1[U1: Primitive contracts and execution]
  U1 --> U2[U2: Collision tests]
  U2 --> U3[U3: Degree reduction]
  G --> U4[U4: Partition and comparison]
  U2 --> U5[U5: Extraction and estimates]
  U3 --> U5
  U4 --> U6[U6: Iterated volume reduction]
  U5 --> U6
  U3 --> U7[U7: Full upper bound]
  U6 --> U7
```

Recommended review checkpoints:

1. **Project skeleton and model:** add the Lake target, common definitions,
   elementary graph proofs, and check files. Compile small uses of the rectangular
   adversary bridge and of the proposed marked-list walk interface.
2. **Lower-bound representation:** finish L1-L3 and review the support types,
   weighted basis normalizations, and explicit numerator.
3. **Lower-bound completion:** finish L4-L6, then audit both finite-field and
   all-large-`n` endpoints before advertising the result in the README.
4. **Upper-bound foundations:** finish U1-U2 with operational implementations.
   A proof conditional on a bundle of subroutine specifications is only intermediate.
5. **Upper-bound combinatorics:** finish U3-U5; retain separate cost and correctness
   theorems so that the final composition can be reviewed locally.
6. **Upper-bound completion:** finish U6-U7, choose explicit constants/log powers,
   and audit the bounded-error and high-probability endpoints.

If a paper step needs repair, keep the precise obligation visible, prove the repair,
and document whether the statement or only the proof changed. Do not replace an
unresolved lemma with an axiom or silently weaken the endpoint.

## 7. Files, correspondence, and completion checks

Besides the modules proposed above, add:

```text
QuantumQueryProblems/GraphCollision.lean
QuantumQueryProblems/Test/GraphCollisionAxioms.lean
QuantumQueryProblems/Test/GraphCollisionEndpoints.lean
docs/graph-collision/PAPER_CORRESPONDENCE.md
```

Register `GraphCollision` with the same Lean options as the other problem targets,
include it in `defaultTargets`, and ensure its check modules are included in the
default check build. Explicit imports in `QuantumQueryProblemsChecks.lean` make
that inclusion easy to see. The existing CI loop already runs every test file
directly with `--trust=0`; extend it only if the chosen structure needs more checks.

The correspondence should map every required result to the milestones above:

| Paper | Planned location |
| --- | --- |
| Definition 2.1; Lemmas 2.2-2.3 | Shared graph layer |
| Lemmas 2.4-2.6; Appendix A | U1 and upstream primitive/walk extensions |
| Lemmas 2.7-2.9; Appendix B | U2 |
| Lemma 2.10 | Upstream rectangular adversary wrapper, used by L6 |
| Lemmas 3.2-3.3; Lemma 4.3 | U4 |
| Lemmas 4.1-4.2; Algorithms 5-6 | U3 |
| Lemma 4.4 | U6 (with Algorithm 9): marked sampling applied to partition pieces, count bounds from U4 |
| Lemmas 4.5-4.6; Algorithms 7-8 | U5 |
| Lemmas 4.7-4.8; Algorithms 9-10 | U6 |
| Section 4.3; Theorem 1.1 | U7 |
| Lemmas C.1-C.2; Algorithm 13 | U4 |
| Section 6 graph construction and (6.1) | L1 |
| Lemma 6.2 | L2 |
| Lemmas 6.3-6.4; (6.2)-(6.4) | L3 |
| Lemmas 6.5-6.6; (6.5)-(6.7) | L4 |
| Lemmas 6.7-6.9; (6.8)-(6.9) | L5, with generic weighted counting upstream |
| Theorems 6.1 and 1.2 | L6 |

Classify entries using the existing correspondence conventions: as in the paper,
explicit constant, change of statement, and change of proof. Record natural versus
base-two logarithms, oracle simulations, finite thresholds, and the exact meaning
of high probability.

For each completed milestone:

- Compile the touched modules and their new checks. Use semantic small examples for
  graph constructions and local operator identities when they can catch a real
  representation error.
- Extend `#audit_axioms_of_modules` to every new module, with pins on the main
  intermediate results and endpoints. Only `propext`, `Classical.choice`, and
  `Quot.sound` are allowed transitively; `sorryAx` and unproved primitive contracts
  are unacceptable.
- Restate endpoint types in full in `GraphCollisionEndpoints.lean`, including
  constants, thresholds, error bounds, oracle model, and workspace quantifiers.
  Check that the upper algorithm is chosen before the unknown input, and that the
  lower graph is chosen before the adversarial algorithm.
- Confirm that the lower-bound promise embeds into the total problem, the upper
  bound holds for every graph/input, and all-large-`n` padding is actually proved.

Final validation, once the implementation exists:

```sh
lake build GraphCollision
lake env lean --trust=0 QuantumQueryProblems/Test/GraphCollisionAxioms.lean
lake env lean --trust=0 QuantumQueryProblems/Test/GraphCollisionEndpoints.lean
lake build
```

Completion means both operational bounds, their explicit finite inequalities and
paper correspondence, passing axiom and endpoint checks, and a reproducible full
build from the committed dependency pins. A matrix estimate alone, an exponent
calculation alone, or an upper bound assuming the needed quantum subroutines is
not the completed formalization.
