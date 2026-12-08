# Triangle finding in Lean: the headline theorems

**Papers:**
- [CGZ] Arjan Cornelissen, Amin Shiraz Gilani and Xingyu Zhou, *A Quantum Lower Bound for Triangle
  Finding*,
  [arXiv:2611.06751](https://arxiv.org/abs/2611.06751) (v1).
- [CLM] Titouan Carette, Mathieu Laurière and Frédéric Magniez, *Extended Learning Graphs for
  Triangle Finding*,
  STACS 2017, [arXiv:1609.07786](https://arxiv.org/abs/1609.07786) (v2).

The detection lower bound also uses the search-to-decision reduction for triangles of [CGP26]
Arjan Cornelissen, Amin Shiraz Gilani and Subhasree Patro, *Quantum algorithms for path and cycle
containment problems*, APPROX/RANDOM 2026, [arXiv:2605.09017](https://arxiv.org/abs/2605.09017)
(v2). [CGZ] cite it, in the conference version, as Lemma 23; in arXiv v2 the reduction is
Lemma 3.4.

Triangle finding asks for three pairwise adjacent vertices in an `N`-vertex graph that an algorithm
can only query, one pair of vertices at a time. Triangle detection asks only whether such vertices
exist. [CLM] give a quantum algorithm with `O(N^{5/4})` queries, without the logarithmic factors of
earlier algorithms. [CGZ] prove that `Ω(N^{13/12})` queries are necessary, the first lower bound
above the linear one, and state the same bound for detecting a triangle and, more generally, any
fixed connected non-bipartite graph. This page shows the Lean statements
of these results and explains how to read them. You do not need to read any Lean proofs. Lean's
kernel checks those, so what matters is whether the *statements* say what the papers say. With the
reading guide below, you can compare each statement with the papers in a few minutes. At the end we
explain how to confirm that the proofs are complete.

| Paper | Lean theorem (namespace `QuantumQueryProblems.Triangle`) |
| --- | --- |
| [CGZ] Theorem 1.1: finding a triangle needs `Ω(N^{13/12})` queries | [`Lower.theorem_1_1`](#theorem-1-finding-a-triangle-cgz-theorem-11) |
| [CGZ] Theorem 5.1 (informally Theorem 1.3): planted triangles in a host graph | [`Lower.theorem_5_1`](#theorem-2-planted-triangles-in-a-host-graph-cgz-theorem-51) |
| [CGZ] page 4, through [CGP26]: detecting a triangle needs `Ω(N^{13/12})` queries | [`Lower.detection_lower`](#theorem-3-detecting-a-triangle-cgz-through-cgp26) |
| [CLM] Theorem 5.1: detecting a triangle with `O(N^{5/4})` queries | [`Upper.detection_upper`](#theorem-4-the-upper-bound-clm-theorem-51) |
| [CGZ] Corollary 1.2: detecting a fixed connected non-bipartite graph needs `Ω(N^{13/12})` queries | [`Lower.corollary_1_2`](#theorem-5-detecting-a-fixed-connected-non-bipartite-subgraph-cgz-corollary-12) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted. The model of quantum
algorithms comes from the `QuantumQueryComplexity` library, which this repository uses as a
dependency; its definitions are quoted in `text` blocks (with comments omitted), with links to the
library's source at the pinned revision. On this page *the library* means that dependency, and
*the formalization* means the Lean files of this repository for the two papers, in
`QuantumQueryProblems/Triangle`.

## How to read the statements

### Graphs and triangles

| Paper | Lean | Meaning |
| --- | --- | --- |
| a graph on `N` vertices | `G : SimpleGraph (Fin N)` | an undirected graph without loops on `Fin N = {0, …, N − 1}`; `G.Adj u v` says that `uv` is an edge |
| the pair of vertices `u, v` | `s(u, v) : Sym2 (Fin N)` | an unordered pair; `s(v, v)` is a diagonal pair |
| the adjacency bit of `u, v` | `adjRead G s(u, v)` | `true` iff `uv` is an edge |
| `G` contains a triangle | `¬ G.CliqueFree 3` | `G` has three pairwise adjacent vertices |
| a valid output of a finder | `IsTriangleOut G o` | `o : Fin N × Fin N × Fin N` lists three pairwise adjacent vertices |
| a correct output of a detector | `IsDetectOut G b` | `b : Bool` is `true` iff `G` contains a triangle |
| `N^{13/12}` | `(N : ℝ) ^ ((13 : ℝ) / 12)` | a real power; Lean writes the conversion of `N` to a real number explicitly |

The input and the two output predicates, from
[Lower/Main.lean](../../QuantumQueryProblems/Triangle/Lower/Main.lean#L49) and
[Lower/Detection.lean](../../QuantumQueryProblems/Triangle/Lower/Detection.lean#L33):

```lean
noncomputable def adjRead {N : ℕ} (G : SimpleGraph (Fin N)) : Sym2 (Fin N) → Bool := fun e => by
  classical exact decide (e ∈ G.edgeSet)
```

```lean
def IsTriangleOut {N : ℕ} (G : SimpleGraph (Fin N)) (o : Fin N × Fin N × Fin N) : Prop :=
  G.Adj o.1 o.2.1 ∧ G.Adj o.2.1 o.2.2 ∧ G.Adj o.1 o.2.2
```

```lean
def IsDetectOut {N : ℕ} (G : SimpleGraph (Fin N)) (b : Bool) : Prop :=
  b = true ↔ ¬ G.CliqueFree 3
```

`adjRead G` is the input string: one bit for each unordered pair of vertices. The bit of `s(u, v)`
is `true` exactly when `uv` is an edge, and the bit of a diagonal pair `s(v, v)` is `false`, since a
simple graph has no loops (`adjRead_mk` and `adjRead_diag` in this folder's
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)). The word `classical` only makes
membership in the edge set decidable; it does not change the value.
Mathlib's [`G.CliqueFree 3`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Clique.html#SimpleGraph.CliqueFree)
says that `G` has no 3-clique, so `¬ G.CliqueFree 3` says that `G` has three pairwise adjacent
vertices (`has_triangle_iff`), which is the case exactly when some output is valid
(`has_triangle_iff_exists_out`). Since adjacency is irreflexive, the three vertices of a valid output
are distinct; they may be listed in any order, and any triangle of `G` counts. The same files
also declare classical instances `DecidablePred (IsTriangleOut G)` and `DecidablePred (IsDetectOut G)`,
which are needed only to sum probabilities over the outputs that satisfy a predicate.

For example, on the complete graph `K₃ = ⊤` and on the empty graph `⊥` with three vertices:

```lean
example : IsTriangleOut (⊤ : SimpleGraph (Fin 3)) (2, 0, 1) := by simp [IsTriangleOut]

example : ¬ IsTriangleOut (⊤ : SimpleGraph (Fin 3)) (0, 0, 1) := by simp [IsTriangleOut]
```

```lean
example : IsDetectOut (⊤ : SimpleGraph (Fin 3)) true := by
  simpa [IsDetectOut] using (has_triangle_iff ⊤).mpr ⟨0, 1, 2, by decide, by decide, by decide⟩

example : IsDetectOut (⊥ : SimpleGraph (Fin 3)) false := by simp [IsDetectOut]
```

The examples are checked in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean).

### Algorithms

A quantum query algorithm is a `QAlg ι σ O W`
([Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L55),
[Quantum/Oracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Oracle.lean#L50)):

```text
abbrev QBasis (ι σ W : Type*) : Type _ := Option ι × Option σ × W

structure QAlg (ι σ O W : Type) [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [Fintype W] [DecidableEq W] where
  init : QBasis ι σ W → ℂ
  init_isQState : IsQState init
  step : ℕ → Matrix (QBasis ι σ W) (QBasis ι σ W) ℂ
  step_unitary : ∀ t, step t ∈ Matrix.unitaryGroup (QBasis ι σ W) ℂ
  readout : QBasis ι σ W → O
```

The state space has a basis indexed by triples: a query index in `ι` (`none` means no query), an
answer register (`none` means blank), and a workspace `W`, which may be any finite type. An
algorithm fixes a unit initial vector `init`, unitaries `step t` (`step 0` before the first query,
`step t` after the `t`-th), and a `readout` that turns the measured basis state into an output of
type `O`. The final measurement is in the basis of `QBasis`; a measurement in another basis can be
folded into the last unitary. Nothing in a `QAlg` depends on the input. For graphs, `ι` is
`Sym2 (Fin N)`, the answers are bits (`σ = Bool`), and the output type is `Fin N × Fin N × Fin N`
for a finder and `Bool` for a detector.

**The XOR oracle.** Most statements on this page use the XOR (bit) oracle
([Quantum/XorOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/XorOracle.lean#L43)):

```text
def optXor : Option Bool → Option Bool → Option Bool
  | some b, some c => some (xor b c)
  | t, _ => t

def xorOracleMap (a : ι → Bool) : QBasis ι Bool W → QBasis ι Bool W
  | (none, t, w) => (none, t, w)
  | (some i, t, w) => (some i, optXor t (some (a i)), w)

def xorState (A : QAlg ι Bool O W) (a : ι → Bool) :
    ℕ → (QBasis ι Bool W → ℂ)
  | 0 => A.step 0 *ᵥ A.init
  | t + 1 => A.step (t + 1) *ᵥ (xorOracleMat a *ᵥ xorState A a t)
```

On query index `i`, the oracle XORs the input bit `a i` into the answer bit; it leaves a blank answer
and an idle query alone (`xorOracleMap_some`, `xorOracleMap_none`, `optXor_cases`). `xorOracleMat a`
is the permutation matrix of `xorOracleMap a` (`xorOracleMat_unfold`), and `xorState A a t` is the
state after `t` queries on input `a` (`xorState_succ_unfold`). Only queries are counted; the
unitaries between them are free.

**Success.** An algorithm succeeds when its output is valid for its input
([Quantum/JointState/Success.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/JointState/Success.lean#L39),
[Quantum/Relation.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Relation.lean#L27),
[Quantum/Measurement.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Measurement.lean#L40)):

```text
def xorSuccessProbOn (A : QAlg ι Bool O W) (q : ℕ) (read : X → ι → Bool) (Good : X → O → Prop)
    [∀ x, DecidablePred (Good x)] (x : X) : ℝ :=
  goodProb A.readout (Good x) (xorState A (read x) q)

def goodProb (rd : H → O) (G : O → Prop) [DecidablePred G] (ψ : H → ℂ) : ℝ :=
  qProb (fun h => decide (G (rd h))) ψ true

def qProb (p : H → O) (ψ : H → ℂ) (o : O) : ℝ :=
  ∑ h, if p h = o then Complex.normSq (ψ h) else 0
```

`xorSuccessProbOn A q read Good x` is the total squared amplitude, after `q` queries to the string
`read x`, on basis states whose readout `o` satisfies `Good x o` (`xorSuccessProbOn_unfold`). In the
theorems, `x` is a graph `G`, `read` is `adjRead`, and `Good` is `IsTriangleOut` or `IsDetectOut`.

**The value oracle.** The companion statements use the library's value oracle instead
([Quantum/Oracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Oracle.lean#L56),
[Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L72),
[Quantum/Relation.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Relation.lean#L80)):

```text
def oracleMap (a : ι → σ) : QBasis ι σ W → QBasis ι σ W
  | (none, t, w) => (none, t, w)
  | (some i, t, w) => (some i, Equiv.swap none (some (a i)) t, w)

def state (A : QAlg ι σ O W) (a : ι → σ) : ℕ → (QBasis ι σ W → ℂ)
  | 0 => A.step 0 *ᵥ A.init
  | t + 1 => A.step (t + 1) *ᵥ (oracleMat a *ᵥ A.state a t)

def successProbOn (A : QAlg ι σ O W) (q : ℕ) (read : X → ι → σ) (Good : X → O → Prop)
    [∀ x, DecidablePred (Good x)] (x : X) : ℝ :=
  goodProb A.readout (Good x) (A.state (read x) q)
```

A value query swaps a blank answer with the answer `a i` (`oracleMap_some`, `state_succ_unfold`,
`successProbOn_unfold`). The library simulates one value query with two XOR queries
(`QAlg.simToXor`), so each value-oracle lower bound below is the XOR lower bound with `t` replaced by
`2t`. In the other direction, a value-oracle algorithm gives an XOR algorithm with twice as many
queries.

**The phase oracle.** [CGZ] state their model with a one-qubit phase register `b` and the query
`O_x|e, b⟩|w⟩ = (−1)^{b x_e}|e, b⟩|w⟩` (their (3.1)). The library defines a phase oracle on its basis
`QBasis`, which has, in addition, an idle index and a blank answer, with the phase on
`(some i, some true, w)` and `1` elsewhere
([Quantum/JointState/Oracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/JointState/Oracle.lean#L168)):

```text
def phaseSign (a : ι → Bool) : QBasis ι Bool W → ℂ
  | (some i, some true, _) => if a i then -1 else 1
  | _ => 1
```

The phase oracle `phaseOracleMat a` is the diagonal matrix with these entries, and the XOR oracle is
the phase oracle conjugated by a Hadamard gate `hadAns` on the answer bit:
`xorOracleMat a = hadAns * phaseOracleMat a * hadAns` (`phaseSign_some_true`,
`xor_is_hadamard_phase`). [CGZ] say the same: their query "is the usual bit oracle conjugated by a
Hadamard on the phase register, so it has the same query cost". An algorithm of [CGZ]'s form
therefore becomes a `QAlg` with the XOR oracle and the same number of queries, by putting the
Hadamards into the unitaries `step t`. This last step is an observation about the two models, not
a Lean theorem.

**The standard model.** Some statements use the library's standard model instead. It has the
textbook basis: a query index, an answer bit and a workspace, with no idle index and no blank
answer
([Quantum/PlainOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/PlainOracle.lean#L47)):

```text
abbrev PBasis (ι W : Type) : Type := ι × Bool × W

def plainOracleMap (a : ι → Bool) (p : PBasis ι W) : PBasis ι W :=
  (p.1, xor p.2.1 (a p.1), p.2.2)

structure PAlg (ι O W : Type) [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] where
  init : PBasis ι W → ℂ
  init_isQState : IsQState init
  step : ℕ → Matrix (PBasis ι W) (PBasis ι W) ℂ
  step_unitary : ∀ t, step t ∈ Matrix.unitaryGroup (PBasis ι W) ℂ
  readout : PBasis ι W → O

def state (A : PAlg ι O W) (a : ι → Bool) : ℕ → (PBasis ι W → ℂ)
  | 0 => A.step 0 *ᵥ A.init
  | t + 1 => A.step (t + 1) *ᵥ (plainOracleMat a *ᵥ A.state a t)
```

A query maps `|i, b, w⟩` to `|i, b ⊕ a i, w⟩` (`plainOracleMap_unfold`, `plainState_succ_unfold`).
The query indices are the pairs of distinct vertices, read from the graph by `offRead`
([Upper/PlainEndpoints.lean](../../QuantumQueryProblems/Triangle/Upper/PlainEndpoints.lean#L37)):

```lean
abbrev OffDiag (N : ℕ) : Type := {e : Sym2 (Fin N) // ¬ e.IsDiag}
```

```lean
noncomputable def offRead {N : ℕ} (G : SimpleGraph (Fin N)) : OffDiag N → Bool :=
  fun e => adjRead G e.1
```

so the input is exactly [CLM]'s string of `N(N − 1)/2` bits (`offRead_unfold`). This is [CLM]'s
model: the usual adjacency oracle, with no idle query and no diagonal pairs. Success is
`goodProb A.readout (Good G) (A.state (offRead G) t)`, as for `xorSuccessProbOn` with `A.state` in
place of `xorState`. With fewer than two vertices there is no pair of distinct vertices, so the
standard model has no basis state and no algorithm (`no_plain_algorithm_below_two`).

**Query complexity.** The detection cost below is a query complexity
([Quantum/XorOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/XorOracle.lean#L159)):

```text
def XorComputesWithErrorOn (A : QAlg ι Bool O W) (q : ℕ)
    (read : X → ι → Bool) (f : X → O) (ε : ℝ) : Prop :=
  ∀ x : X, 1 - ε ≤ qProb A.readout (xorState A (read x) q) (f x)

def XorQueryCounts (read : X → ι → Bool) (f : X → O) (ε : ℝ) : Set ℕ :=
  {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (A : QAlg ι Bool O W), XorComputesWithErrorOn A q read f ε}

noncomputable def xorQQueryOn (read : X → ι → Bool) (f : X → O) (ε : ℝ) : ℕ :=
  sInf (XorQueryCounts read f ε)
```

`xorQQueryOn read f ε` is the least `q` for which some algorithm, on some finite workspace, outputs
`f x` with probability at least `1 − ε` on every input `x` after `q` queries (`xorQQueryOn_unfold`).
It is an `sInf` of a set of natural numbers, and Lean sets `sInf ∅ = 0`; so an upper bound on it
means something only together with the existence of an algorithm, which this page always supplies.
In `∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg …), …` the unnamed binders say that the
workspace `W` is a finite type with decidable equality.

### The shape of the theorems

A **lower bound** has this form:

```text
∀ [N above a threshold] (W : Type) [finite W] (A : QAlg …) (t : ℕ),
  (∀ G, [G is a promised input] → 2/3 ≤ [success probability of A after t queries on G]) →
  [explicit function of N] ≤ t
```

An **upper bound** has this form:

```text
∃ (W : Type) [finite W] (A : QAlg …) (t : ℕ),
  t ≤ [explicit function of N] ∧
  ∀ G, [G is a promised input] → 2/3 ≤ [success probability of A after t queries on G]
```

Check these points when reading one:

1. **Quantifier order.** In a lower bound the algorithm is arbitrary: every finite workspace and
   every `A`. In an upper bound, `W`, `A` and `t` come before the graph, so one algorithm works for
   every graph; it may depend only on `N`.
2. **The algorithm sees the graph only through queries.** This is built into `QAlg`: `init`,
   `step` and `readout` do not mention the input.
3. **Worst case.** Success is required on every promised graph, not on average. Theorem 2 is the
   exception: it bounds an average over a distribution.
4. **The promise.** For finding, the promised graphs are those with a triangle,
   `¬ G.CliqueFree 3`; nothing is required on triangle-free graphs. For detection there is no
   promise: the answer must be correct on every graph.
5. **Numbers.** `t` and `N` are natural numbers; the bounds are real inequalities, with explicit
   casts `(N : ℝ)`. Every division in the bounds, including `2 / 3`, is division of real numbers.

## Theorem 1: finding a triangle ([CGZ] Theorem 1.1)

**Paper.** *Theorem 1.1 (Main result).* The quantum query complexity of the triangle finding
problem is `Ω(N^{13/12})`. The input is an `N`-vertex graph given by queries to its adjacency
matrix, and a search algorithm "has bounded error on a promised class of positive inputs if it
returns a valid solution with probability at least 2/3 on every input in the class. Its output on
an input with no solution is unrestricted" ([CGZ] Section 3.2). The proof (page 35) applies
Theorem 5.1 to the complete tripartite graph `K_{n,n,n}` with `n = ⌊N/3⌋` and leaves the other
vertices isolated.

The theorem,
[Lower/Main.lean](../../QuantumQueryProblems/Triangle/Lower/Main.lean#L230):

```lean
theorem theorem_1_1 (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G o => IsTriangleOut G o) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ≤ t
```

The file declares `variable {n N : ℕ}`, so `N` is an implicit argument.

**Reading it.**
- The hypothesis on the size: `N ≥ 3·10⁸`.
- `A` is any algorithm, on any finite workspace `W`, that queries unordered pairs of vertices with
  the XOR oracle and outputs a triple of vertices. `t` is its number of queries.
- `hA`: on every `N`-vertex graph that contains a triangle, `A` outputs three pairwise adjacent
  vertices with probability at least `2/3`.
- The conclusion: `t ≥ N^{13/12}/50000`. So `t = Ω(N^{13/12})`, with the constant written out.
- The theorem is not vacuous: some XOR algorithm meets `hA` with `t ≤ 2 K_F N^{5/4}`
  (`xor_finder_exists`, from the finder of [Theorem 4](#theorem-4-the-upper-bound-clm-theorem-51)).

**Differences from the paper.**
- *Explicit threshold and constant.* `Ω(N^{13/12})` becomes `t ≥ N^{13/12}/50000` for every
  `N ≥ 3·10⁸`. Below the threshold the theorem says nothing, which an asymptotic statement allows.
  The constant is small: `N^{13/12}/50000 ≤ N` for every `N ≤ 50000¹² ≈ 2.4·10⁵⁶`
  (`finding_bound_at_most_linear`), so the explicit bound exceeds `N` only for astronomically large
  `N`. The theorem is an asymptotic statement with a checked constant.
- *The input model.* [CGZ] work in the adjacency matrix model, where a query names two vertices.
  Lean queries unordered pairs `Sym2 (Fin N)`: the two entries `(u, v)` and `(v, u)` of the matrix
  are one query index, and the diagonal pairs can be queried and read `0`. An
  algorithm that queries ordered pairs is not covered directly. Such an algorithm can be simulated
  at the same cost by computing `s(u, v)` from `(u, v)` before each query and uncomputing it after,
  but that simulation is not formalized.
- *The oracle.* Lean uses the XOR oracle, with an idle query index and a blank answer; [CGZ] use
  the phase oracle. The two are related by Hadamard gates, as explained [above](#algorithms). The
  idle index and the blank answer only give algorithms more freedom, so they do not weaken a lower
  bound; `theorem_1_1_plain` proves this for the standard model.
- *Output and success.* As in the paper: any triangle, in any order, with probability at least
  `2/3` on every graph containing one, and nothing on triangle-free graphs.
- *A stronger form is not stated.* [CGZ]'s proof, and the Lean proof, use the success guarantee only
  on graphs with exactly one triangle: subgraphs of `K_{n,n,n}`, on the first `3n` vertices, in
  the support of the planted distribution. So the bound holds even for algorithms that succeed only
  on graphs with a unique triangle. Lean states only the weaker form above, which is the paper's
  Theorem 1.1.

**Companion statement.** With the value oracle, the bound loses a factor `2`
([Lower/Main.lean](../../QuantumQueryProblems/Triangle/Lower/Main.lean#L287)):

```lean
theorem theorem_1_1_std (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ successProbOn A t adjRead (fun G o => IsTriangleOut G o) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 100000 ≤ t
```

In the standard model of [CLM], with the constant of the XOR model
([Lower/PlainEndpoints.lean](../../QuantumQueryProblems/Triangle/Lower/PlainEndpoints.lean#L83)):

```lean
theorem theorem_1_1_plain {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ goodProb A.readout (fun o => IsTriangleOut G o) (A.state (offRead G) t)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ≤ t
```

`A` queries only the pairs of distinct vertices, with the standard XOR oracle. The proof turns `A`
into an algorithm of the library's model with the same output distribution after every number of
queries (`Plain.PAlg.toXor`), whose queries are then extended to all of `Sym2 (Fin N)`
(`QAlg.restrictIdx`). The extended algorithm never queries a diagonal pair, so it reads exactly what
`A` reads, and `theorem_1_1` applies with the same `t`.

## Theorem 2: planted triangles in a host graph ([CGZ] Theorem 5.1)

**Paper.** Fix a graph `G` known to the algorithm, with `m` edges, maximum degree `Δ` and `M ≥ 1`
triangles. The input is a subgraph of `G`: a bit for each edge of `G`. Under the positive
distribution `μ⁺`, choose a triangle `T` of `G` uniformly, set its edges to one, and sample the other
edges independently with probability `p`, conditioned on `T` being the unique triangle. *Theorem 5.1
(Triangle search in a fixed graph).* There are absolute constants `C₀, C₁ > 0` such that, if

`0 < p ≤ 1/(10√Δ)` and `Δp ≥ C₀ log(2m)`,   (5.1)

then every `t`-query quantum algorithm has average success probability `σ` under `μ⁺` satisfying
`√σ ≤ C₁ (t + 3) Δ^{1/3} / (√M p^{1/6})`   (5.2). Here `σ` is the average probability of finding the
triangle, and `log` is the natural logarithm. Theorem 1.3 of the introduction is an informal version.

The host graph, its edges (the query indices) and its triangles (the candidates), from
[Lower/Graph.lean](../../QuantumQueryProblems/Triangle/Lower/Graph.lean#L36),
[Lower/Distributions.lean](../../QuantumQueryProblems/Triangle/Lower/Distributions.lean#L196) and
[Lower/Verifier.lean](../../QuantumQueryProblems/Triangle/Lower/Verifier.lean#L34):

```lean
abbrev Coord : Type := G.edgeFinset
```

```lean
abbrev Tri : Type := G.cliqueFinset 3
```

```lean
def triEdges (T : Tri G) : Finset (Coord G) :=
  Finset.univ.filter fun i => ∀ v ∈ (i.1 : Sym2 V), v ∈ T.1
```

```lean
def Present (T : Tri G) (x : Coord G → Bool) : Prop := ∀ i ∈ triEdges G T, x i = true
```

```lean
def UniqueTri (T : Tri G) (y : Coord G → Bool) : Prop := ∀ T', Present G T' y ↔ T' = T
```

```lean
def TriOut (y : Coord G → Bool) (o : V × V × V) : Prop :=
  ∃ T : Tri G, Present G T y ∧ T.1 = {o.1, o.2.1, o.2.2}
```

These files declare `variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
[DecidableRel G.Adj]`: the host graph `G` is any graph on a finite vertex type `V`. `Coord G` is the
set of edges of `G`, so an input `x : Coord G → Bool` is a subgraph of `G`, and `Tri G` is the set of
3-cliques of `G`, so `Fintype.card (Tri G)` is `M`. `triEdges G T` is the set of the three edges of
`T`, and `Present G T x` says that all three are in `x`. `UniqueTri G T y` says that `T` is the only
triangle of `G` present in `y`. `TriOut G y o` says that the three vertices listed in `o` are the
vertex set of a triangle present in `y`; as a set equation with the three-element set `T.1`, it
forces the three vertices to be distinct.

The density and the distributions, from
[Lower/Distributions.lean](../../QuantumQueryProblems/Triangle/Lower/Distributions.lean#L47), whose
`variable` line adds `(q : Density)`:

```lean
structure Density where
  /-- The probability of each edge. -/
  p : ℝ
  pos : 0 < p
  le_half : p ≤ 1 / 2
```

```lean
noncomputable def prior : FinDist (Coord G → Bool) := (negCB G q).prior
```

```lean
noncomputable def posDist (T : Tri G) : FinDist (Coord G → Bool) :=
  (prior G q).condOn (UniqueTri G T) (probOf_uniqueTri_pos G q T)
```

```lean
noncomputable def posMix [Nonempty (Tri G)] : FinDist (Tri G × (Coord G → Bool)) :=
  FinDist.mixture (FinDist.uniform (Tri G)) (posDist G q)
```

A `FinDist Ω` is a probability distribution on a finite type, given by its point masses, and the
library builds new ones by conditioning, mixing and taking the uniform distribution
([Quantum/JointState/Basic.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/JointState/Basic.lean#L59),
[Quantum/JointState/Conditioning.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/JointState/Conditioning.lean#L35)):

```text
structure FinDist (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  mass_nonneg : ∀ ω, 0 ≤ mass ω
  sum_mass : ∑ ω, mass ω = 1

noncomputable def probOf (ρ : FinDist Ω) (s : Ω → Prop) [DecidablePred s] : ℝ :=
  ∑ ω, if s ω then ρ.mass ω else 0

noncomputable def condMass (ρ : FinDist Ω) (s : Ω → Prop) [DecidablePred s] (ω : Ω) : ℝ :=
  if s ω then ρ.mass ω / ρ.probOf s else 0

noncomputable def condOn (ρ : FinDist Ω) (s : Ω → Prop) [DecidablePred s]
    (hs : 0 < ρ.probOf s) : FinDist Ω :=
  ⟨ρ.condMass s, ρ.condMass_nonneg s, ρ.sum_condMass s hs⟩

noncomputable def mixMass (π : FinDist L) (ρ : L → FinDist Ω) (lω : L × Ω) : ℝ :=
  π.mass lω.1 * (ρ lω.1).mass lω.2

noncomputable def mixture (π : FinDist L) (ρ : L → FinDist Ω) : FinDist (L × Ω) :=
  ⟨mixMass π ρ, mixMass_nonneg π ρ, sum_mixMass π ρ⟩

noncomputable def uniform (L : Type) [Fintype L] [Nonempty L] : FinDist L :=
  ⟨fun _ => 1 / (Fintype.card L : ℝ), fun _ => by positivity, sum_uniformMass L⟩
```

So:
- `prior G q` is `ν = Bernoulli(p)^{⊗E(G)}`: each edge of `G` is present with probability `p`,
  independently (`prior_mass`). `negCB G q`, defined in the formalization, is an instance of the
  library's structure `CondBern` for Bernoulli bits conditioned to avoid the triangles; `prior` keeps only its bias `p` (see the
  [appendix](#appendix-the-distributions-behind-theorem-2)).
- `posDist G q T` is `μ_T`: `ν` conditioned on "`T` is the unique triangle present"
  (`posDist_mass_unfold`). The proof `probOf_uniqueTri_pos` that this event has positive probability
  is an argument of the definition, not a hypothesis.
- `posMix G q` is `μ⁺`, with the triangle `T` kept as a label: its mass at `(T, y)` is
  `(1/M) μ_T(y)` (`posMix_mass`). The instance `[Nonempty (Tri G)]` is the paper's `M ≥ 1`.

The average success is
([Quantum/JointState/Success.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/JointState/Success.lean#L90)):

```text
noncomputable def avgXorSuccessProb (A : QAlg ι Bool O W) (q : ℕ) (read : Ω → ι → Bool)
    (Good : Ω → O → Prop) [∀ ω, DecidablePred (Good ω)] : ℝ :=
  ∑ ω, ρ.mass ω * xorSuccessProbOn A q read Good ω
```

where `ρ : FinDist Ω` comes from the file's `variable` line (`avgXorSuccessProb_unfold`).

The theorem,
[Lower/Theorem51.lean](../../QuantumQueryProblems/Triangle/Lower/Theorem51.lean#L132):

```lean
theorem theorem_5_1 [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Coord G) Bool (V × V × V) W) (t : ℕ) :
    Real.sqrt ((posMix G q).avgXorSuccessProb A t (fun ty => ty.2) (fun ty o => TriOut G ty.2 o))
      ≤ 2200 * ((t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6))
```

The file declares the same `variable` line for `G`.

**Reading it.**
- The host graph `G` has at least one triangle. Mathlib's
  [`G.maxDegree`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Finite.html#SimpleGraph.maxDegree)
  is `Δ`, and `G.edgeFinset.card` is `m`.
- `hp` and `hlog` are (5.1) with `C₀ = 1`: `p ≤ 1/(10√Δ)` and `log(2m) ≤ Δp`.
  [`Real.log`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Log/Basic.html#Real.log)
  is the natural logarithm, as in the paper.
- `A` is any algorithm, on any finite workspace, that queries the edges of `G` with the XOR oracle
  and outputs a triple of vertices; `t` is any number of queries.
- `read = fun ty => ty.2`: the algorithm queries the subgraph `y` and never sees the label `T`.
  Success on `(T, y)` means outputting the vertices of a triangle present in `y`.
- The conclusion is (5.2) with `C₁ = 2200`: `√σ ≤ 2200 (t + 3) Δ^{1/3} / (√M p^{1/6})`.

**Differences from the paper.**
- *Explicit constants, and the paper's form.* `C₀ = 1` and `C₁ = 2200`. So Lean's statement gives
  the paper's "there are absolute constants `C₀, C₁ > 0` such that …" (`theorem_5_1_paper_form`).
- *`Density` restricts nothing.* A `Density` also requires `p ≤ 1/2`. On a graph with a triangle,
  `Δ ≥ 1`, so every `p` with `p ≤ 1/(10√Δ)` has `p ≤ 1/10`, hence `p ≤ 1/2` (`le_half_of_hp`).
- *The hypotheses can be met, but only on graphs of large degree.* Multiplying `hp` by `Δ` gives
  `log(2m) ≤ Δp ≤ √Δ/10` (`hyp_forces_large_degree`), so small graphs never satisfy them; the paper's
  "`C₀` large enough" has the same effect. The graphs that matter satisfy them: for `K_{n,n,n}` with
  `n ≥ 10⁸` and `p = 1/(10√(2n))`, both hold and there is a triangle (`check_tripDensity_hyp`,
  `tripDensity_p`, `check_nonempty_tri_tripartite`).
- *"Finding the triangle".* `TriOut` accepts any triangle present in `y`. Under `μ_T` the only
  present triangle is `T`, so on these inputs `TriOut` means listing the vertices of `T`, in any order
  (`triOut_iff_of_uniqueTri`).
- *The definition of `μ_T`.* The paper samples the edges outside `T` conditioned on the event `G_T`
  that adding `T` leaves `T` as the unique triangle, and adds `T`. Lean conditions `ν` on
  `UniqueTri G T` instead. The formalization proves that the two agree
  ([Lower/Distributions.lean](../../QuantumQueryProblems/Triangle/Lower/Distributions.lean#L294)):

```lean
theorem posDist_mass (T : Tri G) (y : Coord G → Bool) :
    (posDist G q T).mass y
      = if UniqueTri G T y then
          (∏ i ∈ (triEdges G T)ᶜ, if y i then q.p else 1 - q.p) / ZT G q T
        else 0
```

```lean
theorem uniqueTri_iff (T : Tri G) (y : Coord G → Bool) :
    UniqueTri G T y ↔ Present G T y ∧ PlantOK G T y
```

  `PlantOK G T` is the paper's `G_T` and `ZT G q T` is `ν(G_T)`, the paper's `Z_T` (their
  definitions are in the [appendix](#appendix-the-distributions-behind-theorem-2)). So `μ_T(y)` is
  `ν_T̄(z)/Z_T` when `T` is present in `y` and the rest `z` of `y` lies in `G_T`, and `0` otherwise:
  the paper's formula.

**Companion statement.** With the value oracle, `t + 3` becomes `2t + 3`
([Lower/Theorem51.lean](../../QuantumQueryProblems/Triangle/Lower/Theorem51.lean#L163)):

```lean
theorem theorem_5_1_std [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Coord G) Bool (V × V × V) W) (t : ℕ) :
    Real.sqrt ((posMix G q).avgSuccessProb A t (fun ty => ty.2) (fun ty o => TriOut G ty.2 o))
      ≤ 2200 * (2 * (t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6))
```

`avgSuccessProb` is `avgXorSuccessProb` with `successProbOn` in place of `xorSuccessProbOn`.

In the [standard model](#algorithms), with the constant and the `t + 3` of the XOR model
([Lower/PlainEndpoints.lean](../../QuantumQueryProblems/Triangle/Lower/PlainEndpoints.lean#L66)):

```lean
theorem theorem_5_1_plain {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : PAlg (Coord G) (V × V × V) W) (t : ℕ) :
    Real.sqrt (∑ ty, (posMix G q).mass ty *
        goodProb A.readout (fun o => TriOut G ty.2 o) (A.state ty.2 t))
      ≤ 2200 * ((t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6))
```

`A` queries the edges of `G` with the standard XOR oracle. The library has no average success for
the standard model, so the average is written out: the sum over labelled inputs `ty = (T, y)` of
the mass of `μ⁺` at `ty` times the probability that `A`, after `t` queries on `y`, outputs a
triangle present in `y`. This is `avgXorSuccessProb` with `A.state` in place of `xorState`. The
proof is the first step of the proof of `theorem_1_1_plain`: `A` becomes an algorithm of the
library's model with the same output distribution (`Plain.PAlg.toXor`). The host edges are
already the query indices, so no extension is needed.

## Theorem 3: detecting a triangle ([CGZ], through [CGP26])

**Paper.** [CGZ] state, in the abstract and on page 4, that their result "also implies the same
lower bound for triangle detection": "The same lower bound holds for unrestricted triangle
detection, by the constant-factor search-to-decision reduction for triangles [CGP26, Lemma 23]".
They give no further proof. [CGP26] Lemma 3.4 says that, for a connected non-empty graph `H` of
constant size, the quantum query complexities of detecting and of finding `H` in an `n`-vertex graph
agree up to constant factors; the lemma also allows some vertices of `H` to be fixed in advance,
and covers randomized query complexity. Detection must be correct with probability at least `2/3` on every graph.

The theorem,
[Lower/Detection.lean](../../QuantumQueryProblems/Triangle/Lower/Detection.lean#L109):

```lean
theorem detection_lower {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t
```

**Reading it.**
- `A` is any XOR algorithm, on any finite workspace, that outputs a bit; `t` is its number of
  queries.
- `hA`: on **every** `N`-vertex graph, with or without a triangle, `A` answers correctly
  (`IsDetectOut`) with probability at least `2/3`.
- The conclusion: `t ≥ N^{13/12}/(2·10¹⁶)` for `N ≥ 3·10⁸`.
- The theorem is not vacuous: the detector of [Theorem 4](#theorem-4-the-upper-bound-clm-theorem-51)
  meets `hA`.

**Differences from the paper.**
- *Proved, not cited.* The reduction from finding to detection is proved in Lean, with explicit
  constants. [CGP26]'s proof uses Reichardt's composition theorem; the formalization instead uses
  the library's characterization of bounded-error query complexity by the general adversary
  bound, within the constants `1/72` and `2¹⁵`, together with exact composition of the adversary
  bound. The finder makes at most `10¹¹ D(N) + 1200` value queries, where `D(N)` is the detection cost defined below.
  Only the triangle case is formalized, not [CGP26]'s general `H`.
- *The constant.* `1/(2·10¹⁶)` is far smaller than the constant of Theorem 1: the bound
  `N^{13/12}/(2·10¹⁶)` is below `1` for every `N ≤ 10¹⁵` (`detection_bound_below_one`), and at most
  the trivial `N` for every `N ≤ (2·10¹⁶)¹² ≈ 4·10¹⁹⁵` (`detection_bound_at_most_linear`). As for
  Theorem 1, this is an asymptotic statement with a checked constant.
- *The model.* As for Theorem 1: unordered pairs, with the XOR oracle.

**Companion statements.** The value-oracle form
([Lower/Detection.lean](../../QuantumQueryProblems/Triangle/Lower/Detection.lean#L117)):

```lean
theorem detection_lower_std {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ successProbOn A t adjRead (fun G b => IsDetectOut G b) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 40000000000000000 ≤ t
```

The standard-model form, proved like `theorem_1_1_plain`, with the constant of the XOR model
([Lower/PlainEndpoints.lean](../../QuantumQueryProblems/Triangle/Lower/PlainEndpoints.lean#L95)):

```lean
theorem detection_lower_plain {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ goodProb A.readout (fun b => IsDetectOut G b) (A.state (offRead G) t)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t
```

The proof goes through the **detection cost** `D(N)`, the query complexity of a total Boolean
function of all the pair bits
([Lower/DetectCost.lean](../../QuantumQueryProblems/Triangle/Lower/DetectCost.lean#L40)):

```lean
def graphOf {m : ℕ} (x : Sym2 (Fin m) → Bool) : SimpleGraph (Fin m) :=
  SimpleGraph.fromEdgeSet {e | x e = true}
```

```lean
noncomputable def triDetect (m : ℕ) (x : Sym2 (Fin m) → Bool) : Bool := by
  classical exact decide (¬ (graphOf x).CliqueFree 3)
```

```lean
noncomputable def detCost (m : ℕ) : ℕ :=
  xorQQueryOn (id : (Sym2 (Fin m) → Bool) → Sym2 (Fin m) → Bool) (triDetect m) (1 / 3)
```

`graphOf x` has the edge `uv` when `u ≠ v` and the bit of `s(u, v)` is `true`
([`SimpleGraph.fromEdgeSet`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Basic.html#SimpleGraph.fromEdgeSet)
drops diagonal pairs; `graphOf_adj`), so `triDetect m x` asks whether that graph has a triangle and
ignores the diagonal bits. On the adjacency bits of a graph it answers the triangle question:
`triDetect N (adjRead G) = true ↔ ¬ G.CliqueFree 3` (`check_triDetect_adjRead`). `detCost m` is the
XOR query complexity of `triDetect m` at error `1/3`, over **all** bit strings, and some algorithm
attains it (`check_detCost_mem`), so it is not the junk value `sInf ∅`. The lower bound on it
([Lower/Detection.lean](../../QuantumQueryProblems/Triangle/Lower/Detection.lean#L93)):

```lean
theorem detCost_lower {N : ℕ} (hN : 300000000 ≤ N) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ detCost N
```

and the step from a detector for graphs to the detection cost, `check_detCost_le_of_decides`: an
algorithm meeting `hA` above with `t` queries gives `detCost N ≤ t`.

## Theorem 4: the upper bound ([CLM] Theorem 5.1)

**Paper.** [CLM] encode an `n`-vertex graph by `n(n − 1)/2` bits `z_{ij}`, one for each pair of
distinct vertices, and write `Q(f)` for the number of queries a quantum algorithm needs to evaluate
`f` with error at most `1/3`. `Triangle(G) = 1` iff `G` has a triangle. *Theorem 5.1.* The adaptive
learning graph of their Figure 2 with `|X| = x`, `|A| = a`, `|B| = b`, and using
`Load = DenseLoad`, has complexity
`O(√(xn² + (ax)² + (n/a)²(a·x² + n(b² + (a/b)²(b + b²/x)))))`. In particular, taking `a = n^{3/4}`
and `b = x = √n` leads to `Q(Triangle) = O(n^{5/4})`.

[CLM] write `N` for the number of bits; on this page, as in Lean, `N` is the number of vertices,
[CLM]'s `n`. So their `O(n^{5/4})` is the `N^{5/4}` below.

The constant, from
[Upper/Main.lean](../../QuantumQueryProblems/Triangle/Upper/Main.lean#L39):

```lean
def detUpperConst : ℝ := 16793600
```

`K_D = 16793600 = 2 · 8192 · 1025` (`upper_constants`).

The theorem,
[Upper/Main.lean](../../QuantumQueryProblems/Triangle/Upper/Main.lean#L124):

```lean
theorem detection_upper (N : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W)
      (t : ℕ), (t : ℝ) ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N),
        2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsDetectOut G b) G
```

**Reading it.**
- For every `N`, there is a finite workspace `W`, one algorithm `A` and one query count `t`, all
  chosen before the graph. They may depend on `N` only.
- `t ≤ K_D N^{5/4}`.
- On every `N`-vertex graph, after `t` XOR queries, `A` says correctly whether the graph has a
  triangle with probability at least `2/3`. There is no promise on the graph.

**Companion statements.** The detection cost, for every `N`
([Upper/Main.lean](../../QuantumQueryProblems/Triangle/Upper/Main.lean#L74)):

```lean
theorem detCost_upper (N : ℕ) :
    (detCost N : ℝ) ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4)
```

The same in [CLM]'s standard model, described [above](#algorithms)
([Upper/PlainEndpoints.lean](../../QuantumQueryProblems/Triangle/Upper/PlainEndpoints.lean#L85)):

```lean
theorem detection_upper_plain {N : ℕ} (hN : 2 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : PAlg (OffDiag N) Bool W) (t : ℕ),
      (t : ℝ) ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N),
        2 / 3 ≤ goodProb A.readout (fun b => IsDetectOut G b) (A.state (offRead G) t)
```

It needs `N ≥ 2`, since the standard model has no algorithm with fewer vertices.

The paper's statement `Q(Triangle) = O(n^{5/4})` is a corollary, proved in this folder's
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) (it is not part of the formalization, so
it is shown here as text):

```text
theorem clm_query_complexity_le {N : ℕ} (hN : 2 ≤ N) :
    (PlainQueryCounts (offRead : SimpleGraph (Fin N) → OffDiag N → Bool)
        (fun G => triDetect N (adjRead G)) (1 / 3)).Nonempty ∧
      (plainQQueryOn (offRead : SimpleGraph (Fin N) → OffDiag N → Bool)
        (fun G => triDetect N (adjRead G)) (1 / 3) : ℝ)
        ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4)
```

The library's `PlainQueryCounts` and `plainQQueryOn` are defined like `XorQueryCounts` and
`xorQQueryOn`, with `PAlg` in place of `QAlg`
([Quantum/PlainOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/PlainOracle.lean#L134)).
`triDetect N (adjRead G)` is `true` iff `G` has a triangle (`check_triDetect_adjRead`). So, for
`N ≥ 2`: some standard-model algorithm decides with error at most `1/3`, on every `N`-vertex graph,
whether it has a triangle, and the least number of queries with which this is possible is at most
`K_D N^{5/4}`. The first conjunct rules out the junk value `sInf ∅ = 0`, and since the set of query
counts is a nonempty set of natural numbers, its least element is attained.

**Finding.** The formalization also gives an algorithm that finds a triangle within `O(N^{5/4})`
value queries, by running the search-to-decision finder of Theorem 3 on the detector
([Upper/Main.lean](../../QuantumQueryProblems/Triangle/Upper/Main.lean#L42),
[Upper/Main.lean](../../QuantumQueryProblems/Triangle/Upper/Main.lean#L141)):

```lean
def findUpperConst : ℝ := 100000000000 * detUpperConst + 1200
```

```lean
theorem finding_upper {N : ℕ} (hN : 1 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (q : ℕ),
      (q : ℝ) ≤ findUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ successProbOn A q adjRead (fun G o => IsTriangleOut G o) G
```

`K_F = 10¹¹ K_D + 1200 = 1679360000000001200 ≈ 1.7·10¹⁸` (`upper_constants`). The same finder in the
standard model, with `2 K_F N^{5/4}` queries
([Upper/PlainEndpoints.lean](../../QuantumQueryProblems/Triangle/Upper/PlainEndpoints.lean#L99)):

```lean
theorem finding_upper_plain {N : ℕ} (hN : 2 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : PAlg (OffDiag N) (Fin N × Fin N × Fin N) W) (t : ℕ),
      (t : ℝ) ≤ 2 * findUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ goodProb A.readout (fun o => IsTriangleOut G o) (A.state (offRead G) t)
```

**Differences from the paper.**
- *Explicit constant, every `N`.* The paper's `O(n^{5/4})` becomes `K_D N^{5/4}` for every `N`,
  including `N = 0` (the plain forms need `N ≥ 2`, see above).
- *The size of the constant.* For every `N ≤ 2³²` the budget `K_D N^{5/4}` is at least the number
  `N(N − 1)/2` of pairs, the cost of reading the whole graph (`detection_budget_vs_pairs`).
- *Only the final parameters.* Lean proves the bound for the choice `a = n^{3/4}`, `b = x = √n`, and
  only for numbers of vertices that are fourth powers, `n = L⁴` with `L ≥ 2`, where `a = L³` and
  `b = x = L²`: there it builds a dual adversary solution of cost `32 L⁵` from the learning graph
  (`Upper.hasDualOn_triDetect`). Other `N` are padded with isolated vertices up to
  `L = max(2, ⌈N^{1/4}⌉)`. The general complexity formula of Theorem 5.1 is not formalized.
- *What the paper cites.* [CLM] turn a learning graph into an algorithm through `Q = Θ(ADV±)`
  (their Theorem 2.2) and Theorem 3.3. The library proves the needed direction, with explicit
  constants (`8192 (1 + cost)` queries at error `1/16`), so no cited result is assumed. The paper's
  Lemma A.1 computes a probability as if the sample `X` were drawn independently, while `X` is an
  `x`-subset; the Lean proof counts the subsets directly. This changes the proof, not the
  statement.
- *Finding.* [CLM]'s Theorem 5.1 is about the Boolean function `Triangle`; outputting a triangle
  (`finding_upper`) is an addition, and its constant `K_F` comes from the finder of Theorem 3.
- *The model.* `detection_upper` uses the same model as the lower bounds: unordered pairs including
  the diagonal, and the XOR oracle with an idle index. `detection_upper_plain` and
  `clm_query_complexity_le` are in [CLM]'s model.

## Theorem 5: detecting a fixed connected non-bipartite subgraph ([CGZ] Corollary 1.2)

**Paper.** [CGZ] Corollary 1.2 (page 3, proved on page 35): "For every fixed connected
non-bipartite graph `H`, detecting `H` as a subgraph of an `N`-vertex graph in the adjacency matrix
model requires `Ω(N^{13/12})` quantum queries." The proof reads, in full: "By [GZ26, Corollary 5.3],
detecting a fixed connected non-bipartite graph `H` is at least as hard as detecting a triangle, up
to constant factors in the number of vertices and queries. The result follows from Theorem 1.1 and
the constant-factor search-to-decision reduction for triangles [CGP26, Lemma 23]." Here [GZ26] is
Amin Shiraz Gilani and Xingyu Zhou, *Superlinear Quantum Query Lower Bounds for Subgraph
Detection*, [arXiv:2609.40263](https://arxiv.org/abs/2609.40263) (v2). Theorem 1.1 with [CGP26] is
[Theorem 3](#theorem-3-detecting-a-triangle-cgz-through-cgp26).

The graph `H` to be detected lives on its own finite vertex type `U`. A correct output is defined as
for triangles
([Lower/Corollary12.lean](../../QuantumQueryProblems/Triangle/Lower/Corollary12.lean#L37)):

```lean
def IsSubgraphDetectOut {U : Type} (H : SimpleGraph U) {N : ℕ} (G : SimpleGraph (Fin N))
    (b : Bool) : Prop :=
  b = true ↔ H ⊑ G
```

| Paper | Lean | Meaning |
| --- | --- | --- |
| a fixed graph `H` with `k` vertices | `H : SimpleGraph U`, `[Fintype U]`, `k = Fintype.card U` | a simple graph on a finite type `U` |
| `H` is connected | `H.Connected` | [Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.html#SimpleGraph.Connected): `U` is nonempty and any two vertices are joined by a walk |
| `H` is not bipartite | `¬ H.Colorable 2` | [Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.html#SimpleGraph.Colorable): every colouring of the vertices with two colours gives both ends of some edge the same colour |
| `G` contains `H` as a subgraph | `H ⊑ G` | [Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Copy.html#SimpleGraph.IsContained): some injective map from the vertices of `H` to those of `G` sends every edge to an edge |

`H ⊑ G` asks for a copy of `H` in `G`, not an induced one: the image vertices may span more edges of
`G` than the edges of `H` (`isContained_iff_exists_injective` in
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)). So `IsSubgraphDetectOut H G b` says
that the bit `b` is `true` exactly when `G` contains `H`. As for `IsDetectOut`, the file declares a
classical instance `DecidablePred (IsSubgraphDetectOut H G)`, needed only to sum probabilities.
For the triangle `K₃ = ⊤` on `Fin 3`, `IsSubgraphDetectOut` is `IsDetectOut`
(`isSubgraphDetectOut_triangle_iff`), and `K₃` meets both hypotheses on `H`
(`triangle_connected_not_bipartite`).

The theorem,
[Lower/Corollary12.lean](../../QuantumQueryProblems/Triangle/Lower/Corollary12.lean#L176):

```lean
theorem corollary_1_2 {U : Type} [Fintype U] (H : SimpleGraph U)
    (hconn : H.Connected) (hbip : ¬ H.Colorable 2) {N : ℕ}
    (hN : 300000000 * Fintype.card U ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsSubgraphDetectOut H G b) G) :
    ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t
```

**Reading it.**
- `H` is any connected graph on a finite type `U` that is not 2-colourable, and
  `k = Fintype.card U` is its number of vertices.
- `hN`: `N ≥ 3·10⁸ k`, a threshold that grows with `H`.
- `A` is any XOR algorithm, on any finite workspace, that outputs a bit; `t` is its number of
  queries. It reads the same input `adjRead G` as in Theorems 1 and 3.
- `hA`: on **every** `N`-vertex graph, with or without a copy of `H`, `A` answers correctly
  (`IsSubgraphDetectOut`) with probability at least `2/3`.
- The conclusion: `t ≥ (N/(2k))^{13/12}/(2·10¹⁶)`. The division is in `ℝ`:
  `(N : ℝ) / (2 * Fintype.card U)` converts `k` to a real number, and `k ≥ 1` because a connected
  graph has a vertex (`card_pos_of_connected`). So the denominator is positive, and Lean's
  convention `x / 0 = 0` cannot make the bound trivial.
- The theorem is not vacuous: for every `H` and every `N`, some algorithm meets `hA`
  (`subgraph_detector_exists`, from the library's fact that every function of the input bits has a
  bounded-error algorithm).

**Differences from the paper.**
- *Explicit constants.* The bound is `c N^{13/12}` with `c = 1/(2·10¹⁶ (2k)^{13/12})`
  (`corollary_bound_eq`), for every `N ≥ 3·10⁸ k`. For fixed `H` this is the paper's
  `Ω(N^{13/12})`, with the dependence of the constant and the threshold on `H` explicit. It is the
  bound of Theorem 3 with `N/(2k)` in place of `N`. For `H = K₃` (`k = 3`) the bound is at most that
  of Theorem 3 (`triangle_case_bound_le`) and the threshold is `9·10⁸` instead of `3·10⁸`, so for
  triangles Theorem 3 is the sharper statement.
- *A different reduction, proved.* [GZ26, Corollary 5.3] compares `H` with the clique `K_r`, where
  `r = min{c, 6}` and `c` is the chromatic number of `H`; [GZ26] prove it through a reduction that
  colours the vertices of the input graph at random. The formalization instead reduces triangle
  detection directly to detecting `H`, for every connected non-bipartite `H`, by a deterministic
  reduction that keeps the number of queries. It is proved in Lean and shown below, so nothing is
  cited without proof.
- *Any finite `H`.* The Lean statement does not need `H` to be fixed: it holds for every finite
  connected non-bipartite `H`, with `k` in the threshold and in the constant.
- *The model.* As for Theorems 1 and 3: unordered pairs with the XOR oracle, and diagonal pairs read
  `0`. The paper's adjacency matrix model and its phase oracle are discussed under Theorem 1.

**Companion statements.** The value-oracle form
([Lower/Corollary12.lean](../../QuantumQueryProblems/Triangle/Lower/Corollary12.lean#L217)):

```lean
theorem corollary_1_2_std {U : Type} [Fintype U] (H : SimpleGraph U)
    (hconn : H.Connected) (hbip : ¬ H.Colorable 2) {N : ℕ}
    (hN : 300000000 * Fintype.card U ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ successProbOn A t adjRead (fun G b => IsSubgraphDetectOut H G b) G) :
    ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 40000000000000000 ≤ t
```

The standard-model form, `Plain.corollary_1_2_plain` (in the namespace
`QuantumQueryProblems.Triangle.Plain`, like the other standard-model theorems), with the constant of
the XOR model
([Lower/Corollary12.lean](../../QuantumQueryProblems/Triangle/Lower/Corollary12.lean#L242)):

```lean
theorem corollary_1_2_plain {U : Type} [Fintype U] (H : SimpleGraph U)
    (hconn : H.Connected) (hbip : ¬ H.Colorable 2) {N : ℕ}
    (hN : 300000000 * Fintype.card U ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ goodProb A.readout (fun b => IsSubgraphDetectOut H G b) (A.state (offRead G) t)) :
    ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t
```

The reduction from triangles is one graph built from `H`, a map `col : U → Fin 3` that labels each
vertex of `H` with one of three colours (adjacent vertices may get the same colour), and a graph `G`
on any vertex type `V`
([Lower/SubgraphReduction.lean](../../QuantumQueryProblems/Triangle/Lower/SubgraphReduction.lean#L38)):

```lean
def triRed {U V : Type} (H : SimpleGraph U) (col : U → Fin 3) (G : SimpleGraph V) :
    SimpleGraph (U × V) where
  Adj p q := H.Adj p.1 q.1 ∧ (if col p.1 = col q.1 then p.2 = q.2 else G.Adj p.2 q.2)
  symm := ⟨by
    rintro p q ⟨h, h'⟩
    refine ⟨h.symm, ?_⟩
    by_cases hc : col p.1 = col q.1
    · simp only [hc, ↓reduceIte] at h' ⊢
      exact h'.symm
    · simp only [hc, Ne.symm hc, ↓reduceIte] at h' ⊢
      exact h'.symm⟩
  loopless := ⟨fun _ h => H.irrefl h.1⟩
```

A vertex `(h, u)` is the vertex `h` of `H` placed at the vertex `u` of `G`. Two of them are adjacent
when their vertices of `H` are adjacent and, in addition, they sit at the same vertex of `G` (if the
two vertices of `H` have the same colour) or at adjacent vertices of `G` (if not). The fields `symm`
and `loopless` prove that this relation is a simple graph. One colouring works for every `G`
([Lower/SubgraphReduction.lean](../../QuantumQueryProblems/Triangle/Lower/SubgraphReduction.lean#L236)):

```lean
theorem exists_triangle_reduction {U : Type} [Finite U] (H : SimpleGraph U)
    (hconn : H.Connected) (hbip : ¬ H.Colorable 2) :
    ∃ col : U → Fin 3, ∀ (V : Type) (G : SimpleGraph V),
      (H ⊑ triRed H col G ↔ ¬ G.CliqueFree 3)
```

The colouring is chosen from `H` alone, before `G`, and no randomness is involved. The proof of
`corollary_1_2` sets `n = ⌊N/k⌋` and places `triRed H col G`, for a graph `G` on `n` vertices,
among the `N` vertices, with the other vertices isolated. Every vertex of `H` has a neighbour, so a
copy of `H` never uses an isolated vertex. Each adjacency bit of the placed graph is a known `0`, a
known `1`, or one adjacency bit of `G`. So a detector for `H` becomes a triangle detector on `n`
vertices with the same `t` queries: the known ones are XORed into the oracle as a fixed mask, and
the known zeros are never queried. Theorem 3 then applies with `n` vertices, and `n ≥ N/(2k)`
(`half_le_floor_div`). The
[paper correspondence](../../docs/triangle/PAPER_CORRESPONDENCE.md#corollary-12) describes the
steps.

## The two papers together

The detection cost `D(N)` is pinned between the two bounds: for `N ≥ 3·10⁸`,
`N^{13/12}/(2·10¹⁶) ≤ D(N) ≤ K_D N^{5/4}` (`detCost_lower` and `detCost_upper` above). For finding,
`finding_query_complexity_bounds` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
combines `theorem_1_1_std` and `finding_upper`: for `N ≥ 3·10⁸` the least number of value queries
with which some algorithm finds a triangle with probability at least `2/3` on every `N`-vertex graph
that has one is attained, and lies between `N^{13/12}/100000` and `K_F N^{5/4}`. With the XOR
oracle, `xor_finding_query_complexity_bounds` combines `theorem_1_1` and `xor_finder_exists`: the
least number lies between `N^{13/12}/50000` and `2 K_F N^{5/4}`. Both statements are in the
library's model with unordered pairs. In the standard model of [CLM] the four bounds are stated
separately (`theorem_1_1_plain`, `finding_upper_plain`, `detection_lower_plain`,
`detection_upper_plain`). The exponents `13/12` and `5/4` differ; closing the gap is open.

## Other results

The formalization proves more of the papers than this page shows. The repository's
[paper correspondence](../../docs/triangle/PAPER_CORRESPONDENCE.md) maps the intermediate results to
Lean, among them:

- [CGZ] Section 5: planting locality (5.5), `Lower.one_sub_le_probOf_plantOK`; Lemmas 5.4–5.6,
  `Lower.lemma_5_4_star`, `Lower.lemma_5_4_move`, `Lower.lemma_5_5_through`, `Lower.lemma_5_5_at`,
  `Lower.lemma_5_6`; and Theorem 5.1 for `K_{n,n,n}`, `Lower.tripartite_bound`
  (`√σ ≤ 4400 (t + 3) n^{−13/12}` for `n ≥ 10⁸`).
- [CGP26]: monotonicity and regularity of the detection cost, `Lower.detCost_mono` and
  `Lower.detCost_regular` (`√k · D(m) ≤ 2359296 · D(km)`), and the finder, `Lower.exists_finder`.
- [CLM]: the dual adversary solution of cost `32 L⁵` on `L⁴` vertices, `Upper.hasDualOn_triDetect`;
  the subset stage of Theorem 4.2, `Upper.subsetStage_le`; and Lemma A.1,
  `Upper.sum_card_candPairs_le`.

## What is not formalized

- **Algorithms that query ordered pairs, or use the phase oracle.** The lower bounds are stated for
  algorithms on unordered pairs with the XOR or the value oracle. The translations described under
  Theorem 1 (ordered to unordered pairs, phase to XOR oracle at the level of algorithms) are
  observations, not Lean theorems; the oracle identity `xor_is_hadamard_phase` is a Lean theorem.
- **A stronger form of Theorem 1.1.** The lower bound for algorithms that need to succeed only on
  graphs with a unique triangle, which the proof gives (see Theorem 1).
- **[GZ26] Corollary 5.3**, the reduction [CGZ] cite for Corollary 1.2. Theorem 5 is proved through
  a different, deterministic reduction (`exists_triangle_reduction`). The comparison it yields
  (detecting `H` on `N` vertices is at least as hard as detecting a triangle on `⌊N/k⌋` vertices)
  is proved inside `corollary_1_2`, not stated as a theorem of its own.
- **[CGP26] in general.** Lemma 3.4 for subgraphs `H` other than the triangle, and the easy
  direction (detection from finding), which the lower bound does not need.
- **[CLM] beyond the dense case.** The general complexity formula of Theorem 5.1, the general
  Theorem 3.3 for arbitrary extended learning graphs (the library proves it for the class of
  learning graphs it uses, which contains the one of Theorem 5.1), and the sparse-graph Theorems
  5.2 and 5.3.

The proofs assume no result that the papers cite: the axiom check below shows that they use
nothing beyond Lean's standard axioms.

## Check it yourself

You do not need to trust this page. [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
restates each theorem shown above word for word, as `check_…`, and proves each by citing the
formalization. If the file compiles, the formalization proves exactly these statements. The file
also proves the small facts this page cites:
- the unfolded library definitions quoted in `text` blocks: `xorOracleMap_some`,
  `xorOracleMap_none`, `optXor_cases`, `xorState_succ_unfold`, `xorOracleMat_unfold`,
  `xorSuccessProbOn_unfold`, `xorQQueryOn_unfold`, `phaseSign_some_true`, `avgXorSuccessProb_unfold`,
  `oracleMap_some`, `state_succ_unfold`, `successProbOn_unfold`, `plainOracleMap_unfold`,
  `plainState_succ_unfold`, and the oracle identity `xor_is_hadamard_phase`;
- graphs and outputs: `adjRead_mk`, `adjRead_diag`, `has_triangle_iff`,
  `has_triangle_iff_exists_out`, `graphOf_adj`, `offRead_unfold`;
- Theorem 2: `prior_mass`, `posDist_mass_unfold`, `posMix_mass`, `triOut_iff_of_uniqueTri`,
  `le_half_of_hp`, `hyp_forces_large_degree`, `theorem_5_1_paper_form`, `tripDensity_p`;
- the results cited by name: `check_tripDensity_hyp`, `check_nonempty_tri_tripartite`,
  `check_detCost_mem`, `check_triDetect_adjRead`, `check_detCost_le_of_decides`;
- Theorem 5: `isContained_iff_exists_injective`, `triangle_connected_not_bipartite`,
  `isSubgraphDetectOut_triangle_iff`, `card_pos_of_connected`, `corollary_bound_eq`,
  `triangle_case_bound_le`, `half_le_floor_div`, `subgraph_detector_exists`;
- the paper's form of [CLM] Theorem 5.1, `clm_query_complexity_le` (with the helper
  `goodProb_congr_pred`), and `no_plain_algorithm_below_two`;
- non-vacuity and the two bounds together: `xor_finder_exists`, `finding_query_complexity_bounds`,
  `xor_finding_query_complexity_bounds`;
- the numbers: `finding_bound_at_most_linear`, `detection_bound_below_one`,
  `detection_bound_at_most_linear`, `upper_constants`,
  `detection_budget_vs_pairs`, `decimal_constants`.

It also contains the page's examples. The Lean blocks on this page are copied verbatim from the
linked source files, so the definitions they show are the ones the theorems use.

After every theorem, `#print axioms` lists the axioms its proof depends on, and `#guard_msgs`
makes the file fail to compile unless the list is exactly the expected one: at most Lean's three
standard axioms `propext`, `Classical.choice` and `Quot.sound`. In particular there is no `sorryAx`
(an unfinished proof) and no extra assumption. Lean's kernel checked every proof when `lake build`
compiled the formalization and the library, and `#print axioms` follows every dependency of a
theorem down to the axioms, so an unfinished proof anywhere beneath a theorem would show up there
as `sorryAx`.

To run the checks, install Lean's toolchain manager [`elan`](https://github.com/leanprover/elan),
then:

```sh
git clone https://github.com/troyjlee/quantum-query-problems.git
cd quantum-query-problems
lake exe cache get        # download prebuilt Mathlib
lake build QuantumQueryProblems.Triangle.Lower.Theorem51 \
  QuantumQueryProblems.Triangle.Lower.Main \
  QuantumQueryProblems.Triangle.Lower.Detection \
  QuantumQueryProblems.Triangle.Upper.Main \
  QuantumQueryProblems.Triangle.Upper.PlainEndpoints \
  QuantumQueryProblems.Triangle.Lower.PlainEndpoints \
  QuantumQueryProblems.Triangle.Lower.Corollary12
lake env lean papers/triangle/VerifyHeadlineTheorems.lean
```

The last command should finish with no output.

## Appendix: the distributions behind Theorem 2

`prior G q` is built from the library's conditioned Bernoulli structure, whose forbidden sets are
the edge sets of the triangles of `G`
([Lower/Distributions.lean](../../QuantumQueryProblems/Triangle/Lower/Distributions.lean#L126)):

```lean
noncomputable def negCB : CondBern (Coord G) where
  forbidden := Finset.univ.image (triEdges G)
  forbidden_nonempty := by
    intro C hC
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hC
    exact triEdges_nonempty G T
  p := q.p
  p_pos := q.pos
  p_le_half := q.le_half
```

The structure and its unconditioned distribution, from the library
([Quantum/Records/CondBern.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Records/CondBern.lean#L241),
[Quantum/Records/Domination.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Records/Domination.lean#L85)):

```text
noncomputable def bernMass (p : ℝ) (x : ι → Bool) : ℝ := ∏ i, if x i then p else 1 - p

structure CondBern (ι : Type) [Fintype ι] [DecidableEq ι] where
  forbidden : Finset (Finset ι)
  forbidden_nonempty : ∀ C ∈ forbidden, C.Nonempty
  p : ℝ
  p_pos : 0 < p
  p_le_half : p ≤ 1 / 2

noncomputable def bern (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist (ι → Bool) :=
  ⟨bernMass p, bernMass_nonneg hp0 hp1, sum_bernMass p⟩

noncomputable def prior : FinDist (ι → Bool) :=
  FinDist.bern μ.p μ.p_pos.le (by linarith [μ.p_le_half])
```

`CondBern.prior` uses only the bias `p`, so `prior G q` is the product distribution with mass
`∏_e (p if x_e else 1 − p)` (`prior_mass`). The forbidden sets matter only for the negative
distribution `μ₋` of triangle-free subgraphs, which the proof uses and the statement does not.

The event `G_T` and the constant `Z_T` in `posDist_mass`
([Lower/Graph.lean](../../QuantumQueryProblems/Triangle/Lower/Graph.lean#L167),
[Lower/Distributions.lean](../../QuantumQueryProblems/Triangle/Lower/Distributions.lean#L203),
[Lower/Distributions.lean](../../QuantumQueryProblems/Triangle/Lower/Distributions.lean#L267)):

```lean
def setT (T : Tri G) (U : Finset (Coord G)) (x : Coord G → Bool) : Coord G → Bool :=
  fun i => if i ∈ triEdges G T then decide (i ∈ U) else x i
```

```lean
def PlantOK (T : Tri G) (x : Coord G → Bool) : Prop := UniqueTri G T (setT G T (triEdges G T) x)
```

```lean
noncomputable def ZT (T : Tri G) : ℝ := (prior G q).probOf (PlantOK G T)
```

`setT G T U x` replaces the three edges of `T` in `x` by the indicator of `U`; with `U` all of `T`,
it fills in `T`. So `PlantOK G T x` says that filling in `T` leaves `T` as the unique triangle, and
it depends only on the edges outside `T`. `ZT G q T = ν(G_T)`, which equals the paper's
`Z_T = ν_T̄(G_T)` because `G_T` ignores the edges of `T`.
