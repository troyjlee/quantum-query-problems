# Four-cycle detection in Lean: the headline theorems

**Paper:** T. Lee, *A superlinear quantum query lower bound for four-cycle detection*, manuscript
in progress, 2026.

A four-cycle in a graph is four distinct vertices `a, b, c, d` with the edges `ab`, `bc`, `cd` and
`da`. The paper proves two theorems about deciding whether an `N`-vertex graph, given by its
adjacency matrix, contains a four-cycle. Theorem 1 is a lower bound: a quantum algorithm needs at
least `N^{19/18}/10⁴⁸` queries when `N ≥ 10⁴⁵`, even if it only has to be correct on bipartite
graphs with two fixed parts, known in advance, and at most one four-cycle. Theorem 2 is an upper bound: `1.7·10⁵ N^{5/4}` queries
suffice, with no logarithmic factor, and fewer when the graphs without a four-cycle have small
degrees. This page shows the Lean statements of both theorems and explains how to read them. You
do not need to read any Lean proofs. Lean's kernel checks those, so what matters is whether the
*statements* say what the paper says. With the reading guide below, you can compare each statement
with the paper in a few minutes. At the end we explain how to confirm that the proofs are complete.

| Paper | Lean theorem (namespace `QuantumQueryProblems.FourCycle`) |
| --- | --- |
| Theorem 1, first claim: the lower bound on all graphs | [`Plain.detection_lower_plain`](#theorem-1-first-claim-all-graphs) |
| Theorem 1, second claim: bipartite graphs with at most one four-cycle | [`Plain.unique_bipartite_detection_lower_plain_offDiag`](#theorem-1-second-claim-bipartite-graphs-with-at-most-one-four-cycle) |
| Theorem 2, first claim: the upper bound on all graphs | [`Plain.exists_plain_upper`, `Plain.detection_upper_plain`](#theorem-2-first-claim-all-graphs) |
| Theorem 2, second claim: the upper bound under a degree promise | [`Plain.detection_upper_rms_plain`](#theorem-2-second-claim-a-degree-promise) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted. The model of quantum
algorithms comes from the `QuantumQueryComplexity` library, which this repository uses as a
dependency; its definitions are quoted in `text` blocks (with comments omitted), with links to the
library's source at the pinned revision. On this page "the library" means that dependency, and "the
repository" means this repository's four-cycle files. Names in the table are relative to
`QuantumQueryProblems.FourCycle`. Of the names shown below, `fourCycleAnswer`, `adjRead`,
`PromisedBip`, `liftBip` and `bipEmb` are in `QuantumQueryProblems.FourCycle.Lower`, `OffDiag` and
`offRead` in `QuantumQueryProblems.FourCycle.Plain`, `upperConst` and `sum_degree_sq_le` in
`QuantumQueryProblems.FourCycle.Upper`, and the other graph definitions in
`QuantumQueryProblems.FourCycle`.

## How to read the statements

### Graphs and four-cycles

| Paper | Lean | Meaning |
| --- | --- | --- |
| a graph on `[N]` | `G : SimpleGraph (Fin N)` | a simple undirected graph (no loops) on `Fin N = {0, …, N − 1}` |
| `uv` is an edge | `G.Adj u v` | the adjacency relation, symmetric and irreflexive |
| a four-cycle `a, b, c, d` | `IsFourCycle G a b c d` | four distinct vertices with the edges `ab, bc, cd, da` |
| `G` contains a four-cycle | `HasFourCycle G` | some `a, b, c, d` form a four-cycle |
| the answer | `fourCycleAnswer G : Bool` | `true` iff `HasFourCycle G` |
| the index set `([N] choose 2)` | `OffDiag N` | the unordered pairs `s(u, v)` with `u ≠ v` |
| the input string `x`, `x_{uv}` | `offRead G`, `offRead G ⟨s(u, v), _⟩` | the bit of a pair is `true` iff it is an edge |
| the number of four-cycles | `#(fourCycles G)` | the number of distinct four-cycles, each counted once |
| the degree `d_v` | `G.degree v` | Mathlib's [`SimpleGraph.degree`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Finite.html#SimpleGraph.degree) |
| `⌊N/2⌋` | `N / 2` | division of natural numbers, which rounds down |
| `N^{19/18}`, `√D` | `(N : ℝ) ^ ((19 : ℝ) / 18)`, `Real.sqrt D` | real powers and square roots |

The four-cycle predicates and the answer, from
[Basic.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Basic.lean#L41),
[Basic.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Basic.lean#L50) and
[Basic.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Basic.lean#L105):

```lean
def IsFourCycle (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
```

```lean
def HasFourCycle : Prop := ∃ a b c d, IsFourCycle G a b c d
```

```lean
noncomputable def fourCycleAnswer {V : Type} (G : SimpleGraph V) : Bool := by
  classical exact decide (HasFourCycle G)
```

Here `G : SimpleGraph V` comes from the file's `variable` line. `IsFourCycle G a b c d` says that
the four vertices are distinct and that consecutive ones, including `d` and `a`, are adjacent. The
chords `ac` and `bd` may or may not be edges, so a four-cycle is a subgraph, not necessarily an
induced one, as in the paper. `fourCycleAnswer G` is `true` exactly when `G` contains a four-cycle
(`fourCycleAnswer_unfold` in this folder's
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)). It is `noncomputable` because it
decides the proposition classically; its value is still a definite Boolean. For example, with `⊤`
the complete graph,

```lean
example : fourCycleAnswer (⊤ : SimpleGraph (Fin 4)) = true :=
  (fourCycleAnswer_eq_true_iff _).mpr ⟨0, 1, 2, 3, by decide⟩

example : fourCycleAnswer (⊤ : SimpleGraph (Fin 3)) = false :=
  Bool.eq_false_iff.mpr fun h =>
    Upper.not_hasFourCycle_of_lt_four (by norm_num) _ ((fourCycleAnswer_eq_true_iff _).mp h)
```

The index set of the adjacency oracle and the input string of a graph, from
[PlainEndpoints.lean](../../four-cycle/QuantumQueryProblems/FourCycle/PlainEndpoints.lean#L45),
[PlainEndpoints.lean](../../four-cycle/QuantumQueryProblems/FourCycle/PlainEndpoints.lean#L49)
and [Basic.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Basic.lean#L101):

```lean
abbrev OffDiag (N : ℕ) : Type := {e : Sym2 (Fin N) // ¬ e.IsDiag}
```

```lean
noncomputable def offRead {N : ℕ} (G : SimpleGraph (Fin N)) : OffDiag N → Bool :=
  fun e => adjRead G e.1
```

```lean
noncomputable def adjRead {N : ℕ} (G : SimpleGraph (Fin N)) : Sym2 (Fin N) → Bool := fun e => by
  classical exact decide (e ∈ G.edgeSet)
```

[`Sym2 (Fin N)`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Sym/Sym2.html#Sym2)
is the type of unordered pairs `s(u, v) = s(v, u)`, including the diagonal pairs `s(v, v)`, which
are the ones satisfying `IsDiag`. So `OffDiag N` is the set of pairs of distinct vertices, the
paper's index set `([N] choose 2)`. `offRead G` is the input string of `G`: the bit of `s(u, v)` is
`true` exactly when `uv` is an edge (`offRead_adj`). `adjRead G` is the same string extended to all
of `Sym2 (Fin N)`; it reads `false` on the diagonal (`adjRead_diag`). The library-model forms
below use it.

### The standard query model

The paper's model (Section 3.1): *a quantum query algorithm with `t` queries consists of a
finite-dimensional workspace, an initial state, `t + 1` unitaries that do not depend on the input,
interleaved with `t` applications of the oracle `O_x : |e, b⟩ ↦ |e, b ⊕ x_e⟩` (tensored with the
identity on the rest of the workspace), and a final measurement in the computational basis
followed by a classical readout.* The library's standard model is this model. Its basis and its
oracle
([Quantum/PlainOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/PlainOracle.lean#L47),
[Quantum/PlainOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/PlainOracle.lean#L51)):

```text
abbrev PBasis (ι W : Type) : Type := ι × Bool × W

def plainOracleMap (a : ι → Bool) (p : PBasis ι W) : PBasis ι W :=
  (p.1, xor p.2.1 (a p.1), p.2.2)
```

A basis state is a triple `(e, b, w)`: a query index `e : ι`, an answer bit `b` and a state `w`
of the rest of the workspace, where `W` may be any finite type. A query on the input string `a`
maps `(e, b, w)` to `(e, b ⊕ a e, w)` (`plainOracleMap_unfold`). For example,

```lean
example (a : Fin 3 → Bool) (w : Unit) :
    plainOracleMap a ((1, false, w) : PBasis (Fin 3) Unit) = (1, a 1, w) := by simp
```

An algorithm and its state after `t` queries
([Quantum/PlainOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/PlainOracle.lean#L86),
[Quantum/PlainOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/PlainOracle.lean#L102)):

```text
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

An algorithm fixes a unit initial vector `init`, unitaries `step t` (`step 0` before the first
query, `step t` after the `t`-th), and a `readout` that turns the measured basis state into an
output of type `O`. Nothing in a `PAlg` depends on the input. `A.state a t` is the state after `t`
queries on input `a`, where `plainOracleMat a` is the permutation matrix of `plainOracleMap a`
(`plainOracleMat_mulVec_unfold`, `plainState_zero_unfold`, `plainState_succ_unfold`). An algorithm with `t` queries is a
`PAlg` read after `t` queries: it uses `step 0, …, step t`, the paper's `t + 1` unitaries, and the
later steps play no role. Only queries are counted.

Measuring the final state, and correctness
([Quantum/Measurement.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Measurement.lean#L40),
[Quantum/FiniteHilbert.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/FiniteHilbert.lean#L69),
[Quantum/PlainOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/PlainOracle.lean#L128)):

```text
def qProb (p : H → O) (ψ : H → ℂ) (o : O) : ℝ :=
  ∑ h, if p h = o then Complex.normSq (ψ h) else 0

def qNormSq (ψ : H → ℂ) : ℝ := ∑ h, Complex.normSq (ψ h)

def IsQState (ψ : H → ℂ) : Prop := qNormSq ψ = 1

def PlainComputesWithErrorOn (A : PAlg ι O W) (q : ℕ) (read : X → ι → Bool) (f : X → O)
    (ε : ℝ) : Prop :=
  ∀ x : X, 1 - ε ≤ qProb A.readout (A.state (read x) q) (f x)
```

`qProb A.readout ψ o` is the total squared amplitude of `ψ` on the basis states that the readout
sends to `o`, that is, the probability of the output `o` (`qProb_unfold`). `IsQState ψ` says that
`ψ` is a unit vector (`isQState_unfold`). `PlainComputesWithErrorOn A q read f ε` says that for
every input `x : X`, after `q` queries to the string `read x`, `A` outputs `f x` with probability
at least `1 − ε` (`plainComputesWithErrorOn_unfold`). The type `X` is the set of allowed inputs, and
`read` gives the string that the oracle answers from. This is the paper's "decides `g` on `X` with
error `ε`".

The query complexity
([Quantum/PlainOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/PlainOracle.lean#L134),
[Quantum/PlainOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/PlainOracle.lean#L140)):

```text
def PlainQueryCounts (read : X → ι → Bool) (f : X → O) (ε : ℝ) : Set ℕ :=
  {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : PAlg ι O W),
    PlainComputesWithErrorOn A q read f ε}

noncomputable def plainQQueryOn (read : X → ι → Bool) (f : X → O) (ε : ℝ) : ℕ :=
  sInf (PlainQueryCounts read f ε)
```

`PlainQueryCounts read f ε` is the set of numbers `q` for which some algorithm, on some finite
workspace, decides `f` on `X` with error `ε` in `q` queries. The binders `(_ : Fintype W)` and
`(_ : DecidableEq W)` say that the workspace is a finite type with decidable equality; they are
unnamed because only `A` refers to them. `plainQQueryOn read f ε` is the least such `q`
(`plainQQueryOn_unfold`), which for `ε = 1/3` is the paper's bounded-error query complexity. It
is an `sInf` of a set of natural numbers, and Lean sets `sInf ∅ = 0`, so an upper bound on
`plainQQueryOn` means something only together with the existence of an algorithm.

### The library's value and XOR oracles

The repository's proofs run in the library's main models, and the statements in the standard
model are derived from them at the end. The library's algorithms, `QAlg`, are defined like `PAlg`
on a larger basis: the query index may be `none` (no query) and the answer may be `none` (blank)
([Quantum/Oracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Oracle.lean#L50),
[Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L55),
[Quantum/XorOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/XorOracle.lean#L43),
[Quantum/XorOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/XorOracle.lean#L64)):

```text
abbrev QBasis (ι σ W : Type*) : Type _ := Option ι × Option σ × W

structure QAlg (ι σ O W : Type) [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [Fintype W] [DecidableEq W] where
  init : QBasis ι σ W → ℂ
  init_isQState : IsQState init
  step : ℕ → Matrix (QBasis ι σ W) (QBasis ι σ W) ℂ
  step_unitary : ∀ t, step t ∈ Matrix.unitaryGroup (QBasis ι σ W) ℂ
  readout : QBasis ι σ W → O

def optXor : Option Bool → Option Bool → Option Bool
  | some b, some c => some (xor b c)
  | t, _ => t

def xorOracleMap (a : ι → Bool) : QBasis ι Bool W → QBasis ι Bool W
  | (none, t, w) => (none, t, w)
  | (some i, t, w) => (some i, optXor t (some (a i)), w)
```

The XOR oracle XORs the input bit into a nonblank answer, and does nothing to a blank answer or
when no query is made (`xorOracleMap_some_unfold`, `xorOracleMap_blank_unfold`,
`xorOracleMap_idle_unfold`). `xorState`, `XorComputesWithErrorOn`, `XorQueryCounts` and
`xorQQueryOn` are defined like `PAlg.state`, `PlainComputesWithErrorOn`, `PlainQueryCounts` and
`plainQQueryOn`, with this oracle (`xorState_zero_unfold`, `xorState_succ_unfold`,
`xorComputesWithErrorOn_unfold`, `xorQQueryOn_unfold`). The library's native oracle is the
**value oracle**, which on index `i` exchanges the blank answer with the answer `a i`
([Quantum/Oracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Oracle.lean#L56)); `ComputesWithErrorOn`, `QueryCounts` and
`qQueryOn` are the same notions for it. The library simulates a value query with two XOR queries
and an XOR query with two value queries. In Lean names, the suffix `_std` refers to the value
oracle, not to the standard model of the previous section. For graphs, the library-model
statements use the index type `Sym2 (Fin N)` and the string `adjRead G`, so an algorithm may also
query the diagonal pairs, which always read `0`.

The standard model and the library's XOR model achieve the same query counts on every nonempty
index type
([Quantum/PlainSimulation.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/PlainSimulation.lean#L392)):

```text
theorem plainQueryCounts_eq [Nonempty ι] (read : X → ι → Bool) (f : X → O) (ε : ℝ) :
    PlainQueryCounts read f ε = XorQueryCounts read f ε
```

(restated as `check_plainQueryCounts_eq`, with the library file's `variable` binders written
out). A standard algorithm is a library algorithm that acts as
the identity on the extra basis states. Conversely, the library simulates a `QAlg` with the same
number of queries by parking its query register at a fixed index with the answer in
`(|0⟩ + |1⟩)/√2`, which an XOR leaves unchanged. The repository moves between the index types
`OffDiag N` and `Sym2 (Fin N)` with the library's restriction of an algorithm to an index set with
known zeros: on the diagonal the string `adjRead G` is the constant `0` (`padRead_offIdx_eq`), so
a library algorithm on `Sym2 (Fin N)` gives a standard one on `OffDiag N` with the same number of
queries, once `N ≥ 2` (`plain_of_xor`).

### The shape of the theorems

A **lower bound** has this form:

```text
∀ [N ≥ 10⁴⁵] (W : Type) [finite W] (A : PAlg (OffDiag N) Bool W) (t : ℕ),
  (∀ x : X, 1 − 1/3 ≤ [probability that A outputs the answer for x after t queries to read x]) →
  N^{19/18} / 10⁴⁸ ≤ t
```

An **upper bound** has one of these forms:

```text
∃ q ∈ PlainQueryCounts read answer (1/3), q ≤ [explicit bound]
    -- unfolded: ∃ q, (∃ (W : Type) [finite W] (A : PAlg (OffDiag N) Bool W),
    --              ∀ x : X, 1 − 1/3 ≤ [probability that A outputs the answer after q queries])
    --            ∧ q ≤ [explicit bound]

plainQQueryOn read answer (1/3) ≤ [explicit bound]
```

Check these points when reading one:

1. **Quantifier order.** In a lower bound the algorithm is arbitrary: every finite workspace and
   every `A`. In an upper bound, `W` and `A` come before the input, so one algorithm works for
   every input; it may depend on `N` and on the promise, but not on the graph.
2. **The algorithm sees the input only through queries.** This is built into `PAlg`: `init`, `step`
   and `readout` do not mention the input, and a query reads one bit of `read x`, at the queried
   pair.
3. **Worst case.** Success is required on every allowed input, not on average.
4. **The promise.** The allowed inputs are the type `X`, and `read` gives their strings. For all
   graphs, `X` is `SimpleGraph (Fin N)` and `read` is `offRead`. The other statements use
   bipartite graphs with at most one four-cycle, and graphs satisfying a degree promise.
5. **Numbers.** `t` and `q` are natural numbers, cast to `ℝ` in the bounds, and every bound is an
   inequality of real numbers: in `1 / 3`, `(19 : ℝ) / 18` and `… / 10 ^ 48` the division is real.
   In the types, `N / 2` is natural division (rounding down, as the paper's `⌊N/2⌋`) and
   `N - N / 2` is natural subtraction, which is exact here because `N / 2 ≤ N`.
6. **The least count.** A bound on `plainQQueryOn` needs an algorithm to exist (see above).

## Theorem 1: the lower bound

**Paper.** *Theorem 1 (Lower bound).* Let `N ≥ 10⁴⁵`. Every quantum algorithm that decides whether
an `N`-vertex graph, given by its adjacency-matrix oracle, contains a four-cycle, with success
probability at least `2/3` on every graph, makes at least `N^{19/18}/10⁴⁸` queries. The same bound
holds for an algorithm that is required to be correct only on bipartite graphs with parts
`{1, …, ⌊N/2⌋}` and `{⌊N/2⌋ + 1, …, N}` that contain at most one four-cycle.

Lean states the two claims as two theorems, in the standard model with the pairs of distinct
vertices as indices.

### Theorem 1, first claim: all graphs

The theorem,
[PlainEndpoints.lean](../../four-cycle/QuantumQueryProblems/FourCycle/PlainEndpoints.lean#L81):

```lean
theorem detection_lower_plain {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead
      (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t
```

**Reading it.**
- `hN`: `N ≥ 10⁴⁵`, the paper's threshold.
- `A` is any algorithm, on any finite workspace `W`, that queries the pairs of distinct vertices
  and outputs a bit. `t` is its number of queries.
- `hA`: the allowed inputs are all graphs `G` on `Fin N`, with input string `offRead G`. On every
  one, after `t` queries, `A` outputs `fourCycleAnswer G` with probability at least `1 − 1/3 = 2/3`.
- The conclusion: `t ≥ N^{19/18}/10⁴⁸`, an inequality of real numbers.
- The hypothesis `hA` can be met: for `N ≥ 2`, some algorithm meets it for some `t`
  (`detection_lower_hypothesis_satisfiable`, from the algorithm of Theorem 2).
- In terms of the query complexity, `N^{19/18}/10⁴⁸ ≤ plainQQueryOn offRead fourCycleAnswer (1/3)`
  for `N ≥ 10⁴⁵` (`detection_lower_qQuery`). This is the paper's "in particular, four-cycle
  detection has bounded-error quantum query complexity `Ω(N^{19/18})`".

### Theorem 1, second claim: bipartite graphs with at most one four-cycle

The allowed inputs are bipartite graphs with at most one four-cycle, given by the bits of their
cross pairs
([Basic.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Basic.lean#L123),
[Basic.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Basic.lean#L58),
[Lower/Main.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Lower/Main.lean#L147)):

```lean
def bipGraph (x : α × β → Bool) : SimpleGraph (α ⊕ β) where
  Adj
    | .inl a, .inr b => x (a, b) = true
    | .inr b, .inl a => x (a, b) = true
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> simp at h⟩
```

```lean
def fourCycles [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  ((Finset.univ : Finset (V × V × V × V)).filter
      fun t => IsFourCycle G t.1 t.2.1 t.2.2.1 t.2.2.2).image
    fun t => cycleEdges t.1 t.2.1 t.2.2.1 t.2.2.2
```

```lean
abbrev PromisedBip (a b : ℕ) : Type :=
  {x : Fin a × Fin b → Bool // #(fourCycles (bipGraph x)) ≤ 1}
```

`bipGraph x` is the bipartite graph on the vertex set `α ⊕ β`, with the rows `inl a` on one side
and the columns `inr b` on the other: row `a` and column `b` are adjacent exactly when
`x (a, b) = true`, and no two vertices on the same side are adjacent. `fourCycles G` is the set of
four-cycles of `G`, each recorded as its set of four edges `{ab, bc, cd, da}` (`cycleEdges`, in the
[appendix](#appendix-plumbing)). The eight ways of going around one cycle give the same edge set,
and two different four-cycles have different edge sets, so `#(fourCycles G)`, the size of this
set, is the number of four-cycles of `G`. `PromisedBip a b` is the set of strings
`x : Fin a × Fin b → Bool` whose graph has at most one four-cycle. For example, the complete
bipartite graph `K_{2,3}` has three four-cycles, and removing one of its edges leaves one:

```lean
example : #(fourCycles (bipGraph fun _ : Fin 2 × Fin 3 => true)) = 3 := by
  rw [card_fourCycles_bipGraph]; decide

example : #(fourCycles (bipGraph fun e : Fin 2 × Fin 3 => decide (e ≠ (0, 2)))) = 1 := by
  rw [card_fourCycles_bipGraph]; decide
```

The bipartite graph is placed on the vertices `Fin N`
([Lower/Main.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Lower/Main.lean#L318),
[Lower/Main.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Lower/Main.lean#L314)):

```lean
def liftBip (h : n + m = N) (x : Fin n × Fin m → Bool) : SimpleGraph (Fin N) :=
  (bipGraph x).map (bipEmb h)
```

```lean
def bipEmb (h : n + m = N) : Fin n ⊕ Fin m ↪ Fin N :=
  (finSumFinEquiv.trans (finCongr h)).toEmbedding
```

`bipEmb h` sends row `i` to vertex `i` and column `j` to vertex `n + j` (`bipEmb_inl`,
`bipEmb_inr`), and `liftBip h x` is the image of `bipGraph x` under it
([`SimpleGraph.map`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Maps.html#SimpleGraph.map)).
So row `i` and column `j` are adjacent in `liftBip h x` exactly when `x (i, j) = true`
(`liftBip_adj_cross`), every edge joins a vertex below `n` to a vertex at or above `n`
(`liftBip_adj_parts`), and `liftBip h x` has as many four-cycles as `bipGraph x`
(`card_fourCycles_liftBip`). The theorem takes `n = N / 2` and `m = N − N / 2`; the term
`Nat.add_sub_of_le (Nat.div_le_self N 2)` is the proof that `N / 2 + (N − N / 2) = N`.

The theorem,
[PlainEndpoints.lean](../../four-cycle/QuantumQueryProblems/FourCycle/PlainEndpoints.lean#L110):

```lean
theorem unique_bipartite_detection_lower_plain_offDiag {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type}
    [Fintype W] [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t
      (fun x : PromisedBip (N / 2) (N - N / 2) =>
        offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
      (fun x => fourCycleAnswer (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t
```

**Reading it.**
- `hN`, `A` and `t` are as in the first claim. In particular `A` queries all pairs of distinct
  vertices of `Fin N`, including the pairs inside a part.
- `hA`: the allowed inputs are the strings `x` in `PromisedBip (N/2) (N − N/2)`. The graph of `x` is
  `liftBip … x.1` on `Fin N`, with the parts `{0, …, N/2 − 1}` and `{N/2, …, N − 1}`; `A` reads its
  string `offRead (liftBip … x.1)` and must output `fourCycleAnswer (liftBip … x.1)` with
  probability at least `2/3`. So `A` must be correct on the graphs on `Fin N` whose edges all join
  the two parts and that have at most one four-cycle.
- The conclusion is the same bound.
- The paper's wording follows: `bipartite_lower_paper_form` takes as allowed inputs the graphs `G`
  on `Fin N` such that every edge `uv` has `u < N/2 ↔ N/2 ≤ v`, and `#(fourCycles G) ≤ 1`, and
  proves the same bound from this theorem. (Its statement uses `open Classical`, to count the
  four-cycles of an arbitrary graph.)
- The hypothesis `hA` can be met, by the algorithm of Theorem 2
  (`bipartite_lower_hypothesis_satisfiable`).

**Differences from the paper.**
- *The model.* It is the paper's: `PAlg` on the index set `OffDiag N`, with the oracle
  `|e, b, w⟩ ↦ |e, b ⊕ x_e, w⟩`, any finite workspace and any initial unit vector.
- *The constants.* They are the paper's: the threshold `10⁴⁵` and the constant `10⁴⁸`. The numbers
  are large in both. At the threshold the bound is `10^{-1/2} < 1`
  (`lower_bound_at_threshold`), and it exceeds `N` only for `N > 10⁸⁶⁴`: it is below `N` for
  `1 ≤ N < 10⁸⁶⁴` and equals `N` at `N = 10⁸⁶⁴` (`lower_bound_lt_self`,
  `lower_bound_at_crossover`). Below `10⁸⁶⁴` it is weaker than the `Ω(N)` bound from
  unstructured search that the paper cites as the previous best (a bound not stated in Lean). The
  theorem is an asymptotic statement with checked constants, not a bound for graphs of practical
  size.
- *Indexing.* Lean's vertices are `0, …, N − 1`, so its parts `{0, …, ⌊N/2⌋ − 1}` and
  `{⌊N/2⌋, …, N − 1}` are the paper's parts shifted down by one.
- *The proof.* For the second claim, the paper redirects queries to the pairs inside a part, which
  are known to read `0`. Lean uses the library's restriction of an algorithm to an index set with
  known zeros. This changes the proof, not the statement. The masked finder (Lemma 27) is
  formalized in a weaker form, which also changes only the proof of Theorem 1, not its statement
  (see [what is not formalized](#what-is-not-formalized)).

**Companion statements.** For an algorithm that queries only the cross pairs, as a string
`Fin (N / 2) × Fin (N - N / 2) → Bool`
([PlainEndpoints.lean](../../four-cycle/QuantumQueryProblems/FourCycle/PlainEndpoints.lean#L94)):

```lean
theorem unique_bipartite_detection_lower_plain {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : PAlg (Fin (N / 2) × Fin (N - N / 2)) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t
```

Both this form and the second claim are proved from the library-model form
`Lower.unique_bipartite_detection_lower`. For the second claim, the proof restricts an algorithm on
all pairs of distinct vertices to the cross pairs, the pairs inside a part being known zeros, with
the same number of queries.

In the library's model the first claim reads
([Lower/Main.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Lower/Main.lean#L420)):

```lean
theorem detection_lower (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t
```

Here `N` is an implicit argument from the file's `variable {N : ℕ}` line. `A` is a library XOR
algorithm that may also query the diagonal pairs and make idle queries. The standard-model
theorem is proved from this one: a standard algorithm is a library algorithm with the same
number of queries. The repository also proves the bipartite form in the library's model,
`Lower.unique_bipartite_detection_lower`, and the forms for the value oracle,
`Lower.detection_lower_std` and `Lower.unique_bipartite_detection_lower_std`, with the bound
`N^{19/18}/(2·10⁴⁸)`: two XOR queries simulate one value query, so a value-oracle algorithm with
`t` queries gives an XOR algorithm with `2t` queries, which halves the bound.

## Theorem 2: the upper bound

**Paper.** *Theorem 2 (Upper bound).* Let `N ≥ 2`. Four-cycle detection on `N`-vertex graphs has
bounded-error quantum query complexity at most `1.7·10⁵ N^{5/4}`. More generally, let `D ≥ 1` and
let `𝒢` be a set of graphs on `[N]` such that every graph in `𝒢` without a four-cycle satisfies
`∑_v d_v² ≤ N D²`. Then four-cycle detection on inputs from `𝒢` has bounded-error quantum query
complexity at most `1.4·10⁵ N√D`. The graphs in `𝒢` that contain a four-cycle may have arbitrary
degrees.

Lean's bounds use the constant
([Upper/Main.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Upper/Main.lean#L49)):

```lean
noncomputable def upperConst : ℝ := 8192 * (1 + Real.sqrt 55)
```

So `K = 8192(1 + √55) ≈ 6.89·10⁴`. The bounds below are `2K·2^{1/4}·N^{5/4}` and `2K·N·√D`, and
`2K·2^{1/4} < 1.7·10⁵` and `2K < 1.4·10⁵` (`upperConst_bounds`). The library's construction of
an algorithm from a dual adversary solution of cost `c` uses `8192(1 + c)` value-oracle queries;
the paper's solution has cost `√55·N√D`, and `8192(1 + √55·N√D) ≤ K·N√D` because `N√D ≥ 1`. The
factor `2` comes from simulating each value-oracle query with two XOR queries.

### Theorem 2, first claim: all graphs

The algorithm and the query complexity,
[PlainEndpoints.lean](../../four-cycle/QuantumQueryProblems/FourCycle/PlainEndpoints.lean#L147)
and [PlainEndpoints.lean](../../four-cycle/QuantumQueryProblems/FourCycle/PlainEndpoints.lean#L159):

```lean
theorem exists_plain_upper {N : ℕ} (hN : 2 ≤ N) :
    ∃ q ∈ PlainQueryCounts (fun G : SimpleGraph (Fin N) => offRead G)
        (fun G => fourCycleAnswer G) (1 / 3),
      (q : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4)
```

```lean
theorem detection_upper_plain {N : ℕ} (hN : 2 ≤ N) :
    (plainQQueryOn (fun G : SimpleGraph (Fin N) => offRead G) (fun G => fourCycleAnswer G)
      (1 / 3) : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4)
```

**Reading it.**
- `hN`: `N ≥ 2`, as in the paper.
- `exists_plain_upper`: there are a count `q` and, unfolding `PlainQueryCounts`, a finite
  workspace `W` and one algorithm `A : PAlg (OffDiag N) Bool W`, chosen before the input, such that
  on every graph `G` on `Fin N`, after `q` queries to `offRead G`, `A` outputs `fourCycleAnswer G`
  with probability at least `2/3`. There is no promise. And `q ≤ 2K·2^{1/4}·N^{5/4}`.
- `detection_upper_plain`: the bounded-error query complexity is at most `2K·2^{1/4}·N^{5/4}`.
  Because of `exists_plain_upper`, this least count is a real count, not the value `0` of an
  empty set.
- With the paper's constant: some algorithm uses at most `1.7·10⁵ N^{5/4}` queries
  (`detection_upper_paper_constant`, in the verification file; the repository states only the
  exact constant).

### Theorem 2, second claim: a degree promise

The theorem,
[PlainEndpoints.lean](../../four-cycle/QuantumQueryProblems/FourCycle/PlainEndpoints.lean#L171):

```lean
theorem detection_upper_rms_plain {N : ℕ} (hN : 2 ≤ N) (P : SimpleGraph (Fin N) → Prop)
    [DecidablePred P] {D : ℝ} (hD : 1 ≤ D)
    (hP : ∀ G, P G → ¬ HasFourCycle G → ∑ v, (G.degree v : ℝ) ^ 2 ≤ N * D ^ 2) :
    (plainQQueryOn (fun x : {G // P G} => offRead x.val) (fun x => fourCycleAnswer x.val)
      (1 / 3) : ℝ) ≤ 2 * upperConst * N * Real.sqrt D
```

The source line before it is `open Classical in`.

**Reading it.**
- `P` is any property of graphs on `Fin N`; the paper's `𝒢` is the set `{G // P G}` of graphs with
  the property, and these are the allowed inputs, with strings `offRead G`. The instance argument
  `[DecidablePred P]` is not used by the statement, and every `P` has one classically, so it
  restricts nothing.
- `D` is a real number with `D ≥ 1`.
- `hP`: every graph in `𝒢` without a four-cycle has `∑_v d_v² ≤ N D²`, computed in `ℝ`. Graphs in
  `𝒢` with a four-cycle are not constrained.
- `open Classical in` supplies the decidability of adjacency that Mathlib's `G.degree v` needs (it
  counts a finite set of neighbours). The degree does not depend on how that set is shown to be
  finite (`degree_instance_irrelevant`), so `G.degree v` is the degree `d_v`.
- The conclusion: the bounded-error query complexity on `𝒢` is at most `2K·N·√D`.
- This bounds the least count `plainQQueryOn`. The repository does not export the algorithm for
  this case in the standard model, so the verification file builds it from exported lemmas of the
  repository and the library:
  `rms_plain_algorithm` gives one algorithm, on a finite workspace, that decides four-cycle
  detection on `𝒢` with error `1/3` and at most `2K·N·√D` queries. With the paper's constant,
  at most `1.4·10⁵ N√D` queries (`detection_upper_rms_paper_constant`, in the verification file;
  the repository states only the exact constant).
- The hypothesis `hP` can be met by every graph, with `D = √(2N)` (`rms_hypothesis_all_graphs`),
  and `N·√(√(2N)) = 2^{1/4} N^{5/4}`. This is how the paper gets the first claim from the second,
  using `1.4·2^{1/4} < 1.7`. Lean proves the first claim with the same choice of `D`, but keeps
  the exact constant `2K·2^{1/4}`, which `upperConst_bounds` compares with `1.7·10⁵`.

The bound for all graphs uses the paper's Lemma 31,
[Upper/DegreeMoment.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Upper/DegreeMoment.lean#L61):

```lean
theorem sum_degree_sq_le (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : ¬ HasFourCycle G) :
    ∑ v, G.degree v ^ 2 ≤ 2 * N * (N - 1)
```

A graph on `N` vertices without a four-cycle has `∑_v d_v² ≤ 2N(N − 1)`. This is an inequality of
natural numbers; `N - 1` is natural subtraction, which is exact for `N ≥ 1`, and for `N = 0` both
sides are `0`.

**Differences from the paper.**
- *Explicit constants, slightly smaller than printed.* Lean's constants are
  `2K·2^{1/4} ≈ 1.64·10⁵` and `2K ≈ 1.379·10⁵`, which the paper rounds up to `1.7·10⁵` and
  `1.4·10⁵`. The paper's forms follow (`detection_upper_paper_constant`,
  `detection_upper_rms_paper_constant`), so Lean is slightly stronger here.
- *`N ≥ 2`.* As in the paper. For `N ≤ 1` there are no pairs to query, and the standard model has no
  algorithm at all, since its basis is empty and no vector on an empty basis is a unit vector
  (`no_plain_algorithm`); `plainQQueryOn` is then `sInf ∅ = 0`. The library-model forms below hold
  for every `N`.
- *The set `𝒢`.* The paper's set of graphs on `[N]` is a property `P` of graphs on `Fin N`. The
  two descriptions are the same.
- *The size of the constant.* For `N ≤ 10⁷` the bound `2K·2^{1/4}·N^{5/4}` is at least
  `N(N − 1)/2`, the number of pairs (`upper_bound_vs_trivial`), and reading every pair decides the
  problem with that many queries (a standard fact, not stated in Lean). So the first claim beats
  this trivial algorithm only for larger `N`.
- *What the paper cites.* The paper gets the algorithm from the extended learning graph theorem of
  Carette, Laurière and Magniez (its Theorem 28), and states the dual adversary bound (its
  Theorem 10). The library proves the learning graph theorem for promise problems directly, and
  the construction of an algorithm from a dual solution, with explicit constants; no cited result
  is assumed (see [Check it yourself](#check-it-yourself)). Theorem 10 is not formalized in the
  paper's form for promise problems; the library's promise dual has a different form, and the
  proof goes through it.

**Companion statements.** In the library's model, on the index type `Sym2 (Fin N)` and for every
`N`
([Upper/Main.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Upper/Main.lean#L191)):

```lean
theorem detection_upper (N : ℕ) :
    (xorQQueryOn (fun G : SimpleGraph (Fin N) => adjRead G) (fun G => fourCycleAnswer G)
      (1 / 3) : ℝ) ≤ 2 * upperConst * 2 ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((5 : ℝ) / 4)
```

Its algorithm is `Upper.exists_queryCount_upper` (in the value oracle). The degree-promise form is
`Upper.detection_upper_rms`, from the algorithm `Upper.exists_queryCount_family`. With the
library's value oracle the bounds are `K·2^{1/4}·N^{5/4}` and `K·N·√D`
(`Upper.detection_upper_std`, `Upper.detection_upper_rms_std`).

## Other results

The repository and the library prove more of the paper than this page shows (names relative to
`QuantumQueryProblems.FourCycle` unless written in full):

- Lemma 3, four-cycles and common neighbours: `hasFourCycle_iff_commonNeighbors`,
  `commonNeighbors_subsingleton`.
- Lemma 11, rectangles (four-cycles of a bipartite graph are its `2 × 2` all-ones submatrices):
  `fourCycles_bipGraph`, `card_fourCycles_bipGraph`.
- Lemma 13, planting: `one_sub_le_probOf_plantOK`. Proposition 24, the query bound: `queryBound`.
- Theorem 26, the planted finding bound: `finding_bound_params`, and for the value oracle
  `finding_bound_params_std`.
- Lemma 27, the masked finder, in a weaker form (see below): `maskedFinder_successProbOn`. The
  bound for the square promise problem in the proof of Theorem 1: `Lower.promised_square_bound`.
- Lemma 29, the learning graph: `Upper.upperGraph`, with its dual solution `Upper.hasDualOn_upper`.
  Lemma 30, the witness sizes: `Upper.posCost_le`, `Upper.negCost_le_rms`. Lemma 31:
  `Upper.sum_degree_sq_eq` and `Upper.sum_degree_sq_le` (shown above).
- The results the paper cites from Cornelissen, Gilani and Zhou, proved in the library:
  `QuantumQueryComplexity.FinDist.lemma_4_2` (Lemma 4), `QuantumQueryComplexity.theorem_4_1`
  (Theorem 5), `QuantumQueryComplexity.CondBern.lemma_4_5` and
  `QuantumQueryComplexity.CondBern.lemma_4_6` (Lemmas 7 and 8), and
  `QuantumQueryComplexity.CondBern.recordComm_sq_le`,
  `QuantumQueryComplexity.CondBern.infNormSq_recordComm_mul_le`,
  `QuantumQueryComplexity.CondBern.condDiff_comm_recordComm_sq_le`,
  `QuantumQueryComplexity.FinDist.phaseOp_comm_resolvent` (Lemma 9). The extended learning graph
  theorem (Theorem 28): `QuantumQueryComplexity.ExtLearningGraph.hasDualOn`. The algorithm from a
  dual solution: `QuantumQueryComplexity.exists_algorithm_of_dualPairOn_uniform`.

The repository's [paper correspondence](../../four-cycle/PAPER_CORRESPONDENCE.md) maps the
intermediate results of the paper to Lean.

## What is not formalized

- **The query count of Lemma 27.** The paper's masked finder makes `672t` XOR queries. Lean's makes
  `672t` value-oracle queries, which is `1344t` XOR queries, and the proof of Theorem 1 applies the
  planted finding bound (Theorem 26) with `1344t + 4` in place of the paper's `672t + 4`. Both give
  the constant of Theorem 1, so the headline statement is unaffected.
- **Theorem 10 in the paper's form for promise problems.** The paper's vector form of the dual
  adversary bound, with separate vector families on the negative and positive inputs and separate
  bounds `C₀` and `C₁`, is formalized only for total functions. For promise problems the library
  has a dual of a different form (`QuantumQueryComplexity.DualPairOn`: one pair of vector families,
  constrained for every pair of inputs) and the construction of an algorithm from it
  (`QuantumQueryComplexity.exists_algorithm_of_dualPairOn_uniform`), and the proof of Theorem 2
  uses these: it proves the learning graph theorem (Theorem 28) directly in this form.
- **Remark 32**, that the learning graph is tight on incidence graphs of projective planes.
- **The example after Theorem 2**, `O(N^{7/6})` queries when the inputs without a four-cycle have
  root-mean-square degree `O(N^{1/3})`, is not stated separately. It is the second claim with
  `D = O(N^{1/3})`.

The proofs assume no result that the paper cites: the axiom check below shows that they use
nothing beyond Lean's standard axioms.

## Check it yourself

You do not need to trust this page. [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
restates each theorem shown above in a `lean` block word for word, as `check_…`, and proves each
by citing the repository's theorem. If the file compiles, the repository proves exactly these
statements. The file also proves
the small facts this page cites:
- the unfolded library definitions quoted in `text` blocks: `plainOracleMap_unfold`,
  `plainOracleMat_mulVec_unfold`, `plainState_zero_unfold`, `plainState_succ_unfold`,
  `isQState_unfold`, `qProb_unfold`,
  `plainComputesWithErrorOn_unfold`, `plainQQueryOn_unfold`, `xorOracleMap_some_unfold`,
  `xorOracleMap_blank_unfold`, `xorOracleMap_idle_unfold`, `xorComputesWithErrorOn_unfold`,
  `xorState_zero_unfold`, `xorState_succ_unfold`, `xorQQueryOn_unfold`, and
  `check_plainQueryCounts_eq`;
- the graphs and strings: `fourCycleAnswer_unfold`, `offRead_adj`, `adjRead_diag`,
  `offDiag_isEmpty`, `no_plain_algorithm`, `bipEmb_inl`, `bipEmb_inr`, `liftBip_adj_cross`,
  `liftBip_adj_parts`, `card_fourCycles_liftBip` (with `isFourCycle_map_iff`, `cycleEdges_map`,
  `card_fourCycles_map`), `degree_instance_irrelevant`, `padRead_offIdx_eq`, `plain_of_xor`;
- Theorem 1: `detection_lower_hypothesis_satisfiable`, `bipartite_lower_hypothesis_satisfiable`,
  `detection_lower_qQuery`, `bipartite_lower_paper_form`, and the numbers
  `lower_bound_at_threshold`, `lower_bound_lt_self`, `lower_bound_at_crossover`;
- Theorem 2: `upperConst_bounds`, `detection_upper_paper_constant`, `upper_bound_vs_trivial`,
  `rms_plain_algorithm`, `rms_hypothesis_all_graphs`, `detection_upper_rms_paper_constant`.

It also contains the page's examples. The Lean blocks on this page are copied verbatim from the
linked source files, so the definitions they show are the ones the theorems use.

After every theorem, `#print axioms` lists the axioms its proof depends on, and `#guard_msgs`
makes the file fail to compile unless the list is exactly the expected one: Lean's three standard
axioms `propext`, `Classical.choice` and `Quot.sound`, or fewer. In particular there is no
`sorryAx` (an unfinished proof) and no extra assumption. Lean's kernel checked every proof when
`lake build` compiled the repository and the library, and `#print axioms` follows every dependency of a theorem down
to the axioms, so an unfinished proof anywhere beneath a theorem would show up there as `sorryAx`.

To run the checks, install Lean's toolchain manager [`elan`](https://github.com/leanprover/elan),
then:

```sh
git clone https://github.com/troyjlee/quantum-query-problems.git
cd quantum-query-problems
lake exe cache get        # download prebuilt Mathlib
lake build QuantumQueryProblems.FourCycle.PlainEndpoints
lake env lean papers/four-cycle/VerifyHeadlineTheorems.lean
```

The last command should finish with no output.

## Appendix: plumbing

`fourCycles` records a cycle by its edge set, and needs adjacency to be decidable to filter the
quadruples of vertices. These are
([Basic.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Basic.lean#L53),
[Basic.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Basic.lean#L45),
[Basic.lean](../../four-cycle/QuantumQueryProblems/FourCycle/Basic.lean#L143)):

```lean
def cycleEdges [DecidableEq V] (a b c d : V) : Finset (Sym2 V) :=
  {s(a, b), s(b, c), s(c, d), s(d, a)}
```

```lean
instance [DecidableEq V] [DecidableRel G.Adj] (a b c d : V) :
    Decidable (IsFourCycle G a b c d) := by
  unfold IsFourCycle; infer_instance
```

```lean
instance (x : α × β → Bool) : DecidableRel (bipGraph x).Adj
  | .inl a, .inr b => inferInstanceAs (Decidable (x (a, b) = true))
  | .inr b, .inl a => inferInstanceAs (Decidable (x (a, b) = true))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id
```

`cycleEdges a b c d` is the set `{ab, bc, cd, da}` of unordered pairs. The two instances decide
`IsFourCycle` from the decidability of equality and adjacency, and decide adjacency in `bipGraph x`
by reading the bit `x (a, b)` for a row and a column and answering "no" for two vertices on the
same side. They agree with the definitions they decide; a decision procedure cannot change the
truth value of a proposition, only compute it.
