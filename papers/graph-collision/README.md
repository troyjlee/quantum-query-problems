# Graph collision in Lean: the headline theorems

**Paper:** [CGKLPZ26] A. Cornelissen, A. S. Gilani, S. Kintali, F. Le Gall, S. Patro and X. Zhou,
*Breaking the quantum barriers for Graph Collision*,
[arXiv:2611.05356](https://arxiv.org/abs/2611.05356) (v1).

In the graph collision problem a graph `G` on `n` vertices is known in advance, and an input
`x ∈ {0, 1}^V` marks some of its vertices. The task is to decide whether some edge has both
endpoints marked, with as few queries to `x` as possible. The paper gives a quantum algorithm with
`Õ(n^{11/17})` queries for every graph, refuting a conjectured `Ω(n^{2/3})` lower bound, and a
graph on which `Ω(√(n log n))` queries are needed. This page shows the Lean statements of these
theorems and explains how to read them. You do not need to read any Lean proofs. Lean's kernel
checks those, so what matters is whether the *statements* say what the paper says. With the
reading guide below, you can compare each statement with the paper in a few minutes. At the end we
explain how to confirm that the proofs are complete.

The repository also contains a separate [five-eighths upper bound](../../docs/graph-collision/FIVE_EIGHTHS.md)
for arbitrary graphs and a bound for rectangular bipartite graphs.

| Paper | Lean theorem (namespace `QuantumQueryProblems.GraphCollision`) |
| --- | --- |
| Theorem 1.1: `Õ(n^{11/17})` queries for every graph | [`Upper.theorem_1_1`](#theorem-11-the-upper-bound) |
| Theorem 6.1: `Ω(q √(log q))` queries for the incidence graph `G_q` | [`Lower.theorem_6_1`](#theorem-61-the-incidence-graphs) |
| Theorem 1.2: `Ω(√(n log n))` queries for a graph on `n` vertices | [`Lower.theorem_1_2`](#theorem-12-a-hard-graph-on-n-vertices) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted. The model of quantum
algorithms comes from the `QuantumQueryComplexity` library, which this repository uses as a
dependency; its definitions are quoted in `text` blocks (with comments omitted), with links to the
library's source at the pinned revision.

## How to read the statements

### Graphs, inputs and graph collision

| Paper | Lean | Meaning |
| --- | --- | --- |
| known graph `G = (V, E)` on `n` vertices | `G : SimpleGraph V`, with `[Fintype V]` and `n = Fintype.card V` | a simple undirected graph on a finite vertex type |
| vertex set `[n]` | `Fin n` | `Fin n = {0, …, n − 1}` |
| input `x ∈ {0, 1}^V` | `x : V → Bool` | `true` marks a vertex |
| positive input | `HasCollision G x` | some edge has both endpoints marked |
| `gc_G` | `graphCollision G : (V → Bool) → Bool` | the Boolean function to compute |
| point–line incidence graph `G_q` | `incGraph F`, for a finite field `F` with `q = Fintype.card F` | see [Theorem 6.1](#theorem-61-the-incidence-graphs) |
| `ln x`, `√x` | `Real.log x`, `√x` | the natural logarithm and the real square root |
| `n^{11/17}` | `(n : ℝ) ^ ((11 : ℝ) / 17)` | a real power |
| `⌈y⌉` | `⌈y⌉₊` | the least natural number `≥ y` |

A [`SimpleGraph V`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Basic.html#SimpleGraph)
is a symmetric, irreflexive adjacency relation `G.Adj` on `V`: an undirected graph with no loops
and no multiple edges, as in the paper. The problem, from
[Basic.lean](../../QuantumQueryProblems/GraphCollision/Basic.lean#L47):

```lean
def HasCollision (G : SimpleGraph V) (x : V → Bool) : Prop :=
  ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true
```

```lean
def graphCollision (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : Bool :=
  decide (HasCollision G x)
```

`HasCollision G x` says that some edge `uv` of `G` has both endpoints marked. `graphCollision G` is
the paper's `gc_G`: `decide` turns this proposition into a Boolean, using a procedure that decides
adjacency (the argument `[DecidableRel G.Adj]`) and the finiteness of `V`. In classical logic every
graph has such a procedure, so this argument excludes no graph, and the value does not depend on
which procedure is used (`graphCollision_instance_irrelevant` in this folder's
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean); `graphCollision_unfold` and
`hasCollision_unfold` there restate the two definitions). The library states the correspondence
([Basic.lean](../../QuantumQueryProblems/GraphCollision/Basic.lean#L71)):

```lean
theorem graphCollision_eq_true_iff (x : V → Bool) :
    graphCollision G x = true ↔ HasCollision G x
```

Here `G` comes from the file's `variable` line, `{G : SimpleGraph V} [DecidableRel G.Adj]`. The
function `graphCollision G` is total: every `x : V → Bool` is an input, and there is no promise.
For example, on the triangle (the complete graph on `Fin 3`), two marked vertices make a collision
and one does not:

```lean
example : graphCollision (⊤ : SimpleGraph (Fin 3)) ![true, true, false] = true := by decide

example : graphCollision (⊤ : SimpleGraph (Fin 3)) ![true, false, false] = false := by decide
```

Here `![a, b, c]` is the input with bits `a, b, c` at vertices `0, 1, 2`. The examples are checked
in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean).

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

For graph collision the query indices are the vertices (`ι = V`), the alphabet is `σ = Bool`, and
the output is a `Bool`: every algorithm in the theorems is a `QAlg V Bool Bool W`. The state space
has a basis indexed by triples: a query index (`none` means no query), an answer register (`none`
means blank), and a workspace `W`, which may be any finite type. An algorithm fixes an initial
vector `init` of norm `1` (`IsQState init`, that is, `∑ h, Complex.normSq (init h) = 1`;
`isQState_unfold`), unitaries `step t` (`step 0` before the first query, `step t` after the
`t`-th), and a `readout` that turns the measured basis state into an output. The final measurement is in the
basis of `QBasis`; a measurement in another basis can be folded into the last unitary. Nothing in
a `QAlg` depends on the input. The input enters only through the queries
([Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L72),
[Quantum/Oracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Oracle.lean#L56)):

```text
def state (A : QAlg ι σ O W) (a : ι → σ) : ℕ → (QBasis ι σ W → ℂ)
  | 0 => A.step 0 *ᵥ A.init
  | t + 1 => A.step (t + 1) *ᵥ (oracleMat a *ᵥ A.state a t)

def oracleMap (a : ι → σ) : QBasis ι σ W → QBasis ι σ W
  | (none, t, w) => (none, t, w)
  | (some i, t, w) => (some i, Equiv.swap none (some (a i)) t, w)
```

`A.state a t` is the state after `t` queries on input `a`; `M *ᵥ ψ` is the product of the matrix
`M` and the vector `ψ`. Each query applies `oracleMat a`, the
permutation matrix of `oracleMap a`: on index `i` it swaps a blank answer with the answer `a i`,
and it does nothing when no query is made. This is the **value oracle**. Measuring the final state
gives output `o` with probability
([Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L95),
[Quantum/Measurement.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Measurement.lean#L40))

```text
def prob (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) (o : O) : ℝ :=
  qProb A.readout (A.state a t) o

def qProb (p : H → O) (ψ : H → ℂ) (o : O) : ℝ :=
  ∑ h, if p h = o then Complex.normSq (ψ h) else 0
```

the total squared amplitude on basis states that the readout sends to `o` (`prob_unfold`).
`state_zero_unfold`, `state_succ_unfold`, `oracleMap_some`, `oracleMap_none` and
`oracleMat_mulVec` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) check these
descriptions. Only queries
are counted; the unitaries between them are free. The paper says the same: "Only queries to `x`
are counted; all computation involving the known graph is free."

**Correctness.** An algorithm computes a function `f` with error `ε` when it outputs the right value
with probability at least `1 − ε` on every input
([Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L113)):

```text
def ComputesWithErrorOn (A : QAlg ι σ O W) (q : ℕ) (read : X → ι → σ) (f : X → O)
    (ε : ℝ) : Prop :=
  ∀ x : X, 1 - ε ≤ A.prob (read x) q (f x)
```

`ComputesWithErrorOn A q read f ε` says that after `q` queries, on every input `x`, `A` outputs
`f x` with probability at least `1 − ε` (`computesWithErrorOn_unfold`). In the theorems below,
`read` is `id` (the input is the marking itself) and `f` is `graphCollision G`. Since an algorithm
may make idle steps (index `none`), "after `q` queries" means "with at most `q` queries".

The library's smallest algorithms show the model at work. `projAlg σ i` starts in the basis state
with index `i` and a blank answer, makes one query, and outputs the answer register, an
`Option σ`; the query swaps the blank answer with `x i`, so it outputs `some (x i)` with certainty
(error `0`). `constAlg ι σ c` makes no query and always outputs `c`; on a graph with no edges it
computes graph collision exactly:

```lean
example : ComputesWithErrorOn (projAlg Bool (0 : Fin 2)) 1 id (fun x => some (x 0)) 0 :=
  computesWithErrorOn_proj id 0 le_rfl
```

```lean
example : ComputesWithErrorOn (constAlg (Fin 3) Bool false) 0 id
    (graphCollision (⊥ : SimpleGraph (Fin 3))) 0 :=
  computesWithErrorOn_const id false (fun x => by simp [graphCollision, HasCollision]) le_rfl
```

**Query complexity.** For a total function `f`, `boundedErrorQQuery f` is `Q₂(f)` with the value
oracle: the least `q` for which some algorithm, on some finite workspace, computes `f` with error
at most `1/3` in `q` value queries
([Quantum/Complexity.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Complexity.lean#L34)):

```text
def QueryCounts (read : X → ι → σ) (f : X → O) (ε : ℝ) : Set ℕ :=
  {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
    ComputesWithErrorOn A q read f ε}

noncomputable def qQueryOn (read : X → ι → σ) (f : X → O) (ε : ℝ) : ℕ :=
  sInf (QueryCounts read f ε)

noncomputable abbrev qQuery (f : (ι → σ) → O) (ε : ℝ) : ℕ :=
  qQueryOn (X := ι → σ) id f ε

noncomputable abbrev boundedErrorQQuery (f : (ι → σ) → O) : ℕ :=
  qQuery f (1 / 3)
```

(`boundedErrorQQuery_unfold`.) It is an `sInf` of a set of natural numbers, and Lean sets
`sInf ∅ = 0`; so an upper bound on `boundedErrorQQuery f` means something only together with the
existence of an algorithm, which [Theorem 1.1](#theorem-11-the-upper-bound) provides. A lower
bound on it is meaningful as stated. In statements such as
`∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg …), …`, the binders `(_ : Fintype W)`
and `(_ : DecidableEq W)` say that the workspace `W` is a finite type with decidable equality;
they are unnamed because only `A` refers to them.

**The XOR oracle.** The paper does not name its oracle. For Boolean inputs the usual one is
`|i, b⟩ ↦ |i, b ⊕ x_i⟩`. The library's version, like the value oracle, keeps the "no query"
index and the blank answer, on which it acts as the identity
([Quantum/XorOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/XorOracle.lean#L43)):

```text
def optXor : Option Bool → Option Bool → Option Bool
  | some b, some c => some (xor b c)
  | t, _ => t

def xorOracleMap (a : ι → Bool) : QBasis ι Bool W → QBasis ι Bool W
  | (none, t, w) => (none, t, w)
  | (some i, t, w) => (some i, optXor t (some (a i)), w)
```

`xorState`, `XorComputesWithErrorOn` and `xorQQueryOn` are defined like `state`,
`ComputesWithErrorOn` and `qQueryOn`, with the XOR oracle in place of the value oracle
([Quantum/XorOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/XorOracle.lean#L124);
`xorOracleMap_some_some`, `xorOracleMap_some_none`, `xorOracleMap_none`, `xorState_zero_unfold`,
`xorState_succ_unfold`, `xorOracleMat_mulVec`, `xorComputesWithErrorOn_unfold`,
`xorQQueryOn_unfold`). So `xorQQueryOn id f (1/3)` is `Q₂(f)` with the XOR oracle. The library
proves that each oracle simulates the other at two queries per query, with the same error
([Quantum/Simulation.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Simulation.lean#L445);
restated as `value_to_xor_simulation` and `xor_to_value_simulation`). So every bound below holds
in both models, with the constant changed by a factor `2`. The library states each headline bound
in both models, except the high-probability form of Theorem 1.1, which it states only with the
value oracle.

The standard model has no "no query" index and no blank answer. An algorithm of that model is a
`QAlg` with the XOR oracle that never uses these extra basis states, so a lower bound for every
`QAlg` with the XOR oracle covers it. Conversely, a `QAlg` that uses them can be run with the
standard oracle at the same number of queries: record those branches, with their index, in the
workspace, and on them query a fixed vertex with the answer qubit in `(|0⟩ + |1⟩)/√2`, which the
XOR oracle leaves unchanged. (Both are observations about the models, not Lean theorems.) So for
the paper's `Q₂` in the standard model, the statements that apply are the XOR forms, which the page
shows as companions; the value-oracle forms differ from them by a factor at most `2`.

### The shape of the theorems

An **upper bound** has this form:

```text
∀ (G : SimpleGraph V) [decidable adjacency] (ε > 0),
  ∃ (W : Type) [finite W] (A : QAlg V Bool Bool W),
    ComputesWithErrorOn A [budget in n and ε] id (graphCollision G) ε
```

A **lower bound** has this form:

```text
∀ [sizes meeting the hypotheses] (W : Type) [finite W] (A : QAlg V Bool Bool W) (t : ℕ),
  ComputesWithErrorOn A t id (graphCollision [the fixed graph]) (1 / 3) →
  [explicit function of n] ≤ t
```

Check these points when reading one:

1. **Quantifier order.** In an upper bound, `W` and `A` come after the graph and before the input,
   so one algorithm works for every input; it may depend on the known graph `G` and on `ε`, as in
   the paper. In a lower bound the graph is fixed first and the algorithm is arbitrary: every
   finite workspace, every `A`, every number of queries `t`.
2. **The algorithm sees the input only through queries.** This is built into `QAlg`: `init`,
   `step` and `readout` do not mention the input.
3. **Worst case.** Correctness is required on every input, not on average.
4. **No promise.** `graphCollision G` is total; every marking is an input.
5. **Numbers.** `t` and the budgets are natural numbers; the bounds are real inequalities.
   Natural numbers are converted to reals, sometimes by a written cast such as `(n : ℝ)` and
   sometimes automatically: in `√(n * Real.log n) / 30000 ≤ t`, both `n` and `t` are read as real
   numbers. Every division in the bounds, including `1 / 3` and
   `(11 : ℝ) / 17`, is division of real numbers. Logarithms are natural (`Real.log`); the paper's
   preliminaries use base two, which inside `O` and `Ω` changes nothing (`ln x = ln 2 · log₂ x`,
   `log_eq_log_two_mul_logb`).

## Theorem 1.1: the upper bound

**Paper.** *Theorem 1.1.* There is a quantum algorithm that solves the graph collision problem on
any `n`-vertex graph with high probability using `Õ(n^{11/17})` queries. Here `Õ` suppresses
factors polynomial in `log n`. The paper's preliminaries take error probabilities to be inverse
polynomial in `n` unless stated otherwise, and we read "with high probability" the same way. The
proof (Section 4.3) builds an algorithm with error `1/3` and repeats it `O(log n)` times.

The budget
([Upper/Main.lean](../../QuantumQueryProblems/GraphCollision/Upper/Main.lean#L68)):

```lean
noncomputable def upperBudget (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
      (1 + Real.log (1 / ε))⌉₊
```

So `upperBudget n ε = ⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉` (`upperBudget_unfold`).
Here `n` is a natural number and `Real.log (n + 1)` is the logarithm of the real number `n + 1`.

The theorem,
[Upper/Main.lean](../../QuantumQueryProblems/GraphCollision/Upper/Main.lean#L587):

```lean
theorem theorem_1_1 (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (upperBudget (Fintype.card V) ε) id (graphCollision G) ε
```

The file declares `variable {V : Type} [Fintype V] [DecidableEq V]`, so the vertex type is any
finite type with decidable equality, and `n = Fintype.card V`.

**Reading it.**
- For every known graph `G` on `V` and every error `ε > 0` there is a finite workspace `W` and
  one algorithm `A`. `A` may depend on `G` and `ε`, but not on the input.
- `ComputesWithErrorOn A (upperBudget n ε) id (graphCollision G) ε`: after
  `⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉` value queries, on every input
  `x : V → Bool`, `A` outputs `graphCollision G x` with probability at least `1 − ε`.
- For a fixed `ε`, the budget is `O(n^{11/17} log²⁰ n)`, which is the paper's `Õ(n^{11/17})`, with
  the constant and the power of the logarithm written out.
- For `ε ≥ 1` the conclusion holds for every algorithm, since a probability is at least `0`. The
  cases of interest are small errors, such as `ε = 1/3` or `ε = n^{-a}`.

**Differences from the paper.**
- *Explicit constant, every `n`, any vertex type.* The paper hides polylogarithmic factors and,
  for bounded `n`, queries all input bits. Lean gives the constant `10³⁹` and the factor
  `(1 + ln(n + 1))²⁰`, and holds for every `n` with one constant, including `n ≤ 1`, where there is
  no edge and the constant answer `false` is exact. The vertex type is any finite type, not only
  `Fin n`. All of this makes the Lean statement stronger.
- *The error.* Lean takes any `ε > 0`, with two-sided error on every input, at a cost factor
  `1 + ln(1/ε)`. The paper's "with high probability" is the companion statement
  `theorem_1_1_high_probability` below. The paper gets it by majority vote over `O(log n)` runs;
  Lean gets it by choosing `ε = n^{-a}`, since every subroutine already pays `1 + ln(1/ε)`. This
  changes the proof, not the statement.
- *The oracle.* The theorem uses the value oracle. With the XOR oracle of the standard model the
  budget doubles (`theorem_1_1_xor` below).
- *The size of the constant.* For every `n ≤ 10^110` and every `0 < ε ≤ 1` the budget is at least
  `n`, the number of queries that reads every input bit (`card_le_upperBudget`). The theorem is an
  asymptotic statement with a checked constant, not a practical bound.
- *What the paper cites.* The algorithm uses quantum counting and sampling, combined tests and
  quantum walk search, which the paper cites from the literature (its Lemmas 2.4–2.6). The library
  proves the forms the proof uses, so no cited result is assumed (see
  [Check it yourself](#check-it-yourself)). The repository's
  [paper correspondence](../../docs/graph-collision/PAPER_CORRESPONDENCE.md) lists where the Lean
  proof departs from the paper's; for example, every subroutine has a query budget that holds on
  every execution, so no global cutoff is needed. These change the proof, not the statement.

**Companion statements.** The query complexity, with the ceiling and `ε = 1/3` absorbed into the
constant
([Upper/Main.lean](../../QuantumQueryProblems/GraphCollision/Upper/Main.lean#L601)):

```lean
theorem theorem_1_1_real (G : SimpleGraph V) [DecidableRel G.Adj] :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      3 * 10 ^ 39 * (Fintype.card V : ℝ) ^ ((11 : ℝ) / 17) *
        (1 + Real.log (Fintype.card V + 1)) ^ 20
```

and the high-probability form, with its budget
([Upper/Main.lean](../../QuantumQueryProblems/GraphCollision/Upper/Main.lean#L74),
[Upper/Main.lean](../../QuantumQueryProblems/GraphCollision/Upper/Main.lean#L628)):

```lean
noncomputable def highProbBudget (n a : ℕ) : ℕ :=
  ⌈10 ^ 39 * (a + 1) * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 21⌉₊
```

```lean
theorem theorem_1_1_high_probability (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (highProbBudget (Fintype.card V) a) id (graphCollision G)
        ((Fintype.card V : ℝ) ^ (-(a : ℝ)))
```

`theorem_1_1_real` says `Q₂(gc_G) ≤ 3·10³⁹ n^{11/17} (1 + ln(n + 1))²⁰` for every graph and every
`n`; Theorem 1.1 supplies the algorithm, so the `sInf` is over a nonempty set. In
`theorem_1_1_high_probability`, for each natural number `a` the error is `n^{-a}` (a real power)
and the budget `⌈10³⁹ (a + 1) n^{11/17} (1 + ln(n + 1))²¹⌉` (`highProbBudget_unfold`) is still
`Õ(n^{11/17})` for fixed `a`.
For `a = 0` or `n = 1` the error `n^{-a} = 1` makes the statement trivial; for `n ≥ 2` and
`a ≥ 1` the error is at most `1/2` and tends to `0` with `n`; for `n = 0` and `a ≥ 1` it is `0`
(Lean sets `0^x = 0` for `x ≠ 0`), which the constant answer `false` meets, since there is no
edge.

With the XOR oracle
([Upper/Main.lean](../../QuantumQueryProblems/GraphCollision/Upper/Main.lean#L612)):

```lean
theorem theorem_1_1_xor (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      XorComputesWithErrorOn A (2 * upperBudget (Fintype.card V) ε) id (graphCollision G) ε
```

## Theorem 6.1: the incidence graphs

**Paper.** Let `q` be a prime power. Points and nonvertical lines are two disjoint copies of
`F_q²`; the point `(a, b)` is incident to the line `(s, t)` when `b = s a + t`. `G_q` is the
bipartite graph joining each point to the lines through it, so it has `2q²` vertices, degree `q`
and `q³` edges. *Theorem 6.1.* For all sufficiently large prime powers `q`,
`Q₂(gc_{G_q}) = Ω(q √(log q))`. (Its second sentence is Theorem 1.2, below.)

The graph, from
[Lower/Incidence.lean](../../QuantumQueryProblems/GraphCollision/Lower/Incidence.lean#L37):

```lean
def Incident (P L : F × F) : Prop := P.2 = L.1 * P.1 + L.2
```

```lean
abbrev IncVertex : Type := (F × F) ⊕ (F × F)
```

```lean
def incGraph : SimpleGraph (IncVertex F) where
  Adj u v := match u, v with
    | Sum.inl P, Sum.inr L => Incident F P L
    | Sum.inr L, Sum.inl P => Incident F P L
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u h => by cases u <;> simp_all⟩
```

The file declares `variable (F : Type) [Field F] [Fintype F] [DecidableEq F]`: `F` is any finite
field with decidable equality, and `q = Fintype.card F`. (`incGraph` itself uses only the field
operations; the statements below use the other two.) A point `P = (a, b)` and a line
`L = (s, t)` are both pairs in `F × F`; `Incident F P L` says `b = s a + t`. The vertices are the
disjoint union `(F × F) ⊕ (F × F)`: points `Sum.inl P` and lines `Sum.inr L`. A point and a line are adjacent exactly when they are
incident, in either order, and there are no other edges; `symm` and `loopless` are the proofs that
this relation is a simple graph (`incident_unfold`, `incGraph_adj_inl_inr`, `incGraph_adj_inr_inl`,
`incGraph_adj_inl_inl` and `incGraph_adj_inr_inr` in
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)). Adjacency is decided by testing the
equation `b = s a + t`, using the decidable equality of `F`
([Lower/Incidence.lean](../../QuantumQueryProblems/GraphCollision/Lower/Incidence.lean#L54)):

```lean
instance : DecidableRel (incGraph F).Adj := fun u v => by
  cases u <;> cases v <;> unfold incGraph <;> infer_instance
```

For example, over the two-element field `ZMod 2`:

```lean
example : (incGraph (ZMod 2)).Adj (Sum.inl (0, 1)) (Sum.inr (1, 1)) := by decide

example : ¬ (incGraph (ZMod 2)).Adj (Sum.inl (1, 1)) (Sum.inr (1, 1)) := by decide
```

The point `(0, 1)` lies on the line `b = a + 1`, and `(1, 1)` does not. The counts of the paper,
[Lower/Incidence.lean](../../QuantumQueryProblems/GraphCollision/Lower/Incidence.lean#L79):

```lean
theorem card_incVertex : Fintype.card (IncVertex F) = 2 * Fintype.card F ^ 2
```

```lean
theorem degree_incGraph (v : IncVertex F) : (incGraph F).degree v = Fintype.card F
```

```lean
theorem card_edgeFinset_incGraph : (incGraph F).edgeFinset.card = Fintype.card F ^ 3
```

The theorem,
[Lower/Main.lean](../../QuantumQueryProblems/GraphCollision/Lower/Main.lean#L131):

```lean
theorem theorem_6_1 (hq : 2 ^ 20 ≤ Fintype.card F) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (IncVertex F) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 5000 ≤ t
```

This file declares `variable {F : Type} [Field F] [Fintype F] [DecidableEq F]`, so `F` is an
implicit argument.

**Reading it.**
- `F` is any finite field with `q = |F| ≥ 2^20` elements.
- `A` is any algorithm, on any finite workspace `W`, that reads markings of the vertices of `G_q`
  with the value oracle and outputs a Boolean. `t` is its number of queries.
- `hA`: on every input, `A` outputs `graphCollision (incGraph F) x` with probability at least
  `2/3`.
- The conclusion: `t ≥ q √(ln q)/5000`, which is the paper's `Ω(q √(log q))`, with the constant
  and the threshold written out.
- The theorem is not vacuous. Fields with at least `2^20` elements exist (the field of order
  `2^20`, `card_hardField_two_pow_41`), and every `G_q` has an algorithm meeting `hA`, by Theorem
  1.1 (`incGraph_hypothesis_can_be_met`).

**Differences from the paper.**
- *Any finite field.* The paper takes `F_q` for a prime power `q`. Lean takes any finite field `F`
  and `q = |F|`. The two describe the same graphs: every finite field has prime-power order, there
  is a field of each prime-power order, and fields of the same order are isomorphic (standard facts,
  not restated in Lean). Since Lean's statement holds for every finite field, it covers the paper's
  `G_q` for every prime power `q ≥ 2^20`.
- *Explicit threshold and constant.* "Sufficiently large" is `q ≥ 2^20`, and the constant is
  `1/5000`. The constant is far from optimized: `q √(ln q)/5000` exceeds `q` only when
  `ln q > 2.5·10⁷` (`incidence_bound_le_card_iff`), and a lower bound of order `q`, the square
  root of the number of vertices, is the one that the paper improves on. So the Lean bound improves
  on it only for astronomically large `q`, although it is the paper's `Ω(q √(log q))`.
- *The logarithm.* `ln q` in place of `log₂ q`, which changes only the constant (see
  [the checklist](#the-shape-of-the-theorems)).
- *The oracle.* The theorem uses the value oracle; the XOR form below has constant `1/10000`.
- *What the paper cites.* The proof applies the general adversary bound of [HLŠ07] (the paper's
  Lemma 2.10, cited with a short reduction). The library proves the form used, for rectangular
  matrices, so no cited result is assumed. The repository's
  [paper correspondence](../../docs/graph-collision/PAPER_CORRESPONDENCE.md) maps the lemmas of
  Section 6 (6.2–6.9) to Lean and records where the statements are rearranged, for example the
  adversary ratio multiplied through by `‖Γ‖`.

**Companion statements.** The query complexity, and the XOR oracle
([Lower/Main.lean](../../QuantumQueryProblems/GraphCollision/Lower/Main.lean#L141)):

```lean
theorem theorem_6_1_boundedErrorQQuery (hq : 2 ^ 20 ≤ Fintype.card F) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 5000 ≤
      boundedErrorQQuery (graphCollision (incGraph F))
```

```lean
theorem theorem_6_1_xor (hq : 2 ^ 20 ≤ Fintype.card F) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (IncVertex F) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 10000 ≤ t
```

## Theorem 1.2: a hard graph on `n` vertices

**Paper.** *Theorem 1.2 (informal version of Theorem 6.1).* There is a family of graphs on `n`
vertices for which the quantum query complexity of graph collision is `Ω(√(n log n))`. The formal
version is the second sentence of Theorem 6.1: for sufficiently large `n`, there is an `n`-vertex
graph `G` with `Q₂(gc_G) = Ω(√(n log n))`. Its proof chooses a power of two `q` with
`2q² ≤ n < 8q²` and adds isolated vertices to `G_q`; "restricting their input bits to zero
recovers the original problem".

The theorem,
[Lower/Padded.lean](../../QuantumQueryProblems/GraphCollision/Lower/Padded.lean#L180):

```lean
theorem theorem_1_2 {n : ℕ} (hn : 2 ^ 41 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3)) :
    √(n * Real.log n) / 30000 ≤ t
```

`hardGraph n` is a graph on `Fin n` that depends only on `n`: the paper's construction, `G_q` over
the field with `q = 2^m` elements, `m = ⌊log₄(n/2)⌋`, padded with isolated vertices. What the
theorem says does not depend on how `hardGraph n` is built, only that it is one graph on `n`
vertices, fixed before the algorithm. Its definition, and the facts that it is the paper's graph,
are in the [appendix](#appendix-the-hard-graph).

**Reading it.**
- `n ≥ 2^41`, about `2.2·10¹²`.
- `A` is any algorithm, on any finite workspace, on inputs `x : Fin n → Bool`, and `t` is its
  number of value queries.
- `hA`: on every input, `A` outputs `graphCollision (hardGraph n) x` with probability at least
  `2/3`.
- The conclusion: `t ≥ √(n ln n)/30000`, which is the paper's `Ω(√(n log n))`, with the constant
  and the threshold written out.
- The theorem is not vacuous: Theorem 1.1 gives an algorithm meeting `hA`
  (`hardGraph_hypothesis_can_be_met`). Together the two theorems give, for every `n ≥ 2^41`,
  `√(n ln n)/30000 ≤ Q₂(gc_{hardGraph n}) ≤ 3·10³⁹ n^{11/17} (1 + ln(n + 1))²⁰` with the value
  oracle (`hardGraph_two_sided`), and
  `√(n ln n)/60000 ≤ Q₂(gc_{hardGraph n}) ≤ 2 · upperBudget n (1/3)` with the XOR oracle
  (`hardGraph_two_sided_xor`).

**Differences from the paper.**
- *A named graph.* The paper says "there is an `n`-vertex graph". Lean names it, which is stronger;
  the existential form is `theorem_1_2_exists` below.
- *Explicit threshold and constant.* "Sufficiently large" is `n ≥ 2^41`, and the constant is
  `1/30000`. The constant is far from optimized: `√(n ln n)/30000` exceeds `√n` only when
  `ln n > 9·10⁸` (`lower_bound_le_sqrt_iff`). So the Lean bound improves on a bound of order `√n`
  only for astronomically large `n`, although it is the paper's `Ω(√(n log n))`.
- *The logarithm.* `ln n` in place of `log₂ n`; only the constant changes.
- *The oracle.* The theorem uses the value oracle; the XOR form below has constant `1/60000`.
- *The padding argument.* The paper reduces the padded graph to `G_q` by fixing the added bits to
  zero, a simulation of algorithms. The library proves that simulation only for the XOR oracle
  (`xorQQueryOn_le_map`). The Lean proof of `theorem_1_2` instead reads the adversary matrix of
  Theorem 6.1 through the padding: at an added vertex the two inputs of every entry agree, so the
  bound is unchanged (`Lower.theorem_6_1_map`). This changes the proof, not the statement.

**Companion statements**
([Lower/Padded.lean](../../QuantumQueryProblems/GraphCollision/Lower/Padded.lean#L202)):

```lean
theorem theorem_1_2_boundedErrorQQuery {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    √(n * Real.log n) / 30000 ≤ boundedErrorQQuery (graphCollision (hardGraph n))
```

```lean
theorem theorem_1_2_xor {n : ℕ} (hn : 2 ^ 41 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3)) :
    √(n * Real.log n) / 60000 ≤ t
```

The paper's form, with the graph chosen before the workspace and the algorithm
([Lower/Padded.lean](../../QuantumQueryProblems/GraphCollision/Lower/Padded.lean#L231)):

```lean
theorem theorem_1_2_exists {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      ∀ {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) Bool Bool W) (t : ℕ),
        ComputesWithErrorOn A t id (graphCollision G) (1 / 3) → √(n * Real.log n) / 30000 ≤ t
```

## Other results

The library proves more of the paper than this page shows:

- Theorem 1.1 as an outcome law: `Upper.exists_upper` gives, for each input, the output
  distribution `P x` of some algorithm with `upperBudget n ε` queries, and says that `P x` gives the
  right answer with probability at least `1 − ε` on every input. Every subroutine of the proof is
  stated in this form. The query
  complexity forms `Upper.theorem_1_1_boundedErrorQQuery` (`Q₂ ≤ upperBudget n (1/3)`) and
  `Upper.theorem_1_1_xorQQuery`, and the XOR forms of the lower bounds
  `Lower.theorem_6_1_xorQQuery` and `Lower.theorem_1_2_xorQQuery`.
- Theorem 6.1 for `G_q` with isolated vertices added along any embedding, `Lower.theorem_6_1_map`,
  and the paper's padding argument for the XOR oracle, `xorQQueryOn_le_map`.
- Section 2: marked volume and Lemma 2.2 (`markedVol`, `markedVol_eq_sum_card`,
  `markedVol_eq_sum_of_partition`), the bipartite double cover of Lemma 2.3 (`doubleCover`,
  `hasCollision_doubleCover_iff`), and the collision tests of Lemmas 2.7–2.9
  (`Upper.exists_coverTest`, `Upper.exists_bipartiteTest`, `Upper.exists_fewMarkedTest`), each with
  an explicit budget.
- Sections 3–4 and Appendix C, the parts that Theorem 1.1 uses: Lemmas 3.2 and 3.3
  (`Upper.thresholding`, `Upper.sqErr_le_of_psi_le`), Lemmas 4.1–4.8 (`Upper.exists_sampleNbr`,
  `Upper.exists_capDegrees`, `Upper.separate_thresholds`, `Upper.exists_sampleSides`,
  `Upper.exists_extract`, `Upper.exists_estimateSums`, `Upper.exists_reduceVolume`,
  `Upper.exists_lowDegree`), and Lemmas C.1 and C.2 (`Upper.piece_bounds`, `Upper.exists_partition`).
- Section 6: the adversary matrix and Lemmas 6.2–6.9, for example `Lower.phiNeg_orthonormal`
  (Lemma 6.2), `Lower.sqrt_le_norm_adversaryGamma` (Lemma 6.4), `Lower.norm_negProj_commutator_le`
  (Lemma 6.6) and `Lower.queryErr_weighted_le` (Lemma 6.9).

The repository's [paper correspondence](../../docs/graph-collision/PAPER_CORRESPONDENCE.md) maps
every one of these to the paper, with the differences of statement and of proof.

## What is not formalized

- **Theorem 3.1**, the elementary `Õ(n^{92/139})` algorithm of Section 3. Theorem 1.1 is stronger;
  only the parts of Section 3 that Section 4 reuses (Lemmas 3.2 and 3.3) are in Lean.
- **Section 5**, functions with positive certificates of size two: the reduction to graph collision
  (Lemma 5.1), the `Õ((nq)^{11/17})` bound for such functions over an alphabet of size `q`
  (Theorem 5.2, stated in the abstract), and Corollaries 5.3 and 5.4.
- **The correspondences between models** described in [Algorithms](#algorithms): that the paper's
  standard-oracle algorithms are exactly the `QAlg`s with the XOR oracle up to the extra basis
  states, and that fields of the same order give isomorphic `G_q`. Lean proves the bounds for every
  `QAlg` with the value oracle and with the XOR oracle, and for every finite field.

The proofs assume no result that the paper cites: the axiom check below shows that they use nothing
beyond Lean's standard axioms.

## Check it yourself

You do not need to trust this page. [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
restates each theorem shown above word for word, as `check_…`, and proves each by citing the
library. If the file compiles, the library proves exactly these statements. The file also proves
the small facts this page cites:
- the unfolded library definitions quoted in `text` blocks: `state_succ_unfold`, `oracleMap_some`,
  `oracleMap_none`, `oracleMat_mulVec`, `prob_unfold`, `computesWithErrorOn_unfold`,
  `boundedErrorQQuery_unfold`, `xorOracleMap_some_some`, `xorOracleMap_some_none`,
  `xorState_succ_unfold`, `xorOracleMat_mulVec`, `xorComputesWithErrorOn_unfold`,
  `xorQQueryOn_unfold`;
- the simulations between the oracles, `value_to_xor_simulation` and `xor_to_value_simulation`,
  and `graphCollision_instance_irrelevant`;
- that the hypotheses of the lower bounds can be met: `incGraph_hypothesis_can_be_met`,
  `hardGraph_hypothesis_can_be_met`, `card_hardField_two_pow_41`; and `hardGraph_two_sided`;
- the numbers the page gives: `card_le_upperBudget`, `lower_bound_le_sqrt_iff`,
  `log_eq_log_two_mul_logb`.

It also contains the page's examples. The Lean blocks on this page are copied verbatim from the
linked source files, so the definitions they show are the ones the theorems use.

After every theorem, `#print axioms` lists the axioms its proof depends on, and `#guard_msgs`
makes the file fail to compile unless the list is exactly the expected one: Lean's three standard
axioms `propext`, `Classical.choice` and `Quot.sound` (two small facts use only `propext`). In
particular there is no `sorryAx` (an unfinished proof) and no extra assumption. Lean's kernel
checked every proof when `lake build` compiled the library, and `#print axioms` follows every
dependency of a theorem down to the axioms, so an unfinished proof anywhere beneath a theorem would
show up there as `sorryAx`.

To run the checks, install Lean's toolchain manager [`elan`](https://github.com/leanprover/elan),
then:

```sh
git clone https://github.com/troyjlee/quantum-query-problems.git
cd quantum-query-problems
lake exe cache get        # download prebuilt Mathlib
lake build QuantumQueryProblems.GraphCollision.Upper.Main \
  QuantumQueryProblems.GraphCollision.Lower.Padded
lake env lean papers/graph-collision/VerifyHeadlineTheorems.lean
```

The last command should finish with no output.

## Appendix: the hard graph

`hardGraph n` is built in three steps
([Lower/Padded.lean](../../QuantumQueryProblems/GraphCollision/Lower/Padded.lean#L45)):

```lean
def gcExp (n : ℕ) : ℕ := Nat.log 4 (n / 2)
```

```lean
def hardField (n : ℕ) : Type := GaloisField 2 (gcExp n)
```

```lean
def hardGraph (n : ℕ) : SimpleGraph (Fin n) :=
  if h : Fintype.card (IncVertex (hardField n)) ≤ n then
    (incGraph (hardField n)).map (finEmb h)
  else ⊥
```

[`Nat.log 4 m`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Log.html#Nat.log)
is `⌊log₄ m⌋` (and `0` for `m = 0`), and `n / 2` is division of natural numbers, rounding down.
So for `n ≥ 2`, `m = gcExp n` is the exponent with `2 · 4^m ≤ n < 8 · 4^m`, and `q = 2^m`
satisfies `2q² ≤ n < 8q²`, as in the paper (`gcExp_unfold`, `hardField_unfold` and
`hardGraph_unfold` restate the three definitions).
[`GaloisField 2 m`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/FieldTheory/Finite/GaloisField.html#GaloisField)
is a field with `2^m` elements (for `m ≥ 1`). `hardGraph n` is `G_q` over this field, carried into
`Fin n` along an embedding by
[`SimpleGraph.map`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Maps.html#SimpleGraph.map):
the images of the vertices of `G_q` are adjacent exactly when the vertices are, and the other
vertices of `Fin n` are isolated. The fallback `⊥` (no edges) is used only when `G_q` does not fit,
which happens only for `n < 8`. The embedding
([Padding.lean](../../QuantumQueryProblems/GraphCollision/Padding.lean#L149)):

```lean
noncomputable def finEmb {n : ℕ} (h : Fintype.card V ≤ n) : V ↪ Fin n :=
  (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb h)
```

It numbers the vertices of `G_q` by
[`Fintype.equivFin`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/EquivFin.html#Fintype.equivFin)
and includes `Fin (2q²)` into `Fin n`. The numbering is a definite bijection that the library never
computes; the theorems hold for whichever one it is. The instances that make these objects
finite and decidable
([Lower/Padded.lean](../../QuantumQueryProblems/GraphCollision/Lower/Padded.lean#L71)):

```lean
instance (n : ℕ) : Field (hardField n) := inferInstanceAs (Field (GaloisField 2 (gcExp n)))
```

```lean
instance (n : ℕ) : Finite (hardField n) := inferInstanceAs (Finite (GaloisField 2 (gcExp n)))
```

```lean
instance (n : ℕ) : Fintype (hardField n) := Fintype.ofFinite _
```

```lean
instance (n : ℕ) : DecidableEq (hardField n) := Classical.decEq _
```

```lean
instance (n : ℕ) : DecidableRel (hardGraph n).Adj := Classical.decRel _
```

The first three say that `hardField n` is the field `GaloisField 2 (gcExp n)` and is finite; the
`Fintype` instance lists its elements in a definite order that the library never computes, and
`Fintype.card` does not depend on the order. The last two decide by classical logic. The
`DecidableEq` instance occurs in none of the statements on this page; the proofs use it when they
apply Theorem 6.1 to this field. The `DecidableRel` instance is the one in `graphCollision
(hardGraph n)`, and by `graphCollision_instance_irrelevant` the choice does not change that
function.

The facts that `hardGraph n` is the paper's graph
([Lower/Padded.lean](../../QuantumQueryProblems/GraphCollision/Lower/Padded.lean#L48)):

```lean
theorem two_mul_four_pow_gcExp_le {n : ℕ} (hn : 2 ≤ n) : 2 * 4 ^ gcExp n ≤ n
```

```lean
theorem lt_eight_mul_four_pow_gcExp (n : ℕ) : n < 8 * 4 ^ gcExp n
```

```lean
theorem twenty_le_gcExp {n : ℕ} (hn : 2 ^ 41 ≤ n) : 20 ≤ gcExp n
```

```lean
theorem card_hardField {n : ℕ} (hn : 8 ≤ n) : Fintype.card (hardField n) = 2 ^ gcExp n
```

```lean
theorem hardGraph_eq_map {n : ℕ} (hn : 8 ≤ n) :
    ∃ e : IncVertex (hardField n) ↪ Fin n, hardGraph n = (incGraph (hardField n)).map e
```

```lean
theorem degree_hardGraph {n : ℕ} (hn : 8 ≤ n) (i : Fin n) :
    (hardGraph n).degree i = 2 ^ gcExp n ∨ (hardGraph n).degree i = 0
```

```lean
theorem card_filter_degree_hardGraph {n : ℕ} (hn : 8 ≤ n) :
    (univ.filter fun i => (hardGraph n).degree i ≠ 0).card = 2 * 4 ^ gcExp n
```

For `n ≥ 8`: `2q² ≤ n < 8q²` with `q = 2^{gcExp n}`; the field has `q` elements; `hardGraph n` is
`G_q` embedded into `Fin n`; every vertex has degree `q` or `0`; and exactly `2q²` vertices are not
isolated. For `n ≥ 2^41`, `gcExp n ≥ 20`, so `q ≥ 2^20` and Theorem 6.1 applies.
