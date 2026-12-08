# Minimum cut in Lean: the headline theorems

**Papers:**
- [AL] S. Apers and T. Lee, *Quantum complexity of minimum cut*,
  [arXiv:2011.09823](https://arxiv.org/abs/2011.09823v4) (v4; theorem numbers follow this version).
- [CS] T. Lee, *Cut Sparsifiers of Weighted Graphs from Õ(√(mn)/ε) Quantum Queries*, manuscript in
  progress, 2026.

A cut of a weighted graph splits its vertices into two nonempty sets, and its weight is the total
weight of the edges between them. [AL] finds the weight `λ(G)` of a minimum cut, and the two sides
of one, with `Õ(n^{3/2}√τ)` quantum queries to the adjacency matrix or `Õ(√(mnτ))` queries to the
adjacency array, where `n` and `m` are the numbers of vertices and edges and `τ` bounds the ratio of
the largest weight to the smallest. It also proves that `Ω(n^{3/2}√τ)` queries are needed when
`1 ≤ τ < n`. Its
algorithm calls a cut sparsifier, which [AL] takes from the literature. [CS] builds a cut sparsifier
with `Õ(√(mn)/ε)` array queries, by learning `k` successive maximum spanning forests at once, and the
Lean proof of [AL]'s upper bound uses it. This page shows the Lean statements of the main results of
both papers and explains how to read them. You do not need to read any Lean proofs. Lean's kernel
checks those, so what matters is whether the *statements* say what the papers say. With the reading
guide below, you can compare each statement with the papers in a few minutes. At the end we explain
how to confirm that the proofs are complete.

| Paper | Lean theorem (namespace `QuantumQueryProblems.MinimumCut`) |
| --- | --- |
| [AL] Theorem 29, with Corollary 31: the lower bounds | [`Lower.theorem_29_value`, `Lower.theorem_29_shore`, `Lower.theorem_29_edges`](#theorem-1-the-lower-bounds-al-theorem-29-and-corollary-31) |
| [AL] Theorem 19: the upper bound | [`Upper.theorem_19_matrix`, `Upper.theorem_19_array`](#theorem-2-the-upper-bound-al-theorem-19) |
| [CS] *Quantum cut sparsification* | [`Upper.sparsify_matrix`, `Upper.sparsify_array`](#theorem-3-quantum-cut-sparsification-cs) |
| [CS] *Learning k maximum spanning forests* | [`Upper.Sparsifier.learnPacking`](#theorem-4-learning-k-maximum-spanning-forests-cs) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted. The model of quantum
algorithms comes from the `QuantumQueryComplexity` library, which this repository uses as a
dependency; its definitions are quoted in `text` blocks (with comments omitted), with links to the
library's source at the pinned revision. On this page *the library* means `QuantumQueryComplexity`,
and *the repository* means this repository, where the results on minimum cut are proved.

## How to read the statements

### Weighted graphs and cuts

| Paper | Lean | Meaning |
| --- | --- | --- |
| weighted graph `G = (V, w)` on `n` vertices | `G : WGraph (Fin n)` | rational weights `G.w u v` on `Fin n = {0, …, n − 1}`; weight `0` means no edge |
| an edge `{u, v}` | `s(u, v) : Sym2 (Fin n)` | an unordered pair |
| `E(G)`, `m = \|E(G)\|`, `deg(v)` | `G.edges`, `G.edges.card`, `G.deg v` | pairs of positive weight, their number, the number of neighbours of `v` |
| a cut `(X, X̄)`; `X` is a shore | `S : Finset (Fin n)` with `IsShore S` | `S` and its complement `Sᶜ` are nonempty |
| `w(Δ(X))` | `cutWeight G S` | the total weight of the edges between `S` and `Sᶜ` |
| `Δ_G(X)` | `cutEdges G S` | the edges between `S` and `Sᶜ` |
| `λ(G)` | `minCut G` | the least weight of a cut |
| shores of a minimum cut | `IsMinShore G S` | `S` is a shore of a cut of weight `λ(G)` |
| an `α`-approximate minimum cut | `IsApproxMinShore G α S` | a shore whose cut weighs at most `α λ(G)` |
| edge-weight ratio `τ` | `hratio` (see [Theorem 2](#theorem-2-the-upper-bound-al-theorem-19)) | any two positive weights are within a factor `τ` |

The graphs, from [Basic.lean](../../QuantumQueryProblems/MinimumCut/Basic.lean#L50) (all definitions in this subsection are in that file):

```lean
structure WGraph (V : Type) where
  /-- The weight of the pair `{u, v}`. -/
  w : V → V → ℚ
  /-- Undirected: `w(u, v) = w(v, u)`. -/
  symm : ∀ u v, w u v = w v u
  /-- No loops. -/
  loopless : ∀ v, w v v = 0
  /-- Nonnegative weights. -/
  nonneg : ∀ u v, 0 ≤ w u v
```

```lean
def wPair : Sym2 V → ℚ := Sym2.lift ⟨G.w, G.symm⟩
```

```lean
def edges : Finset (Sym2 V) := univ.filter fun e => 0 < G.wPair e
```

A `WGraph V` is a weight function `w : V → V → ℚ` with three proofs attached: it is symmetric, zero
on the diagonal and nonnegative. There are no other constraints, so every simple graph with
nonnegative rational weights is a `WGraph`. Weight `0` means that there is no edge. `G.wPair` is the
weight of an unordered pair (`Sym2.lift` evaluates the symmetric function `w` on it), and `G.edges`
is the set of pairs of positive weight. In all the theorems below the vertices are `Fin n`. The cuts:

```lean
def IsShore (S : Finset V) : Prop := S.Nonempty ∧ Sᶜ.Nonempty
```

```lean
def cutWeight (G : WGraph V) (S : Finset V) : ℚ := ∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v
```

```lean
def minCut (G : WGraph V) : ℚ :=
  if h : (univ.filter (IsShore (V := V))).Nonempty then
    (univ.filter (IsShore (V := V))).inf' h (cutWeight G)
  else 0
```

```lean
def cutEdges (G : WGraph V) (S : Finset V) : Finset (Sym2 V) :=
  G.edges.filter fun e => ∃ u ∈ S, ∃ v ∈ Sᶜ, e = s(u, v)
```

```lean
def IsMinShore (G : WGraph V) (S : Finset V) : Prop :=
  IsShore S ∧ ∀ T, IsShore T → cutWeight G S ≤ cutWeight G T
```

```lean
def IsApproxMinShore (G : WGraph V) (α : ℝ) (S : Finset V) : Prop :=
  IsShore S ∧ (cutWeight G S : ℝ) ≤ α * minCut G
```

```lean
def IsApproxCutEdges (G : WGraph V) (α : ℝ) (E : Finset (Sym2 V)) : Prop :=
  ∃ S, IsApproxMinShore G α S ∧ cutEdges G S = E
```

`cutWeight G S` adds `w(u, v)` over `u ∈ S` and `v ∉ S`, so each edge between `S` and its complement
is counted once. `minCut G` is the least of these over the shores, and `0` when there is no shore
(`n ≤ 1`). `IsMinShore G S` says that `S` is a shore whose cut weighs no more than any other; its
complement is then one too (`isMinShore_compl` in the repository), so a shore is accepted in either
orientation, and any minimum cut will do. `IsApproxCutEdges G α E` says that `E` is exactly the set
of edges `Δ(S)` of some shore `S` whose cut weighs at most `α λ(G)`. (`inf'` is the minimum over a
nonempty finite set, the proof `h` of nonemptiness being an argument.) For example,

```lean
example :
    let G : WGraph (Fin 3) :=
      ⟨![![0, 3, 0], ![3, 0, 1], ![0, 1, 0]], by decide, by decide, by decide⟩
    cutWeight G {0} = 3 ∧ minCut G = 1 ∧ IsMinShore G {2} ∧ IsMinShore G {0, 1} ∧
      cutEdges G {2} = {s(1, 2)} := by
  decide +kernel
```

Here `G` is the path `0 — 1 — 2` with weights `3` and `1`, given by its weight matrix
(`![a, b, c]` is the vector with entries `a, b, c`), and the three `by decide` prove that the matrix is
symmetric, zero on the diagonal and nonnegative.

### Reading a graph: the adjacency matrix and the adjacency array

The two input models of [AL] (Section 2.3) are readings: functions that turn a graph into a string,
which the algorithm queries. They are in [Oracle.lean](../../QuantumQueryProblems/MinimumCut/Oracle.lean#L53):

```lean
abbrev Pair (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}
```

```lean
def matrixRead (code : ℚ → C) (G : WGraph (Fin n)) : Pair n → C :=
  fun e => code (G.wPair e.1)
```

```lean
abbrev ArrayQuery (n : ℕ) := Fin n ⊕ (Fin n × Fin n)
```

```lean
abbrev ArrayAnswer (n : ℕ) (C : Type) := Fin (n + 1) ⊕ Option (Fin n × C)
```

```lean
abbrev NbrTable (n : ℕ) := Fin n → Fin n → Option (Fin n)
```

```lean
def degAnswer (G : WGraph (Fin n)) (v : Fin n) : Fin (n + 1) := ⟨G.deg v, G.deg_lt_succ v⟩
```

```lean
def arrayRead (code : ℚ → C) (G : WGraph (Fin n)) (nb : NbrTable n) :
    ArrayQuery n → ArrayAnswer n C
  | .inl v => .inl (degAnswer G v)
  | .inr (v, i) => .inr ((nb v i).map fun u => (u, code (G.w v u)))
```

```lean
structure IsNbrTable (G : WGraph (Fin n)) (nb : NbrTable n) : Prop where
  /-- Exactly the first `deg v` slots are filled. -/
  isSome_iff : ∀ v i, (nb v i).isSome ↔ (i : ℕ) < G.deg v
  /-- Every entry is a neighbour. -/
  mem_nbrs : ∀ v i u, nb v i = some u → u ∈ G.nbrs v
  /-- No neighbour is listed twice. -/
  injective : ∀ v i j u, nb v i = some u → nb v j = some u → i = j
  /-- Every neighbour is listed. -/
  surjective : ∀ v u, u ∈ G.nbrs v → ∃ i, nb v i = some u
```

**The adjacency matrix.** `Pair n` is the set of unordered pairs of distinct vertices, and the query
`{u, v}` returns `code (w(u, v))`.

**Weights and codes.** Every reading takes a map `code : ℚ → C` into an alphabet `C`; in the
theorems `C` is any finite type. One query returns the code of a whole weight. [AL] queries weights
as binary numbers of a fixed length; here the encoding is arbitrary. The lower bounds hold for every
code. The upper bounds assume a decoder `dec : C → ℚ` that recovers every weight of the input
graphs, `dec (code w) = w`.

**The adjacency array.** A query is either `Sum.inl v`, which returns the degree of `v` (in
`Fin (n + 1)`), or `Sum.inr (v, i)`, which returns `some (u, code (w(v, u)))` for the `i`-th
neighbour `u` of `v`, and `none` when `i ≥ deg v`. The order of the neighbour lists is a neighbour
table `nb`, with `nb v i` the `i`-th neighbour of `v`; `IsNbrTable G nb` says that each list is a
duplicate-free enumeration of the neighbours of `v`, in positions `0, …, deg v − 1`. The definitions
of `nbrs` and `deg` ([Basic.lean](../../QuantumQueryProblems/MinimumCut/Basic.lean#L65)):

```lean
def nbrs (v : V) : Finset V := univ.filter fun u => 0 < G.w v u
```

```lean
def deg (v : V) : ℕ := (G.nbrs v).card
```

**The ordered adjacency array** of [AL, Section 6.1] lists the neighbours in increasing order
([Oracle.lean](../../QuantumQueryProblems/MinimumCut/Oracle.lean#L111)):

```lean
def sortedTable (G : WGraph (Fin n)) : NbrTable n := fun v i =>
  if h : (i : ℕ) < (G.nbrs v).card then some ((G.nbrs v).orderEmbOfFin rfl ⟨i, h⟩) else none
```

```lean
def orderedRead (code : ℚ → C) (G : WGraph (Fin n)) : ArrayQuery n → ArrayAnswer n C :=
  arrayRead code G (sortedTable G)
```

`orderEmbOfFin` lists a finite set of `Fin n` in increasing order. The repository proves that
`sortedTable G` is the unique valid neighbour table with increasing lists (`isSortedTable_sortedTable`,
`IsSortedTable.eq_sortedTable`). For example, with the identity as the code:

```lean
example :
    let G : WGraph (Fin 3) :=
      ⟨![![0, 3, 0], ![3, 0, 1], ![0, 1, 0]], by decide, by decide, by decide⟩
    let nb : NbrTable 3 := ![![some 1, none, none], ![some 2, some 0, none], ![some 1, none, none]]
    IsNbrTable G nb ∧ matrixRead id G ⟨s(0, 1), by decide⟩ = 3 ∧
      arrayRead id G nb (.inl 1) = .inl 2 ∧ arrayRead id G nb (.inr (1, 0)) = .inr (some (2, 1)) ∧
      arrayRead id G nb (.inr (1, 2)) = .inr none := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  decide +kernel
```

This table lists the neighbours of vertex `1` as `2, 0`, out of increasing order, which the
(unordered) adjacency array allows. The examples are checked in
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean).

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

The state space has a basis indexed by triples: a query index (`none` means no query), an answer
register (`none` means blank), and a workspace `W`, which may be any finite type. An algorithm fixes
a unit initial vector `init`, unitaries `step t` (`step 0` before the first query, `step t` after
the `t`-th), and a `readout` that turns the measured basis state into an output of type `O`. Nothing
in a `QAlg` depends on the input. The input enters only through the queries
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

`A.state a t` is the state after `t` queries on the string `a`. Each query applies `oracleMat a`,
the permutation matrix of `oracleMap a`: on index `i` it swaps a blank answer with the answer
`a i`, and it does nothing when no query is made. This is the **value oracle**. Measuring the final
state gives output `o` with probability
([Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L95),
[Quantum/Measurement.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Measurement.lean#L40))

```text
def prob (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) (o : O) : ℝ :=
  qProb A.readout (A.state a t) o

def qProb (p : H → O) (ψ : H → ℂ) (o : O) : ℝ :=
  ∑ h, if p h = o then Complex.normSq (ψ h) else 0
```

the total squared amplitude on basis states that the readout sends to `o` (`prob_unfold`).
`state_succ_unfold`, `oracleMap_some` and `oracleMap_none` check the descriptions above. Only
queries are counted; the unitaries between them are free.

**Success.** An algorithm for a function is judged by `ComputesWithErrorOn`, and one for a
relation (several correct outputs, such as the shores of a minimum cut) by the probability of a
valid output
([Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L113),
[Quantum/Relation.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Relation.lean#L80)):

```text
def ComputesWithErrorOn (A : QAlg ι σ O W) (q : ℕ) (read : X → ι → σ) (f : X → O)
    (ε : ℝ) : Prop :=
  ∀ x : X, 1 - ε ≤ A.prob (read x) q (f x)

def successProbOn (A : QAlg ι σ O W) (q : ℕ) (read : X → ι → σ) (Good : X → O → Prop)
    [∀ x, DecidablePred (Good x)] (x : X) : ℝ :=
  goodProb A.readout (Good x) (A.state (read x) q)

def SolvesWithErrorOn (A : QAlg ι σ O W) (q : ℕ) (read : X → ι → σ) (Good : X → O → Prop)
    [∀ x, DecidablePred (Good x)] (ε : ℝ) : Prop :=
  ∀ x, 1 - ε ≤ successProbOn A q read Good x
```

The inputs are a **promise**: a finite type `X` of input names and a reading `read : X → ι → σ`
that turns each into the string the algorithm queries, for example
`fun M => orderedRead code (hardGraph b τ M)`. `ComputesWithErrorOn A q read f ε` says that after
`q` queries `A` outputs `f x` with probability at least `1 − ε`, on every `x : X`
(`computesWithErrorOn_unfold`). `successProbOn A q read Good x` is the total squared amplitude, after
`q` queries on `read x`, on basis states whose readout `o` satisfies `Good x o`
(`successProbOn_unfold`), and `SolvesWithErrorOn` asks that it be at least `1 − ε` on every `x`
(`solvesWithErrorOn_unfold`).

**Randomness.** The algorithms of [AL] and [CS] toss coins. In Lean a random choice among finitely
many algorithms is again one `QAlg` (the library's `mixAlg`), so the theorems are stated for `QAlg`s
and the coins are inside the algorithm.

**Query complexity.** `boundedErrorQQueryOn read f` is the least `q` for which some algorithm, on
some finite workspace, computes `f` on the promise with error at most `1/3` in `q` queries
(`boundedErrorQQueryOn_unfold`). It is an `sInf` of a set of natural numbers, and Lean sets
`sInf ∅ = 0`, so a lower bound on it means something only when some algorithm exists.

In statements such as `∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg …), …`, the
binders `(_ : Fintype W)` and `(_ : DecidableEq W)` say that the workspace `W` is a finite type
with decidable equality; they are unnamed because only `A` refers to them.

**The papers' oracles.** [AL, Section 2.3] uses oracles that add the answer into the answer
register: the matrix oracle XORs the weight, written in binary, into it, and the array oracle acts
on valid slots `(v, i)`, `i < deg v`, only, adding the neighbour modulo `n` and XORing its weight.
The library's additive oracle `addOracleMat` over a finite abelian group covers both, and the
library simulates one additive query by two value queries and one value query by two additive
queries, with the same output distribution. The repository restates the main bounds for the paper's
oracles (the `_add` theorems listed under Theorems 1 and 2). [CS] uses the value oracle and notes
the same factor `2`.

### The shape of the theorems

A **lower bound** has this form:

```text
∀ [sizes meeting the hypotheses] (code : ℚ → C) (A : QAlg …) (q : ℕ),
  [for every promised input, A succeeds with probability ≥ 2/3 after q queries] →
  [explicit function of n and τ] ≤ q
```

An **upper bound** has this form:

```text
∀ [finite family of inputs X] [code and decoder] [parameters],
  ∃ (W : Type) [finite W] (A : QAlg …),
    [for every x : X, A succeeds with probability ≥ 1 − ε after B queries]
```

Check these points when reading one:

1. **Quantifier order.** In a lower bound the algorithm is arbitrary: every finite workspace, every
   `A`, every code. In an upper bound, `W` and `A` come after the family `X`, the code, the decoder
   and the parameters, and before the input `x`. So one algorithm works for every input of the
   family, and the budget `B` depends only on the parameters named in it.
2. **The algorithm sees the input only through queries.** This is built into `QAlg`.
3. **Worst case.** Success is required on every promised input, not on average.
4. **The promise.** It is the type `X` with its reading, and, for the upper bounds, the hypotheses on
   the family (`hdec`, `hratio`, `hnb`, `hm`).
5. **Numbers.** Budgets and query counts are natural numbers. The bounds are inequalities between
   real numbers, with explicit casts such as `(n : ℝ)`, so every division in them is a division of
   real numbers. `√` is the real square root, `Real.log` the natural logarithm, `Real.logb 2` the
   base-2 logarithm, `Nat.log 2` the base-2 logarithm rounded down, and `⌊·⌋₊`, `⌈·⌉₊` the floor and
   ceiling as natural numbers. Subtraction of natural numbers stops at `0`. It occurs in the
   promises of Theorem 1 (`b * τ / 4 - 1` and `⌊(b * τ : ℝ) / (4 * α)⌋₊ - 1`, both exact since
   `b ≥ 4` and `16α ≤ nτ`) and as `n - 1` or `Fintype.card V - 1` in the budgets and in the lower
   bound of Theorem 4, where it is exact as soon as there is a vertex.

## Theorem 1: the lower bounds ([AL], Theorem 29 and Corollary 31)

**Paper.** *Theorem 29.* Let `n, τ ∈ ℕ` satisfy `1 ≤ τ < n`. There is a family of `Θ(n)`-vertex
graphs `𝒢` with `m ∈ Ω(n²)` edges, all of which have edge weights in `{1, τ}`, such that:
1. any quantum algorithm that for every graph `G ∈ 𝒢` computes with probability at least `2/3` the
   weight of a minimum cut must make `Ω(n^{3/2}√τ)` queries in the ordered adjacency array model;
2. the same for computing the shores `(X, X̄)` of a minimum cut;
3. for any constant `α ≥ 1`, the same for outputting the edges `Δ_G(X)` of an `α`-approximate
   minimum cut.

*Corollary 31.* The same bounds hold in the adjacency array model, and `Ω(n^{3/2}√τ / log n)` in
the adjacency matrix model.

**The hard graphs.** The proof embeds a Boolean `b × b` matrix `M` into a weighted graph `G_M` on
`7b` vertices, in seven blocks `X, Y, A, B, L, R, K` of `b` vertices each. The cut around
`L ∪ X ∪ Y` weighs `2|M|` and the cut around `K` weighs `bτ/2` (`Lower.cutWeight_shoreLXY`,
`Lower.cutWeight_shoreK`), and by [AL]'s Lemma 30 (`Lower.lemma_30`) every other cut, except the
one around their union, weighs at least `(b − 1)τ`. So on the promise below `λ(G_M)` is `bτ/2` when
`|M| = bτ/4 + 1` and `bτ/2 − 2` when `|M| = bτ/4 − 1` (`Lower.minCut_of_hw_succ`,
`Lower.minCut_of_hw_pred`): computing it solves an exact counting problem on `M`. Each query to the
ordered array of `G_M` reads at most one entry of `M` (`Lower.isLocal_orderedRead`). The full
definition (`hardGraph`, built from `blockW`) is in the
[appendix](#appendix-the-hard-graphs). The parameters
([Lower/Main.lean](../../QuantumQueryProblems/MinimumCut/Lower/Main.lean#L64), [Lower/Counting.lean](../../QuantumQueryProblems/MinimumCut/Lower/Counting.lean#L60)):

```lean
def blockSize (n : ℕ) : ℕ := 4 * ((n + 3) / 4)
```

```lean
abbrev CountPromise (b τ : ℕ) :=
  {M : Fin b × Fin b → Bool // hw M = b * τ / 4 + 1 ∨ hw M = b * τ / 4 - 1}
```

```lean
abbrev ApproxPromise (b τ : ℕ) (α : ℝ) :=
  {M : Fin b × Fin b → Bool // hw M = ⌊(b * τ : ℝ) / (4 * α)⌋₊ - 1}
```

```lean
def hw (x : U → Bool) : ℕ := (ones x).card
```

```lean
def ones (x : U → Bool) : Finset U := univ.filter fun u => x u = true
```

`blockSize n` is the least multiple of `4` that is at least `n`. `hw M` is the number of ones of `M`
(its Hamming weight). The promise of parts 1 and 2 is `|M| = bτ/4 ± 1`, and that of part 3 is
`|M| = ⌊bτ/(4α)⌋ − 1`, with `b = blockSize n`; these are the promises of [AL]'s proof, with `n`
replaced by `b`. (`b * τ / 4` divides natural numbers, which is exact since `4` divides `b`.)

The three parts, from [Lower/Main.lean](../../QuantumQueryProblems/MinimumCut/Lower/Main.lean#L431):

```lean
theorem theorem_29_value (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C) ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q
```

```lean
theorem theorem_29_shore (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q
```

```lean
theorem theorem_29_edges (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α) (hαn : 16 * α ≤ n * τ)
    (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : ApproxPromise (blockSize n) τ α => orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q
```

The file declares `variable {C : Type} [Fintype C] [DecidableEq C]`,
`variable {W : Type} [Fintype W] [DecidableEq W]` and `variable {n τ : ℕ}`: the alphabet `C` and
the workspace `W` are any finite types, and `n` and `τ` are implicit natural numbers.

**Reading it.**
- The sizes: `n` and `τ` are natural numbers with `1 ≤ τ < n`, as in the paper. The hard graphs have
  `b = blockSize n` vertices in each block, `7b` in all.
- `code` is any code of the weights into any finite alphabet `C`.
- `A` is any algorithm, on any finite workspace, that reads the ordered adjacency array of the
  graph; `q` is its number of queries.
- An element `M` of the promise is a matrix with a proof that it satisfies the promise; `M.1` is
  the matrix.
- `hA`, part 1: on every `G_M` with `|M| = bτ/4 ± 1`, `A` outputs `λ(G_M)` with probability at least
  `2/3`. Part 2: it outputs a shore of a minimum cut of `G_M`, in either orientation. Part 3: for a
  real `α ≥ 1` with `16α ≤ nτ`, on every `G_M` with `|M| = ⌊bτ/(4α)⌋ − 1`, it outputs the edge set of
  some `α`-approximate minimum cut.
- The conclusion: `q ≥ n√(nτ)/250` in parts 1 and 2, and `q ≥ n√(nτ/α)/1000` in part 3. For constant
  `α` both are `Ω(n^{3/2}√τ)`.
- The hypothesis `hA` can be met: for every `n`, `τ` and code, some algorithm computes `λ(G_M)` on
  the promise (`theorem_29_value_hypothesis_met`, which reads the whole ordered array; the array
  determines `M`). So can those of parts 2 and 3, for `n ≥ 1` and `α ≥ 1`
  (`theorem_29_shore_hypothesis_met`, `theorem_29_edges_hypothesis_met`).

The family has the properties the paper states ([Lower/Main.lean](../../QuantumQueryProblems/MinimumCut/Lower/Main.lean#L408)):

```lean
theorem theorem_29_family (hτ : 1 ≤ τ) (hτn : τ < n) :
    7 * n ≤ 7 * blockSize n ∧ 7 * blockSize n < 7 * n + 28 ∧
      (∀ M, 6 * n ^ 2 ≤ (hardGraph (blockSize n) τ M).edges.card) ∧
      ∀ M u v, hardW (blockSize n) τ M u v = 0 ∨ hardW (blockSize n) τ M u v = 1 ∨
        hardW (blockSize n) τ M u v = τ
```

The graphs have at least `7n` and fewer than `7n + 28` vertices, at least `6n²` edges, and weights
`0` (no edge), `1` or `τ`.

**Differences from the paper.**
- *Explicit constants, every size.* The paper's `Ω` is the constant `1/250` (and `1/1000` in part
  3), for every `n` and `τ` with `1 ≤ τ < n`.
- *Any `α`, not only constants.* Part 3 holds for every `α ≥ 1` with `16α ≤ nτ`, with the bound
  `n√(nτ/α)/1000`. For a constant `α` the condition holds as soon as `n ≥ 16α`. This is stronger
  than the paper's part 3.
- *One family or three promises.* The paper speaks of one family `𝒢`; its proof, like the Lean
  theorems, uses the promise families above. An algorithm that is correct on every `G_M`, with no
  promise on `M`, is correct on each promise, so the bounds hold for the whole family `{G_M}`:
  `theorem_29_value_all_M`, `theorem_29_shore_all_M`, `theorem_29_edges_all_M`.
- *The model.* The lower bounds are for the value oracle with any code, so they hold whatever the
  encoding of the weights. The library's states have an idle query index and a blank answer, which
  [AL]'s registers do not, and the native array offers quantum degree queries and answers `none`
  past the end of a list. These extras can only help the algorithm, so the bounds hold without them.
  The value oracle itself differs from [AL]'s additive oracle, which XORs the answer into the
  register; each simulates the other with two queries per query, so the bounds change by a factor
  `2`. For the paper's additive array oracle on the valid slots, with the degrees public (they do
  not depend on `M`), `Lower.theorem_29_value_add`, `Lower.theorem_29_shore_add` and
  `Lower.theorem_29_edges_add` give `n√(nτ)/500` and `n√(nτ/α)/2000`.

**Companion statements: Corollary 31.** An algorithm for the adjacency array must be correct for
every order of the neighbour lists; the ordered array is one of them
([Lower/Main.lean](../../QuantumQueryProblems/MinimumCut/Lower/Main.lean#L490)):

```lean
theorem corollary_31_array_value (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C) ℚ W) (q : ℕ)
    (hA : ∀ nb : CountPromise (blockSize n) τ → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      ComputesWithErrorOn A q (fun M => arrayRead code (hardGraph (blockSize n) τ M.1) (nb M))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q
```

In the adjacency matrix the bound holds without the factor `1/log n` of Corollary 31. [AL] derives
its matrix bound by simulating each matrix query with a binary search of `O(log n)` queries to the
ordered array, which loses that factor. The Lean proof instead transfers the adversary bound
directly, since each matrix entry of `G_M` depends on at most one entry of `M`
([Lower/Main.lean](../../QuantumQueryProblems/MinimumCut/Lower/Main.lean#L530)):

```lean
theorem matrix_value_lower (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q
```

```lean
theorem corollary_31_matrix_value (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (250 * (1 + Real.log (n + 1))) ≤ q
```

The second is the paper's form, with `log n` made explicit as `L(n) = 1 + ln(n + 1)`; it follows
from the first. The same holds for shores and approximate cut edges (`Lower.corollary_31_array_shore`,
`Lower.corollary_31_array_edges`, `Lower.matrix_shore_lower`, `Lower.matrix_edges_lower`,
`Lower.corollary_31_matrix_shore`, `Lower.corollary_31_matrix_edges`), for the paper's additive
oracles (`Lower.corollary_31_array_value_add`, `Lower.matrix_value_lower_add` and the others with
`_add`), and for the query complexity `boundedErrorQQueryOn` (`Lower.theorem_29_value_qQuery`, and
`Lower.matrix_value_qQuery`, which assumes `code 0 ≠ code τ` so that some algorithm exists).

[AL]'s Theorem 3 and its introduction state the matrix lower bound without the factor `1/log n`,
citing Theorem 29, but the paper proves only Corollary 31's form; `matrix_value_lower` proves the
bound as stated there. [AL]'s Theorem 3 also leaves out the condition `τ < n`, without which the
bound fails for large `τ`, since `n(n − 1)/2` queries read the whole matrix. In the matrix, unlike
the array, the hypothesis `hA` can fail for every algorithm: if `code` gives `0`, `1` and `τ` the
same letter, all the hard graphs have the same matrix, and the bound says nothing for that code.

## Theorem 2: the upper bound ([AL], Theorem 19)

**Paper.** *Theorem 19.* Let `G = (V, w)` be an `n`-vertex weighted graph with `m` edges and
edge-weight ratio `τ`. There is a quantum algorithm that finds the weight and shores of a minimum cut
of `G` with probability at least `3/4` after `Õ(n^{3/2}√τ)` queries to the adjacency matrix of `G`
or `Õ(√(mnτ))` queries to the adjacency array. Here the edge-weight ratio is the ratio of the
largest weight to the smallest. The proof runs Algorithm 6 (Theorem 17) after normalizing the
weights.

A correct output is the value `λ(G)` together with a shore of a minimum cut
([Upper/Template.lean](../../QuantumQueryProblems/MinimumCut/Upper/Template.lean#L69)):

```lean
def IsMinCutAnswer (G : WGraph V) (o : ℚ × Finset V) : Prop :=
  o.1 = minCut G ∧ IsMinShore G o.2
```

The budgets are the sums of the budgets of the three subroutines of Algorithm 6 that make queries:
FindMinStar, the sparsifier of [Theorem 3](#theorem-3-quantum-cut-sparsification-cs) with
`ε = 1/100` and error `1/16`, and LearnContraction with cap `⌊100τn⌋`
([Upper/Main.lean](../../QuantumQueryProblems/MinimumCut/Upper/Main.lean#L55)):

```lean
noncomputable def mcBudgetMatrix (n : ℕ) (τ : ℝ) : ℕ :=
  ⌊8192 * (1 + 48 * ((n : ℝ) - 1) * Real.sqrt n)⌋₊ + sparsBudget (n.choose 2) n (1 / 100) (1 / 16)
    + enumBudget (n.choose 2) ⌊100 * τ * n⌋₊
```

```lean
noncomputable def mcBudgetArray (n m : ℕ) (τ : ℝ) : ℕ :=
  ⌊8192 * (1 + 40 * Real.sqrt ((n : ℝ) * (2 * m + 1)))⌋₊
    + sparsArrayBudget n m (1 / 100) (1 / 16) + arrayBudget n m (2 * ⌊100 * τ * n⌋₊)
```

Their parts are in the [appendix](#appendix-the-budgets); closed forms come below. The theorems,
from [Upper/Main.lean](../../QuantumQueryProblems/MinimumCut/Upper/Main.lean#L220):

```lean
theorem theorem_19_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) C (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A (min (mcBudgetMatrix n τ) (n.choose 2)) (fun x => matrixRead code (G x))
        (fun x o => IsMinCutAnswer (G x) o) (1 / 4)
```

```lean
theorem theorem_19_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A (min (mcBudgetArray n m τ) (n + 2 * m))
        (fun x => arrayRead code (G x) (nb x)) (fun x o => IsMinCutAnswer (G x) o) (1 / 4)
```

The file declares `variable {n : ℕ}` and `variable {C X : Type} [Fintype C] [DecidableEq C]
[Fintype X]`: the alphabet `C` and the family `X` are finite types. Arguments in braces, such as
`{τ : ℝ}`, are implicit: Lean infers them from later arguments (here from `hτ`), and they are
quantified like the others.

**Reading it.**
- `X` names a finite family of graphs `G x` on `Fin n`, with `n ≥ 2`. `code` encodes the weights and
  `dec` decodes them: `hdec` says that `dec` recovers every weight of every graph of the family.
- `hratio`: in every graph of the family, any two positive weights are within a factor `τ ≥ 1`. So
  `τ` bounds the edge-weight ratio of every graph, and the algorithm knows it.
- Matrix: there is a finite workspace and one algorithm `A`, chosen after `X`, `G`, `code`, `dec` and
  `τ`, that on every graph of the family outputs `λ(G x)` with a shore of a minimum cut, with
  probability at least `3/4`, after `min(mcBudgetMatrix n τ, n(n − 1)/2)` queries. The budget depends
  only on `n` and `τ`. The second term is the cost of reading every pair, which the repository also
  achieves.
- Array: `nb x` is any valid neighbour table for `G x`, so the lists may come in any order, and every
  graph of the family has exactly `m` edges; `m` is a parameter of the algorithm. The budget is
  `min(mcBudgetArray n m τ, n + 2m)`, the second term being the cost of reading the whole array.
- One algorithm for all graphs: since the alphabet is finite and `dec` recovers the weights, the
  graphs whose weights `dec` recovers and whose ratio is at most `τ` form a finite family. So one
  algorithm handles all of them at once (`theorem_19_matrix_all_graphs`, and
  `theorem_19_array_all_graphs` for all graphs with `m` edges and all valid tables).

**The budgets in closed form** ([Upper/Closed.lean](../../QuantumQueryProblems/MinimumCut/Upper/Closed.lean#L58)):

```lean
noncomputable def mcClosedMatrix (n : ℕ) (τ : ℝ) : ℝ :=
  47 * 10 ^ 4 * (n * Real.sqrt n) * Real.sqrt τ + 55 * 10 ^ 9 * (n * Real.sqrt n) *
    (Real.logb 2 n + 3) ^ 4 * (8 + Real.logb 2 (Real.logb 2 n + 3)) ^ 2
```

```lean
noncomputable def mcClosedArray (n m : ℕ) (τ : ℝ) : ℝ :=
  17 * 10 ^ 5 * Real.sqrt (m * n * τ) + 12 * 10 ^ 10 * Real.sqrt (m * n) *
    (Real.logb 2 n + 4) ^ 4 * (9 + Real.logb 2 (Real.logb 2 n + 4)) ^ 2
```

```lean
theorem mcBudgetMatrix_le_closed (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ) :
    (mcBudgetMatrix n τ : ℝ) ≤ mcClosedMatrix n τ
```

```lean
theorem mcBudgetArray_le_closed (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n.choose 2) {τ : ℝ}
    (hτ : 1 ≤ τ) : (mcBudgetArray n m τ : ℝ) ≤ mcClosedArray n m τ
```

With `Λ = log₂ n + 3` and `μ = log₂ n + 4`, the matrix budget is at most
`470000 n^{3/2}√τ + 5.5·10¹⁰ n^{3/2} Λ⁴(8 + log₂ Λ)² = Õ(n^{3/2}√τ)`, and for `1 ≤ m ≤ n(n − 1)/2`
the array budget is at most `1.7·10⁶ √(mnτ) + 1.2·10¹¹ √(mn) μ⁴(9 + log₂ μ)² = Õ(√(mnτ))`. The
polylogarithmic factors do not multiply `√τ`.

**Differences from the paper.**
- *`τ` and `m` are given.* The algorithm is chosen knowing `τ`, an upper bound on the ratio of the
  weights, and, in the array, the number `m` of edges. [AL]'s algorithm finds the smallest and the
  largest weight itself (FindMaxWeight and its analogue for the minimum), and reads the degrees, so
  its number of queries adapts to the input. In the model in which an algorithm makes a number of
  queries fixed in advance, a query bound is a bound for a class of inputs, here the graphs with
  ratio at most `τ` and `m` edges, and the Lean theorems are of this form. Lean gives no algorithm
  that does not know `τ` or `m`.
- *Weights.* The weights are rational and the code is arbitrary, where [AL] uses binary
  numbers of a fixed length.
- *The model.* The theorems use the value oracle and the native array, whose degree queries are
  quantum and whose lists answer `none` past their end. For the paper's oracles, in the library's
  additive model: `Upper.theorem_19_matrix_add` with twice the matrix budget, and
  `Upper.theorem_19_array_add` with four times the array budget, for `m ≥ 1`, on the valid slots
  only, with the degrees given in advance: every graph of the family has the same degree sequence
  `d` (hypothesis `hd`), since the valid slots form the index set of the oracle. The paper reads the
  degrees with `n` classical queries, which are then not counted. The library's model has an idle
  query index and a blank answer, which [AL]'s registers do not; see
  [what is not formalized](#what-is-not-formalized).
- *The size of the constants.* The constants are large. For `n ≤ 2^39` already the first term of
  `mcBudgetMatrix` is at least `n(n − 1)/2`, so the budget is that of reading every pair
  (`mcBudgetMatrix_ge_choose`). A numerical evaluation outside Lean, at `τ = 1`, finds that the
  matrix budget falls below `n(n − 1)/2` only for `n` above about `2^146.5`. The theorem is an
  asymptotic statement with checked constants, not a practical bound.
- *Edge cases.* Lean needs `n ≥ 2` (with one vertex there is no cut). The array theorem covers
  `m = 0`; `Upper.theorem_19_array_zero` answers that case with no query.
- *The proof.* [AL]'s proof of Theorem 17 has a gap. Line 5 of Algorithm 6 keeps the non-star cuts
  `X` of the sparsifier `H` with `w_H(Δ(X)) ≤ (1 + ε)λ(H)`, but the proof only shows
  `w_H(Δ(X)) ≤ (1 + 3ε)λ(H)` for a non-star minimum cut `X` of `G` before concluding that `X` is
  kept. The Lean proof uses the threshold `(1 + 3ε)λ(H)`, for which both parts of the argument go
  through (`ε = 1/100`). This changes the algorithm, not the statement of Theorem 19. [AL]'s proof of
  Theorem 19 also has a small gap: it first finds the least weight with a bounded-error search,
  then applies Theorem 17, whose success probability is exactly `3/4`, without counting the error
  of the search. Running the subroutines with smaller errors closes it. Lean needs no such search,
  since `τ` is given and the ratio condition does not change when the weights are scaled. The proof
  also uses [CS]'s sparsifier in place of the one [AL] cites, and proves bounded enumeration and the
  other quantum primitives from the library's adversary-to-algorithm conversion, so it assumes no
  cited result (see [Check it yourself](#check-it-yourself)).

**Companion statement: Theorem 17.** Theorem 17 states Algorithm 6 for any oracle, with the
query-making subroutines as hypotheses ([Upper/Main.lean](../../QuantumQueryProblems/MinimumCut/Upper/Main.lean#L78)):

```lean
theorem theorem_17 (read : X → ι → σ) (G : X → WGraph (Fin n)) (dec : C → ℚ) (hn : 2 ≤ n)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v')
    {K q₁ q₂ q₃ : ℕ}
    (h₁ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Option (ℚ × Fin n)) W),
      ComputesWithErrorOn A q₁ read (fun x => starMin (G x)) (1 / 16))
    (h₂ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A q₂ read (fun x H => IsSparsifierRecs (G x) dec (1 / 100) K H) (1 / 16))
    (h₃ : ∀ P : Finpartition (univ : Finset (Fin n)), ∃ (W : Type) (_ : Fintype W)
      (_ : DecidableEq W) (A : QAlg ι σ (Option (Finset (Sym2 (Fin n) × ℚ))) W),
      ComputesWithErrorOn A q₃ read (fun x => learnContraction (G x) P ⌊100 * τ * n⌋₊) (1 / 16)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A (q₁ + q₂ + q₃) read (fun x o => IsMinCutAnswer (G x) o) (3 / 16)
```

Here the file declares `variable {ι σ X C : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
[DecidableEq σ] [Fintype X] [DecidableEq C]`: any finite oracle `read : X → ι → σ`. If FindMinStar
(`starMin`, the least weighted degree together with the least vertex attaining it), a
`(1 + 1/100)`-cut sparsifier in the form of records (`IsSparsifierRecs`, any number `K` of records)
and LearnContraction (`learnContraction`, the crossing edges of a partition with their weights, or
`none` when there are more than `⌊100τn⌋`; a `Finpartition univ` is a partition of the vertices into
nonempty blocks) can each be solved with error `1/16` in `q₁`, `q₂` and `q₃` queries, then
Algorithm 6 finds `λ(G)` and a shore with error `3/16` in `q₁ + q₂ + q₃` queries. `starMin` and
`learnContraction` are in the [appendix](#appendix-the-subroutines-of-theorem-17).

These hypotheses ask more of the subroutines than [AL] does. [AL]'s FindMinStar may return any
vertex of least weighted degree, where `h₁` asks for the least such vertex. [AL]'s sparsifier
(Definition 7) may give its edges any positive weights, where `h₂` asks for records of edges of `G`,
each with the code of its weight and a factor `2^ℓ`. So a sparsifier from the literature does not
plug into this Theorem 17 as it stands; Theorem 19 plugs in [CS]'s sparsifier, which outputs such
records. The other differences from the paper: there is no FindMaxWeight, since `τ` is given;
each subroutine errs with probability `1/16` rather than `1/20`, and the total error `3/16` is below
the paper's `1/4`; the weights need not be normalized, since `hratio` is invariant under scaling;
the threshold of line 5 is corrected; and the sparsifier is required in the two-sided sense of [Theorem 3](#theorem-3-quantum-cut-sparsification-cs), which
implies [AL]'s Definition 7 (`isSparsifierRecs_two_sided`).

**Other forms.** With the edges of the cut in the output (`IsMinCutAnswerEdges`, through
Proposition 14): `Upper.theorem_19_matrix_edges`, `Upper.theorem_19_array_edges`. With the closed
bounds: `Upper.theorem_19_matrix_closed`, `Upper.theorem_19_array_closed` (for `m ≥ 1`) and their
`_edges` and `_add` forms.

## Theorem 3: quantum cut sparsification ([CS])

**Paper.** *Quantum cut sparsification.* Let `n ≥ 2`, `m ≥ 1`, `0 < ε ≤ 1` and `0 < δ ≤ 1`. There
is a quantum algorithm that, given `m` and query access to the adjacency array of any undirected
graph `G` with `n` vertices, `m` edges and positive edge weights, outputs with probability at least
`1 − δ` a `(1 + ε)`-cut sparsifier `H` of `G` with `O(nε⁻²log⁴(n/δ))` edges, in which every edge
has its weight in `G` multiplied by a power of two, using `Õ(√(mn)/ε)` queries. With the adjacency
matrix instead, an algorithm that needs no knowledge of `m` does the same with `Õ(n^{3/2}/ε)`
queries. Here `Õ` hides a factor `O(log⁵(n/δ) log log(4n/δ))`. [CS] states the formal versions with
explicit budgets as *The sparsifier in the adjacency matrix* and *The sparsifier in the adjacency
array*.

The output is a set of records `(e, c, ℓ)`: an edge `e`, the code `c` of its weight and an exponent
`ℓ`, standing for the edge `e` with weight `2^ℓ w(e)`
([Upper/Sparsifier/Main.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Main.lean#L999), [Upper/Sparsifier/Projection.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Projection.lean#L52)):

```lean
def recWeight (dec : C → ℚ) (H : Finset (Sym2 V × C × ℕ)) (S : Finset V) : ℚ :=
  ∑ h ∈ H.filter (fun h => Upper.Sparsifier.crosses S h.1 = true), 2 ^ h.2.2 * dec h.2.1
```

```lean
def IsSparsifierRecs (G : WGraph V) (dec : C → ℚ) (ε : ℝ) (M : ℕ)
    (H : Finset (Sym2 V × C × ℕ)) : Prop :=
  (∀ h ∈ H, 0 < G.wPair h.1 ∧ dec h.2.1 = G.wPair h.1) ∧
  (∀ h ∈ H, ∀ h' ∈ H, h.1 = h'.1 → h = h') ∧ H.card ≤ M ∧
  ∀ S : Finset V, (cutWeight G S : ℝ) ≤ (1 + ε) * (recWeight dec H S : ℝ) ∧
    (recWeight dec H S : ℝ) ≤ (1 + ε) * (cutWeight G S : ℝ)
```

```lean
def crosses (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => xor (decide (u ∈ S)) (decide (v ∈ S)), fun _ _ => Bool.xor_comm _ _⟩
```

`crosses S e` says that exactly one endpoint of `e` is in `S`. `IsSparsifierRecs G dec ε M H` says
that every record is an edge of `G` whose code decodes to its weight, that no edge is recorded twice,
that there are at most `M` records, and that for **every** set `S` of vertices, including `∅`, `V`
and the sets whose cut weighs `0`, `w(Δ(S)) ≤ (1 + ε) w_H(Δ(S))` and `w_H(Δ(S)) ≤ (1 + ε) w(Δ(S))`.
This is [CS]'s definition of a cut sparsifier. The theorems, from
[Upper/Sparsifier/Matrix.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Matrix.lean#L138) and [Upper/Sparsifier/Array.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Array.lean#L419):

```lean
theorem sparsify_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A (sparsBudget (n.choose 2) n ε δ) (fun x => matrixRead code (G x))
        (fun x H => IsSparsifierRecs (G x) dec ε (sparsSize (n.choose 2) n ε δ) H) δ
```

```lean
theorem sparsify_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A (sparsArrayBudget n m ε δ) (fun x => arrayRead code (G x) (nb x))
        (fun x H => IsSparsifierRecs (G x) dec ε (sparsSize (2 * m) n ε (δ / 2)) H) δ
```

Both files declare `variable {n : ℕ} {C X : Type} [Fintype C] [DecidableEq C] [Fintype X]`.

**Reading it.**
- As in Theorem 2, `X` is a finite family of graphs on `Fin n`, `code` and `dec` encode and decode
  the weights, and the algorithm is chosen before the input. Here the weights are otherwise
  arbitrary; there is no ratio bound.
- For `0 < ε ≤ 1` and `0 < δ ≤ 1`, with probability at least `1 − δ` the output is a
  `(1 + ε)`-cut sparsifier of `G x`.
- Matrix: at most `sparsSize N n ε δ = L k (n − 1)` records, with `sparsBudget N n ε δ` queries, for
  the table of `N = n(n − 1)/2` pairs. These are [CS]'s parameters: `L` rounds, `k` forests per
  round, and `L` times the budget of [Theorem 4](#theorem-4-learning-k-maximum-spanning-forests-cs)
  with confidence `t`; all are written out in the [appendix](#appendix-the-budgets).
- Array: for graphs with exactly `m` edges and any valid neighbour table, with
  `sparsArrayBudget n m ε δ = 4γ·Enum(n, 2m) + sparsBudget (2m) n ε (δ/2)` queries, where
  `γ = degConf δ` and `Enum` is the budget of bounded enumeration (`enumBudget`): first the degrees,
  then the sparsifier of the table of the `2m` array slots.
- As for Theorem 19, one algorithm handles every graph whose weights `dec` recovers
  (`sparsify_matrix_all_graphs`, `sparsify_array_all_graphs`).

**Differences from the paper.**
- *The budgets are explicit; their `Õ` forms are not formalized.* Lean proves the explicit budgets
  and record bounds of [CS]'s formal versions. The step from them to `O(nε⁻²log⁴(n/δ))` records and
  `Õ(√(mn)/ε)` or `Õ(n^{3/2}/ε)` queries is [CS]'s corollary *Closed forms*, which is not formalized.
  So the asymptotic claims of the result rest on a calculation that Lean does not check. Lean
  proves a first estimate, `Upper.Sparsifier.sparsBudget_le`, and closed forms only for the
  instance `ε = 1/100`, `δ = 1/16` that Theorem 2 uses.
- *Weights.* The weights are rational, read through a code with an exact decoder.
- *`m`.* The array theorem allows `m = 0` (the paper assumes `m ≥ 1`). Like the paper, it gives
  `m` to the algorithm; [CS]'s remark on an unknown number of edges is not formalized.
- *Ties.* In the matrix, ties between equal weights are broken by a fixed order on the pairs.

**Companion statement: the sparsifier on a table.** [CS] proves its result for a table of `N`
slots, each holding an edge between two of `n` fixed vertices with a weight, or a blank; one query
reads one slot ([Upper/Sparsifier/Main.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Main.lean#L754)):

```lean
theorem sparsifySlots [LinearOrder ι] (en : ι → σ → Sym2 V) (wt : ι → σ → ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {X : Type} [Fintype X]
    (read : X → ι → σ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Finset (ι × σ × ℕ)) W),
      SolvesWithErrorOn A (sparsBudget (Fintype.card ι) (Fintype.card V) ε δ) read
        (fun x H => IsSlotSparsifier en wt ε
          (sparsSize (Fintype.card ι) (Fintype.card V) ε δ) (read x) H) δ
```

```lean
def IsSlotSparsifier (ε : ℝ) (M : ℕ) (a : ι → σ) (H : Finset (ι × σ × ℕ)) : Prop :=
  (∀ h ∈ H, h.2.1 = a h.1 ∧ 0 < wt h.1 h.2.1) ∧
  (∀ h ∈ H, ∀ h' ∈ H, h.1 = h'.1 → h = h') ∧ H.card ≤ M ∧
  ∀ S : Finset V, tableCut en wt a S ≤ (1 + ε) * recCut en wt H S ∧
    recCut en wt H S ≤ (1 + ε) * tableCut en wt a S
```

```lean
noncomputable def tableCut (a : ι → σ) (S : Finset V) : ℝ :=
  ∑ i ∈ univ.filter (fun i => crosses S (en i (a i)) = true ∧ 0 < wt i (a i)), wt i (a i)
```

```lean
noncomputable def recCut (H : Finset (ι × σ × ℕ)) (S : Finset V) : ℝ :=
  ∑ h ∈ H.filter (fun h => crosses S (en h.1 h.2.1) = true), 2 ^ h.2.2 * wt h.1 h.2.1
```

The file declares `variable {V ι σ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
[Fintype σ] [DecidableEq σ]`, and `en`, `wt` are explicit arguments of the three definitions (a
`variable` line of their section). A table is a string `a : ι → σ` over a finite, linearly ordered
set `ι` of `N` slots; slot `i` holding letter `s` has endpoints `en i s` and real weight `wt i s`,
and it is a blank when the weight is not positive. Records are triples (slot, letter, exponent).
With `X = ι → σ` and `read` the identity, the promise is every table. This is [CS]'s theorem *The
sparsifier on a table*; the weights are real here.

## Theorem 4: learning k maximum spanning forests ([CS])

**Paper.** *Learning `k` maximum spanning forests.* Let `N ≥ 1`, `n ≥ 2` and `k, t ≥ 1`. There is a
quantum algorithm that, given query access to any table of `N` slots on `n` vertices, outputs the
canonical packing of `k` forests of the table, with the weights of its edges, with probability at
least `1 − 2^{−t}`, using `O(t√(Nkn) log^{3/2}(2N) log log(4N))` queries. The formal statement is
[CS]'s theorem *Learning the packing*, with the budget `4t·b·4s·Enum(N, q)`, where
`b = ⌊log(64N)⌋ + 1`, `s = ⌊log(64b)⌋ + 1`, `q = min{N, 64br}` and `r = k(n − 1)`. In [CS], `log`
is to base `2` and `ln` is the natural logarithm. (This `b` is unrelated to the block size `b` of
Theorem 1.)

The canonical packing: order the edges of the table by decreasing weight, breaking ties by slot
index; Kruskal's rule on this order gives a maximum spanning forest `F_1`; remove it and repeat to
obtain `F_2, …, F_k`. The packing is `F_1 ∪ ⋯ ∪ F_k`
([Upper/Sparsifier/LearnPacking.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/LearnPacking.lean#L159)):

```lean
def prioKey (a : ι → σ) (i : ι) : ℝᵒᵈ ×ₗ ι := toLex (OrderDual.toDual (wt (a i)), i)
```

```lean
noncomputable def prio (a : ι → σ) : List ι :=
  (((univ.filter fun i => 0 < wt (a i)).image (prioKey wt a)).sort (· ≤ ·)).map
    fun p => (ofLex p).2
```

```lean
noncomputable def canon (a : ι → σ) (A : Finset ι) : Finset ι :=
  canonOn (fun i => en (a i)) (prio wt a) k A
```

```lean
def recs (a : ι → σ) (A : Finset ι) : Finset (ι × σ) :=
  A.image fun i => (i, a i)
```

`ℝᵒᵈ ×ₗ ι` is the product ordered lexicographically, and `toLex`, `ofLex` convert to and from it.
`prio wt a` lists the slots of positive weight by decreasing weight (the order dual `ℝᵒᵈ` reverses
`≤`), ties broken by increasing slot. `canon en wt k a A` is the packing of `k` forests of the slots
of `A` in this order; `canonOn` and `packing`, which run Kruskal's rule `k` times, are in the
[appendix](#appendix-the-canonical-packing). With `A = univ` it is the canonical packing of the
table. `recs a A` attaches to each slot of `A` its letter, which carries its endpoints and weight.
The theorem ([Upper/Sparsifier/LearnPacking.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/LearnPacking.lean#L832)):

```lean
theorem learnPacking {X : Type} [Fintype X] (read : X → ι → σ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Finset (ι × σ)) W),
      ComputesWithErrorOn A (packBudget (Fintype.card ι) (Fintype.card V) k t) read
        (fun x => recs (read x) (canon en wt k (read x) univ)) ((1 / 2) ^ t)
```

The file declares `variable {V ι σ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
[LinearOrder ι] [Fintype σ] [DecidableEq σ]` and `variable (en : σ → Sym2 V) (wt : σ → ℝ)
(k : ℕ)`, so `en`, `wt` and `k` are explicit arguments.

**Reading it.**
- A table is a string `a : ι → σ` on a finite, linearly ordered set `ι` of `N = Fintype.card ι` slots,
  over a finite alphabet `σ`; the letter `s` in a slot has endpoints `en s` among the
  `n = Fintype.card V` vertices and weight `wt s`, a blank when `wt s ≤ 0`.
- `X` and `read` are any promise; with `X = ι → σ` and `read` the identity it is every table
  (`learnPacking_all_tables`).
- For `t ≥ 1` there is one algorithm, chosen after `en`, `wt`, `k`, `t`, the order on the slots and
  the promise, that outputs the canonical packing of `k` forests with the letters of its slots, with
  probability at least `1 − 2^{−t}`, after `packBudget N n k t = 4t · b · 4s · Enum(N, q)` queries,
  [CS]'s budget (written out in the [appendix](#appendix-the-budgets)). The correct output is
  unique, so this is `ComputesWithErrorOn`.

The budget in a first closed form ([Upper/Sparsifier/LearnPacking.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/LearnPacking.lean#L416)):

```lean
theorem packBudget_le (N n k t : ℕ) :
    (packBudget N n k t : ℝ) ≤ 16 * t * packLevels N * packAmp (packLevels N) *
      (8192 * (1 + 8 * Real.sqrt (N * (64 * packLevels N * (k * (n - 1) : ℕ) + 1))))
```

that is, at most `16 t b s · 8192(1 + 8√(N(64br + 1)))`, the first inequality of [CS]'s corollary on
this budget.

**Differences from the paper.**
- *The `O` form is not formalized.* The second inequality of that corollary,
  `≤ 2·10⁹ t√(Nkn) log^{3/2}(2N) log log(4N)` for `N ≥ 1`, `n ≥ 2`, `k ≥ 1`, is not formalized. The
  explicit budget is.
- *Every size.* Lean needs only `t ≥ 1`; the paper's `N ≥ 1`, `n ≥ 2`, `k ≥ 1` serve the `O` form.
- *Endpoints come from the letter.* In this theorem the endpoints and weight of a slot are functions
  of its letter, so the letter carries the endpoints, as in [CS]'s tables, whose slot contents are the
  endpoints and an encoded weight. `Upper.Sparsifier.learnPacking_lift` lets them depend on the slot
  too.
- *Weights.* Real weights; a letter of nonpositive weight is a blank (the paper's blanks have weight
  `0`).

**Companion statement: the lower bound.** [CS]'s theorem *A lower bound for learning the packing*
([Upper/Sparsifier/LowerBound.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/LowerBound.lean#L647)):

```lean
theorem learnPacking_lower (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ)
    (hN : 2 * (k * (Fintype.card V - 1)) ≤ Fintype.card ι)
    (hblank : ∃ s, wt s ≤ 0) (hedge : ∀ u v : V, u ≠ v → ∃ s, en s = s(u, v) ∧ 0 < wt s)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ (Finset (ι × σ)) W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun a : ι → σ => a) (fun a => recs a (canon en wt k a univ))
      (1 / 3)) :
    √((Fintype.card ι : ℝ) * (k * (Fintype.card V - 1) : ℕ)) / 341 ≤ q
```

For `2k(n − 1) ≤ N`, if the alphabet has a blank and, for any two distinct vertices, a letter of
positive weight with those endpoints, every algorithm that outputs the canonical packing of every
table with error at most `1/3` makes at least `√(Nk(n − 1))/341` queries. So the budget of
`learnPacking` is optimal on tables up to its logarithmic factors when `k(n − 1) > 0`. The hard
tables are stars with `k` parallel copies of each edge, so the bound is for tables, which may hold
parallel edges, not for simple graphs. `Upper.Sparsifier.learnPacking_lower_slots` gives the same
bound for outputting the slots alone.

## Other results

The repository proves more of [AL] and [CS] than this page shows:

- [AL] Section 6: exact counting (Theorem 27), `Lower.theorem_27`; support recovery (Lemma 28,
  for `k ≤ N/2`), `Lower.lemma_28`; the cuts of the hard graphs (Lemma 30, up to complements),
  `Lower.lemma_30`.
- [AL] Sections 3 and 4: Lemma 2, `Upper.lemma_2`; bounded enumeration (Theorem 11),
  `Upper.theorem_11`; Proposition 14, `Upper.proposition_14_matrix`, `Upper.proposition_14_array`; the
  subroutines of Lemma 18, for example `Upper.findMinStar_matrix`, `Upper.findMinStar_array`,
  `Upper.readAll_matrix`, `Upper.readAll_array`.
- [CS]: the constant-accuracy sparsifiers used by Theorem 2, `Upper.sparsify_matrix_u3`,
  `Upper.sparsify_array_u3`; the properties of forest packings, one sampling round, and the filter
  that learns the packing, in the files `Upper/Sparsifier/Packing.lean`,
  `Upper/Sparsifier/Sampling.lean` and `Upper/Sparsifier/Filter.lean`.
- [AL]'s Theorem 3 combines the matrix upper bound with the matrix lower bound; Lean has both parts,
  the lower bound for `1 ≤ τ < n` and without the factor `1/log n` (see Corollary 31 under
  Theorem 1),
  `Upper.theorem_19_matrix` and `Lower.matrix_value_lower` (the hard graphs have weight ratio `τ`),
  not as one theorem.

The repository's [paper correspondence](../../docs/minimum-cut/PAPER_CORRESPONDENCE.md) maps the
intermediate results to Lean.

## What is not formalized

- **The closed forms of [CS].** The `O` and `Õ` forms of both results of [CS] (its corollaries on
  the budget of learning the packing, second inequality, and *Closed forms*); see the differences
  under Theorems 3 and 4. Lean proves the explicit budgets, and closed forms for the instance used in
  Theorem 2.
- **An unknown number of edges** ([CS]'s remark), and algorithms that do not know `τ` or `m`; see
  the differences under Theorem 2.
- **The papers' register model for the upper bounds.** The `_add` forms of Theorem 19 are in the
  library's additive model, whose states include an idle query index and a blank answer. [AL]'s
  registers have neither. The repository checks the identity on basis states that would remove them
  (`Upper.paperQuery_gadget`), but not its assembly into a theorem about [AL]'s registers. The lower
  bounds are not affected: the extra states only help the algorithm.
- **Running times.** [AL]'s time bounds (Section 5, and the time part of Theorem 5 and Lemma 18) are
  outside this query formalization.

The proofs assume no result that the papers cite: the axiom check below shows that they use nothing
beyond Lean's standard axioms.

## Check it yourself

You do not need to trust this page. [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
restates each theorem shown above word for word, as `check_…`, and proves each by citing the
repository. If the file compiles, the repository proves exactly these statements. The file also
proves the small facts this page cites:
- the unfolded library definitions quoted in `text` blocks: `state_succ_unfold`, `oracleMap_some`,
  `oracleMap_none`, `prob_unfold`, `computesWithErrorOn_unfold`, `successProbOn_unfold`,
  `solvesWithErrorOn_unfold`, `boundedErrorQQueryOn_unfold`;
- for Theorem 1: `theorem_29_value_hypothesis_met`, `theorem_29_shore_hypothesis_met`,
  `theorem_29_edges_hypothesis_met` (with the helper `solvesWithErrorOn_of_computes`), and the bounds
  for the whole family,
  `theorem_29_value_all_M`, `theorem_29_shore_all_M`, `theorem_29_edges_all_M`;
- for Theorems 2 and 3, one algorithm for all graphs: `theorem_19_matrix_all_graphs`,
  `theorem_19_array_all_graphs`, `sparsify_matrix_all_graphs`, `sparsify_array_all_graphs` (with the
  helper `wgraph_eq_of_codes`), and `mcBudgetMatrix_ge_choose`, `isSparsifierRecs_two_sided`;
- for Theorem 4: `learnPacking_all_tables`.

It also contains the page's examples. The Lean blocks on this page are copied verbatim from the
linked source files, so the definitions they show are the ones the theorems use.

After every theorem, `#print axioms` lists the axioms its proof depends on, and `#guard_msgs` makes
the file fail to compile unless the list is exactly the expected one: Lean's three standard axioms
`propext`, `Classical.choice` and `Quot.sound` (one helper uses only two of them). In particular
there is no `sorryAx` (an unfinished proof) and no extra assumption. Lean's kernel checked every
proof when `lake build` compiled the repository and the library, and `#print axioms` follows every
dependency of a theorem down to the axioms, so an unfinished proof anywhere beneath a theorem would
show up there as `sorryAx`.

To run the checks, install Lean's toolchain manager [`elan`](https://github.com/leanprover/elan),
then:

```sh
git clone https://github.com/troyjlee/quantum-query-problems.git
cd quantum-query-problems
git checkout <commit>     # optional: the version you are browsing
lake exe cache get        # download prebuilt Mathlib
lake build QuantumQueryProblems.MinimumCut.Lower.Main \
  QuantumQueryProblems.MinimumCut.Upper.Closed \
  QuantumQueryProblems.MinimumCut.Upper.Sparsifier.LowerBound
lake env lean papers/minimum-cut/VerifyHeadlineTheorems.lean
```

The last command should finish with no output.

## Appendix: the hard graphs

The vertices of `G_M` are `Fin (7b)`. The first `4b` labels interleave the blocks `X, Y, A, B`
(`x_i = 4i`, `y_i = 4i + 1`, `a_i = 4i + 2`, `b_i = 4i + 3`), and `L`, `R`, `K` follow in runs of
`b` ([Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumCut/Lower/HardGraph.lean#L188)):

```lean
inductive Block
  | X | Y | A | B | L | R | K
  deriving DecidableEq, Repr
```

```lean
def blk (v : Fin (7 * b)) : Block :=
  if (v : ℕ) < 4 * b then
    match (v : ℕ) % 4 with
    | 0 => .X
    | 1 => .Y
    | 2 => .A
    | _ => .B
  else if (v : ℕ) < 5 * b then .L
  else if (v : ℕ) < 6 * b then .R
  else .K
```

```lean
def idx (v : Fin (7 * b)) : Fin b :=
  if h : (v : ℕ) < 4 * b then ⟨v / 4, by omega⟩
  else if h' : (v : ℕ) < 5 * b then ⟨v - 4 * b, by omega⟩
  else if h'' : (v : ℕ) < 6 * b then ⟨v - 5 * b, by omega⟩
  else ⟨v - 6 * b, by have := v.isLt; omega⟩
```

```lean
def blockW (b τ : ℕ) (M : Fin b × Fin b → Bool) : Block → Fin b → Block → Fin b → ℚ
  | .X, _, .X, _ | .Y, _, .Y, _ | .A, _, .A, _ | .B, _, .B, _ => τ
  | .L, _, .L, _ | .R, _, .R, _ | .K, _, .K, _ => τ
  | .L, _, .X, _ | .X, _, .L, _ | .L, _, .Y, _ | .Y, _, .L, _ => τ
  | .R, _, .A, _ | .A, _, .R, _ | .R, _, .B, _ | .B, _, .R, _ => τ
  | .X, i, .Y, j | .Y, j, .X, i => if M (i, j) then 0 else τ
  | .A, j, .B, i | .B, i, .A, j => if M (i, j) then 0 else τ
  | .X, i, .A, j | .A, j, .X, i => if M (i, j) then 1 else 0
  | .Y, j, .B, i | .B, i, .Y, j => if M (i, j) then 1 else 0
  | .R, i, .K, j | .K, j, .R, i => if i = j ∧ 2 * (i : ℕ) < b then τ else 0
  | _, _, _, _ => 0
```

```lean
def hardW (b τ : ℕ) (M : Fin b × Fin b → Bool) (u v : Fin (7 * b)) : ℚ :=
  if u = v then 0 else blockW b τ M (blk u) (idx u) (blk v) (idx v)
```

```lean
def hardGraph (b τ : ℕ) (M : Fin b × Fin b → Bool) : WGraph (Fin (7 * b)) where
  w := hardW b τ M
  symm u v := by
    unfold hardW
    by_cases h : u = v
    · simp [h]
    · simp only [h, Ne.symm h, ↓reduceIte, blockW_symm]
  loopless v := by simp [hardW]
  nonneg u v := by
    unfold hardW
    split_ifs
    · exact le_rfl
    · exact blockW_nonneg _ _ _ _ _ _ _
```

`blockW` gives the weight between two distinct vertices from their blocks and indices: `τ` inside
each block, between `L` and `X ∪ Y`, and between `R` and `A ∪ B`; `x_i y_j` and `a_j b_i` weigh `τ`
unless `M(i, j) = 1`; `x_i a_j` and `y_j b_i` weigh `1` when `M(i, j) = 1`; `r_i k_i` weighs `τ` for
`i < b/2`; every other pair weighs `0`. `hardGraph` packages `hardW` as a `WGraph`; the rest of its
body is the three proofs.

## Appendix: the budgets

Bounded enumeration over `N` positions with cap `t` costs `Enum(N, t)`, and its version for the
arcs of an adjacency array costs `arrayBudget`
([Upper/Enumeration.lean](../../QuantumQueryProblems/MinimumCut/Upper/Enumeration.lean#L195), [Upper/LearnArray.lean](../../QuantumQueryProblems/MinimumCut/Upper/LearnArray.lean#L78)):

```lean
noncomputable def enumBudget (N t : ℕ) : ℕ :=
  ⌊8192 * (1 + 8 * Real.sqrt ((N : ℝ) * ((t : ℝ) + 1)))⌋₊
```

```lean
noncomputable def arrayBudget (n m t : ℕ) : ℕ :=
  ⌊8192 * (1 + 8 * (Real.sqrt ((n : ℝ) * (2 * m + 1))
    + Real.sqrt ((2 * (m : ℝ) + 1) * ((t : ℝ) + 1))))⌋₊
```

Learning the packing ([Upper/Sparsifier/LearnPacking.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/LearnPacking.lean#L411)): `b = packLevels N` levels, each an
enumeration with cap `q = packCap N b (k(n − 1))` run `4s` times, with `s = packAmp b`, to bring its
error down to `2^{−s}`; and `4t` attempts.

```lean
def packLevels (N : ℕ) : ℕ := Nat.log 2 (64 * N) + 1
```

```lean
def packAmp (b : ℕ) : ℕ := Nat.log 2 (64 * b) + 1
```

```lean
def packCap (N b r : ℕ) : ℕ := min N (64 * b * r)
```

```lean
noncomputable def attemptBudget (N n k : ℕ) : ℕ :=
  packLevels N *
    (4 * packAmp (packLevels N) * enumBudget N (packCap N (packLevels N) (k * (n - 1))))
```

```lean
noncomputable def packBudget (N n k t : ℕ) : ℕ := 4 * t * attemptBudget N n k
```

The sparsifier on a table ([Upper/Sparsifier/Main.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Main.lean#L114)): `L = sparsRounds N δ` rounds, `k =
sparsForests N n ε δ` forests per round, confidence `t = sparsConf N δ`:

```lean
noncomputable def sparsRounds (N : ℕ) (δ : ℝ) : ℕ := Nat.log 2 ⌈4 * N / δ⌉₊ + 1
```

```lean
noncomputable def sparsForests (N n : ℕ) (ε δ : ℝ) : ℕ :=
  ⌈4 / (ε / (2 * sparsRounds N δ)) ^ 2 *
    Real.log (4 * n * (N : ℝ) ^ 2 / (δ / (4 * sparsRounds N δ)))⌉₊
```

```lean
noncomputable def sparsConf (N : ℕ) (δ : ℝ) : ℕ := Nat.log 2 ⌈4 * sparsRounds N δ / δ⌉₊ + 1
```

```lean
noncomputable def sparsBudget (N n : ℕ) (ε δ : ℝ) : ℕ :=
  sparsRounds N δ * packBudget N n (sparsForests N n ε δ) (sparsConf N δ)
```

```lean
noncomputable def sparsSize (N n : ℕ) (ε δ : ℝ) : ℕ :=
  sparsRounds N δ * (sparsForests N n ε δ * (n - 1))
```

These are [CS]'s `L = ⌊log⌈4N/δ⌉⌋ + 1`, `k = ⌈(4/η²) ln(4nN²/ρ)⌉` with `η = ε/(2L)` and
`ρ = δ/(4L)`, and `t = ⌊log⌈4L/δ⌉⌋ + 1`. In the array ([Upper/Sparsifier/Array.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Array.lean#L52)):

```lean
noncomputable def degConf (δ : ℝ) : ℕ := Nat.log 2 ⌈2 / δ⌉₊ + 1
```

```lean
noncomputable def sparsArrayBudget (n m : ℕ) (ε δ : ℝ) : ℕ :=
  4 * degConf δ * enumBudget n (2 * m) + sparsBudget (2 * m) n ε (δ / 2)
```

## Appendix: the canonical packing

`canon` runs Kruskal's rule `k` times on the priority list. Kruskal's rule scans the list and
accepts a slot unless the accepted slots already join its endpoints by a path; `resid l j` is the
list with the first `j` forests removed ([Upper/Sparsifier/Filter.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Filter.lean#L259),
[Upper/Sparsifier/Packing.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Packing.lean#L66), [Upper/Sparsifier/Projection.lean](../../QuantumQueryProblems/MinimumCut/Upper/Sparsifier/Projection.lean#L64)):

```lean
noncomputable def canonOn (L : List ι) (k : ℕ) (A : Finset ι) : Finset ι :=
  packing ends (L.filter (· ∈ A)) k
```

```lean
noncomputable def packing (l : List ι) (k : ℕ) : Finset ι :=
  (range k).biUnion (forest ends l)
```

```lean
noncomputable def forest (l : List ι) (j : ℕ) : Finset ι :=
  kruskal ends (resid ends l j)
```

```lean
noncomputable def resid (l : List ι) : ℕ → List ι
  | 0 => l
  | j + 1 => (resid l j).filter fun i => decide (i ∉ kruskal ends (resid l j))
```

```lean
noncomputable def kruskal (l : List ι) : Finset ι :=
  l.foldl (kruskalStep ends) ∅
```

```lean
noncomputable def kruskalStep (F : Finset ι) (i : ι) : Finset ι :=
  @ite _ (Spans ends F (ends i)) (Classical.propDecidable _) F (insert i F)
```

```lean
def Spans (ends : ι → Sym2 V) (F : Finset ι) (e : Sym2 V) : Prop :=
  ∀ u v, e = s(u, v) → (slotGraph ends F).Reachable u v
```

```lean
def slotGraph (ends : ι → Sym2 V) (F : Finset ι) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ i ∈ F, ends i = e}
```

In `Packing.lean` and `Filter.lean`, `ends : ι → Sym2 V` (the endpoints of each slot) is an explicit
argument from a `variable` line. `canonOn ends L k A` keeps the slots of `A` in the order of `L`
(slots of `A` not in `L`, the blanks, are dropped) and packs them. Forests are numbered from `0`.
A loop never enters a forest, since its endpoints are always joined. `kruskalStep` is
`if Spans ends F (ends i) then F else insert i F`, written with `@ite` to use classical
decidability for `Spans`.

## Appendix: the subroutines of Theorem 17

([Upper/LearnMatrix.lean](../../QuantumQueryProblems/MinimumCut/Upper/LearnMatrix.lean#L75), [Upper/LearnMatrix.lean](../../QuantumQueryProblems/MinimumCut/Upper/LearnMatrix.lean#L56), [Contraction.lean](../../QuantumQueryProblems/MinimumCut/Contraction.lean#L70)):

```lean
def starMin {n : ℕ} (G : WGraph (Fin n)) : Option (ℚ × Fin n) :=
  if h : (univ : Finset (Fin n)).Nonempty then
    some (ofLex (univ.inf' h fun v => toLex (cutWeight G {v}, v)))
  else none
```

```lean
def learnContraction (G : WGraph V) (P : Finpartition (univ : Finset V)) (M : ℕ) :
    Option (Finset (Sym2 V × ℚ)) :=
  if (crossingEdges G P).card ≤ M then
    some ((crossingEdges G P).image fun e => (e, G.wPair e))
  else none
```

```lean
def crossingEdges (G : WGraph V) (P : Finpartition (univ : Finset V)) : Finset (Sym2 V) :=
  G.edges.filter fun e => ¬ ∃ p ∈ P.parts, ∀ x ∈ e, x ∈ p
```

`starMin G` is the least weighted degree `w(Δ({v}))` with the least vertex attaining it (`none`
without vertices): `toLex` orders the pairs `(w(Δ({v})), v)` lexicographically, so `inf'` picks the
least weight and, among ties, the least vertex. `learnContraction G P M` is the set of edges between
different blocks of the partition `P`, with their weights, when there are at most `M` of them, and
`none` otherwise; these edges and weights determine the contracted graph `Contract(G, P)`.
