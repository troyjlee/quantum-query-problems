# Weighted minimum s–t cut in Lean: the headline theorems

**Paper:** T. Lee, *Tight Quantum Query Complexity of Weighted s–t Minimum Cut*, manuscript in
progress, 2026.

The paper asks how many queries a quantum algorithm needs to find an exact minimum `s`–`t` cut of
a weighted graph that it reads through adjacency arrays: it may ask for the degree of a vertex, or
for an entry of a neighbour list together with the weight of that edge. For graphs on `n` vertices
with at most `m` edges and weights in `[1, τ]`, Theorem 1 gives an algorithm with
`n + min{2m, Õ(n^{3/2}√τ)}` queries that outputs a minimum cut and its value. Theorem 2 shows
that `Ω(min{n², n^{3/2}√τ})` queries are needed on dense graphs, even with sorted neighbour lists
and for only one of the two outputs. This page shows the Lean statements of both theorems, and of
the two-sided bound they give together, and explains how to read them. You do not need to read
any Lean proofs. Lean's kernel checks those, so what matters is whether the *statements* say what
the paper says. With the reading guide below, you can compare each statement with the paper in a
few minutes. At the end we explain how to confirm that the proofs are complete.

| Paper | Lean theorem (namespace `QuantumQueryProblems.MinimumSTCut`) |
| --- | --- |
| Theorem 1: the algorithm | [`Upper.orderedOrUnorderedArray_stMinCut_upper`](#theorem-1-the-algorithm), with the budget bound `Upper.weightedSTQueryBudget_le` |
| Theorem 2: the lower bound | [`Lower.all_n_ordered_value_lower`, `Lower.all_n_ordered_shore_lower`](#theorem-2-the-lower-bound), with `Upper.hardFamilyEdges_dense` |
| The two together | [`Upper.stMinCut_dense_query_bounds`](#the-two-together-both-bounds-in-one-model) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted. The model of quantum
algorithms comes from the `QuantumQueryComplexity` library, which this repository uses as a
dependency; its definitions are quoted in `text` blocks (with comments omitted), with links to the
library's source at the pinned revision.

## How to read the statements

### Graphs and cuts

| Paper | Lean | Meaning |
| --- | --- | --- |
| a graph `G` on `{1, …, n}` with weights `w` | `G : WGraph (Fin n)` | symmetric, loopless, nonnegative rational weights `G.w u v`; weight `0` means no edge; `Fin n = {0, …, n − 1}`, so the paper's vertex `i` is Lean's `i − 1` |
| the degree `d(v)` | `G.deg v` | the number of neighbours of `v` |
| the number of edges | `G.edges.card` | unordered pairs of positive weight |
| the weighted degree `D(v)` | `∑ u, G.w v u` | |
| `cut_G(S)` | `cutWeight G S` | the total weight of the edges with exactly one endpoint in `S` |
| an `s`–`t` shore | `IsSTShore s t S` | `s ∈ S` and `t ∉ S` |
| `λ_st(G)` | `stMinCut G s t` | the least cut weight of an `s`–`t` shore |
| a minimum shore | `IsMinSTShore G s t S` | a shore attaining `λ_st(G)` |
| weights in `[1, τ]` | `HasWeightCap τ G` | every positive weight lies in `[1, τ]` |
| `⌈x⌉`, `⌊x⌋` | `⌈x⌉₊`, `⌊x⌋₊` | the ceiling and floor of a real, as natural numbers |
| `⌈log₂ n⌉` | `Nat.clog 2 n` | the least `k` with `n ≤ 2^k` ([`Nat.clog`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Log.html#Nat.clog)) |

Graphs, from [MinimumCut/Basic.lean](../../QuantumQueryProblems/MinimumCut/Basic.lean#L50):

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

A `WGraph` has one weight for each pair of vertices, so it has no parallel edges; the paper's
simple undirected graphs with positive weights are exactly the `WGraph`s, with weight `0` for the
pairs that are not edges. Degrees, edges and cuts
([MinimumCut/Basic.lean](../../QuantumQueryProblems/MinimumCut/Basic.lean#L65),
[MinimumCut/Basic.lean](../../QuantumQueryProblems/MinimumCut/Basic.lean#L68),
[MinimumCut/Basic.lean](../../QuantumQueryProblems/MinimumCut/Basic.lean#L71),
[MinimumCut/Basic.lean](../../QuantumQueryProblems/MinimumCut/Basic.lean#L74),
[MinimumCut/Basic.lean](../../QuantumQueryProblems/MinimumCut/Basic.lean#L108)):

```lean
def nbrs (v : V) : Finset V := univ.filter fun u => 0 < G.w v u
```

```lean
def deg (v : V) : ℕ := (G.nbrs v).card
```

```lean
def wPair : Sym2 V → ℚ := Sym2.lift ⟨G.w, G.symm⟩
```

```lean
def edges : Finset (Sym2 V) := univ.filter fun e => 0 < G.wPair e
```

```lean
def cutWeight (G : WGraph V) (S : Finset V) : ℚ := ∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v
```

`G.edges` is the set of unordered pairs ([`Sym2`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Sym/Sym2.html))
of positive weight; loops have weight `0`, so they are not edges. `cutWeight G S` sums `w(u, v)`
over `u ∈ S` and `v ∉ S`, so each edge with exactly one endpoint in `S` is counted once: it is
the paper's `cut_G(S)`.

The `s`–`t` notions, from
[MinimumSTCut/Basic.lean](../../QuantumQueryProblems/MinimumSTCut/Basic.lean#L23)
(and lines
[30](../../QuantumQueryProblems/MinimumSTCut/Basic.lean#L30),
[42](../../QuantumQueryProblems/MinimumSTCut/Basic.lean#L42),
[46](../../QuantumQueryProblems/MinimumSTCut/Basic.lean#L46),
[83](../../QuantumQueryProblems/MinimumSTCut/Basic.lean#L83)):

```lean
def IsSTShore (s t : V) (S : Finset V) : Prop := s ∈ S ∧ t ∉ S
```

```lean
def shores (s t : V) : Finset (Finset V) := univ.filter (IsSTShore s t)
```

```lean
def stMinCut (G : WGraph V) (s t : V) : ℚ :=
  if h : (shores s t).Nonempty then (shores s t).inf' h (cutWeight G) else 0
```

```lean
def IsMinSTShore (G : WGraph V) (s t : V) (S : Finset V) : Prop :=
  IsSTShore s t S ∧ ∀ T, IsSTShore s t T → cutWeight G S ≤ cutWeight G T
```

```lean
def IsValueOutput {C : Type} (decode : C → ℚ) (G : WGraph V) (s t : V) (o : C) : Prop :=
  decode o = stMinCut G s t
```

Shores are oriented: they contain the source `s` and not the sink `t`. `stMinCut G s t` is the
least cut weight over all shores
([`Finset.inf'`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Lattice/Fold.html#Finset.inf')
is the minimum over a nonempty finite set). When `s = t` there is no shore and Lean sets the value
to `0`, but every theorem below has `s ≠ t`. A minimum shore is one whose cut weight is at most
that of every shore. Two library facts, restated in
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
([MinimumSTCut/Basic.lean](../../QuantumQueryProblems/MinimumSTCut/Basic.lean#L64),
[MinimumSTCut/Basic.lean](../../QuantumQueryProblems/MinimumSTCut/Basic.lean#L73)):

```lean
theorem isMinSTShore_iff {G : WGraph V} {s t : V} {S : Finset V} :
    IsMinSTShore G s t S ↔ IsSTShore s t S ∧ cutWeight G S = stMinCut G s t
```

```lean
theorem exists_isMinSTShore (G : WGraph V) {s t : V} (hst : s ≠ t) :
    ∃ S, IsMinSTShore G s t S
```

So a minimum shore is a shore `S` with `cut_G(S) = λ_st(G)`, the paper's definition, and one
exists when `s ≠ t`. An algorithm's output need not be a number: `IsValueOutput decode G s t o`
says that `decode` turns the output `o` into `λ_st(G)`. The decoder is part of the algorithm's
description, chosen before the input.

The weight bound, from
[Lower/AllSizes.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizes.lean#L26):

```lean
def HasWeightCap (τ : ℝ) (G : WGraph (Fin n)) : Prop :=
  ∀ u v, 0 < G.w u v → 1 ≤ G.w u v ∧ (G.w u v : ℝ) ≤ τ
```

The weights are rational and `τ` is real, as in the paper. For example, in the triangle with
`w(0,1) = 2`, `w(1,2) = 3` and `w(0,2) = 1`, the minimum `0`–`2` cut is `3`, attained by `{0}`:

```lean
example : stMinCut (⟨![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]], by decide, by decide, by decide⟩ :
      WGraph (Fin 3)) 0 2 = 3 ∧
    IsMinSTShore (⟨![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]], by decide, by decide, by decide⟩ :
      WGraph (Fin 3)) 0 2 {0} := by
  decide +kernel
```

Here `![![0, 2, 1], …]` is the weight matrix, and the three `by decide` prove that it is
symmetric, has a zero diagonal and is nonnegative.

### Adjacency arrays

The oracle, from [MinimumCut/Oracle.lean](../../QuantumQueryProblems/MinimumCut/Oracle.lean#L64)
(and lines
[68](../../QuantumQueryProblems/MinimumCut/Oracle.lean#L68),
[71](../../QuantumQueryProblems/MinimumCut/Oracle.lean#L71),
[79](../../QuantumQueryProblems/MinimumCut/Oracle.lean#L79),
[83](../../QuantumQueryProblems/MinimumCut/Oracle.lean#L83),
[90](../../QuantumQueryProblems/MinimumCut/Oracle.lean#L90)):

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

A query is either `Sum.inl v`, a **degree query** to `v`, or `Sum.inr (v, i)`, an **entry query**
to slot `i` of the list of `v`. A neighbour table `nb` gives each vertex a list with `n` slots,
`nb v i` being the entry in slot `i` (`none` if the slot is blank). Slots are numbered from `0`,
so slot `i` is the paper's position `i + 1`. `IsNbrTable G nb` says that the table is a valid
adjacency array of `G` in the paper's sense: the first `d(v)` slots of the list of `v` hold each
neighbour of `v` exactly once, in some order, and the other slots are blank.

The answers are given by `arrayRead code G nb`: a degree query returns `d(v)`, and an entry query
returns the neighbour `u` in that slot together with `code (w(v, u))`, or a blank. The map
`code : ℚ → C` into a finite type `C` is the paper's finite encoding of the weights. The
oracle must have a finite answer set, so it cannot return rational numbers themselves. An
algorithm that uses the weights needs a decoder `dec : C → ℚ`; Theorem 1 covers the graphs whose
weights it decodes exactly.

The lower bound reads the **sorted** arrays
([MinimumCut/Oracle.lean](../../QuantumQueryProblems/MinimumCut/Oracle.lean#L107),
[MinimumCut/Oracle.lean](../../QuantumQueryProblems/MinimumCut/Oracle.lean#L111)):

```lean
def sortedTable (G : WGraph (Fin n)) : NbrTable n := fun v i =>
  if h : (i : ℕ) < (G.nbrs v).card then some ((G.nbrs v).orderEmbOfFin rfl ⟨i, h⟩) else none
```

```lean
def orderedRead (code : ℚ → C) (G : WGraph (Fin n)) : ArrayQuery n → ArrayAnswer n C :=
  arrayRead code G (sortedTable G)
```

Slot `i` of the sorted list of `v` holds the `(i + 1)`-st smallest neighbour of `v`
([`Finset.orderEmbOfFin`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Sort.html#Finset.orderEmbOfFin)
lists a finite set in increasing order). In the triangle above, with the code `w ↦ ⌊w⌋ mod 4`
into `Fin 4`, vertex `1` has degree `2`, slot `1` of its list holds vertex `2` with weight code
`3`, and slot `2` is blank:

```lean
example : orderedRead (fun w : ℚ => Fin.ofNat 4 ⌊w⌋₊)
      (⟨![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]], by decide, by decide, by decide⟩ : WGraph (Fin 3))
      (.inl 1) = .inl 2 ∧
    orderedRead (fun w : ℚ => Fin.ofNat 4 ⌊w⌋₊)
      (⟨![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]], by decide, by decide, by decide⟩ : WGraph (Fin 3))
      (.inr (1, 1)) = .inr (some (2, 3)) ∧
    orderedRead (fun w : ℚ => Fin.ofNat 4 ⌊w⌋₊)
      (⟨![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]], by decide, by decide, by decide⟩ : WGraph (Fin 3))
      (.inr (1, 2)) = .inr none := by
  have h : (⟨![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]], by decide, by decide, by decide⟩ :
      WGraph (Fin 3)).nbrs 1 = {0, 2} := by decide +kernel
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  simp [orderedRead, arrayRead, sortedTable, Finset.orderEmbOfFin_apply, h, Finset.sort_insert]
```

Both examples are checked in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean).

### Quantum algorithms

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

Here `ι` is the set of queries (for us `ArrayQuery n`), `σ` the set of answers
(`ArrayAnswer n C`), `O` the set of outputs and `W` a workspace, which may be any finite type. The
state space has a basis indexed by triples: a query (`none` means no query), an answer register
(`none` means blank), and a workspace element. An algorithm fixes a unit initial vector `init`,
unitaries `step t` (`step 0` before the first query, `step t` after the `t`-th), and a `readout`
that turns the measured basis state into an output. The final measurement is in the basis of
`QBasis`; a measurement in another basis can be folded into the last unitary. Nothing in a `QAlg`
depends on the input. The input enters only through the queries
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

`A.state a t` is the state after `t` queries to the function `a : ι → σ`; in the theorems below,
`a` is `arrayRead code G nb` or `orderedRead code G`. Each query applies `oracleMat a`, the
permutation matrix of `oracleMap a`: on query `i` it swaps a blank answer with the answer `a i`,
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
`state_succ_unfold`, `oracleMap_some` and `oracleMap_none` in
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) check the descriptions above. Only
queries are counted; the unitaries between them are free, as in the paper.

**Success.** The lower bounds judge an algorithm by the probability of a valid output
([Quantum/Relation.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Relation.lean#L27),
[Quantum/Relation.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Relation.lean#L80),
[Quantum/Relation.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Relation.lean#L85)):

```text
def goodProb (rd : H → O) (G : O → Prop) [DecidablePred G] (ψ : H → ℂ) : ℝ :=
  qProb (fun h => decide (G (rd h))) ψ true

def successProbOn (A : QAlg ι σ O W) (q : ℕ) (read : X → ι → σ) (Good : X → O → Prop)
    [∀ x, DecidablePred (Good x)] (x : X) : ℝ :=
  goodProb A.readout (Good x) (A.state (read x) q)

def SolvesWithErrorOn (A : QAlg ι σ O W) (q : ℕ) (read : X → ι → σ) (Good : X → O → Prop)
    [∀ x, DecidablePred (Good x)] (ε : ℝ) : Prop :=
  ∀ x, 1 - ε ≤ successProbOn A q read Good x
```

`goodProb rd G ψ` is the squared amplitude of `ψ` on basis states whose readout satisfies `G`.
`successProbOn A q read Good x` is that mass after `q` queries on the input `read x`, for the
predicate `Good x` (`successProbOn_unfold`). `SolvesWithErrorOn A q read Good ε` says that for
every `x` in a finite index set `X`, `A` outputs a valid answer with probability at least `1 − ε`
(`solvesWithErrorOn_unfold`). Theorem 1 writes its success probability as
`∑ o, if Good o then A.prob a q o else 0`, the total probability of the valid outputs; this
equals `goodProb A.readout Good (A.state a q)` (`sum_ite_prob_eq_goodProb`).

In statements such as `∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg …), …`, the
binders `(_ : Fintype W)` and `(_ : DecidableEq W)` say that the workspace `W` is a finite type
with decidable equality; they are unnamed because only `A` refers to them.

**Lean notation.** `M *ᵥ v` is the product of a matrix and a vector. Arguments such as
`hn : 33 ≤ n` are proofs of hypotheses; a definition such as `allSizeHardGraph hn τ z` takes the
proof only so that its construction typechecks, and its value does not depend on the proof. For an
element `z` of a subtype such as `CountPromise U d`, `z.1` is the underlying bit string. Some
letters have several roles. `W` is the workspace type in statements about `QAlg`s and the heavy
weight `allSizeW n τ` in the hard family. `q` is the block size of the hard family, and also a
query count in some statements. In `state` and `oracleMap`, `t` is a query count or an answer
register and `w` a workspace element, not the terminal and the weights. `A` is an algorithm, and
`Block.A` a block of the hard graph. `d` is the degree in the glossary and the counting level
`qW/8` in Theorem 2.

**The oracle convention.** The paper uses "the standard quantum query model" and remarks that
"any of the usual oracle conventions changes query counts by at most a factor two". Both
theorems are proved for the value oracle above only. The paper's appendix says that the formal
statements use this oracle, and that this part of the library does not instantiate an XOR
oracle.

### The shape of the theorems

An **upper bound** has this form:

```text
∀ [code, decoder, terminals, sizes], ∃ (W : Type) [finite W] (A : QAlg …),
  ∀ G nb, [nb a valid table of G] → [G in the class] →
    2/3 ≤ [probability that A outputs a valid answer after B queries to arrayRead code G nb]
```

A **lower bound** has this form:

```text
∀ [sizes] [code] (Space : Type) [finite Space] (A : QAlg …) (T : ℕ),
  (∀ z, 1 − 1/3 ≤ [probability that A outputs a valid answer after T queries on input z]) →
  [explicit function of n and τ] ≤ T
```

Check these points when reading one:

1. **Quantifier order.** In an upper bound, `W` and `A` come after the code, the decoder, the
   terminals and the sizes, and before the graph: one algorithm works for every graph in the
   class and every valid table. In a lower bound the algorithm is arbitrary: every finite
   workspace and every `A`.
2. **The algorithm sees the graph only through queries.** This is built into `QAlg`: `init`,
   `step` and `readout` do not mention the input.
3. **Worst case.** Success is required on every input of the class, not on average.
4. **The class of inputs.** In the upper bound: every graph with at most `m` edges and weights in
   `[1, τ]` that the decoder recovers, with every valid table. In the lower bound: the graphs of
   one hard family, with sorted tables.
5. **Numbers.** Query counts and budgets are natural numbers; probabilities and the bounds are
   real numbers, with explicit casts `(n : ℝ)`. `2 / 3`, `1 / 3` and the division by `48960` are
   divisions of real numbers. Natural-number division and subtraction appear only in the hard
   family's parameters, where they are what the paper means (see Theorem 2).

## Theorem 1: the algorithm

**Paper.** *Theorem 1 (Weighted minimum s–t cut).* Let `n ≥ 2` and `m ≥ 0` be integers, let
`τ ≥ 1` be real, and let `s ≠ t` be vertices. Fix a finite encoding of the weights: a map from
the rationals to a finite set of codes, and a decoding map back. There is a quantum query
algorithm that makes at most `n + min{2m, Õ(n^{3/2}√τ)}` adjacency-array queries and has the
following property. For every simple undirected graph on `n` vertices with at most `m` edges and
rational weights in `[1, τ]` that are recovered exactly by decoding their codes, and for every
order of its neighbor lists, it outputs with probability at least `2/3` both a minimum `s`–`t`
shore and the exact value `λ_st(G)`. The query bound does not depend on the encoding. Here `Õ`
hides a factor polylogarithmic in `n`, with a universal implicit constant.

The output is a shore together with a finite code for the value
([Upper/ReadAll.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/ReadAll.lean#L277),
[Upper/ReadAll.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/ReadAll.lean#L280),
[Upper/ReadAll.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/ReadAll.lean#L282),
[Upper/SweepDriver.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/SweepDriver.lean#L157)):

```lean
abbrev CutValueCode (n : ℕ) (C : Type) := Finset (Fin n × Fin n × C)
```

```lean
abbrev JointSTAnswer (n : ℕ) (C : Type) := Finset (Fin n) × CutValueCode n C
```

```lean
def decodeCutValue (dec : C → ℚ) (c : CutValueCode n C) : ℚ :=
  ∑ e ∈ c, dec e.2.2
```

```lean
def SweepAnswerGood (dec : C → ℚ) (G : WGraph (Fin n)) (s t : Fin n)
    (o : JointSTAnswer n C) : Prop :=
  IsMinSTShore G s t o.1 ∧ IsValueOutput (decodeCutValue dec) G s t o.2
```

An output `o` is a set of vertices `o.1` and a finite set `o.2` of records `(u, v, c)`. It is
good when `o.1` is a minimum `s`–`t` shore and the decoded weights of the records sum to
`λ_st(G)` (`sweepAnswerGood_iff`).

The budget
([Upper/Main.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/Main.lean#L16),
[Upper/Main.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/Main.lean#L18)):

```lean
noncomputable def sweepWeightK (n : ℕ) (τ : ℝ) : ℕ := n * ⌈τ⌉₊
```

```lean
noncomputable def weightedSTQueryBudget (n m : ℕ) (τ : ℝ) : ℕ :=
  n + min (2 * m) (if τ ≤ n then sweepBodyBudget n (sweepWeightK n τ) else n ^ 2)
```

The budget is `n` queries for the degrees, plus the smaller of `2m`, the cost of reading every
filled entry, and the cost of the paper's sweep over bands (`sweepBodyBudget`, defined in the
[appendix](#appendix-the-budget)); for `τ > n` the sweep is replaced by `n²`
(`weightedSTQueryBudget_of_lt`). It is a definite natural number, depending only on `n`, `m` and
`τ`; Lean never computes it (it is `noncomputable` because `τ` is real).

The theorem,
[Upper/Main.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/Main.lean#L153):

```lean
theorem orderedOrUnorderedArray_stMinCut_upper (code : ℚ → C) (dec : C → ℚ)
    (s t : Fin n) (hst : s ≠ t) (m : ℕ) (τ : ℝ) (hτ : 1 ≤ τ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (JointSTAnswer n C) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ ∑ o, if SweepAnswerGood dec G s t o then
          A.prob (arrayRead code G nb) (weightedSTQueryBudget n m τ) o else 0
```

The file declares `variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]`: `C` is any finite
type with decidable equality. The theorem is preceded by `open scoped Classical in`, which
supplies a decision procedure for the condition of the `if`. An `if` has the same value whichever
decision procedure is used, so this does not change the meaning.

**Reading it.**
- The data fixed first: a finite alphabet `C`, a code `code : ℚ → C` and a decoder `dec : C → ℚ`,
  terminals `s ≠ t` in `Fin n`, a bound `m` on the number of edges, and `τ ≥ 1`.
- Then there is a finite workspace `W` and one algorithm `A` that reads adjacency arrays with
  weight codes in `C` and outputs a `JointSTAnswer`.
- For every graph `G` on `Fin n` and every valid table `nb` of `G`, if `G` has at most `m` edges,
  `dec` recovers each positive weight of `G` from its code, and the positive weights lie in
  `[1, τ]`, then after `weightedSTQueryBudget n m τ` queries to `arrayRead code G nb` the
  probability that `A` outputs a good answer is at least `2/3`. A good answer is both a minimum
  shore and the value, on the same event.
- `nb` is any valid table: the neighbour lists may be in any order, as in the paper. In
  particular the sorted table `sortedTable G` is valid (`isSortedTable_sortedTable` in
  [MinimumCut/Oracle.lean](../../QuantumQueryProblems/MinimumCut/Oracle.lean#L115)), hence the
  name.

The size of the budget, in the form the paper gives
([Upper/Main.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/Main.lean#L21)):

```lean
theorem weightedSTQueryBudget_le (n m : ℕ) {τ : ℝ} (hn : 0 < n) (hτ : 1 ≤ τ) :
    (weightedSTQueryBudget n m τ : ℝ) ≤ (n : ℝ) + min (2 * (m : ℝ))
      (48000000000000 * (n : ℝ) * Real.sqrt ((n : ℝ) * τ) * (sweepLog n : ℝ) ^ 6)
```

Here `sweepLog n = ⌈log₂ n⌉ + 1` (`sweepLog_eq`: it is `Nat.clog 2 n + 1`). So the budget is at
most `n + min{2m, 4.8·10¹³ · n√(nτ) · (⌈log₂ n⌉ + 1)⁶}`, the paper's
`n + min{2m, Õ(n^{3/2}√τ)}` with the constant and the logarithmic factor written out. The
paper's introduction quotes this explicit bound for the formalization.

**Differences from the paper.**
- *The algorithm depends on the weight encoding, as in the paper.* `A` is chosen after `code`
  and `dec`, and the theorem covers only the graphs whose positive weights `w` satisfy
  `dec (code w) = w`. The paper's Theorem 1 also fixes the encoding first. It must: when `τ > 1`
  there are infinitely many rational weights in `[1, τ]`, and an oracle with a finite answer set
  cannot return all of them exactly. Since `C` is finite, one code recovers only finitely many
  weights; for every finite set of rationals there is a code and decoder that recover all of them
  (`exists_exact_code`). The budget does not depend on `C`,
  `code` or `dec`, so for every finite set of weights in `[1, τ]` the theorem gives an algorithm
  with the same budget.
- *The value is output as a code.* Theorem 1 writes its success probability as a sum over all
  outputs, which needs a finite output type. So the value is output as a finite set of records,
  which the fixed decoder `decodeCutValue dec` turns into `λ_st(G)`. The
  decoder depends only on `dec`, not on the input.
- *Exactly the budget.* Success is measured after exactly `weightedSTQueryBudget n m τ` queries.
  The paper says "at most"; an algorithm that finishes early can make idle queries, so the two
  forms are equivalent.
- *Explicit constants, and a very large budget.* For `2 ≤ n ≤ 5·10^16`, every `m` and every
  `τ ≥ 1`, the budget is at least `n + min(2m, n²)` (`budget_ge_full_read`), which is at least
  what it costs to read every degree and then every filled entry. So in that range the theorem is
  no better than reading the whole graph; it is an asymptotic statement with a checked constant.
  The closed form of `weightedSTQueryBudget_le` drops below `n²` only when
  `√(n/τ) > 4.8·10¹³ (⌈log₂ n⌉ + 1)⁶`, which needs `n` above about `10^55` even for `τ = 1` (a
  calculation with the closed form, not a Lean theorem).
- *Sizes.* The paper assumes `n ≥ 2`; in Lean, `s ≠ t` in `Fin n` forces it. `m` and the query
  counts are natural numbers, and `τ` is real, as in the paper.
- *The oracle.* The value oracle only; see [the oracle convention](#quantum-algorithms).

## Theorem 2: the lower bound

**Paper.** *Theorem 2 (Lower bound).* Let `n ≥ 33` be an integer and `τ ≥ 1` real. There are
vertices `s ≠ t` and a family of simple undirected graphs on `{1, …, n}`, each with at least
`n²/256` edges and with weights in `[1, τ]`, in which all graphs have the same degree and the same
weighted degree at every vertex, such that the following holds. Every quantum algorithm that,
given the sorted adjacency arrays of any graph of the family, outputs `λ_st(G)` with probability
at least `2/3` makes `Ω(min{n², n^{3/2}√τ})` queries. The same bound holds for algorithms that
output a minimum `s`–`t` shore with probability at least `2/3`. The implicit constant is
universal.

**The hard family.** The paper builds, from `q = 8⌊(n − 1)/32⌋` and `W = min{q, ⌊τ⌋}`, a graph
`G_z` for each `z ∈ {0, 1}^{q(q−1)}`, with bits indexed by ordered pairs `(i, j)`, `i ≠ j`: four
cliques of weight `W`, two matchings of weight `W`, unit "switch" edges chosen by the bits, `t`
joined to `q/4` vertices with weight `W`, and at most `31` unit leaves at `s`. The family is the
set of `G_z` with `|z| = d ± 1`, where `d = qW/8`. In Lean
([Lower/AllSizeParams.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizeParams.lean#L18),
[Lower/AllSizeParams.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizeParams.lean#L21),
[Lower/AllSizeParams.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizeParams.lean#L24),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L39),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L308)):

```lean
def allSizeQ (n : ℕ) : ℕ := 8 * ((n-1) / 32)
```

```lean
abbrev allSizeN₀ (n : ℕ) : ℕ := 4 * allSizeQ n + 1
```

```lean
noncomputable def allSizeW (n : ℕ) (τ : ℝ) : ℕ := min (allSizeQ n) ⌊τ⌋₊
```

```lean
abbrev OffDiag (q : ℕ) := {p : Fin q × Fin q // p.1 ≠ p.2}
```

```lean
abbrev countingLevel (q W : ℕ) := (q / 8) * W
```

`allSizeQ n` is `q` (natural division rounds down, and `n − 1` is exact for `n ≥ 33`),
`allSizeW n τ` is `W`, and `allSizeN₀ n = 4q + 1` is the number of vertices before the leaves are
added. A bit string `z : OffDiag q → Bool` has one bit for each ordered pair `(i, j)` with
`i ≠ j`. `countingLevel q W = (q/8)·W` is `d`; the division is exact because `8` divides `q`. The
promise and the Hamming weight
([Lower/Transfer.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/Transfer.lean#L29),
[MinimumCut/Lower/Counting.lean](../../QuantumQueryProblems/MinimumCut/Lower/Counting.lean#L57),
[MinimumCut/Lower/Counting.lean](../../QuantumQueryProblems/MinimumCut/Lower/Counting.lean#L60)):

```lean
abbrev CountPromise (U : Type) [Fintype U] (d : ℕ) :=
  {x : U → Bool // hw x = d + 1 ∨ hw x = d - 1}
```

```lean
def ones (x : U → Bool) : Finset U := univ.filter fun u => x u = true
```

```lean
def hw (x : U → Bool) : ℕ := (ones x).card
```

`hw x` is the number of ones `|x|`, so `CountPromise (OffDiag q) d` is the set of `z` with
`|z| = d + 1` or `|z| = d − 1`. The subtraction `d - 1` is exact because `d ≥ 1`. The set is
nonempty (`countPromise_nonempty`). The graphs and the terminals
([Lower/AllSizes.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizes.lean#L30),
[Lower/AllSizes.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizes.lean#L35),
[Lower/AllSizes.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizes.lean#L39)):

```lean
noncomputable def allSizeHardGraph (hn : 33 ≤ n) (τ : ℝ) (z : OffDiag (allSizeQ n) → Bool) :
    WGraph (Fin n) :=
  padGraph (allSizeN₀_le hn) (hardGraph (allSizeQ n) (allSizeW n τ) z) (source (allSizeQ n))
```

```lean
def allSizeSource (hn : 33 ≤ n) : Fin n :=
  Fin.castLE (allSizeN₀_le hn) (source (allSizeQ n))
```

```lean
def allSizeTerminal (hn : 33 ≤ n) : Fin n :=
  Fin.castLE (allSizeN₀_le hn) (terminal (allSizeQ n))
```

`hardGraph q W z` is the paper's graph without leaves, on `4q + 1` vertices labelled in the
paper's order `x₁, b₁, …, x_q, b_q, y₁, a₁, …, y_q, a_q, t`; `padGraph` adds the vertices
`4q + 1, …, n − 1` as leaves joined to the source with weight `1`. Both are in the
[appendix](#appendix-the-hard-graph). `allSizeSource hn` is vertex `0`, the paper's `s = x₁`, and
`allSizeTerminal hn` is vertex `4q`, the paper's `t` (`Fin.castLE` views a vertex of the smaller
graph as a vertex of `Fin n`).

The theorems,
[Lower/AllSizes.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizes.lean#L137) and
[Lower/AllSizes.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizes.lean#L164):

```lean
theorem all_n_ordered_value_lower (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    {C O Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C) (valueDecode : O → ℚ)
    (A : QAlg (ArrayQuery n) (ArrayAnswer n C) O Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun z : CountPromise (OffDiag (allSizeQ n)) (countingLevel (allSizeQ n) (allSizeW n τ)) =>
        orderedRead code (allSizeHardGraph hn τ z.1))
      (fun z o => IsValueOutput valueDecode (allSizeHardGraph hn τ z.1)
        (allSizeSource hn) (allSizeTerminal hn) o)
      (1 / 3)) :
    min ((n : ℝ)^2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960 ≤ T
```

```lean
theorem all_n_ordered_shore_lower (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    {C Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C) (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Fin n)) Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun z : CountPromise (OffDiag (allSizeQ n)) (countingLevel (allSizeQ n) (allSizeW n τ)) =>
        orderedRead code (allSizeHardGraph hn τ z.1))
      (fun z S =>
        IsMinSTShore (allSizeHardGraph hn τ z.1) (allSizeSource hn) (allSizeTerminal hn) S)
      (1 / 3)) :
    min ((n : ℝ)^2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960 ≤ T
```

The file declares `variable {n : ℕ} {τ : ℝ}`.

**Reading it.**
- The sizes: `n ≥ 33` and `τ ≥ 1`.
- `C` is any finite alphabet and `code : ℚ → C` any map: no decoder is required. `A` is any
  algorithm, on any finite workspace `Space`, with outputs in any type `O` and any decoder
  `valueDecode` fixed with it; `T` is its number of queries.
- `hA`: for every `z` in the promise, after `T` queries to the sorted arrays of `G_z`, `A` outputs
  an `o` with `valueDecode o = λ_st(G_z)` with probability at least `1 − 1/3 = 2/3`.
- The conclusion: `T ≥ min(n², n√(nτ))/48960`. Since `n√(nτ) = n^{3/2}√τ`, this is the paper's
  `Ω(min{n², n^{3/2}√τ})` with the constant written out.
- The second theorem is the same for algorithms that output a minimum shore.

The family has the properties the paper lists
([Lower/AllSizes.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizes.lean#L42),
[Lower/AllSizes.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizes.lean#L49),
[Lower/AllSizes.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizes.lean#L79),
[Lower/AllSizes.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizes.lean#L86)):

```lean
theorem allSizeSource_ne_terminal (hn : 33 ≤ n) :
    allSizeSource hn ≠ allSizeTerminal hn
```

```lean
theorem allSizeHardGraph_weightCap (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    (z : OffDiag (allSizeQ n) → Bool) : HasWeightCap τ (allSizeHardGraph hn τ z)
```

```lean
theorem allSizeHardGraph_deg_eq (hn : 33 ≤ n) (τ : ℝ)
    (z z' : OffDiag (allSizeQ n) → Bool) (v : Fin n) :
    (allSizeHardGraph hn τ z).deg v = (allSizeHardGraph hn τ z').deg v
```

```lean
theorem allSizeHardGraph_weightedDegree_eq (hn : 33 ≤ n) (τ : ℝ)
    (z z' : OffDiag (allSizeQ n) → Bool) (v : Fin n) :
    (∑ u, (allSizeHardGraph hn τ z).w v u) = ∑ u, (allSizeHardGraph hn τ z').w v u
```

All graphs have the same number of edges, and it is at least `n²/256`
([Upper/DenseBounds.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/DenseBounds.lean#L16),
[Upper/DenseBounds.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/DenseBounds.lean#L19),
[Upper/DenseBounds.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/DenseBounds.lean#L30)):

```lean
noncomputable def hardFamilyEdges (hn : 33 ≤ n) (τ : ℝ) : ℕ :=
  (allSizeHardGraph hn τ (fun _ => false)).edges.card
```

```lean
theorem allSizeHardGraph_edges_eq_public (hn : 33 ≤ n) (τ : ℝ)
    (z : OffDiag (allSizeQ n) → Bool) :
    (allSizeHardGraph hn τ z).edges.card = hardFamilyEdges hn τ
```

```lean
theorem hardFamilyEdges_dense (hn : 33 ≤ n) (hτ : 1 ≤ τ) :
    n ^ 2 ≤ 256 * hardFamilyEdges hn τ
```

The degree and weighted-degree statements hold for all bit strings `z, z'`, not only those in the
promise. `theorem_2_paper_form` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
puts these facts and the two bounds together in the paper's form: for `n ≥ 33` and `τ ≥ 1` there
are a nonempty finite family of graphs on `Fin n` and vertices `s ≠ t` with all the listed
properties, such that every value algorithm and every shore algorithm with error at most `1/3` on
the family's sorted arrays makes at least `min(n², n√(nτ))/48960` queries.

The hypothesis `hA` can be met. `lower_hypotheses_met` shows that the algorithm of Theorem 1 meets
it, for both outputs, at the budget of Theorem 1, whenever the code and decoder recover the two
weights `1` and `W` of the family; and `lower_bound_le_budget` shows that the two bounds are
consistent.

**Differences from the paper.**
- *Explicit constant.* The paper's `Ω` has no explicit constant; Lean's is `1/48960`. The paper's
  proof answers each array query with two queries to `z`; Lean applies the counting bound directly
  to the sorted-array oracle (`Lower.count_lower_of_isLocal`), which avoids that factor two.
- *The code is arbitrary.* The algorithm sees the weights only through `code`, which may be any
  map into a finite set, even one that merges weights. A lower bound for every code includes the
  exact ones, so this is at least as strong as the paper's statement.
- *The oracle.* The value oracle only. The paper's appendix notes that the constant halves for an
  XOR oracle, which this part of the library does not instantiate.
- *Known degrees.* Degree queries are part of the oracle and are counted, as in the paper. They
  reveal nothing about `z`, since all graphs of the family have the same degrees.
- *One edge count.* The theorem is about dense graphs: the family has a fixed number of edges, at
  least `n²/256`. The paper says the same ("we do not determine the complexity at each edge
  count").

**Companion statements.** The library first proves the bound for the graph without leaves, for
every `q ≥ 8` divisible by `8` and every `1 ≤ W ≤ q`
([Lower/Main.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/Main.lean#L95),
[Lower/Main.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/Main.lean#L119)):

```lean
theorem ordered_value_lower (hq : 8 ≤ q) (hq8 : 8 ∣ q) (hW : 1 ≤ W)
    (hWq : W ≤ q)
    {C O Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C) (valueDecode : O → ℚ)
    (A : QAlg (ArrayQuery (4 * q + 1)) (ArrayAnswer (4 * q + 1) C) O Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun x : CountPromise (OffDiag q) (countingLevel q W) => orderedRead code (hardGraph q W x.1))
      (fun x o => IsValueOutput valueDecode (hardGraph q W x.1) (source q) (terminal q) o)
      (1 / 3)) :
    ((4 * q + 1 : ℕ) : ℝ) * Real.sqrt (((4 * q + 1 : ℕ) : ℝ) * W) / 6120 ≤ T
```

```lean
theorem ordered_shore_lower (hq : 8 ≤ q) (hq8 : 8 ∣ q) (hW : 1 ≤ W)
    (hWq : W ≤ q)
    {C Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C)
    (A : QAlg (ArrayQuery (4 * q + 1)) (ArrayAnswer (4 * q + 1) C)
      (Finset (Fin (4 * q + 1))) Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun x : CountPromise (OffDiag q) (countingLevel q W) => orderedRead code (hardGraph q W x.1))
      (fun x S => IsMinSTShore (hardGraph q W x.1) (source q) (terminal q) S) (1 / 3)) :
    ((4 * q + 1 : ℕ) : ℝ) * Real.sqrt (((4 * q + 1 : ℕ) : ℝ) * W) / 6120 ≤ T
```

With `N = 4q + 1` vertices this is `T ≥ N√(NW)/6120`. The theorems for every `n ≥ 33` are
proved the same way on the padded graph, which has at most `31` leaves, and the two forms of the
bound agree
([Lower/AllSizes.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizes.lean#L74),
[Lower/AllSizes.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/AllSizes.lean#L114)):

```lean
theorem allSize_padding_le (hn : 33 ≤ n) : n - allSizeN₀ n ≤ 31
```

```lean
theorem allSize_scale_eq_min (n : ℕ) (τ : ℝ) :
    (n : ℝ) * Real.sqrt ((n : ℝ) * min (n : ℝ) τ) =
      min ((n : ℝ)^2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ))
```

The second is the paper's last step, `n√(n·min{n, τ}) = min{n², n^{3/2}√τ}`.

## The two together: both bounds in one model

The paper concludes that "together, the two theorems determine the worst-case complexity over
`n`-vertex graphs with weights in `[1, τ]`: it is `Θ̃(min{n², n^{3/2}√τ})`, since `2m ≤ n²`".
Theorem 1 is about all graphs with at most `m` edges and arbitrary tables, Theorem 2 about one
family with sorted tables. The library states both in the model of Theorem 1, with `m` the hard
family's edge count
([Upper/DenseBounds.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/DenseBounds.lean#L100)):

```lean
theorem stMinCut_dense_query_bounds (hn : 33 ≤ n) (hτ : 1 ≤ τ) (code : ℚ → C) (dec : C → ℚ)
    (hOne : dec (code 1) = 1) (hHeavy : dec (code (allSizeW n τ)) = allSizeW n τ) :
    let s := allSizeSource hn
    let t := allSizeTerminal hn
    let m := hardFamilyEdges hn τ
    let bound := min ((n : ℝ) ^ 2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (JointSTAnswer n C) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ ∑ o, if SweepAnswerGood dec G s t o then
          A.prob (arrayRead code G nb) (weightedSTQueryBudget n m τ) o else 0) ∧
    (∀ {O W : Type} [Fintype W] [DecidableEq W] (value : O → ℚ)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) O W) (q : ℕ),
      (∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ goodProb A.readout (IsValueOutput value G s t) (A.state (arrayRead code G nb) q)) →
      bound ≤ q) ∧
    (∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Fin n)) W) (q : ℕ),
      (∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ goodProb A.readout (IsMinSTShore G s t) (A.state (arrayRead code G nb) q)) →
      bound ≤ q)
```

As with Theorem 1, the file declares `C` a finite type with decidable equality, and the theorem
is preceded by `open scoped Classical in`, which does not change its meaning.

**Reading it.**
- `s` and `t` are the hard family's terminals, `m` its edge count, and `bound` the lower bound of
  Theorem 2. `hOne` and `hHeavy` say that the decoder recovers the two weights `1` and `W` that
  the family uses, so that the family lies in the class of graphs of Theorem 1.
- The first part is Theorem 1 for these `s`, `t` and `m`.
- The second part: every algorithm that outputs the value with probability at least `2/3` on
  every graph of the class (at most `m` edges, weights in `[1, τ]` recovered by `dec`), for every
  valid table, makes at least `bound` queries. The third part is the same for shores. These follow
  from Theorem 2: such an algorithm succeeds in particular on the hard family with sorted tables.
- So for this class, an algorithm exists with `weightedSTQueryBudget n m τ` queries, and every
  algorithm needs at least `min(n², n√(nτ))/48960`. The two bounds are within a polylogarithmic
  factor: the budget is at most `1 + 4.8·10¹³ (⌈log₂ n⌉ + 1)⁶` times `min(n², n√(nτ))`
  (`dense_budget_le_ratio`), using `2m ≤ n²` (`dense_budget_le`).

**Differences from the paper.** The paper speaks of all graphs on `n` vertices. The lower bounds
here apply to any algorithm that succeeds on all graphs on `n` vertices with weights in `[1, τ]`
recovered by `dec`, since such an algorithm meets their hypothesis. For the upper bound, a graph on
`n` vertices has at most `n²/2` edges (`two_mul_edges_le`), so Theorem 1 with `m = n²` covers all
of them, with budget at most `n + min{2n², 4.8·10¹³ n√(nτ)(⌈log₂ n⌉ + 1)⁶}`. The statement for
the class of all graphs is not a separate Lean theorem. The lower bounds are also for one pair of
terminals, vertices `0` and `4q`, while Theorem 1 holds for every pair; moving them to other
terminals needs a relabelling of the vertices, which is not formalized. (The paper's Theorem 2 is
likewise stated for some pair `s ≠ t`.)

## Other results

The library also proves the paper's lemmas, some in a different form. Among them:

- Lemma 3 (capped enumeration): `Upper.exists_checked_enum_prog`, built on
  `MinimumCut.Upper.theorem_11`.
- Lemma 4 (sparsifying weighted records): `Upper.Spectral.tunedSampler_budget`,
  `Upper.Spectral.tunedSampler_failure_le`, `Upper.physicalBucketSketch_failure_le`.
- Lemma 5 (bilinear error): `Upper.polarization_sq`.
- Lemmas 7 and 8 (cuts of feasible shores, exact recovery): `Upper.cutWeight_eq_bank_add_residual`,
  `Upper.finishSweep_correct`.
- Lemmas 10 to 22 (one band of the algorithm), for example `Upper.GraphLayerData.cut_agreement`,
  `Upper.optimum_mem_retainedCuts`, `Upper.minorityUnion_volume_le`, `Upper.coarseFold_stable` and
  `Upper.successful_round_marks_le_cap`.
- Lemma 23 (peeling ledger): `Upper.peeled_queries_le_six`.
- Lemma 24 (invariant): `Upper.SweepInvariant`, `Upper.sweepRounds_failure_le`.
- Lemma 25 (exact counting, after Nayak and Wu): `MinimumCut.Lower.theorem_27`, with the bound
  `√(Nd)/102`. The proof of Theorem 2 does not cite this statement: it applies the same adversary
  matrices directly to the sorted arrays, through `Lower.count_lower_of_isLocal`.
- Lemma 26 (cut values): `Lower.hardGraph_stMinCut`, which gives
  `λ_st(G_z) = min{(q/4)·W, 2|z|}` for the graph without leaves (`q/4` is natural division,
  exact in the family since `8` divides `q`). The clauses on the two layers are
  `Lower.hard_value_upper_layer`, `Lower.hard_value_lower_layer`, `Lower.hard_shore_upper_layer`
  and `Lower.hard_shore_lower_layer_ne_isolate`, in a different form: on the upper layer every
  minimum shore is `V ∖ {t}`, and on the lower layer no minimum shore is `V ∖ {t}` (rather than
  "contains `a₁`" and "excludes `a₁`"). `Lower.stMinCut_padGraph` and
  `Lower.isMinSTShore_padRestrict` transfer them to the graph with leaves.
- Lemma 27 (public degrees and local arrays): `Lower.allSizeHardGraph_deg_eq`,
  `Lower.allSizeHardGraph_weightedDegree_eq`, `Lower.isLocal_allSize_orderedRead`.

The paper's appendix maps every numbered result to its Lean counterpart and notes where the
formulations differ.

## What is not formalized

- **Other oracle conventions.** Both theorems are stated for the library's value oracle. The
  paper's remark that the usual conventions change query counts by at most a factor two, and its
  constant for an XOR oracle, are not formalized for this problem.
- **The statement for all graphs on `n` vertices** as one theorem; see the differences under
  [the two theorems together](#the-two-together-both-bounds-in-one-model).
- **The comparison with earlier bounds.** The paper's comparison of Theorem 1 with the algorithm
  of Apers, Auza and Lee, including the inequality
  `min{m, n^{3/2}√τ} ≤ √m n^{5/6} τ^{1/3}`, is not formalized.
- **The remark on connectivity** after the proof of Theorem 2 (for `n ≥ 65` every graph of the
  family is connected) is not formalized.
- **The paper's own proofs of Lemmas 3 and 4.** The paper derives them from cited theorems (an
  enumeration algorithm of Apers and Lee, and the unweighted sparsification lemma of Lu, Ren and
  Liu). The library proves both lemmas by other routes, from the query model up, and does not
  formalize the paper's derivations.

The proofs assume no result that the paper cites: exact counting, enumeration and spectral
sparsification are all proved in the library, and the axiom check below shows that the proofs use
nothing beyond Lean's standard axioms.

## Check it yourself

You do not need to trust this page. [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
restates each theorem shown above word for word, as `check_…`, and proves each by citing the
library. If the file compiles, the library proves exactly these statements. The file also proves
the small facts this page cites:
- the unfolded library definitions quoted in `text` blocks: `state_succ_unfold`, `oracleMap_some`,
  `oracleMap_none`, `prob_unfold`, `successProbOn_unfold`, `solvesWithErrorOn_unfold`, and the
  two forms of a success probability, `sum_ite_prob_eq_goodProb` (with `goodProb_mono`, used
  below);
- for Theorem 1: `sweepAnswerGood_iff`, `sweepLog_eq`, `weightedSTQueryBudget_of_lt`,
  `budget_ge_full_read`, `exists_exact_code`, `two_mul_edges_le`;
- for Theorem 2: `countPromise_nonempty`, `theorem_2_paper_form`;
- for the two together: `lower_hypotheses_met`, `lower_bound_le_budget`, `dense_budget_le`,
  `dense_budget_le_ratio`.

It also contains the page's examples. The Lean blocks on this page are copied verbatim from the
linked source files, so the definitions they show are the ones the theorems use.

After every theorem, `#print axioms` lists the axioms its proof depends on, and `#guard_msgs`
makes the file fail to compile unless the list is exactly the expected one: Lean's standard
axioms `propext`, `Classical.choice` and `Quot.sound` (or fewer of them). In particular there is
no `sorryAx` (an unfinished proof) and no extra assumption. Lean's kernel checked every proof when
`lake build` compiled the library, and `#print axioms` follows every dependency of a theorem down
to the axioms, so an unfinished proof anywhere beneath a theorem would show up there as
`sorryAx`.

To run the checks, install Lean's toolchain manager [`elan`](https://github.com/leanprover/elan),
then:

```sh
git clone https://github.com/troyjlee/quantum-query-problems.git
cd quantum-query-problems
lake exe cache get        # download prebuilt Mathlib
lake build QuantumQueryProblems.MinimumSTCut.Upper.DenseBounds
lake env lean papers/minimum-st-cut/VerifyHeadlineTheorems.lean
```

The last command should finish with no output.

## Appendix: the hard graph

The graph without leaves lives on `Fin (4q + 1)`. Its vertices are named by sites: a block and an
index, or `none` for the terminal
([Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L31),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L42),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L45),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L52),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L55),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L71)):

```lean
inductive Block | X | B | Y | A
  deriving DecidableEq, Repr
```

```lean
abbrev Site (q : ℕ) := Option (Block × Fin q)
```

```lean
def vtx (q : ℕ) : Block → Fin q → Fin (4 * q + 1)
  | .X, i => ⟨2 * i, by have := i.isLt; omega⟩
  | .B, i => ⟨2 * i + 1, by have := i.isLt; omega⟩
  | .Y, i => ⟨2 * q + 2 * i, by have := i.isLt; omega⟩
  | .A, i => ⟨2 * q + 2 * i + 1, by have := i.isLt; omega⟩
```

```lean
def terminal (q : ℕ) : Fin (4 * q + 1) := Fin.last (4 * q)
```

```lean
def source (q : ℕ) : Fin (4 * q + 1) := 0
```

```lean
def decode {q : ℕ} (v : Fin (4 * q + 1)) : Site q :=
  if h : v.val < 2 * q then
    some (if v.val % 2 = 0 then .X else .B, ⟨v.val / 2, by omega⟩)
  else if h' : v.val < 4 * q then
    some (if (v.val - 2 * q) % 2 = 0 then .Y else .A, ⟨(v.val - 2*q)/2, by omega⟩)
  else none
```

With indices from `0`, `x_{i+1}` is vertex `2i`, `b_{i+1}` is `2i + 1`, `y_{i+1}` is `2q + 2i`,
`a_{i+1}` is `2q + 2i + 1`, and `t` is `4q`: the paper's order
`x₁, b₁, …, x_q, b_q, y₁, a₁, …, y_q, a_q, t`. The source is vertex `0`, which is `x₁`. `decode`
inverts this labelling. The weights
([Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L136),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L146),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L149),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L153),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L155),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L160),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L166),
[Lower/HardGraph.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/HardGraph.lean#L196)):

```lean
def switchBit (z : OffDiag q → Bool) (i j : Fin q) : Bool :=
  if h : i ≠ j then z ⟨(i,j),h⟩ else false
```

```lean
def straightW (W : ℕ) (z : OffDiag q → Bool) (i j : Fin q) : ℚ :=
  if i = j then W else if switchBit z i j then 0 else 1
```

```lean
def crossW (z : OffDiag q → Bool) (i j : Fin q) : ℚ :=
  if switchBit z i j then 1 else 0
```

```lean
def cliqueW (W : ℕ) (i j : Fin q) : ℚ := if i = j then 0 else W
```

```lean
def attachW (q W : ℕ) (P : Block) (i : Fin q) : ℚ :=
  if P = .A ∧ i.val < q/4 then W else 0
```

```lean
def coreW (W : ℕ) (z : OffDiag q → Bool) : Block → Fin q → Block → Fin q → ℚ
  | .X,i,.X,j | .B,i,.B,j | .Y,i,.Y,j | .A,i,.A,j => cliqueW W i j
  | .X,i,.Y,j | .Y,j,.X,i | .B,i,.A,j | .A,j,.B,i => straightW W z i j
  | .X,i,.A,j | .A,j,.X,i | .B,i,.Y,j | .Y,j,.B,i => crossW z i j
  | _,_,_,_ => 0
```

```lean
def siteW (W : ℕ) (z : OffDiag q → Bool) : Site q → Site q → ℚ
  | none,none => 0
  | none,some (P,i) | some (P,i),none => attachW q W P i
  | some (P,i),some (Q,j) => coreW W z P i Q j
```

```lean
def hardGraph (q W : ℕ) (z : OffDiag q → Bool) : WGraph (Fin (4*q+1)) where
  w u v := siteW W z (decode u) (decode v)
  symm u v := siteW_symm W z _ _
  loopless v := siteW_loopless W z _
  nonneg u v := by rcases siteW_mem W z (decode u) (decode v) with h | h | h <;> rw [h] <;> simp
```

These are the paper's edges:
- `cliqueW`: weight `W` between distinct vertices of the same block, so each of `X`, `B`, `Y`, `A`
  is a clique of weight `W`.
- `straightW` on `X`–`Y` and `B`–`A` pairs: weight `W` on the matchings `x_i y_i` and `b_i a_i`;
  for `i ≠ j`, weight `1` on `x_i y_j` and `b_i a_j` when `z_ij = 0`, and no edge when `z_ij = 1`.
- `crossW` on `X`–`A` and `B`–`Y` pairs: weight `1` on `x_i a_j` and `b_i y_j` when `z_ij = 1`.
  In both cases the bit is indexed by the `X`/`B` index first.
- `attachW`: `t` is joined to `a_1, …, a_{q/4}` (indices `0, …, q/4 − 1`) with weight `W`.
- All other pairs (`X`–`B`, `Y`–`A`) have weight `0`.

The leaves
([Lower/Padding.lean](../../QuantumQueryProblems/MinimumSTCut/Lower/Padding.lean#L15)):

```lean
def padGraph (hm : m ≤ n) (G : WGraph (Fin m)) (s : Fin m) : WGraph (Fin n) where
  w u v := if hu : u.val < m then
      if hv : v.val < m then G.w ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else if u = Fin.castLE hm s then 1 else 0
    else if hv : v.val < m then if v = Fin.castLE hm s then 1 else 0 else 0
  symm u v := by
    split_ifs <;> simp_all [G.symm]
  loopless u := by
    split_ifs <;> simp_all [G.loopless]
  nonneg u v := by
    split_ifs <;> first | exact G.nonneg _ _ | norm_num
```

`padGraph hm G s` keeps the weights of `G` on its `m` vertices and joins each new vertex
`m, …, n − 1` to `s` with weight `1`, and to nothing else. With `m = 4q + 1 ≤ n` and `s` the
source, this adds the paper's at most `31` leaves (`allSize_padding_le`).

## Appendix: the budget

The sweep's budget
([Upper/SweepBudget.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/SweepBudget.lean#L104),
[Upper/SweepBudget.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/SweepBudget.lean#L101),
[Upper/SweepBudget.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/SweepBudget.lean#L95),
[Upper/SweepBudget.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/SweepBudget.lean#L98),
[Upper/SweepBudget.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/SweepBudget.lean#L32),
[Upper/SweepBudget.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/SweepBudget.lean#L22),
[Upper/RatioBands.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/RatioBands.lean#L14)):

```lean
noncomputable def sweepBodyBudget (n K : ℕ) : ℕ :=
  (2 * bandCountBase n) * bandCountBase n * sweepBucketBudget n K
```

```lean
noncomputable def sweepBucketBudget (n K : ℕ) : ℕ :=
  sweepSketchBudget n K + sweepAcquisitionBudget n K
```

```lean
noncomputable def sweepSketchBudget (n K : ℕ) : ℕ :=
  bucketSketchBudget n K (n ^ 2) (sweepEta n)
```

```lean
def sweepAcquisitionBudget (n K : ℕ) : ℕ :=
  294919 * sweepTries n * (69 * n * (K.sqrt + 1))
```

```lean
def sweepTries (n : ℕ) : ℕ := 4 + 2 * sweepLog n
```

```lean
def sweepLog (n : ℕ) : ℕ := bandCountBase n + 1
```

```lean
def bandCountBase (n : ℕ) : ℕ := Nat.clog 2 n
```

With `k = ⌈log₂ n⌉` and `K = n⌈τ⌉`, the sweep runs `2k` bands with `k` degree layers each, and
each cell costs a sketch (the sparsification of Lemma 4) and an acquisition (the capped
enumeration of Lemma 3, together with the peeling reserve of Lemma 23). `K.sqrt` is the integer
square root `⌊√K⌋`. The sketch budget `bucketSketchBudget` is a longer explicit formula from the
sparsifier; it is not needed to read Theorem 1, because `weightedSTQueryBudget_le` bounds the
whole budget by the closed form shown there. The algorithm itself, `weightedSTUpperProg` in
[Upper/Main.lean](../../QuantumQueryProblems/MinimumSTCut/Upper/Main.lean), is a witness: Theorem
1 asserts that some `QAlg` achieves the bound, and a `QAlg` sees the graph only through the
oracle, so its definition does not affect what the theorem means.
