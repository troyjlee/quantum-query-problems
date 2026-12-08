# Pathfinding in welded trees in Lean: the headline theorems

**Papers:**
- [WT26] Joseph Carolan, Andrew M. Childs, Matthew Coudron, Amin Shiraz Gilani, David
  Miloschewsky and Supartha Podder, *Algorithmic Wave-Particle Duality: Pathfinding in Welded
  Trees is Hard*, [arXiv:2611.05912](https://arxiv.org/abs/2611.05912) (v1).
- [Bel24] Aleksandrs Belovs, *Global Phase Helps in Quantum Search: Yet Another Look at the Welded
  Tree Problem*, [arXiv:2404.19476](https://arxiv.org/abs/2404.19476) (v1).
- [BJY23] Aleksandrs Belovs, Stacey Jeffery and Duyal Yolcu, *Taming Quantum Time Complexity*,
  [arXiv:2311.15873](https://arxiv.org/abs/2311.15873) (v3).

The welded trees graph of height `n` consists of two complete binary trees of height `n` whose
leaves are joined by a cycle, the weld. An algorithm knows the label of one root, the entrance,
and explores the graph through an oracle that returns the labels of neighbors. The labels are
random. A quantum walk reaches the other root, the exit, with `poly(n)` queries. [WT26] proves
that *finding a path* from the entrance to the exit is nevertheless hard for quantum algorithms:
with `q` queries the success probability is `O(q/2^{n/3} + n q³/2^n)`, so constant success needs
`Ω̃(2^{n/3})` queries. It also sketches an algorithm that finds a path with `O(n · 2^{n/3})`
queries: find the exit with a quantum walk, then search for a collision between walks from the two
roots down to the weld. The library proves both bounds. For the walk it uses Belovs's walk
([Bel24], Theorem 8), run as an algorithm by [BJY23]'s Theorem 5.5. The lower-bound proof uses
compressed permutation oracles, and its estimate for a single query comes from Sunyeop Kim's Lean
formalization (*Improved Soundness for Compressed Permutation Oracles*, IACR ePrint 2026/2135),
which this repository vendors in [vendor/kim-cpo](../../vendor/kim-cpo).

This page shows the Lean statements of the four headline results and explains how to read them.
You do not need to read any Lean proofs. Lean's kernel checks those, so what matters is whether
the *statements* say what the papers say. With the reading guide below, you can compare each
statement with the papers in a few minutes. At the end we explain how to confirm that the proofs
are complete.

| Paper | Lean theorem (namespace `QuantumQueryProblems.WeldedTrees`) |
| --- | --- |
| [WT26] Theorem 1.1, the informal version of Theorem 4.1: the success bound | [`theorem_1_1`](#theorem-1-the-success-bound-wt26-theorem-11) |
| [WT26] Theorem 4.1, last sentences: the query lower bound in the worst case | [`query_lower_bound_worstCase`](#theorem-2-the-query-lower-bound-wt26-theorem-41) |
| [WT26] §1: the `O(n · 2^{n/3})` algorithm, using [Bel24] Theorem 8 and [BJY23] Theorem 5.5 | [`Upper.path_finding`](#theorem-3-the-upper-bound-wt26-1) |
| [WT26] abstract and §1: the bounds match up to a factor polynomial in `n` | [`Upper.pathfinding_tight_adjacency`](#theorem-4-the-bounds-match) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted. The model of quantum
algorithms comes from the `QuantumQueryComplexity` library, which this repository uses as a
dependency; its definitions are quoted in `text` blocks (with comments omitted), with links to the
library's source at the pinned revision.

## How to read the statements

### Graphs, labels and colors

| Paper | Lean | Meaning |
| --- | --- | --- |
| height `n`, `N = 2^n` | `n : ℕ` | each tree has `n + 1` levels of vertices; the graph has columns `0, …, 2n + 1` |
| colors `C = {α, β, γ}` | `Color = Fin 3` | the three edge colors `0, 1, 2` |
| labels `[0, M]`, `M = 2^{2n}` | `Label n = Fin (labelMax n + 1)` | the numbers `0, …, 2^{2n}`; the graph has `2^{n+2} − 2` vertices |
| `(2n + 1)`-bit strings | `Word n = Hot (Fin (2n + 1))` | functions `Fin (2n + 1) → Bool`, with bitwise XOR `hotXor` |
| a query `(l, α)` | `Query n = Word n × Color` | an address word and a color |
| a labelled, colored graph | `F : Label n → Color → Label n` | `F l α` is the neighbor of `l` along its edge of color `α`, and `l` itself if there is no such edge |
| an instance `G_n` with entrance label `0` and exit label `e` | `IsWeldedTrees n F 0 e` | `F` is a welded trees graph of height `n` |
| a path from the entrance to the exit | `IsWalk F 0 p e`, `IsColoredWalk F 0 p e` | the output `p` lists the labels (and colors) after the entrance |
| `l`, the middle columns `B_mid = [n − l, n + l]` | `ℓ : ℕ` | the columns around the weld whose edges are randomly permuted; Theorem 1.1 takes `ℓ = ⌊2n/3⌋` |
| `σ = (σ_label, σ_edge)` | `σ : WTInput n ℓ` | the randomness of the hard distribution; see [Theorem 1](#theorem-1-the-success-bound-wt26-theorem-11) |
| the event `S` | `IsSingleCycle σ.2` | the weld edges form a single cycle |
| `D_prod`, `D_sing = D_prod \| S` | `Dprod n ℓ`, `Dsing n ℓ` | the hard distributions: uniform `σ`, and uniform `σ` conditioned on `S` |
| the oracle `O^{(wt)}_σ`, (26) | `oracleInput σ = oracleOf (nbLabel σ)` | word queries to the graph of `σ` |

The basic types, [Basic.lean](../../QuantumQueryProblems/WeldedTrees/Basic.lean#L34):

```lean
abbrev Color : Type := Fin 3
```

```lean
abbrev Word (n : ℕ) : Type := Hot (Fin (2 * n + 1))
```

```lean
def labelMax (n : ℕ) : ℕ := 2 ^ (2 * n)
```

```lean
abbrev Label (n : ℕ) : Type := Fin (labelMax n + 1)
```

```lean
abbrev Query (n : ℕ) : Type := Word n × Color
```

`Hot κ` is the library's `κ → Bool`
([Quantum/OneHot.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/OneHot.lean#L56)),
so a word is a string of `2n + 1` bits. `Fin m` is the set `{0, …, m − 1}`, so `Label n` is
exactly the paper's `[0, M]`. Since `M = 2^{2n} < 2^{2n+1}`, every label is the value of exactly
one word.

**Welded trees graphs.** A graph is given by its neighbor function `F`, and an absent edge is a
fixed point: `F l α = l` says that `l` has no edge of color `α`. A labelled welded trees graph is
defined without reference to the random construction
([Distributions.lean](../../QuantumQueryProblems/WeldedTrees/Distributions.lean#L593)):

```lean
def upDeg (n c : ℕ) : ℕ := if c ≤ n then 2 else if c ≤ 2 * n then 1 else 0
```

```lean
def downDeg (n c : ℕ) : ℕ := if c = 0 then 0 else if c ≤ n then 1 else 2
```

```lean
def IsWeldedTrees (n : ℕ) (F : Label n → Color → Label n) (entr ext : Label n) : Prop :=
  (∀ l α, F (F l α) α = l) ∧
  ∃ col : Label n → Option ℕ,
    (∀ l, col l = some 0 ↔ l = entr) ∧
    (∀ l, col l = some (2 * n + 1) ↔ l = ext) ∧
    (∀ l c, col l = some c → c ≤ 2 * n + 1) ∧
    (∀ l α, col l = none → F l α = l) ∧
    (∀ l c α, col l = some c → F l α ≠ l →
      col (F l α) = some (c + 1) ∨ ∃ c', col (F l α) = some c' ∧ c' + 1 = c) ∧
    (∀ l c, col l = some c →
      (Finset.univ.filter fun α => F l α ≠ l ∧ col (F l α) = some (c + 1)).card = upDeg n c ∧
      (Finset.univ.filter fun α => F l α ≠ l ∧
        ∃ c', col (F l α) = some c' ∧ c' + 1 = c).card = downDeg n c) ∧
    (∀ l l', (col l = some n ∨ col l = some (n + 1)) → (col l' = some n ∨ col l' = some (n + 1)) →
      (SimpleGraph.fromRel fun a b =>
        col a = some n ∧ col b = some (n + 1) ∧ ∃ α, F a α = b).Reachable l l')
```

Read `IsWeldedTrees n F entr ext` clause by clause:

- `F (F l α) α = l`: following the edge of color `α` and coming back returns to `l`. So the edges
  are undirected, each color class is a matching, and the coloring is proper.
- `col` assigns each label a column `c ∈ [0, 2n + 1]`, or `none` for labels that are not
  vertices. The entrance is the only label in column `0`, the exit the only one in column
  `2n + 1`.
- A label with `col = none` has no edges, and every edge joins two adjacent columns.
- A vertex of column `c` has `upDeg n c` colors leading to column `c + 1` and `downDeg n c`
  leading to column `c − 1`. The entrance has two children. A vertex of columns `1, …, n` has one
  parent and two edges up: its two children, or, at the leaves in column `n`, two weld edges.
  The other tree, columns `n + 1, …, 2n + 1`, is the mirror image, with the exit as its root.
- The last clause: the weld edges, between columns `n` and `n + 1`, form a connected graph.
  `SimpleGraph.fromRel r` is the simple graph with an edge between `a ≠ b` whenever `r a b` or
  `r b a`, and `.Reachable l l'` says that a path joins `l` and `l'`
  ([Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Path.html)).

These conditions describe the paper's `G_n` (§3.1), with labels in `[0, M]`, entrance label `0`,
and any proper 3-edge-coloring. The degrees force the columns `0, …, n` to form a binary tree
rooted at the entrance: by the involution, two colors from a vertex to the same label would give
that label two parents. Likewise the columns `n + 1, …, 2n + 1` form a binary tree rooted at the
exit. Every leaf has two weld edges. Two weld edges between the same two leaves would form a
component of their own, which connectivity rules out once there are at least four leaves
(`n ≥ 1`), and a connected 2-regular graph is a single cycle. This reading is an argument, not a
Lean theorem. Lean proves the consequences that the upper bound uses, for example that column `c`
has `2^{min(c, 2n+1−c)}` labels (`Upper.card_column`) and that for `n ≥ 1` no two colors join the
same pair of labels (`Upper.eq_of_nbLabel_eq`). The definition can be met at every height `n ≥ 2`
(`exists_isWeldedTrees` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)).

**Walks.** An algorithm's output is a list of labels: the walk after the entrance. Success means
that the list is a walk in the hidden graph
([Paths.lean](../../QuantumQueryProblems/WeldedTrees/Paths.lean#L56)):

```lean
def IsWalk (F : Label n → Color → Label n) : Label n → List (Label n) → Label n → Prop
  | z, [], e => z = e
  | z, z' :: p, e => (∃ α, F z α = z') ∧ z' ≠ z ∧ IsWalk F z' p e
```

`IsWalk F z p e` holds when `p = [z₁, …, z_m]`, each `z_i` is joined to the one before (with
`z₀ = z`) by an edge of some color, no step stays in place, and `z_m = e`; for `p = []` it says
`z = e`. A walk may visit a label twice and may have any length. For example, in the graph of
height `0`, the entrance `0` and the exit `1` joined by edges of colors `0` and `1`:

```lean
/-- The height-0 graph: labels `0` and `1` joined by edges of colors `0` and `1`. -/
example : IsWalk (n := 0) (fun v α => if α = 2 then v else v + 1) 0 [1] 1 ∧
    IsWalk (n := 0) (fun v α => if α = 2 then v else v + 1) 0 [1, 0, 1] 1 ∧
    ¬ IsWalk (n := 0) (fun v α => if α = 2 then v else v + 1) 0 [0, 1] 1 := by
  decide
```

Here `v + 1` is addition in `Fin 2`, so `0 + 1 = 1` and `1 + 1 = 0`. `[1]` and `[1, 0, 1]` are
walks to the exit; `[0, 1]` is not, because its first step stays at `0`. `walk_unfold` restates
the definition, and Lean decides it with the instance `decIsWalk`, which follows the definition
clause by clause.

### Algorithms and queries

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
register (`none` means blank), and a workspace `W`, which may be any finite type. An algorithm
fixes a unit initial vector `init`, unitaries `step t` (`step 0` before the first query, `step t`
after the `t`-th), and a `readout` that turns the measured basis state into an output of type `O`.
Nothing in a `QAlg` depends on the input; the input enters only through the queries. Only queries
are counted; the unitaries between them are free. (Here `σ` is the answer alphabet. Elsewhere on
this page, as in the paper, `σ` is the random input of the hard distribution.) `IsQState ψ` says
that `ψ` is a unit vector, and `qPerm e` is the permutation matrix that sends `|b⟩` to `|e b⟩`
([Quantum/FiniteHilbert.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/FiniteHilbert.lean#L74)):

```text
def IsQState (ψ : H → ℂ) : Prop := qNormSq ψ = 1

def qPerm (e : Equiv.Perm H) : Matrix H H ℂ := (e⁻¹).permMatrix ℂ
```

**Word queries.** The oracle of [WT26]'s theorems, its (26), XORs a `(2n + 1)`-bit answer word
into the answer register
([WordOracle.lean](../../QuantumQueryProblems/WeldedTrees/WordOracle.lean#L47)):

```lean
def wordOracleMap (x : ι → Hot κ) : QBasis ι (Hot κ) W → QBasis ι (Hot κ) W
  | (none, t, w) => (none, t, w)
  | (some i, t, w) => (some i, optHotXor t (x i), w)
```

```lean
def wordOraclePerm (x : ι → Hot κ) : Equiv.Perm (QBasis ι (Hot κ) W) :=
  Function.Involutive.toPerm _ (wordOracleMap_involutive x)
```

```lean
noncomputable def wordOracleMat (x : ι → Hot κ) :
    Matrix (QBasis ι (Hot κ) W) (QBasis ι (Hot κ) W) ℂ :=
  qPerm (wordOraclePerm x)
```

```lean
noncomputable def wordState (A : QAlg ι (Hot κ) O W) (x : ι → Hot κ) :
    ℕ → (QBasis ι (Hot κ) W → ℂ)
  | 0 => A.step 0 *ᵥ A.init
  | t + 1 => A.step (t + 1) *ᵥ (wordOracleMat x *ᵥ wordState A x t)
```

```text
abbrev Hot (σ : Type) : Type := σ → Bool

def hotZero : Hot σ := fun _ => false

def hotXor (h g : Hot σ) : Hot σ := fun b => xor (h b) (g b)

def optHotXor (t : Option (Hot σ)) (s : Hot σ) : Option (Hot σ) :=
  t.map fun h => hotXor h s
```

(library,
[Quantum/OneHot.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/OneHot.lean#L56)).
On a query index `i` with answer word `a`, one query replaces `a` by `a ⊕ x i`; it fixes a blank
answer and does nothing when no query is made (`wordOracleMap_unfold`). The map is an involution
(`wordOracleMap_involutive`), so `Function.Involutive.toPerm` makes it a permutation of the basis,
and `wordOracleMat x` is its permutation matrix (`wordOracleMat_unfold`). `wordState A x t` is the
state `U_t O_x ⋯ O_x U_0 |init⟩` after `t` queries (`wordState_unfold`).

**Success.** Outputs are judged by a relation, and success is the probability of a good output
([WordOracle.lean](../../QuantumQueryProblems/WeldedTrees/WordOracle.lean#L80)):

```lean
noncomputable def wordSuccessProb (A : QAlg ι (Hot κ) O W) (q : ℕ) (x : ι → Hot κ)
    (Good : O → Prop) [DecidablePred Good] : ℝ :=
  goodProb A.readout Good (wordState A x q)
```

```lean
noncomputable def avgWordSuccessProb (ρ : FinDist Ω) (A : QAlg ι (Hot κ) O W) (q : ℕ)
    (read : Ω → ι → Hot κ) (Good : Ω → O → Prop) [∀ ω, DecidablePred (Good ω)] : ℝ :=
  ∑ ω, ρ.mass ω * wordSuccessProb A q (read ω) (Good ω)
```

```text
def goodProb (rd : H → O) (G : O → Prop) [DecidablePred G] (ψ : H → ℂ) : ℝ :=
  qProb (fun h => decide (G (rd h))) ψ true

def qProb (p : H → O) (ψ : H → ℂ) (o : O) : ℝ :=
  ∑ h, if p h = o then Complex.normSq (ψ h) else 0

structure FinDist (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  mass_nonneg : ∀ ω, 0 ≤ mass ω
  sum_mass : ∑ ω, mass ω = 1
```

(library,
[Quantum/Relation.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Relation.lean#L27),
[Quantum/Measurement.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Measurement.lean#L40),
[Quantum/JointState/Basic.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/JointState/Basic.lean#L59)).
`wordSuccessProb A q x Good` is the total squared amplitude, after `q` queries, on basis states
whose readout satisfies `Good` (`wordSuccessProb_unfold`). A `FinDist Ω` is a probability
distribution on a finite set, and `avgWordSuccessProb ρ A q read Good` is
`∑_ω ρ(ω) · wordSuccessProb A q (read ω) (Good ω)` (`avgWordSuccessProb_unfold`): the
probability over the input and the measurement that the output is good for the input. This is
[WT26]'s "probability over `σ` and the measurement outcomes of `A`" (Theorem 4.1).

**The input.** The graph `F` becomes a word input as follows
([Oracle.lean](../../QuantumQueryProblems/WeldedTrees/Oracle.lean#L153),
[Basic.lean](../../QuantumQueryProblems/WeldedTrees/Basic.lean#L50)):

```lean
def oracleOf (F : Label n → Color → Label n) : Query n → Word n
  | (w, α) =>
    match wordLabel? w with
    | some l => labelWord (F l α)
    | none => hotZero
```

```lean
def wordVal {n : ℕ} (w : Word n) : ℕ := ∑ i, if w i then 2 ^ (i : ℕ) else 0
```

```lean
def labelWord {n : ℕ} (l : Label n) : Word n := fun i => (l : ℕ).testBit i
```

```lean
def wordLabel? {n : ℕ} (w : Word n) : Option (Label n) :=
  if h : wordVal w < labelMax n + 1 then some ⟨wordVal w, h⟩ else none
```

At an address word that encodes a label `l ≤ M`, the answer is the word of `F l α`. At an
address whose value exceeds `M`, the answer is the zero word, so the query does nothing
(`oracleOf_unfold`). This is (26): `|l, α, l′⟩ ↦ |l, α, l′ ⊕ F(l, α)⟩`, "for `l > M` … the
identity". In a welded trees graph, a label that is not a vertex, or a color missing at a
vertex, is a fixed point of `F` (an absent edge), so it is answered with the queried label itself,
as in the paper's (25).

**The swap oracle.** The adjacency-list results (Theorems 3 and 4) use the library's standard
query, which is not an XOR: it swaps a blank answer with the value of the input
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

`A.state a t` is the state after `t` queries to `a`; each query applies `oracleMat a`, the
permutation matrix of `oracleMap a` (`state_succ_unfold`, `oracleMap_unfold`;
[Quantum/Oracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Oracle.lean#L108)). Success is `goodProb A.readout G (A.state a q)`.
A swap query and an XOR query are not the same operation: the library simulates one swap query
with two XOR queries, which is where the factors `2` and `6` in the simulations below come from.

**The paper's model.** [WT26]'s algorithm (its §2) is a sequence of unitaries on its workspace,
started in `|0⟩`, with queries in between and a final measurement. A `QAlg` may start in any unit
vector, may use the idle index and the blank answer, on which the oracle acts as the identity,
and measures in the basis of `QBasis` before its readout. An algorithm of [WT26]'s form is
therefore a `QAlg` that starts in `|0⟩`, never uses the extra basis states, and puts the basis
change of its measurement into its last unitary. So a lower bound for every `QAlg` covers
[WT26]'s algorithms. (This embedding is an observation about the two models, not a Lean
theorem.)

### The shape of the theorems

A bound on the **average success** has this form:

```text
∃ C > 0, ∀ n [height conditions], ∀ (W : Type) [finite W] (A : QAlg (Query n) (Word n) Out W) (q : ℕ),
  1 ≤ q → [average over σ ∼ D_sing of Pr[A's output after q word queries to the graph of σ
           is a walk from 0 to its exit]] ≤ C · [function of n and q]
```

A **query lower bound** in the worst case:

```text
∀ … (A : QAlg …) (q : ℕ), 1 ≤ q →
  (∀ F e, IsWeldedTrees n F 0 e → 2/3 ≤ [Pr[A's output after q queries to F is a walk 0 → e]]) →
  [function of n] ≤ q
```

An **upper bound**:

```text
∃ (W : Type) [finite W] (A : QAlg …),
  ∀ F e, IsWeldedTrees n F 0 e → 2/3 ≤ [Pr[A's output after B queries to F is a shortest walk 0 → e]]
```

Check these points when reading one:

1. **Quantifier order.** In a lower bound the algorithm is arbitrary: every finite workspace and
   every `A`. The constant `C` comes before `n`, so one constant serves every height, which is
   what the paper's `O(·)` means. The distribution `Dsing n ℓ` depends only on `n` and `ℓ`, so
   it is fixed before the algorithm. In an upper bound, `W` and `A` come before the instance, so
   one algorithm works on every instance.
2. **The algorithm sees the input only through queries.** This is built into `QAlg`. It knows `n`
   and the entrance label `0`, as in the paper.
3. **Average or worst case.** Theorem 1 averages over `D_sing`; Theorems 2 to 4 require success on
   every valid instance.
4. **The oracle.** Word queries to `oracleOf F` are the paper's (26), which reveals colors. The
   adjacency list `adjOf F` of Theorems 3 and 4 does not.
5. **Numbers.** `q` and the budgets are natural numbers, and the bounds are real inequalities with
   explicit casts such as `(q : ℝ)`. Every division in a bound is division of real numbers,
   except `2 * n / 3`, which is division of natural numbers, so it is `⌊2n/3⌋`. The subtraction
   `n - ℓ` and `n - 4` are natural subtractions, which stop at `0`; they are exact because
   `ℓ ≤ n - 4` and `n ≥ 16`.
   `(2 : ℝ) ^ ((n : ℝ) / 3)` is a real power, and `⌊x⌋₊` is the natural-number floor.

## Theorem 1: the success bound ([WT26], Theorem 1.1)

**Paper.** *Theorem 1.1 (Informal version of Theorem 4.1).* For any quantum algorithm `A` making
`q ≥ 1` queries to a welded trees graph oracle,
`Pr[A outputs an entrance-exit path] = O(q/2^{n/3} + n · q³/2^n)`, with the oracle sampled from a
distribution over welded trees graphs with a single cycle.

**The hard distribution.** [WT26] fixes one welded trees graph with a proper coloring and draws
two independent random permutations: `σ_label` relabels the vertices by a permutation of
`[0, M]` that fixes the entrance label `0`, and `σ_edge` permutes the tree edges whose child lies
in one of the middle columns `[n − ℓ, n + ℓ]`, separately for each column and color, and the weld
edges, separately for each color.
In Lean ([Oracle.lean](../../QuantumQueryProblems/WeldedTrees/Oracle.lean#L82)):

```lean
abbrev EdgePerm (n ℓ : ℕ) : Type := (b : EdgeClass ℓ) → Equiv.Perm (Edges n ℓ b)
```

```lean
abbrev LabelPerm (n : ℕ) : Type := {π : Equiv.Perm (Label n) // π 0 = 0}
```

```lean
abbrev WTInput (n ℓ : ℕ) : Type := LabelPerm n × EdgePerm n ℓ
```

`Edges n ℓ b` is the set of edges of the class `b` (a column and a color, or a weld color); the
appendix shows it. The graph of `σ` and its exit
([Oracle.lean](../../QuantumQueryProblems/WeldedTrees/Oracle.lean#L148)):

```lean
def nbLabel (σ : WTInput n ℓ) (l : Label n) (α : Color) : Label n :=
  σ.1.1 (nbIdx σ.2 (σ.1.1.symm l) α)
```

```lean
def oracleInput (σ : WTInput n ℓ) : Query n → Word n := oracleOf (nbLabel σ)
```

```lean
def exitLabel (σ : WTInput n ℓ) : Label n := σ.1.1 (svLabel SVert.exit)
```

`σ.1.1` is the label permutation `σ_label`, and `nbIdx σ.2 v α` is the neighbor of the vertex
`v` along color `α` after the edge permutation `σ.2` (the paper's `Nb_σ`, (25); see the
[appendix](#appendix-the-construction-of-the-hard-distribution)). So `nbLabel σ` is the paper's
`F_σ(l, α) = σ_label(Nb_σ(σ_label⁻¹(l), α))`, `oracleInput σ` is the oracle `O^{(wt)}_σ`, and
`exitLabel σ` is the label of the root of the second tree. The entrance has label `σ_label(0) = 0`.

The distributions ([Distributions.lean](../../QuantumQueryProblems/WeldedTrees/Distributions.lean#L71)):

```lean
def IsSingleCycle (σe : EdgePerm n ℓ) : Prop :=
  ∀ u v : SVert n, u.IsLeaf → v.IsLeaf → (weldGraph σe).Reachable u v
```

```lean
noncomputable def Dprod (n ℓ : ℕ) : FinDist (WTInput n ℓ) := FinDist.uniform (WTInput n ℓ)
```

```lean
noncomputable def Dsing (n ℓ : ℕ) : FinDist (WTInput n ℓ) :=
  if h : 0 < (Dprod n ℓ).probOf (fun σ : WTInput n ℓ => IsSingleCycle σ.2) then
    (Dprod n ℓ).condOn _ h
  else Dprod n ℓ
```

```text
noncomputable def probOf (ρ : FinDist Ω) (s : Ω → Prop) [DecidablePred s] : ℝ :=
  ∑ ω, if s ω then ρ.mass ω else 0

noncomputable def condOn (ρ : FinDist Ω) (s : Ω → Prop) [DecidablePred s]
    (hs : 0 < ρ.probOf s) : FinDist Ω :=
  ⟨ρ.condMass s, ρ.condMass_nonneg s, ρ.sum_condMass s hs⟩

noncomputable def uniform (L : Type) [Fintype L] [Nonempty L] : FinDist L :=
  ⟨fun _ => 1 / (Fintype.card L : ℝ), fun _ => by positivity, sum_uniformMass L⟩
```

(library,
[Quantum/JointState/Conditioning.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/JointState/Conditioning.lean#L35);
`condMass s ω` is `ρ.mass ω / ρ.probOf s` on `s` and `0` off it). `Dprod n ℓ` is uniform on the
inputs `σ`. `IsSingleCycle σe` says that the weld graph of `σe` is connected on the leaves, which
for a 2-regular weld means a single cycle (the paper's event `S`). `Dsing n ℓ` is `D_prod`
conditioned on `S`. The `if` is there only so that the definition does not need a proof: the event
has positive probability for `n ≥ 2` (`check_probOf_isSingleCycle_pos`), so `Dsing n ℓ` is the
conditional distribution, uniform on the single-cycle inputs (`check_Dsing_mass`). For `n ≥ 2`,
every input it gives positive mass is a valid instance, `IsWeldedTrees n (nbLabel σ) 0 (exitLabel σ)`
(`check_isWeldedTrees_of_mass_pos`).

The theorem, [Lower/Main.lean](../../QuantumQueryProblems/WeldedTrees/Lower/Main.lean#L212):

```lean
theorem theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n)
```

**Reading it.**
- `∃ C : ℝ, 0 < C ∧ ∀ n`: one positive constant for every height, algorithm and `q`, which is
  the paper's `O(·)`.
- `Even n → 16 ≤ n`: the standing assumptions of [WT26]'s Theorem 4.1.
- `A` is any algorithm, on any finite workspace `W`, that makes word queries and outputs a list
  of labels. `q ≥ 1` is its number of queries; [WT26] also assumes at least one query.
- The left side is the probability, over `σ ∼ D_sing` with `ℓ = ⌊2n/3⌋` and over the
  measurement, that the output is a walk from the entrance `0` to the exit `exitLabel σ` in the
  graph of `σ`.
- The right side is `C (q/2^{n/3} + n q³/2^n)`.

**Differences from the paper.**
- *Walks, not paths.* [WT26]'s candidate path (§3.3) has pairwise distinct labels; it notes that
  loops "may be removed without making any queries". Lean counts every walk from the entrance to
  the exit as a success, so its success event is larger and its bound is stronger.
- *Labels only.* [WT26]'s path lists the colors of its edges. Here the output lists only labels,
  and success requires each step to follow an edge of some color. Forgetting the colors of a
  color-annotated walk gives a walk (`isWalk_of_isColoredWalk`), so this form is the stronger one:
  for every algorithm that outputs color-annotated walks, its success is at most that of the same
  algorithm with the colors dropped (`colored_le_labels` on each instance, `avg_colored_le_labels`
  on average), and the bound holds for it with the same constant
  (`theorem_1_1_colored_explicit`). Here `A.postcomp f` is `A` with its readout followed by `f`
  ([Quantum/Postcomp.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Postcomp.lean#L43)).
- *One distribution.* The informal theorem asks for "a distribution over welded trees graphs with a
  single cycle"; Lean gives one, `D_sing` at `ℓ = ⌊2n/3⌋`, the paper's "suitable choice of `l`".
  The paper builds `D_sing` from "some edge coloring", fixed by Kőnig's theorem. Lean defines one
  coloring, `locColor` (see the [appendix](#appendix-the-construction-of-the-hard-distribution)),
  and the theorem is about the distribution built from it. [WT26] notes that this distribution is
  not the original one of Childs et al.; Theorem 1.1 does not claim the bound for that one (the
  paper sketches how to obtain it and omits the details).
- *Constants.* The existential form keeps the paper's `Even n`. Its proof instantiates the explicit
  form below with `C = 6 · 10¹⁵`, which holds for every `n ≥ 16`. The constant is large: the
  explicit bound is at least `1` for every `q ≥ 1` when `n ≤ 157`
  (`success_bound_explicit_ge_one`), so there the explicit statement says nothing.
- *The model.* The class of algorithms contains [WT26]'s (see [the paper's model](#algorithms-and-queries)).

**Companion statements.** The explicit form,
[Lower/Main.lean](../../QuantumQueryProblems/WeldedTrees/Lower/Main.lean#L149):

```lean
theorem theorem_1_1_explicit (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
        (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      6 * 10 ^ 15 * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n)
```

The file declares `variable {n ℓ : ℕ}`, so `n` is an implicit argument here. Lean proves it from
Theorem 4.1 for label-only outputs at `ℓ = ⌊2n/3⌋`. Theorem 4.1 itself, with color-annotated
outputs as in the paper,
[Lower/Main.lean](../../QuantumQueryProblems/WeldedTrees/Lower/Main.lean#L188):

```lean
theorem theorem_4_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ n ℓ : ℕ, Even n → 16 ≤ n → 2 ≤ ℓ → ℓ ≤ n - 4 →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n ℓ) A q oracleInput
            (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n)
```

where ([Paths.lean](../../QuantumQueryProblems/WeldedTrees/Paths.lean#L42)):

```lean
def IsColoredWalk (F : Label n → Color → Label n) : Label n → List (Color × Label n) → Label n →
    Prop
  | z, [], e => z = e
  | z, s :: p, e => F z s.1 = s.2 ∧ s.2 ≠ z ∧ IsColoredWalk F s.2 p e
```

An output `[(α₁, z₁), …, (α_m, z_m)]` is a color-annotated walk when `F z_{i−1} α_i = z_i ≠ z_{i−1}`
for each `i` (with `z₀ = 0`) and `z_m` is the exit. The bound is
`C (q/N_ℓ + q² ε_ℓ + n q³/N)` with `N_ℓ = 2^{n−ℓ}`, `ε_ℓ = 2^{−ℓ}` and `N = 2^n`, for every even
`n ≥ 16` and every `ℓ ∈ [2, n − 4]`, as in the paper's (48). The same holds for label-only outputs
(`theorem_4_1_labels`), and the explicit forms `theorem_4_1_explicit` (`C = 10¹²`) and
`theorem_4_1_labels_explicit` (`C = 2 · 10¹⁵`) hold for every `n ≥ 16`.

## Theorem 2: the query lower bound ([WT26], Theorem 4.1)

**Paper.** Theorem 4.1 ends: "For a suitable choice of `l`, constant success probability requires
`Ω((N/(n + 1))^{1/3})` queries. In particular, the lower bound for `σ ∼ D_sing` implies a lower
bound in the worst case." §1 concludes that "an algorithm must make `Ω̃(2^{n/3})` queries".

The theorem, in the worst case,
[Lower/Main.lean](../../QuantumQueryProblems/WeldedTrees/Lower/Main.lean#L236):

```lean
theorem query_lower_bound_worstCase :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        (∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
          2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)) →
        c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q
```

**Reading it.**
- One constant `c > 0` for every even height `n ≥ 16`, every finite workspace, every algorithm
  making word queries, and every `q ≥ 1`.
- The hypothesis: on every labelled welded trees graph `F` of height `n` with entrance `0` and
  exit `e`, the algorithm outputs a walk from `0` to `e` with probability at least `2/3` after `q`
  queries to `oracleOf F`. The graphs range over all of `IsWeldedTrees`, with any labels and any
  proper coloring, not only the support of `D_sing`.
- The conclusion: `q ≥ c (2^n/(n + 1))^{1/3}`, which is `Ω((N/(n + 1))^{1/3})` with `N = 2^n`.
- The hypothesis can be met: some algorithm succeeds on every valid instance with `q ≥ 1` word
  queries (`worstCase_hypothesis_met`, from Theorem 3).

The library proves it as the paper suggests: an algorithm that succeeds with probability at least
`2/3` on every valid instance does so on average under `D_sing`, whose support consists of valid
instances (`check_twoThirds_le_avg_of_worstCase`), and Theorem 1 then bounds `q`.

**Differences from the paper.**
- *The worst case is the weaker form.* Requiring success on every valid instance is a stronger
  hypothesis than requiring it on average under `D_sing`. So `query_lower_bound` below, which
  assumes only average success, is the stronger theorem, and the worst-case form follows from it.
  Quantifying over all of `IsWeldedTrees` is the usual meaning of "worst case".
- *The success probability is `2/3`.* The paper allows any constant. Lean fixes `2/3`; the theorem
  says nothing about an algorithm that succeeds with a smaller constant probability.
- *Walks and labels.* As in Theorem 1, success is any walk, without colors. An algorithm that
  outputs color-annotated paths gives, after dropping the colors, an algorithm with the same number
  of queries that meets the hypothesis whenever the original succeeds with probability `2/3` on
  every instance (`colored_le_labels`).
- *Explicit constant.* The explicit form below has `c = 1/(18 · 10¹⁵)` and holds for every
  `n ≥ 16`. Its bound is at most `1` for every `n ≤ 169` (`query_bound_explicit_range`), so there
  it says no more than `q ≥ 1`. It first exceeds `1` at `n = 170`.
- *No query complexity.* The theorem is about each algorithm; Lean defines no minimum number of
  queries. See [what is not formalized](#what-is-not-formalized).

**Companion statements.** The same on average under `D_sing`,
[Lower/Main.lean](../../QuantumQueryProblems/WeldedTrees/Lower/Main.lean#L223):

```lean
theorem query_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        2 / 3 ≤ avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) →
        c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q
```

Its hypothesis can also be met (`average_hypothesis_met`). The explicit worst case,
[Lower/Main.lean](../../QuantumQueryProblems/WeldedTrees/Lower/Main.lean#L175):

```lean
theorem query_lower_bound_worstCase_explicit (hn : 16 ≤ n) (W : Type) [Fintype W]
    [DecidableEq W] (A : QAlg (Query n) (Word n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
      2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)) :
    1 / (18 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q
```

The explicit average form is `query_lower_bound_explicit`, with the same constant.

## Theorem 3: the upper bound ([WT26], §1)

**Paper.** [WT26], §1: "an algorithm can find a path in `O(n · 2^{n/3})` queries, as follows.
First, run the quantum walk algorithm to find the exit. Then observe that a nonbacktracking walk of
length `n` from the entrance finds a leaf on the left side of the weld, and a nonbacktracking walk
of length `n` from the exit finds a leaf on the right side of the weld. Furthermore, we can
determine with two queries whether a given left leaf is connected to a given right leaf. Using the
collision algorithm of [BHT98] … we can then find a pair of connected leaves in `O(n · 2^{n/3})`
queries. … Furthermore, the pathfinding algorithm produces a shortest entrance-exit path by joining
two root-to-leaf paths across a single weld edge."

The first step is [Bel24]'s *Theorem 1 (Informal)*: "`O(n)` iterations of a standard discrete-time
quantum walk on a welded tree graph of depth `n` are sufficient to find the vertex of the opposite
tree." Its proof is Theorem 8 (for welded trees, Theorem 6): `−U` *transduces* `|s⟩` into
`(−1)^{(n+1)/2}|t⟩` with transduction complexity at most `½ ∑_k (C_k + 1/C_k)`, where the `C_k`
are computed from the sizes of the layers of the graph. A unitary `S` on `H ⊕ L` transduces
`ξ ∈ H` into `τ ∈ H` when `S(ξ ⊕ v) = τ ⊕ v` for some *catalyst* `v ∈ L`, and the transduction
complexity `W(S, ξ)` is `‖v‖²` for the smallest catalyst. [BJY23]'s Theorem 5.5 turns a transducer
into an algorithm: with `K` controlled applications of `S`, it maps `ξ` to within
`2√(W(S, ξ)/K)` of `τ`.

**The adjacency list.** The algorithm queries the neighbors of a label without their colors
([Lower/OracleModels.lean](../../QuantumQueryProblems/WeldedTrees/Lower/OracleModels.lean#L65)):

```lean
def nbrSet (F : Label n → Color → Label n) (v : Label n) : Finset (Label n) :=
  (Finset.univ.image (F v)).erase v
```

```lean
def adjOf (F : Label n → Color → Label n) : Label n × Fin 3 → Option (Label n)
  | (v, j) => ((nbrSet F v).sort (· ≤ ·))[(j : ℕ)]?
```

`nbrSet F v` is the set of labels `F v α ≠ v`, the neighbors of `v`. Port `j` of `v`,
`adjOf F (v, j)`, is the `j`-th neighbor in increasing order of labels, and `none` if `v` has at
most `j` neighbors (`adjOf_unfold`). `s.sort (· ≤ ·)` lists a finite set in increasing order, and
`l[j]?` is the `j`-th entry of a list, or `none`. For example:

```lean
/-- A label `0` whose edges of colors `0` and `1` lead to `3` and `1`, and which has no edge of
color `2`: its adjacency list is `1`, `3`, then nothing. The colors are not reported. -/
example : adjOf (n := 1) (fun v α => if v = 0 then ![3, 1, 0] α else v) (0, 0) = some 1 ∧
    adjOf (n := 1) (fun v α => if v = 0 then ![3, 1, 0] α else v) (0, 1) = some 3 ∧
    adjOf (n := 1) (fun v α => if v = 0 then ![3, 1, 0] α else v) (0, 2) = none := by
  have h : nbrSet (n := 1) (fun v α => if v = 0 then ![3, 1, 0] α else v) 0 =
      ({1, 3} : Finset (Label 1)) := by
    decide
  have hs : ({1, 3} : Finset (Label 1)).sort (· ≤ ·) = [1, 3] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by decide) (by decide), Finset.sort_singleton]
  simp only [adjOf, h, hs]
  decide
```

(`![3, 1, 0] α` is the entry of index `α`; this `F` only illustrates the ports and is not a
graph.) An algorithm with this oracle is a `QAlg (Label n × Fin 3) (Option (Label n)) O W` with
the swap query `A.state (adjOf F) q`. Its answer register holds an `Option (Option (Label n))`:
the outer `none` is the blank register, and `some none` is the answer "no such port". Success is a
shortest walk
([Upper/Basic.lean](../../QuantumQueryProblems/WeldedTrees/Upper/Basic.lean#L25)):

```lean
def IsShortestWalk (F : Label n → Color → Label n) (z : Label n) (p : List (Label n))
    (e : Label n) : Prop :=
  IsWalk F z p e ∧ ∀ p' : List (Label n), IsWalk F z p' e → p.length ≤ p'.length
```

A shortest walk visits no label twice, its start included (`check_IsShortestWalk_nodup`), and
every walk from the entrance to the exit has at least `2n + 1` steps
(`check_two_mul_add_one_le_length`). So a shortest walk is a path in the paper's sense.

The theorem, [Upper/Main.lean](../../QuantumQueryProblems/WeldedTrees/Upper/Main.lean#L103), in
the namespace `QuantumQueryProblems.WeldedTrees.Upper`:

```lean
theorem path_finding (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (adjOf F) ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊)
```

The file puts `open scoped Classical in` before it. `IsShortestWalk` quantifies over all lists, so
Lean has no algorithm deciding it, and `goodProb` takes the classical decidability instance. This
does not change the value: `goodProb` sums the squared amplitudes of the basis states whose output
satisfies the predicate, and every decidability instance gives the same truth values.

**Reading it.**
- For every height `n`, with no hypothesis, there are a finite workspace `W` and an algorithm `A`
  making adjacency-list queries and outputting a list of labels. They come before the instance, so
  one algorithm serves every instance of height `n`. (At height `1` there is no instance: six
  vertices do not fit in five labels, `not_isWeldedTrees_one`. The statement is empty there.)
- On every valid instance `F` with exit `e`, after `⌊10⁴ (n + 1) 2^{n/3}⌋` queries, the output is
  a shortest walk from the entrance to the exit with probability at least `2/3`.
- The hypothesis `IsWeldedTrees n F 0 e` can be met for `n ≥ 2` (`exists_isWeldedTrees`), so the
  theorem is not vacuous.

**Differences from the paper.**
- *A different oracle.* The adjacency list reports no colors, so it gives less information than
  the paper's oracle (26). But its queries are swap queries, not XOR queries (see
  [the swap oracle](#algorithms-and-queries)), so the model is not simply weaker than an XOR
  adjacency list: the two agree up to a constant factor (one direction is the library's simulation
  of a swap query by two XOR queries; the other is a standard remark, not stated in Lean). The
  ports are in increasing order of labels, a function of the graph; [WT26] does not fix an order,
  and an adversarial order is not covered (an algorithm could sort the three answers itself, at
  three queries per label; this is a remark, not a Lean theorem). Of the upper bounds, only
  `Upper.path_finding_word` below is in the paper's model: it uses six word queries per
  adjacency-list query, two for each of the three colors (`adjacency_simulation`).
- *Small heights.* For `n ≤ 9` the budget is at least `3 (M + 1)`, the number of ports
  (`ports_le_pathBudget`), so an algorithm may read the whole adjacency list and compute a shortest
  path classically; the theorem says something beyond that only for larger `n`. Likewise exit
  finding for `n ≤ 7` (`ports_le_exitBudget`). (That reading every port suffices is a remark, not a
  Lean theorem.)
- *Explicit constant, every instance, every height.* The paper's `O(n · 2^{n/3})` becomes
  `⌊10⁴ (n + 1) 2^{n/3}⌋`, with success `2/3` on every valid instance.
- *The proof is not the sketch, step by step.* The exit is found with Belovs's discrete-time walk
  ([Bel24], Theorem 8 for welded trees, with the bound `5 (n + 1)` on the catalyst rather than
  Theorem 6's `3 (n + 1)`), run by [BJY23]'s Theorem 5.5; the paper's §1 cites the walk of Childs
  et al. The exit carries no mark: the algorithm recognizes it by its ports
  (`Upper.exitTest_iff`). The collision step uses amplitude amplification over pairs of
  nonbacktracking walks, with a counting argument (Hall's condition on the weld,
  `Upper.card_le_card_weldNbrs`), rather than [BHT98] as a black box. These change the proof, not
  the statement.
- *Queries only.* Time and memory are not counted (the paper's §1.2 discusses the memory of the
  collision algorithm).

**Companion statements.** Exit finding with `10⁴ (n + 1)` queries,
[Upper/Main.lean](../../QuantumQueryProblems/WeldedTrees/Upper/Main.lean#L75):

```lean
theorem exit_finding (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (Label n) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun l => l = e) (A.state (adjOf F) (10 ^ 4 * (n + 1)))
```

(preceded by `set_option synthInstance.maxSize 4096 in`, which only lets instance search handle
the large workspace type). Pathfinding with the paper's word queries,
[Upper/Main.lean](../../QuantumQueryProblems/WeldedTrees/Upper/Main.lean#L137) (also under
`open scoped Classical in`):

```lean
theorem path_finding_word (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Query n) (Word n) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ wordSuccessProb A (6 * ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊)
          (oracleOf F) (fun p => IsShortestWalk F 0 p e)
```

## Theorem 4: the bounds match

**Paper.** The abstract: "the quantum query complexity of finding a path between the roots with
constant probability is `Θ̃(2^{n/3})`". §1: "This lower bound is nearly tight", and "finding any
entrance-exit path is just as difficult as finding a shortest one up to factors polynomial in
`n`". §1.2: "`Ω((2^n/n)^{1/3})` queries are required for constant success probability, while the
straightforward collision-finding algorithm described above uses `O(n 2^{n/3})` queries."

The theorem pairs both bounds for the adjacency list,
[Upper/Main.lean](../../QuantumQueryProblems/WeldedTrees/Upper/Main.lean#L218) (under
`open scoped Classical in`):

```lean
theorem pathfinding_tight_adjacency (hn : 16 ≤ n) :
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (adjOf F) ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊)) ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W]
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W) (q : ℕ), 1 ≤ q →
      (∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsWalk F 0 p e) (A.state (adjOf F) q)) →
      1 / (108 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q
```

**Reading it.**
- For every height `n ≥ 16`.
- The first part is Theorem 3: some algorithm finds a shortest walk on every valid instance with
  probability at least `2/3` after `B = ⌊10⁴ (n + 1) 2^{n/3}⌋` adjacency-list queries.
- The second part is the worst-case lower bound for the same oracle: every algorithm that finds
  any walk on every valid instance with probability at least `2/3` after `q ≥ 1` queries has
  `q ≥ L = (2^n/(n + 1))^{1/3}/(108 · 10¹⁵)`.
- A shortest walk is a walk, so the algorithm of the first part meets the hypothesis of the second
  (`adjacency_hypothesis_met`), and `L ≤ B`. In the other direction,
  `B ≤ 1.08 · 10²¹ · (n + 1)^{4/3} · L` (`budget_le_gap_mul_lower`). So the two bounds differ by a
  factor polynomial in `n`, which is `Θ̃(2^{n/3})`; and finding any walk costs, up to that factor,
  as much as finding a shortest one.

**Differences from the paper.**
- *Two statements.* Lean pairs an algorithm with a lower bound; it defines no query complexity, and
  the gap inequality is proved in this folder's verification file, not in the library.
- *The oracle.* Both bounds are for the adjacency list. The lower bound comes from Theorem 2 by
  simulating one adjacency-list query with six word queries (`adjacency_simulation`), hence
  `108 = 6 · 18`. Its bound is at most `1` for `n ≤ 177`, and first exceeds `1` at `n = 178`
  (`query_bound_adjacency_range`).
- *Success `2/3`*, as in Theorem 2.

The same pairing holds for the value oracle `Function.uncurry F` (`Upper.pathfinding_tight_value`,
`36 · 10¹⁵`) and for word queries (`Upper.pathfinding_tight_word`, `18 · 10¹⁵`, with the budget
`6B`).

## Other results

The library proves more of the papers than this page shows:

- **Other oracles for the lower bound.** One value query (`F l α` for a label `l` and a color `α`)
  is simulated by two word queries (`value_simulation`), and one adjacency-list query by six
  (`adjacency_simulation`). This gives Theorem 1.1 and the query bounds for the value oracle
  (`theorem_1_1_value`, `48 · 10¹⁵`; `query_lower_bound_value`, `query_lower_bound_worstCase_value`,
  `c = 1/(36 · 10¹⁵)`) and for the adjacency list (`theorem_1_1_adjacency`, `1296 · 10¹⁵`;
  `query_lower_bound_adjacency`, `query_lower_bound_worstCase_adjacency`, `c = 1/(108 · 10¹⁵)`).
- **Other oracles for the upper bound.** `Upper.exit_finding_word`, `Upper.exit_finding_value`,
  `Upper.path_finding_value`, with `Upper.adjacency_value_simulation`.
- **Intermediate results of [WT26].** Among them, Lemma 3.8 (`Compressed.lemma_3_8`), Lemma 3.11
  (`PermOracle.lemma_3_11`), Theorem 3.12 (`Compressed.theorem_3_12`), Theorem 4.9
  (`Good.theorem_4_9`), Proposition 4.12 (`Good.proposition_4_12`) and Lemma 4.13
  (`lemma_4_13`, the transfer from `D_prod` to `D_sing`).
- **[Bel24] and [BJY23].** Theorem 8 for welded trees of every height `n ≥ 1`, as an exact
  identity `−U(|s⟩ + v) = ±|t⟩ + v` (`Upper.neg_walkU_mulVec_srcVec_add_catalyst`) with
  `‖v‖² ≤ 5 (n + 1)` (`Upper.qNormSq_catalyst_le`); [BJY23]'s Theorem 5.5 is the library's
  `QuantumQueryComplexity.Transducer.circuit_close`.

The repository's correspondences map the intermediate results to Lean:
[the lower bound](../../docs/welded-trees/PAPER_CORRESPONDENCE.md) and
[the upper bound](../../docs/welded-trees/UPPER_BOUND_CORRESPONDENCE.md).

## What is not formalized

- **Other constant success probabilities.** The query bounds and the upper bound fix `2/3`.
- **A query complexity.** There is no definition of the least number of queries; the bounds are
  statements about algorithms, and Theorem 4 is a pair of them.
- **Theorem 4.1 for other colorings.** The average-case statements are for the distribution built
  from the coloring `locColor`. The worst-case statements cover every coloring.
- **The original distribution.** [WT26] sketches an average-case bound for the distribution of
  Childs et al. and omits its details; it is not formalized.
- **Appendix A** (Proposition A.1, on the database of the exit-finding walk), which no proof
  uses.
- **Parts of §1 and §1.2.** The continuous-time walk of Childs et al., the classical query
  complexity `Θ̃(2^{n/2})`, [BHT98] as a general collision algorithm, the two-query test of a pair
  of leaves, and the time and memory of pathfinding.
- **[WT26]'s route to its query estimate (18).** The paper derives (18) in the proof of its
  Lemma 2.8, from [CM26]'s Proposition 4.8 for swap queries and a simulation of an XOR query by
  swap queries. Lean proves (18) directly for XOR queries, with Kim's vendored formalization, so
  that route is replaced rather than formalized.
- **Parts of [Bel24] and [BJY23] not needed here.** [Bel24]'s Theorem 8 for general hierarchical
  graphs, the bound `3 (n + 1)` of Theorem 6, Theorem 5 and Proposition 9; [BJY23]'s Theorem 5.1
  and the time bound of Theorem 5.5.

The proofs assume no result that the papers cite: the estimate (18) is proved in Lean, and the
axiom check below covers the vendored modules too.

## Check it yourself

You do not need to trust this page. [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
restates each theorem shown above word for word, as `check_…`, and proves each by citing the
library. If the file compiles, the library proves exactly these statements. The file also proves
the small facts this page cites:
- the unfolded definitions of the model: `wordState_unfold`, `wordOracleMat_unfold`,
  `wordOracleMap_unfold`, `wordSuccessProb_unfold`, `avgWordSuccessProb_unfold`,
  `state_succ_unfold`, `oracleMap_unfold`, `oracleOf_unfold`, `walk_unfold`, `adjOf_unfold`,
  `isShortestWalk_unfold`;
- the relation between colored and label-only outputs: `isWalk_of_isColoredWalk`,
  `colored_le_labels`, `avg_colored_le_labels`, `theorem_1_1_colored_explicit`;
- that the hypotheses can be met, or not: `exists_isWeldedTrees`, `not_isWeldedTrees_one`,
  `worstCase_hypothesis_met`,
  `average_hypothesis_met`, `adjacency_hypothesis_met` (with `one_le_pathBudget` and
  `goodProb_mono`);
- the ranges where the explicit bounds say nothing: `success_bound_explicit_ge_one`,
  `query_bound_explicit_range`, `query_bound_adjacency_range` (with `query_bound_le_one` and
  `one_lt_query_bound`), and the small heights where the upper bounds' budgets cover every port:
  `ports_le_pathBudget`, `ports_le_exitBudget`;
- the gap between the bounds: `budget_le_gap_mul_lower`;
- the results cited by name: `check_Dsing_mass`, `check_probOf_isSingleCycle_pos`,
  `check_isWeldedTrees_of_mass_pos`, `check_twoThirds_le_avg_of_worstCase`,
  `check_IsShortestWalk_nodup`, `check_two_mul_add_one_le_length`.

It also contains the page's examples. The Lean blocks on this page are copied verbatim from the
linked source files, so the definitions they show are the ones the theorems use.

After every theorem, `#print axioms` lists the axioms its proof depends on, and `#guard_msgs`
makes the file fail to compile unless the list is exactly the expected one: Lean's three standard
axioms `propext`, `Classical.choice` and `Quot.sound`, or fewer. In particular there is no
`sorryAx` (an unfinished proof) and no extra assumption. Lean's kernel checked every proof when
`lake build` compiled the library, and `#print axioms` follows every dependency of a theorem down
to the axioms, so an unfinished proof anywhere beneath a theorem, including in the vendored
modules, would show up there as `sorryAx`.

To run the checks, install Lean's toolchain manager [`elan`](https://github.com/leanprover/elan),
then:

```sh
git clone https://github.com/troyjlee/quantum-query-problems.git
cd quantum-query-problems
lake exe cache get        # download prebuilt Mathlib
lake build QuantumQueryProblems.WeldedTrees.Upper.Main
lake env lean papers/welded-trees/VerifyHeadlineTheorems.lean
```

The last command should finish with no output.

## Appendix: the construction of the hard distribution

[WT26] identifies each vertex with a structural index in `[0, 2^{n+2} − 3]`: the first tree in
heap order (root `0`, children `2u + 1` and `2u + 2`), then the second tree. Lean does the same
([Graph.lean](../../QuantumQueryProblems/WeldedTrees/Graph.lean#L47)):

```lean
def treeSize (n : ℕ) : ℕ := 2 ^ (n + 1) - 1
```

```lean
abbrev SVert (n : ℕ) : Type := Fin (2 * treeSize n)
```

```lean
def InT1 (v : SVert n) : Prop := (v : ℕ) < treeSize n
```

```lean
def loc (v : SVert n) : ℕ := if v.InT1 then v else v - treeSize n
```

```lean
def depth (v : SVert n) : ℕ := Nat.log 2 (v.loc + 1)
```

```lean
def col (v : SVert n) : ℕ := if v.InT1 then v.depth else 2 * n + 1 - v.depth
```

```lean
def IsRoot (v : SVert n) : Prop := v.loc = 0
```

```lean
def IsLeaf (v : SVert n) : Prop := v.depth = n
```

```lean
def exit : SVert n := ⟨treeSize n, by have := one_le_treeSize n; omega⟩
```

`InT1` says the vertex is in the first tree, `loc` is its heap index in its tree, `depth` its depth
(`Nat.log 2` rounds down), and `col` its column: the depth in the first tree, and `2n + 1` minus
the depth in the second. The exit is the root of the second tree. Parents, children, and the
vertex with the same heap index in the other tree
([Graph.lean](../../QuantumQueryProblems/WeldedTrees/Graph.lean#L96)):

```lean
def atLoc (v : SVert n) (u : ℕ) : SVert n :=
  if h : u < treeSize n then
    if v.InT1 then ⟨u, by omega⟩ else ⟨treeSize n + u, by omega⟩
  else v
```

```lean
def parent? (v : SVert n) : Option (SVert n) :=
  if v.loc = 0 then none else some (v.atLoc ((v.loc - 1) / 2))
```

```lean
def child (v : SVert n) (right : Bool) : SVert n :=
  v.atLoc (2 * v.loc + 1 + if right then 1 else 0)
```

```lean
def swapSide (v : SVert n) : SVert n :=
  if h : v.InT1 then ⟨v + treeSize n, by unfold InT1 at h; omega⟩
  else ⟨v - treeSize n, by omega⟩
```

**The coloring.** [WT26] fixes some proper 3-edge-coloring (Observation 3.1). Lean defines one by
the parent color `χ(v)` of each vertex
([Graph.lean](../../QuantumQueryProblems/WeldedTrees/Graph.lean#L119)):

```lean
def locColor : ℕ → Color
  | 0 => 0
  | u + 1 => locColor (u / 2) + if u % 2 = 0 then 1 else 2
decreasing_by omega
```

```lean
def parentColor (v : SVert n) : Color := locColor v.loc
```

The root has `0`, a left child (odd heap index) its parent's color plus `1`, a right child plus `2`,
in `Fin 3`. So at every vertex the parent edge and the two child edges have the distinct colors
`χ`, `χ + 1`, `χ + 2`; at the roots `0` is the missing color, and a leaf's two weld edges have the
two colors other than `χ`.

**Edge classes and permutations.** An edge is indexed by its tail: the child for a tree edge, the
leaf of the first tree for a weld edge
([Oracle.lean](../../QuantumQueryProblems/WeldedTrees/Oracle.lean#L68)):

```lean
abbrev EdgeClass (ℓ : ℕ) : Type := (Fin (2 * ℓ + 1) × Color) ⊕ Color
```

```lean
def edgeSet (n ℓ : ℕ) : EdgeClass ℓ → Finset (SVert n)
  | .inl (k, α) => Finset.univ.filter fun v => ¬ v.IsRoot ∧ v.col = n - ℓ + k ∧ v.parentColor = α
  | .inr α => Finset.univ.filter fun v => v.InT1 ∧ v.IsLeaf ∧ v.parentColor ≠ α
```

```lean
abbrev Edges (n ℓ : ℕ) (b : EdgeClass ℓ) : Type := {v : SVert n // v ∈ edgeSet n ℓ b}
```

The class `.inl (k, α)` holds the tree edges whose tail is in column `n − ℓ + k` and has parent
color `α`, for the `2ℓ + 1` middle columns `[n − ℓ, n + ℓ]`; the class `.inr α` holds the weld
edges of color `α`, indexed by the leaves of the first tree whose parent color is not `α`. These are
the paper's `E_{tr,c,α}` and `E_{wld,α}` for `c ∈ B_mid`, (20)–(23). Tree edges outside the middle
columns are not permuted. Applying a permutation, and the class of a tree edge
([Oracle.lean](../../QuantumQueryProblems/WeldedTrees/Oracle.lean#L98)):

```lean
def tailClass (n ℓ : ℕ) (v : SVert n) : Option (EdgeClass ℓ) :=
  if h : ¬ v.IsRoot ∧ n - ℓ ≤ v.col ∧ v.col ≤ n + ℓ then
    some (.inl (⟨v.col - (n - ℓ), by omega⟩, v.parentColor))
  else none
```

```lean
def permApply (σe : EdgePerm n ℓ) (b : EdgeClass ℓ) (v : SVert n) : SVert n :=
  if h : v ∈ edgeSet n ℓ b then (σe b ⟨v, h⟩).1 else v
```

```lean
def permApplyInv (σe : EdgePerm n ℓ) (b : EdgeClass ℓ) (v : SVert n) : SVert n :=
  if h : v ∈ edgeSet n ℓ b then ((σe b).symm ⟨v, h⟩).1 else v
```

**The neighbor function** `Nb_σ(v, α)`, the paper's (25)
([Oracle.lean](../../QuantumQueryProblems/WeldedTrees/Oracle.lean#L112)):

```lean
def nbSV (σe : EdgePerm n ℓ) (v : SVert n) (α : Color) : SVert n :=
  if α = v.parentColor then
    -- the parent edge; at the roots `0` is the missing color
    match v.parent? with
    | none => v
    | some p =>
      match tailClass n ℓ v with
      | none => p
      | some b => ((permApply σe b v).parent?).getD v
  else if v.IsLeaf then
    -- a weld edge
    if v.InT1 then (permApply σe (.inr α) v).swapSide
    else permApplyInv σe (.inr α) v.swapSide
  else
    -- the child edge of color `α`: left for `χ(v) + 1`, right for `χ(v) + 2`
    let u := v.child (decide (α = v.parentColor + 2))
    match tailClass n ℓ u with
    | none => u
    | some b => permApplyInv σe b u
```

For the parent color, the neighbor is the parent, after applying `σ_b` to the edge when its class
`b` is permuted; at the roots `α = 0` is the missing color and the vertex is its own neighbor. For
a leaf, the other two colors are weld edges: from the first tree the leaf `swapSide (σ_b u)`, from
the second `σ_b⁻¹` of its partner. Otherwise the child of color `α` (left for `χ + 1`, right for
`χ + 2`), with `σ_b⁻¹` applied when its class is permuted. The weld of color `α` is thus the
bijection `u ↦ swapSide (σ_{wld,α} u)` between the leaves of parent color other than `α` of the two
trees; for uniform `σ_{wld,α}` it is a uniform bijection, as in the paper. On labels
([Oracle.lean](../../QuantumQueryProblems/WeldedTrees/Oracle.lean#L134)):

```lean
def svLabel (v : SVert n) : Label n := ⟨(v : ℕ) % (labelMax n + 1), Nat.mod_lt _ (by omega)⟩
```

```lean
def labelSV? (l : Label n) : Option (SVert n) :=
  if h : (l : ℕ) < 2 * treeSize n then some ⟨l, h⟩ else none
```

```lean
def nbIdx (σe : EdgePerm n ℓ) (v : Label n) (α : Color) : Label n :=
  match labelSV? v with
  | some s => svLabel (nbSV σe s α)
  | none => v
```

A structural index is a label (the reduction modulo `M + 1` matters only for `n ≤ 1`, where some
indices exceed `M`), and an index `v ∈ [0, M]` that is not a vertex is its own neighbor, as in (25).

**The weld graph** behind `IsSingleCycle`
([Distributions.lean](../../QuantumQueryProblems/WeldedTrees/Distributions.lean#L54)):

```lean
def WeldRel (σe : EdgePerm n ℓ) (u v : SVert n) : Prop :=
  u.InT1 ∧ u.IsLeaf ∧ ∃ α : Color, α ≠ u.parentColor ∧ v = (permApply σe (.inr α) u).swapSide
```

```lean
def weldGraph (σe : EdgePerm n ℓ) : SimpleGraph (SVert n) := SimpleGraph.fromRel (WeldRel σe)
```

`WeldRel σe u v` joins a leaf `u` of the first tree to the leaf at the end of each of its two weld
edges. The weld is a 2-regular bipartite multigraph on the leaves; it is a single cycle exactly
when it is connected, since a double edge would form a component of its own.
