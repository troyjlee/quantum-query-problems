# Welded trees upper bound formalization plan

> **Historical working plan.** Written before and during the formalization and kept as a
> record; it is not maintained, so statuses, dates and file names in it may be out of date. For
> what is formalized, see [`UPPER_BOUND_CORRESPONDENCE.md`](UPPER_BOUND_CORRESPONDENCE.md).

Formalize the matching upper bounds for welded trees graphs, to go with the lower bound of
`FORMALIZATION_PLAN.md` (complete: Theorems 4.1 and 1.1 of [WT26], the query bounds, and the value-oracle and
adjacency-list models). There are two algorithmic results:

1. **Exit finding** (the welded tree problem of Childs et al.): given the entrance, find the label of the exit with
   `O(n)` queries. The proof is Belovs's discrete-time quantum walk [Bel24], run through the transducer theorem of
   Belovs, Jeffery and Yolcu [BJY23]. It replaces the continuous-time walk of Childs et al., which would need
   Hamiltonian simulation and a scattering analysis.
2. **Pathfinding**: output an entrance–exit path with `O(n · 2^{n/3})` queries, after the sketch in [WT26, §1]:
   find the exit, walk from each root to the leaves, and search for a pair of joined leaves with the library's
   amplitude-amplification search.

Together with the proved lower bound, the second result shows that pathfinding needs `2^{n/3}` queries up to a
factor polynomial in `n`, in each of the three oracle models of the lower bound.

The welded-trees development belongs in `quantum-query-problems`, in the existing target `WeldedTrees`, with files
under `QuantumQueryProblems/WeldedTrees/Upper/` and namespace `QuantumQueryProblems.WeldedTrees.Upper`. The generic
results (the transducer theorem, the query gadget, decision trees and derived oracles) go into the library
`quantum-query-complexity`, through its own reviewed pull requests, and this repository then re-pins the library (owner
decision, 2026-11-21). The UB0 declarations are committed (`Upper/Basic.lean`, `Upper/Main.lean`) for owner review;
nothing is frozen until the owner accepts them.

**Status (2026-11-23):** complete. Milestones UB0–UB7 are proved (sorry-free, standard axioms only) on the pinned
library, and UB8 adds the correspondence with the sources, `UPPER_BOUND_CORRESPONDENCE.md`, the driver checks and the
README entry. Where the proofs departed from this plan, the correspondence and the module documentation are
authoritative; the plan is otherwise kept as written.

## 1. Sources and baseline

| Tag | Source | SHA-256 of the PDF used |
| --- | --- | --- |
| [Bel24] | A. Belovs, *Global Phase Helps in Quantum Search: Yet Another Look at the Welded Tree Problem*, [arXiv:2404.19476v1](https://arxiv.org/abs/2404.19476v1), 14 pages | `34425e4b4a247d4cbc3732f16fb07ba7b755bbcad781692fde5a8188ab6df896` |
| [BJY23] | A. Belovs, S. Jeffery, D. Yolcu, *Taming Quantum Time Complexity*, [arXiv:2311.15873v3](https://arxiv.org/abs/2311.15873v3), 81 pages | `d5a4ec66024540dc407148de06a6342932e3fcb368bb7f46eb0ea9c2478e2624` |
| [LLL24] | G. Li, L. Li, J. Luo, *Recovering the original simplicity: succinct and deterministic quantum algorithm for the welded tree problem*, [arXiv:2304.08395](https://arxiv.org/abs/2304.08395), 27 pages | `dde6146047ad82b625dd1967d98c3d8151decf004fb59d3fa08d19012e942bfb` |
| [WT26] | the lower-bound paper, §1 (printed p. 2), the `O(n · 2^{n/3})` pathfinding sketch | see `FORMALIZATION_PLAN.md` |

What each source contributes:

- **[Bel24]** §2.2–2.3: the walk `U = R_B R_A` on the welded tree extended by two dangling edges, with star states
  `ψ_u = ∑_{e∼u} √w_e |e⟩` and the reflections of their spans. Theorem 6 (odd depth) and Theorem 8 (1-dimensional
  hierarchical graphs, every depth): `−U` transduces `|s⟩` into `±|t⟩`, with transduction complexity `O(n)`.
  Proposition 9 (flattening to a line) is not needed: the proof below checks the identities vertex by vertex. §3 (the
  electric-walk search) and §5 beyond welded trees are not needed.
- **[BJY23]** §5: Theorem 5.1 (existence of transductions) and Theorem 5.5. The algorithm of Theorem 5.5 uses a clock
  register of size `K` and `K` controlled applications of the transducer `S`, with error at most `2‖v‖/√K` for any
  catalyst `v`; its proof uses only the catalyst identity and two perturbations. Only Theorem 5.5 is needed, with an
  explicit catalyst. §6 (electric walks as transducers) is background.
- **[LLL24]** Appendix A builds the neighbor superposition `|u, ⊥⟩ ↦ |u, φ(u)⟩` with a row oracle, one query returning
  all three neighbors. It is the model for the diffusion gadget of §3.4, here with one port per query.
- **[WT26, §1]**: the reduction of pathfinding to exit finding and collision finding [BHT98]. Every root-to-leaf walk
  costs `O(n)` queries, and two leaves are tested for being joined with `O(1)` queries.

Baseline: problems branch `welded-trees` at `003daec` (the lower bound and its documentation complete), pinned library
`df7f2e8199bd845a35a4200e0c74d964ec6b02b8`, Lean and Mathlib `v4.35.0-rc2`.

## 2. The required endpoints

### Oracle model and success

The primary model is the **adjacency list** of milestone WT9 (owner decision, 2026-11-21): an algorithm is a library
`QAlg (Label n × Fin 3) (Option (Label n)) O W`, run by `QAlg.state` with the swap oracle on the table `adjOf F`.
Port `j` of `v` holds the `j`-th element of `nbrSet F v` in increasing label order, and `none` past the degree. This
is the weakest of the three models (it reveals no colors), it is the oracle of [Bel24, §2.3] up to one port per query,
and the transfers of §3.7 carry the bounds to the other two models.

Success is judged on every valid instance: for every `F` and `e` with `IsWeldedTrees n F 0 e`, as in the worst-case
lower bounds `query_lower_bound_worstCase_*`. The algorithm, its workspace and its query count are fixed before `F`
and `e`. The probability threshold is `2/3`.

The endpoints can be stated for **every height** `n` at no cost; the construction of §3 is for `n ≥ 2`.
- **Height `1` is vacuous.** `Label 1` has `M + 1 = 5` elements, while the four columns need `1 + 2 + 2 + 1 = 6`
  vertices, so no `F`, `e` satisfies `IsWeldedTrees 1 F 0 e` (checked in Lean in the review of this plan).
- **Height `0` is trivial.** `Label 0 = Fin 2` and the exit is always `1`. A valid instance may join the roots by two
  parallel edges, which the neighbor-set table collapses, so the general algorithm does not apply. But the constant
  output `1` (exit) or `[1]` (path) is always correct and needs no queries; it is padded to the budget.
- **Tests.** Small model tests use heights `2` and `3`, one of each parity. Height `1` can still test the abstract walk
  of §3.2, which does not need a valid labelling.

### Exit finding

```lean
theorem exit_finding (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (Label n) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun l => l = e) (A.state (adjOf F) (10 ^ 4 * (n + 1)))
```

The construction uses `exitBudget n = 7680 (n + 1) + 6 ≤ 10⁴ (n + 1)` queries (§3.5) and is padded with idle
queries to the headline count in the statement, so the frozen statement does not depend on the internal accounting.

### Pathfinding

```lean
open scoped Classical in
theorem path_finding (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (adjOf F) ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊)
```

where (`Upper/Basic.lean`)

```lean
def IsShortestWalk (F : Label n → Color → Label n) (z : Label n) (p : List (Label n)) (e : Label n) : Prop :=
  IsWalk F z p e ∧ ∀ p' : List (Label n), IsWalk F z p' e → p.length ≤ p'.length
```

The construction uses `pathBudget n` queries, an explicit natural number with
`(pathBudget n : ℝ) ≤ 10⁴ (n + 1) · 2^{n/3}` (a real power, as in the lower bound, §3.6), so `pathBudget n` is at most
the floor in the statement, and the algorithm is padded to it. The output is a **shortest** entrance–exit walk (owner decision, 2026-11-21), on label-only
outputs. Shortness is defined intrinsically, against every walk, so the statement does not rely on knowing the
distance. UB3 proves the distance is `2n + 1` (§3.1), and the algorithm outputs exactly `2n + 1` labels. A shortest
walk is also a simple path, recorded as a corollary: `IsShortestWalk F z p e → (z :: p).Nodup`. The start `z` must be
included, since `IsWalk` lists omit it: on the height-`2` `cycleInput`, `[2, 0, 1, 3, 10, 8, 7]` is a walk to the
exit with distinct entries that returns to the entrance. `IsShortestWalk` quantifies over all lists, so the
`DecidablePred` that `goodProb` needs comes from the classical instance; `goodProb` does not depend on the choice of
instance. This matches [WT26, §1]: the sketched algorithm
"produces a shortest entrance-exit path by joining two root-to-leaf paths across a single weld edge".

### Other oracle models and tightness

- **Word-XOR (the paper's oracle):** `adjacency_simulation` turns each adjacency-list algorithm into a word-XOR
  algorithm with `6q` queries and the same success on every `F`. The frozen statements apply it to the frozen
  adjacency-list statements, at the headline counts `6 · 10⁴ (n + 1)` (exit finding) and `6 ⌊10⁴ (n + 1) 2^{n/3}⌋`
  (pathfinding). Applying it before padding would give the smaller `6 · exitBudget n` and `6 · pathBudget n`.
- **Value oracle** (`Function.uncurry F`): a new simulation, case `k = 3` of G2 in §4, turns each adjacency-list
  algorithm into a value-oracle algorithm with `6q` queries; the frozen statements use the same headline counts as
  the word-XOR ones. An adjacency answer is a fixed function of the three
  values `F v α`.
- **Tightness:** for each model, two statements at probability `2/3` on every valid instance. The lower bound is
  `query_lower_bound_worstCase_*`, for outputs that are any entrance–exit walk: `q ≥ c (2^n/(n + 1))^{1/3}` for
  `n ≥ 16` and `q ≥ 1`. The upper bound is an algorithm with at most `C (n + 1) 2^{n/3}` queries, where `C = 10⁴`, or
  `6 · 10⁴` for the word-XOR and value models, whose output is a shortest walk. Since a shortest walk is a walk, both
  bounds apply to both tasks. Finding any walk and finding a shortest one then cost `2^{n/3}` queries up to a factor
  polynomial in `n`, as [WT26, §1] remarks. Optional: a minimum-query-complexity wrapper. The upper bound gives its nonemptiness; the two-exit argument
  recorded in `FORMALIZATION_PLAN.md` (milestone WT9) excludes zero-query success.

## 3. The mathematics

### 3.1 Valid instances as layered graphs

Fix `n ≥ 2` and `F`, `e` with `IsWeldedTrees n F 0 e`, and its column function `col`. Every fact below follows from
the definition (involutions, the degrees `upDeg`/`downDeg`, edges only between adjacent columns, a connected weld). All
are to be proved in milestone UB3.

- **Edges and layers.** The edges are the pairs `{u, F u α}` with `F u α ≠ u`. At positive height no two colors join
  the same pair: the WT9 statement review proved this in a probe, and it becomes a repository lemma. Layer `L_k`,
  `1 ≤ k ≤ 2n + 1`, consists of the edges between columns `k − 1` and `k`.
- **Sizes.** The involutions give `|S_c| · upDeg n c = |S_{c+1}| · downDeg n (c + 1)` for the columns
  `S_c = col⁻¹(c)`. With `|S_0| = 1` this gives `|S_c| = 2^{min(c, 2n+1−c)}`, so `|L_k| = 2^k` for `k ≤ n`,
  `|L_{n+1}| = 2^{n+1}`, and `|L_k| = 2^{2n+2−k}` for `k ≥ n + 2`.
- **Degrees.** A vertex of column `c` has `downDeg n c` neighbors in column `c − 1` and `upDeg n c` in column `c + 1`.
  So the roots (columns `0` and `2n + 1`) are the only labels with exactly two neighbors, internal vertices have three,
  and non-vertex labels none. The exit is therefore the unique label `u ≠ 0` with exactly two neighbors. With the
  adjacency list the **exit test** is `u ≠ 0 ∧ adjOf F (u, 1) ≠ none ∧ adjOf F (u, 2) = none`. It uses only ports `1`
  and `2` (two queries) and the guard `u ≠ 0`, which costs none. Without the guard the predicate also accepts the
  entrance: on the height-`2` `cycleInput` of the examples driver it accepts exactly `0` and `7`.
- **Trees.** For `1 ≤ c ≤ n` a vertex of column `c` has exactly one neighbor in column `c − 1`, its parent. For
  `n + 1 ≤ c ≤ 2n` it has exactly one in column `c + 1`, its parent toward the exit. So a nonbacktracking walk (never
  return to the previous label) of length `n` from `0` ends in column `n`. One from `e` ends in column `n + 1`.
  Choosing at each step one of the two non-parent neighbors by a bit gives bijections between `{0,1}^n` and the
  columns `n` and `n + 1`.
- **The weld.** Each vertex of column `n` has two neighbors in column `n + 1`, and each vertex of column `n + 1` two
  in column `n`. Double counting gives `|N(S) ∩ S_{n+1}| ≥ |S|` for every `S ⊆ S_n` (Hall's condition).
- **Distance.** Edges join adjacent columns only, and an `IsWalk` step moves along an edge, so each step changes the
  column by exactly `1`. A walk from `0` (column `0`) to `e` (column `2n + 1`) therefore has at least `2n + 1` labels,
  and a walk with exactly `2n + 1` labels satisfies `IsShortestWalk`. This also holds at height `0`, where the
  output `[1]` has one label.

### 3.2 Belovs's walk and its transduction

**The extended graph.** It is the bipartite graph with parts `A` (even columns) and `B` (odd columns), with all edge
weights `1`, plus two dangling edges: `ss′` at `s = 0` with weight `W₀ = 1`, and `t′t` at `t = e` with weight
`W_{2n+2}`. Edges are oriented from `A` to `B`. The walk is `U = R_B R_A` on `ℂ^{E ∪ E′}`, where `R_X` is the
reflection of `span{ψ_u : u ∈ X}`. The public space is `ℂ^{E′}`, spanned by the dangling edges; the private space is
`ℂ^E`.

**Theorem 8 of [Bel24], specialized.** The graph has `L = 2n + 1` layers, always an odd number, with weights
`W_k = |L_k|`. Set `C_0 = 1` and `C_k = C_{k−1} · (W_{k−1}/W_k)^{(−1)^k}`. The ratios `W_{k−1}/W_k` are `1/2` for
`k ≤ n + 1` and `2` for `k ≥ n + 2`.

| `n` | `C_1, …, C_n` | `C_{n+1}` | `C_{n+2}, …, C_{2n+1}` | `W_{2n+2}` (makes `C_{2n+2} = 1`) |
| --- | --- | --- | --- | --- |
| odd | `2, 1, 2, …, 2` | `1` | `1/2, 1, 1/2, …, 1/2` | `1` |
| even | `2, 1, 2, …, 1` | `2` | `4, 2, 4, …, 2` | `4` |

With `|L_k⟩ = |L_k|^{−1/2} ∑_{e∈L_k} |e⟩`, the catalysts are

```text
v₂ = ∑_k (−1)^{⌊k/2⌋} √C_k |L_k⟩,   v₃ = ∑_k (−1)^{⌈k/2⌉} (1/√C_k) |L_k⟩,   v = (v₂ + v₃)/2.
```

Then `−U (|s⟩ + v) = (−1)^{n+1} |t⟩ + v` exactly, since `(L + 1)/2 = n + 1`. Each half follows from four facts
[Bel24, proof of Theorem 8]:

- `|s⟩ + v₂ ∈ span{ψ_u : u ∈ A}`;
- `v₂ + (−1)^{n+1} |t⟩ ⊥ span{ψ_u : u ∈ B}`;
- `|s⟩ + v₃ ⊥ span{ψ_u : u ∈ A}`;
- `v₃ + (−1)^{n+1} |t⟩ ∈ span{ψ_u : u ∈ B}`.

All four are local. Every vertex of a column meets the same numbers of edges of the two adjacent layers, so membership
uses coefficients that are constant on each column, and orthogonality is one linear identity per column. Flattening to
a line is not needed. The catalyst norm is

```text
‖v‖² ≤ (‖v₂‖² + ‖v₃‖²)/2 = (1/2) ∑_k (C_k + 1/C_k) ≤ (17/8)(2n + 1) ≤ 5(n + 1),
```

since `C_k ∈ {1/2, 1, 2}` (`n` odd) or `{1, 2, 4}` (`n` even).

**A numerical check made while writing this plan.** The identity and the table were checked on random single-cycle
welds of heights `1–7`, with three welds per height, in exact layer arithmetic and floating-point vectors. The residual
was `0`. The squared catalyst norms `‖v‖²` were `1.25, 2.94, 3.50, 5.75, 5.75, 8.56, 8.00` (at height `2`,
`‖v‖² = 47/16`), below the bound `5(n + 1)`.

### 3.3 From a transducer to an algorithm ([BJY23, Theorem 5.5])

Let `S` be a unitary on `H ⊕ L`, and suppose a basis-state predicate (the privacy flag) separates `H` from `L`. If
`S (ξ ⊕ v) = τ ⊕ v` with `ξ, τ ∈ H` and `v ∈ L`, and `0 < K`, the following algorithm ends within `2‖v‖/√K` of
`|0⟩_K ⊗ τ`. Put a clock register of size `K` into the uniform superposition. For `t = 0, …, K − 1`, apply `S` controlled on clock value
`t`, then increment the clock on the private part. Finally undo the uniform superposition. The proof perturbs the
start by `‖v‖/√K` (adding the catalyst on clock value `0`), runs exactly, and perturbs back; unitarity carries the two
errors to the end. The minimal catalyst of Theorem 5.1 is never needed: any catalyst works, here the explicit `v` of
§3.2. In Lean it is a routine-level theorem. If a routine `R` of length `c` realizes `S_x` for every input `x`, the
algorithm is a routine of length `K · c`. It is built from `QRoutine.control` (same length), the free basis permutation
"increment the clock on the private part", and a free clock-preparation unitary with its adjoint. A basis permutation
cannot prepare the uniform clock for `K > 1`; the pinned `fourierMat K` has the required first column and is a fixed
unitary, so it costs no queries.

### 3.4 The walk with adjacency-list queries

**Encoding** (diffuse and shift, [Bel24, §2.2]). The walk register is `Option (Label n) × Option (Label n)`. The edge
`{u, w}` with `u ∈ A`, `w ∈ B` is `|u⟩|w⟩`; the dangling edge `ss′` is `|0⟩|⊥⟩`, and `t′t` is `|⊥⟩|e⟩`.

**Operators.** Up to normalization, `φ_u` is `∑_{w ∈ nbrSet F u} |w⟩`, plus `√W₀ |⊥⟩` if `u = 0`, plus
`√W_{2n+2} |⊥⟩` if `u` passes the exit test. The diffusion `D` acts on the second register, controlled by the first
label `u`, as `D_u = I − 2|φ_u⟩⟨φ_u|`: it negates `φ_u` and fixes its orthogonal complement, as [Bel24] negates the
star spans. `D` is the identity on the row `⊥` and on the rows with `φ_u = 0`, which on a valid instance of positive
height are the labels outside the graph (the entrance row always has the `|⊥⟩` term). The sign matters. Mathlib's
`Submodule.reflection` is `2P − I`, the negative of this on each active row but not on the identity rows, and the
difference survives a full step: on the entrance dangling edge `⟨s|U|s⟩` is `1/3` for [Bel24]'s walk and `−1/3` for
the other sign. The catalyst identity alone does not tell them apart, so UB5 also tests the embedding on `|s⟩`. The
shift `Sw` swaps the two registers, and `U_reg = Sw D Sw D`.

**Why it is the walk.** The states `|u⟩|w⟩` with `u ∈ A`, `w ∈ B` and the two dangling states span a copy of
`ℂ^{E ∪ E′}`. On it, `D = R_A` and `Sw D Sw = R_B`, so `U_reg = U` there. This is the double cover `G × K₂`: the other
orientation is the second component, which the walk never enters. The privacy flag is "one register is `⊥`"; the
public part is then larger than `span{|ss′⟩, |t′t⟩}`, which is harmless because §3.3 needs only unitarity and the
catalyst identity.

**The gadget.** For a basis state `|u⟩|x⟩`:
1. read the three ports of `u` into blank scratch registers (three queries; a swap query writes the answer into a blank
   register);
2. apply the reflection about `φ_u`, a fixed unitary controlled by `u` and the scratch contents;
3. read the ports again, which blanks the scratch (three queries).

The exit test inside `φ_u` (with its guard `u ≠ 0`) uses the same answers (§3.1). So `D` costs `6` queries, a walk step `−U_reg` costs
`12`, and its controlled version also `12`. It is the routine pattern of `WordSim.block` (gather, act, ungather), with
a general controlled unitary in place of the swap and the library's swap oracle in place of the word-XOR oracle.

### 3.5 Exit finding

**One trial.**
- Run §3.3 with `S = −U_reg`, `ξ = |0⟩|⊥⟩` and the catalyst of §3.2, which has `‖v‖² ≤ 5(n + 1)`.
- With `K = 320(n + 1)` the final state is within `2 √(5/320) = 1/4` of `|0⟩_K ⊗ (±|⊥⟩|e⟩)`.
- Measuring the second label register gives `e` with probability at least `(3/4)² = 9/16`.
- The trial makes `12 K = 3840(n + 1)` queries.

**Verification and repetition.**
- A trial's output `u` is accepted only if the exit test of §3.1 holds:
  `u ≠ 0 ∧ adjOf F (u, 1) ≠ none ∧ adjOf F (u, 2) = none` (two port queries; the budget reserves three). On valid
  instances a verified output is always `e`.
- `firstOf` (`Quantum/FirstOf.lean`) runs two verified trials and returns the first verified output. Its failure
  probability is at most `(7/16)² = 49/256`, by `pr_firstOf_none` and the zero probability of a wrong verified output.
- UB5 proves the stronger option-valued law, `Pr[some e] ≥ 207/256` with `Pr[some u] = 0` for `u ≠ e`, and UB6 uses
  it in `Realizes.bind`. Combining only the `2/3` of the endpoint with the `8/9` of the search would give `16/27 < 2/3`.
- The endpoint's readout maps `none` to `0`. Its success probability is `≥ 207/256 ≥ 2/3`, with
  `exitBudget n = 2(3840(n + 1) + 3)` queries.

### 3.6 Pathfinding

**Stage 0.** Find the exit `e` (§3.5), with the option-valued law of UB5.

**Stage 1.** Walk from `0` along the first `k = 2^a` bit strings, `a = ⌈n/3⌉ ≤ n`, reading the three ports of each of
the `n` vertices before the leaf. This is `3nk` queries, deterministic and exact (G1 in §4). The outputs are `k`
distinct column-`n` leaves `x_b` with their paths (§3.1).

**Stage 2.** Search the `N = 2^n` bit strings `r` of walks from `e`.
- A string `r` is **marked** when the column-`(n + 1)` leaf `y_r` it reaches has a column-`n` neighbor among the
  stored `x_b`.
- The marked bit `y_r` is a decision tree of depth `T = 3(n + 1)`: the walk, then the ports of the leaf.
- By Hall's condition at least `k` strings are marked.
- `searchAlg` (`Quantum/Amplitude/Search.lean`) with `m = 2^b`, `b = ⌈(n − a)/2⌉`, satisfies `m · √(k/N) ≥ 1`. So
  `two_thirds_le_searchReturnProb` returns an index with probability `≥ 2/3`, and `searchAlg_prob_some_of_unmarked` says
  every returned index is marked.
- Its `searchBudget m = 8m` value queries to the derived Boolean oracle `y` are simulated by G2 with `2T` adjacency
  queries each.
- `firstOf` of two searches fails with probability `≤ 1/9`. Stages 1 and 2 are chosen from the outcome `e` by
  `Realizes.bind` (`Quantum/AdaptiveRun.lean`).

**Stage 3.** Recompute the walk `r` and the matching stored leaf (`3(n + 1)` queries, G1). `IsWalk` lists omit the
starting root, so let `L` be the `n` step labels of the left walk from `0` (ending at the matched leaf `x_b`) and `R`
the `n` step labels of the right walk from `e` (ending at `y_r`). The output is `L ++ (e :: R).reverse`: the left walk,
then `y_r`, then the right walk back up to `e`. This is a walk from `0` to `e` with `2n + 1` labels, hence a shortest
one (§3.1). The literal
splice `L ++ [y_r] ++ R.reverse` would repeat `y_r` and omit `e`.

**Success.** At least `(207/256) · (8/9) > 0.718 ≥ 2/3`.

**Queries.**

```text
pathBudget n = exitBudget n + 3n · 2^a + 2 · 8 · 2^b · 2 · 3(n + 1) + 3(n + 1)
             ≤ (n + 1) (7683 + 6 · 2^{n/3} + 96√2 · 2^{n/3}) + 6 ≤ 10⁴ (n + 1) 2^{n/3},
```

using `2^a ≤ 2 · 2^{n/3}` and `2^b ≤ √2 · 2^{n/3}`. All stage lengths are fixed in advance. Branches are padded to
common lengths, as `Realizes.bind` and `firstOf` require.

### 3.7 Transfers and tightness

- Word-XOR: apply `adjacency_simulation` to the algorithms of §3.5 and §3.6. The success equality holds for every `F`,
  so the worst-case statements transfer verbatim at `6×` the queries.
- Value oracle: G2 with the three non-adaptive reads `(v, α)`, `α ∈ Color`, and the decoding of `adjOf F (v, j)` from
  the three labels `F v α`, at `6×` the queries. This is a label-valued variant of `adjPort`, which decodes the same
  port from word answers (`adjPort_oracleOf`).
- Tightness theorems pair each upper bound with the existing `query_lower_bound_worstCase_value`,
  `query_lower_bound_worstCase_adjacency` and `query_lower_bound_worstCase_explicit`.

## 4. Existing foundations and new library work

Available now:

- **Library (`df7f2e8`):**
  - routines: `QRoutine`, `QRoutine.comp`, `QRoutine.runWith`;
  - control: `QRoutine.control` with `control_len`, `control_run_true`, `control_run_false`, and `ctrlQuery`;
  - padding: `QRoutine.padTwo`, `padOne`;
  - search: `searchAlg`, `searchBudget`, `two_thirds_le_searchReturnProb`, `searchAlg_prob_some_of_unmarked`;
  - repetition: `firstOf`, `OTrial`, `pr_firstOf_none`;
  - exact outcome laws: `Realizes`, `Realizes.bind`;
  - coherent selection: `QRoutine.sig`, `selectPadded`.
- **This repository:**
  - the model: `IsWeldedTrees`, `upDeg`, `downDeg`, `IsWalk`, `adjOf`, `nbrSet`, `adjPort`;
  - simulations: `adjacency_simulation`, `value_simulation`, and the generic `exists_wordSim` with its block
    construction `WordSim.block`;
  - the lower bounds `query_lower_bound_worstCase_*`.

New generic work, in the library `quantum-query-complexity` (owner decision, 2026-11-21):

- **G0, reads-controlled unitaries.** For addresses `a(i, j)` (`j < k`) that depend on a workspace value `i`, and fixed
  unitaries `M(i, answers)`, a fixed routine with `2k` swap queries realizes
  `|i⟩|ψ⟩ ↦ |i⟩ M(i, x(a(i, ·))) |ψ⟩` for every input `x`. It generalizes `WordSim.block` (a general unitary in place
  of a swap, and the swap oracle as the physical oracle). It is used for `D`.
- **G1, classical adaptive procedures.** A deterministic decision tree of depth `T` over the swap oracle is realized
  with exactly `T` queries, with its output as a point mass (`Realizes`). It can be built from `T` uses of
  `Realizes.bind`.
- **G2, derived oracles.** Suppose each value `y_i` is the output of a decision tree of depth at most `T` over `x`
  (adaptive addresses). Then every algorithm making `q` swap queries to `y` has a simulation with `2Tq` swap queries
  to `x`, with the same success for every relation, fixed before `x`. The proof is compute, swap into the answer, and
  uncompute, as in `exists_wordSim`, which is the non-adaptive word-XOR case.
- **T, the transducer algorithm.** [BJY23, Theorem 5.5] at routine level, with an arbitrary catalyst (§3.3).

## 5. Implementation milestones

Each milestone from UB1 on has a statement review (statements with `sorry`, a review, owner acceptance), then a
proof loop. **UB0 is a statement freeze only.** Its endpoint statements stay `sorry` until UB5–UB7 prove them, as the
WT0 endpoints of the lower bound did until WT8. The strict build of the intermediate proof loops tolerates exactly
those pending `sorry` warnings in `Upper/Main.lean`, and the axiom driver excludes that module until UB7 removes the
tolerance. UB1 and UB2 are library milestones. They run in `quantum-query-complexity` (statement review, proof loop,
pull request), and this repository re-pins the merged library revision before UB5 and UB6 use them.

### UB0. Freeze the endpoint contracts

- **Statements** (`Upper/Main.lean`): `IsShortestWalk`; `exit_finding`, `path_finding`; the word-XOR and value
  transfers; the tightness pairs `pathfinding_tight_adjacency`, `_value`, `_word`. The word-XOR transfers follow from
  the adjacency-list statements by `adjacency_simulation`, and the tightness pairs from the upper bounds and the
  worst-case lower bounds, so only `exit_finding`, `path_finding`, `exit_finding_value` and `path_finding_value` stay
  `sorry`.
- **Budgets:** the statements carry the headline counts `10⁴ (n + 1)` and `⌊10⁴ (n + 1) 2^{n/3}⌋` (times `6` for the
  other models); `exitBudget` and `pathBudget`, with their bounds, are internal to UB5 and UB6.
- **Acceptance:** an owner decision on the open choices of §8.

### UB1. Transducers (T), in the library

- **Statement:** the routine-level Theorem 5.5 with an arbitrary catalyst and `0 < K`.
- **Tests:** a finite example, for instance the three-dimensional transducer of [BJY23, Example 5.3] (public space
  `span{|0⟩}`, private space `span{|1⟩, |2⟩}`, `S` the reflection of `|0⟩ − |1⟩ − |2⟩`, catalyst `(|1⟩ + |2⟩)/2`).

### UB2. Query gadgets and derived oracles (G0–G2), in the library

- **Statements:** G0, G1 and G2, stated for the library's swap oracle with no welded-trees vocabulary.
- **In this repository after the re-pin:** the value-oracle simulation of adjacency queries (G2 at `k = 3`), and, if
  cheap, `exists_wordSim` restated through the general construction.

### UB3. Valid instances as layered graphs

All of §3.1: no parallel edges at positive height; column and layer sizes; degrees; the characterization of the exit;
the distance `2n + 1` and `IsShortestWalk` for walks of that length;
nonbacktracking walks and their bijections with bit strings; Hall's condition for the weld.

### UB4. Belovs's transduction

- **The abstract space:** the extended graph on `ℂ^{E ∪ E′}` for a valid instance, the star states, `R_A`, `R_B`.
- **The identity:** the table of `C_k`, the catalysts, the four membership and orthogonality facts, and the exact
  identity `−U(|s⟩ + v) = (−1)^{n+1}|t⟩ + v`.
- **The bound:** `‖v‖² ≤ 5(n + 1)`.
- **Tests:** exact checks of the abstract identity at heights `1` and `2`, and of the instance-level statements at
  heights `2` and `3`, in the examples driver.

### UB5. The walk in the query model, and exit finding

- **The register walk:** the encoding of §3.4 with `D_u = I − 2|φ_u⟩⟨φ_u|`, and the isometric embedding of
  `ℂ^{E ∪ E′}`; `U_reg = U` on its image, tested on `|s⟩` (`⟨s|U|s⟩ = 1/3`).
- **The routine:** `D` as a G0 routine (6 queries) and the controlled walk step (12 queries).
- **The theorem:** UB1 applied with the UB4 catalyst; verification, `firstOf`; the option-valued law
  (`Pr[some e] ≥ 207/256`, no wrong verified output) with `exitBudget n` queries; and, as the final step, padding with
  idle queries (the library's `padAlg`) to the headline count `10⁴ (n + 1)` of `exit_finding`.

### UB6. Pathfinding

- **Stages:** stages 1–3 of §3.6, with G1 and G2; the derived marked oracle; the count of marked strings; `searchAlg`
  and `firstOf`.
- **Assembly:** `Realizes.bind` with exit finding, the assembled walk with its validity and shortness, at `pathBudget n`
  queries; and, as the final step, padding with idle queries (`padAlg`) to the headline count
  `⌊10⁴ (n + 1) 2^{n/3}⌋` of `path_finding` (for example `23 643` and `47 622` queries at height `2`).

### UB7. Transfers and tightness

The word-XOR and value-oracle versions (shortest walks, `6×` the queries), and the tightness pairs. Optional: the
minimum-query-complexity wrapper.

### UB8. Completion

- **Documents:** `UPPER_BOUND_CORRESPONDENCE.md`, mapping each statement to [Bel24], [BJY23] and [WT26, §1] with
  changes of statement and proof.
- **Drivers:** the axiom driver audits the new modules; the endpoints driver restates the endpoints in full; the
  examples driver adds small instances at heights `2` and `3`: the transduction, the exit test (accepting `e`, rejecting
  `0`), a nonbacktracking walk, the assembled path, and the marked count.
- **README:** the problems table records both bounds.

## 6. Dependency order and repository layout

```text
UB0 → UB1, UB2 (library), UB3
UB3 → UB4
(UB1, UB2 merged and re-pinned, UB4) → UB5
(UB2, UB3, UB5) → UB6
UB6 → UB7 → UB8
```

UB1, UB2 and UB3 are independent and can proceed in parallel; UB1 and UB2 in a library worktree. The core is UB4 and UB5. UB4 is pure finite linear
algebra on one instance. UB5 is register engineering, mitigated by proving the walk identity once on the abstract
space and transporting it along an explicit isometry.

Library (`quantum-query-complexity`, proposed paths, namespace `QuantumQueryComplexity`):

```text
QuantumQueryComplexity/Quantum/Transducer.lean          T
QuantumQueryComplexity/Quantum/ReadGadget.lean          G0
QuantumQueryComplexity/Quantum/DecisionTree.lean        G1, G2
```

This repository:

```text
QuantumQueryProblems/WeldedTrees/Upper/Basic.lean       UB0 (IsShortestWalk)
QuantumQueryProblems/WeldedTrees/Upper/Layers.lean      UB3 (imports Upper/Basic)
QuantumQueryProblems/WeldedTrees/Upper/Transduction.lean UB4
QuantumQueryProblems/WeldedTrees/Upper/Walk.lean        UB5 (register walk, gadget)
QuantumQueryProblems/WeldedTrees/Upper/Exit.lean        UB5 (exit finding)
QuantumQueryProblems/WeldedTrees/Upper/Collision.lean   UB6
QuantumQueryProblems/WeldedTrees/Upper/Main.lean        UB0 statements, UB7
docs/welded-trees/UPPER_BOUND_CORRESPONDENCE.md         UB8
```

The axiom, endpoint and example drivers are extended in place.

## 7. Verification and completion

The workflow is that of the lower bound:
- statement review before each proof milestone;
- the strict package build and the direct test drivers with `--trust=0`;
- a transitive axiom audit of every new declaration, private helpers included, allowing only `propext`,
  `Classical.choice` and `Quot.sound`.

Generic results that move to the library are audited there and pinned. The endpoint driver restates the endpoint
formulas in full: the oracle model, the worst-case quantifier over `IsWeldedTrees`, the budgets with their real bounds,
and the success notion. Small finite checks (§5, UB8) exercise the encoding and the transduction where modeling errors
are likely.

The project is complete when UB0–UB7 pass these checks on the pinned library, the correspondence document records every
change against the sources, and the README states the proved scope of both bounds.

## 8. Risks and owner decisions

Risks:

- **Library pull requests.** UB1 and UB2 must be reviewed and merged in the library, and the problems repository
  re-pinned (with its checks rerun), before UB5. This serializes UB5 behind the library work.
- **Register engineering in UB5.** The double-cover encoding, the privacy flag and the clock control are the largest
  Lean effort. They are mitigated by proving the walk identity once on the abstract space and checking the gadget on
  basis states, as `WordSim` did.
- **Unitarity on every input.** All gadgets must be unitary for every table, valid or not. They are: queries are
  permutations, and the controlled reflections are unitary for every set of answers.
- **Small heights.** The construction needs `n ≥ 2`; heights `0` and `1` are handled separately (§2). The tightness
  statements live at `n ≥ 16`, where both bounds apply.
- **Constants.** They are explicit but large (`10⁴`), inherited from `K = 320(n + 1)` and the search budget, and are not
  optimized.

Decisions for the owner:

1. **Primary oracle model:** decided (2026-11-21): the adjacency list, with transfers to word-XOR and value.
2. **Success notion:** `2/3` on every valid instance, for every height (recommended; height `1` is vacuous and height
   `0` trivial, §2). Decided (2026-11-21): the pathfinding output is a shortest walk (`IsShortestWalk`).
3. **Scope:** exit finding, pathfinding, transfers and tightness (recommended). Optional: the minimum-query-complexity
   wrapper, now meaningful in both directions.
4. **Placement of T, G0, G1, G2:** decided (2026-11-21): in the library `quantum-query-complexity`, through its own
   reviewed pull requests, re-pinned here before UB5 and UB6.
5. **Out of scope** unless requested: [Bel24] §3 and §5 beyond welded trees; [BJY23] beyond Theorem 5.5; the spectral
   analysis of [LLL24]; the continuous-time walk of Childs et al.
