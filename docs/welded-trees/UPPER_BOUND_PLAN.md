# Welded trees upper bound formalization plan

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

The development belongs in `quantum-query-problems`, in the existing target `WeldedTrees`, with files under
`QuantumQueryProblems/WeldedTrees/Upper/` and namespace `QuantumQueryProblems.WeldedTrees.Upper`. Generic results (the
transducer theorem, query gadgets, simulation of derived oracles) are library candidates; they are prototyped in this
repository first, as `WordOracle` and `WordSim` were. This is a plan only; no statement has been committed or frozen.

## 1. Sources and baseline

| Tag | Source | Local copy | SHA-256 |
| --- | --- | --- | --- |
| [Bel24] | A. Belovs, *Global Phase Helps in Quantum Search: Yet Another Look at the Welded Tree Problem*, [arXiv:2404.19476v1](https://arxiv.org/abs/2404.19476v1), 14 pages | `~/TEX/TRIANGLE_LOWER/belovs-upper.pdf` | `34425e4b4a247d4cbc3732f16fb07ba7b755bbcad781692fde5a8188ab6df896` |
| [BJY23] | A. Belovs, S. Jeffery, D. Yolcu, *Taming Quantum Time Complexity*, [arXiv:2311.15873v3](https://arxiv.org/abs/2311.15873v3), 81 pages | `~/TEX/TRIANGLE_LOWER/belovs-taming.pdf` | `d5a4ec66024540dc407148de06a6342932e3fcb368bb7f46eb0ea9c2478e2624` |
| [LLL24] | G. Li, L. Li, J. Luo, *Recovering the original simplicity: succinct and deterministic quantum algorithm for the welded tree problem*, [arXiv:2304.08395](https://arxiv.org/abs/2304.08395), 27 pages | `~/TEX/TRIANGLE_LOWER/tmp/pdfs/lilluo/lilluo.pdf` | `dde6146047ad82b625dd1967d98c3d8151decf004fb59d3fa08d19012e942bfb` |
| [WT26] | the lower-bound paper, §1 (printed p. 2), the `O(n · 2^{n/3})` pathfinding sketch | see `FORMALIZATION_PLAN.md` | as there |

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

The primary model is the **adjacency list** of milestone WT9: an algorithm is a library
`QAlg (Label n × Fin 3) (Option (Label n)) O W`, run by `QAlg.state` with the swap oracle on the table `adjOf F`.
Port `j` of `v` holds the `j`-th element of `nbrSet F v` in increasing label order, and `none` past the degree. This
is the weakest of the three models (it reveals no colors), it is the oracle of [Bel24, §2.3] up to one port per query,
and the transfers of §3.7 carry the bounds to the other two models.

Success is judged on every valid instance: for every `F` and `e` with `IsWeldedTrees n F 0 e`, as in the worst-case
lower bounds `query_lower_bound_worstCase_*`. The algorithm, its workspace and its query count are fixed before `F`
and `e`. The height is `n ≥ 1`. At height `0` a valid instance may join the roots by two parallel edges, which the
neighbor-set table collapses, and the exit is the unique other root only for `n ≥ 1`. The probability threshold is
`2/3`.

### Exit finding

```lean
theorem exit_finding (hn : 1 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (Label n) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun l => l = e) (A.state (adjOf F) (exitBudget n))
```

Here `exitBudget n = 7680 (n + 1) + 6 ≤ 10⁴ (n + 1)`; the count is derived in §3.5.

### Pathfinding

```lean
theorem path_finding (hn : 1 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsWalk F 0 p e) (A.state (adjOf F) (pathBudget n))
```

Here `pathBudget n` is an explicit natural number with `(pathBudget n : ℝ) ≤ 10⁴ (n + 1) · 2^{n/3}`, a real power, as
in the lower bound (§3.6). The success notion is the lower bound's: `IsWalk` on label-only outputs. The output is in
fact a shortest path, with `2n + 1` labels; an optional strengthening records this (`p.length = 2n + 1` and `p.Nodup`).

### Other oracle models and tightness

- **Word-XOR (the paper's oracle):** `adjacency_simulation` turns each adjacency-list algorithm into a word-XOR
  algorithm with `6q` queries and the same success on every `F`. So exit finding takes `6 · exitBudget n` and
  pathfinding `6 · pathBudget n` word-XOR queries on every valid instance.
- **Value oracle** (`Function.uncurry F`): a new simulation, case `k = 3` of G2 in §4, turns each adjacency-list
  algorithm into a value-oracle algorithm with `6q` queries. An adjacency answer is a fixed function of the three
  values `F v α`.
- **Tightness:** for each model, two statements with the same success notion (`2/3` on every valid instance). The
  lower bound is `query_lower_bound_worstCase_*`: `q ≥ c (2^n/(n + 1))^{1/3}` for `n ≥ 16` and `q ≥ 1`. The upper bound
  is an algorithm with at most `C (n + 1) 2^{n/3}` queries, where `C = 10⁴`, or `6 · 10⁴` for the word-XOR and value
  models. Optional: a minimum-query-complexity wrapper. The upper bound gives its nonemptiness; the two-exit argument
  recorded in `FORMALIZATION_PLAN.md` (milestone WT9) excludes zero-query success.

## 3. The mathematics

### 3.1 Valid instances as layered graphs

Fix `n ≥ 1` and `F`, `e` with `IsWeldedTrees n F 0 e`, and its column function `col`. Every fact below follows from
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
  adjacency list this is `adjOf F (u, 1) ≠ none ∧ adjOf F (u, 2) = none`, three queries in all.
- **Trees.** For `1 ≤ c ≤ n` a vertex of column `c` has exactly one neighbor in column `c − 1`, its parent. For
  `n + 1 ≤ c ≤ 2n` it has exactly one in column `c + 1`, its parent toward the exit. So a nonbacktracking walk (never
  return to the previous label) of length `n` from `0` ends in column `n`. One from `e` ends in column `n + 1`.
  Choosing at each step one of the two non-parent neighbors by a bit gives bijections between `{0,1}^n` and the
  columns `n` and `n + 1`.
- **The weld.** Each vertex of column `n` has two neighbors in column `n + 1`, and each vertex of column `n + 1` two
  in column `n`. Double counting gives `|N(S) ∩ S_{n+1}| ≥ |S|` for every `S ⊆ S_n` (Hall's condition).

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
was `0`. The catalyst norms were `1.25, 2.94, 3.50, 5.75, 5.75, 8.56, 8.00`, below the bound.

### 3.3 From a transducer to an algorithm ([BJY23, Theorem 5.5])

Let `S` be a unitary on `H ⊕ L`, and suppose a basis-state predicate (the privacy flag) separates `H` from `L`. If
`S (ξ ⊕ v) = τ ⊕ v` with `ξ, τ ∈ H` and `v ∈ L`, the following algorithm ends within `2‖v‖/√K` of `|0⟩_K ⊗ τ`. Put a
clock register of size `K` into the uniform superposition. For `t = 0, …, K − 1`, apply `S` controlled on clock value
`t`, then increment the clock on the private part. Finally undo the uniform superposition. The proof perturbs the
start by `‖v‖/√K` (adding the catalyst on clock value `0`), runs exactly, and perturbs back; unitarity carries the two
errors to the end. The minimal catalyst of Theorem 5.1 is never needed: any catalyst works, here the explicit `v` of
§3.2. In Lean it is a routine-level theorem. If a routine `R` of length `c` realizes `S_x` for every input `x`, the
algorithm is a routine of length `K · c` built from `QRoutine.control` (same length) and free basis permutations.

### 3.4 The walk with adjacency-list queries

**Encoding** (diffuse and shift, [Bel24, §2.2]). The walk register is `Option (Label n) × Option (Label n)`. The edge
`{u, w}` with `u ∈ A`, `w ∈ B` is `|u⟩|w⟩`; the dangling edge `ss′` is `|0⟩|⊥⟩`, and `t′t` is `|⊥⟩|e⟩`.

**Operators.** The diffusion `D` reflects, on the second register controlled by the first label `u`, about the unit
vector `φ_u`. Up to normalization, `φ_u` is `∑_{w ∈ nbrSet F u} |w⟩`, plus `√W₀ |⊥⟩` if `u = 0`, plus
`√W_{2n+2} |⊥⟩` if `u` is the exit. `D` is the identity when the first register is `⊥` or `u` has no neighbor. The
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

The exit test inside `φ_u` uses the same three answers (§3.1). So `D` costs `6` queries, a walk step `−U_reg` costs
`12`, and its controlled version also `12`. It is the routine pattern of `WordSim.block` (gather, act, ungather), with
a general controlled unitary in place of the swap and the library's swap oracle in place of the word-XOR oracle.

### 3.5 Exit finding

**One trial.**
- Run §3.3 with `S = −U_reg`, `ξ = |0⟩|⊥⟩` and the catalyst of §3.2, which has `‖v‖² ≤ 5(n + 1)`.
- With `K = 320(n + 1)` the final state is within `2 √(5/320) = 1/4` of `|0⟩_K ⊗ (±|⊥⟩|e⟩)`.
- Measuring the second label register gives `e` with probability at least `(3/4)² = 9/16`.
- The trial makes `12 K = 3840(n + 1)` queries.

**Verification and repetition.**
- A trial's output is accepted only if the three-query exit test of §3.1 holds; on valid instances a verified output is
  always `e`.
- `firstOf` (`Quantum/FirstOf.lean`) runs two verified trials and returns the first verified output. Its failure
  probability is at most `(7/16)² = 49/256`, by `pr_firstOf_none` and the zero probability of a wrong verified output.
- The readout maps `none` to `0`. The success probability is `≥ 207/256 ≥ 2/3`, with `exitBudget n = 2(3840(n + 1) + 3)`
  queries.

### 3.6 Pathfinding

**Stage 0.** Find the exit `e` (§3.5); its output is `Option (Label n)`.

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

**Stage 3.** Recompute the walk `r` and the matching stored leaf (`3(n + 1)` queries, G1), and output the labels of the
left walk, then `y_r`, then the right walk reversed, ending at `e`. This is a walk from `0` to `e` with `2n + 1` labels
(§3.1).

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

New generic work (library candidates, prototyped here):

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

Each milestone has a statement review (statements with `sorry`, a Codex review, owner acceptance), then a proof loop.

### UB0. Freeze the endpoint contracts

- **Statements:** the endpoint statements of §2: `exit_finding`, `path_finding`, the word-XOR and value transfers, and
  the tightness pairs.
- **Budgets:** the definitions `exitBudget` and `pathBudget`, with their real bounds.
- **Acceptance:** an owner decision on the open choices of §8.

### UB1. Transducers (T)

- **Statement:** the routine-level Theorem 5.5 with an arbitrary catalyst.
- **Tests:** a finite example, for instance the two-dimensional transducer of [BJY23, Example 5.3].

### UB2. Query gadgets and derived oracles (G0–G2)

- **Statements:** G0, G1 and G2.
- **Corollary:** the value-oracle simulation of adjacency queries.
- **Regression:** `exists_wordSim` restated as a corollary of the general construction, if that is cheap.

### UB3. Valid instances as layered graphs

All of §3.1: no parallel edges at positive height; column and layer sizes; degrees; the characterization of the exit;
nonbacktracking walks and their bijections with bit strings; Hall's condition for the weld.

### UB4. Belovs's transduction

- **The abstract space:** the extended graph on `ℂ^{E ∪ E′}` for a valid instance, the star states, `R_A`, `R_B`.
- **The identity:** the table of `C_k`, the catalysts, the four membership and orthogonality facts, and the exact
  identity `−U(|s⟩ + v) = (−1)^{n+1}|t⟩ + v`.
- **The bound:** `‖v‖² ≤ 5(n + 1)`.
- **Tests:** exact checks at heights `1` and `2` in the examples driver.

### UB5. The walk in the query model, and exit finding

- **The register walk:** the encoding of §3.4 and the isometric embedding of `ℂ^{E ∪ E′}`; `U_reg = U` on its image.
- **The routine:** `D` as a G0 routine (6 queries) and the controlled walk step (12 queries).
- **The theorem:** UB1 applied with the UB4 catalyst; verification, `firstOf`, and `exit_finding`.

### UB6. Pathfinding

- **Stages:** stages 1–3 of §3.6, with G1 and G2; the derived marked oracle; the count of marked strings; `searchAlg`
  and `firstOf`.
- **Assembly:** `Realizes.bind` with exit finding, the assembled walk and its validity, and `path_finding` with
  `pathBudget`.

### UB7. Transfers and tightness

The word-XOR and value-oracle versions, and the tightness pairs. Optional: the minimum-query-complexity wrapper, and
the shortest-path strengthening.

### UB8. Completion

- **Documents:** `UPPER_BOUND_CORRESPONDENCE.md`, mapping each statement to [Bel24], [BJY23] and [WT26, §1] with
  changes of statement and proof.
- **Drivers:** the axiom driver audits the new modules; the endpoints driver restates the endpoints in full; the
  examples driver adds small instances: the transduction at heights `1` and `2`, the exit test, a nonbacktracking walk,
  and the marked count.
- **README:** the problems table records both bounds.

## 6. Dependency order and repository layout

```text
UB0 → UB1, UB2, UB3
UB3 → UB4
(UB1, UB2, UB4) → UB5
(UB2, UB3, UB5) → UB6
UB6 → UB7 → UB8
```

UB1, UB2 and UB3 are independent and can proceed in parallel. The core is UB4 and UB5. UB4 is pure finite linear
algebra on one instance. UB5 is register engineering, mitigated by proving the walk identity once on the abstract
space and transporting it along an explicit isometry.

```text
QuantumQueryProblems/WeldedTrees/Transducer.lean        T   (generic)
QuantumQueryProblems/WeldedTrees/ReadGadget.lean        G0  (generic)
QuantumQueryProblems/WeldedTrees/DecisionTree.lean      G1, G2 (generic)
QuantumQueryProblems/WeldedTrees/Upper/Layers.lean      UB3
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

- **Register engineering in UB5.** The double-cover encoding, the privacy flag and the clock control are the largest
  Lean effort. They are mitigated by proving the walk identity once on the abstract space and checking the gadget on
  basis states, as `WordSim` did.
- **Unitarity on every input.** All gadgets must be unitary for every table, valid or not. They are: queries are
  permutations, and the controlled reflections are unitary for every set of answers.
- **Positive height.** The adjacency-list model needs `n ≥ 1` (§2). The tightness statements live at `n ≥ 16`, where
  both bounds apply.
- **Constants.** They are explicit but large (`10⁴`), inherited from `K = 320(n + 1)` and the search budget, and are not
  optimized.

Decisions for the owner:

1. **Primary oracle model:** the adjacency list (recommended, as in [Bel24] and WT9), with transfers to word-XOR and
   value; or state the primary results in the word-XOR model.
2. **Success notion:** `2/3` on every valid instance of height `n ≥ 1` (recommended); and whether to add the
   shortest-path strengthening.
3. **Scope:** exit finding, pathfinding, transfers and tightness (recommended). Optional: the minimum-query-complexity
   wrapper, now meaningful in both directions.
4. **Placement of T, G0, G1, G2:** in this repository first, as `WordOracle` was (recommended), or as library pull
   requests before UB5 and UB6.
5. **Out of scope** unless requested: [Bel24] §3 and §5 beyond welded trees; [BJY23] beyond Theorem 5.5; the spectral
   analysis of [LLL24]; the continuous-time walk of Childs et al.
