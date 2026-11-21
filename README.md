# Quantum query problems in Lean

Formalized quantum query bounds for specific problems, built on the
[`QuantumQueryComplexity`](https://github.com/troyjlee/quantum-query-complexity) library.
The library provides the reusable methods: query algorithms and oracles, adversary and
polynomial bounds, joint states, transfer and comparison of computations, and conditional
resampling. This repository holds the problem-specific arguments, organized by problem, with
upper and lower bounds side by side.

## Problems

| Problem | Library target | Results |
| --- | --- | --- |
| Triangle finding | `Triangle` | **Lower bound** `Ω(N^{13/12})`, from Cornelissen, Gilani and Zhou, *A Quantum Lower Bound for Triangle Finding*: `QuantumQueryProblems.Triangle.Lower.theorem_5_1` (planted triangles in a host graph, with `C₀ = 1`, `C₁ = 2200`) and `QuantumQueryProblems.Triangle.Lower.theorem_1_1` (`N^{13/12}/50000 ≤ t` for `N ≥ 3·10⁸`, unordered adjacency model; `theorem_1_1_std` for the value oracle). **Detection** (the decision version, stated in that paper without proof), via the search-to-decision reduction of Cornelissen, Gilani and Patro: `QuantumQueryProblems.Triangle.Lower.detection_lower` (`N^{13/12}/(2·10¹⁶) ≤ t` for `N ≥ 3·10⁸`, two-sided bounded error; `detection_lower_std` for the value oracle). Correspondence with the paper: [`docs/triangle/PAPER_CORRESPONDENCE.md`](docs/triangle/PAPER_CORRESPONDENCE.md). |
| k-distinctness | `KDistinctness` | **Lower bounds for k-distinctness search**, from Belovs, *Tight Quantum Lower Bound for k-Distinctness*. Theorem 6.16: for `k ≥ 2`, `n ≥ (8k)^{3k}` and alphabet `Z_q` with `q ≥ n²`, success `2/3` on every input with exactly one `k`-subset of equal elements needs `n^β/(k·2^{k+3})^{k+1}` phase queries, `β = (3·2^{k−2}−1)/(2^k−1) = 3/4 − 1/(4(2^k−1))` (`QuantumQueryProblems.KDistinctness.Lower.theorem_6_16_zq`; `theorem_6_16_std` for the value oracle, with an extra factor `2`), also when the numbers of `ℓ`-tuples of equal elements are known (`theorem_6_16_profile_zq` and variants). Element Distinctness (`k = 2`), Theorem 6.10: for `n ≥ 2` and alphabet `Z_q` with `q ≥ n²`, `t` queries find the unique pair of equal elements with average success `σ`, `√σ ≤ (8 + 6 t^{3/2})/n` with the phase oracle (`QuantumQueryProblems.KDistinctness.Lower.theorem_6_10_zq`) and `√σ ≤ (8 + 17 t^{3/2})/n` with the value oracle (`theorem_6_10_std`); success `2/3` on every such input needs `n^{2/3}/6` phase or `n^{2/3}/12` value queries for `n ≥ 30` (`theorem_6_10_zq_two_thirds`, `theorem_6_10_std_two_thirds`). Correspondence with the paper: [`docs/kdistinctness/PAPER_CORRESPONDENCE.md`](docs/kdistinctness/PAPER_CORRESPONDENCE.md). |
| Graph collision | `GraphCollision` | **Upper bound** `Õ(n^{11/17})` and **lower bound** `Ω(√(n log n))`, from Cornelissen, Gilani, Kintali, Le Gall, Patro and Zhou, *Breaking the quantum barriers for Graph Collision*. Theorem 1.1: for every known graph `G` on a finite vertex type with `n` vertices and every `ε > 0`, some algorithm on a finite workspace, chosen before the input, decides graph collision with error at most `ε` on every input with `⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉` value queries (`QuantumQueryProblems.GraphCollision.Upper.theorem_1_1`); hence `Q₂ ≤ 3·10³⁹ n^{11/17} (1 + ln(n + 1))²⁰` for every `n` (`theorem_1_1_real`), twice the budget with XOR queries (`theorem_1_1_xor`), and error `n^{-a}` with `⌈10³⁹ (a + 1) n^{11/17} (1 + ln(n + 1))²¹⌉` queries (`theorem_1_1_high_probability`). Theorem 1.2: for every `n ≥ 2^41`, the fixed graph `hardGraph n` on `Fin n` requires `√(n ln n)/30000` value queries (`QuantumQueryProblems.GraphCollision.Lower.theorem_1_2`) or `√(n ln n)/60000` XOR queries (`theorem_1_2_xor`). Theorem 6.1: the incidence graph `G_q` over any finite field of order `q ≥ 2^20` requires `q√(ln q)/5000` value queries (`theorem_6_1`) or `q√(ln q)/10000` XOR queries (`theorem_6_1_xor`). The lower bounds are decision bounds with error at most `1/3` on every input, for every finite workspace, with query-complexity corollaries in both oracle models. Correspondence with the paper: [`docs/graph-collision/PAPER_CORRESPONDENCE.md`](docs/graph-collision/PAPER_CORRESPONDENCE.md). |
| Minimum cut | `MinimumCut` | **Lower bounds** `Ω(n^{3/2}√τ)`, from Apers and Lee, *Quantum complexity of minimum cut*. Theorem 29: for `1 ≤ τ < n`, on a family of graphs with `7b` vertices (`b = 4⌈n/4⌉`), at least `6n²` edges and weights `1` and `τ`, computing the minimum cut value or returning a minimum-cut shore with error at most `1/3` needs `n√(nτ)/250` queries in the ordered adjacency array model (`QuantumQueryProblems.MinimumCut.Lower.theorem_29_value`, `theorem_29_shore`, with the query-complexity form `theorem_29_value_qQuery`), and listing the edges of an `α`-approximate minimum cut needs `n√(nτ/α)/1000` queries for `α ≥ 1` and `16α ≤ nτ` (`theorem_29_edges`). Corollary 31: the same bounds in the adjacency array model for algorithms correct for every neighbour order (`corollary_31_array_*`) and in the adjacency matrix model, there without the paper's `log n` loss (`matrix_*_lower`; the paper's form `corollary_31_matrix_*`). Theorem 27 (exact counting, `√(Nk)/102`) and Lemma 28 (support recovery, `√(Nk)/278`) are proved with explicit adversary matrices (`theorem_27`, `lemma_28`). Every bound on an algorithm holds for every finite workspace and every encoding of the weights, in the library's value oracle; for the paper's XOR and modular-addition oracles (the library's additive oracle) the same bounds hold with the constants doubled, `n√(nτ)/500` and `n√(nτ/α)/2000` (`QuantumQueryProblems.MinimumCut.Lower.theorem_29_*_add`, `corollary_31_*_add`, `matrix_*_add`). The query-complexity forms assume that the reading determines the graph: in the matrix model the encoding tells weight `0` from weight `τ` (`hcode`, `hbin`), and with the paper's array oracle it names the neighbour and the public degrees cover the true ones (`henc`, `hd`). **Upper bound**: Theorem 19, in the library's value oracle, for graphs with `n ≥ 2` vertices whose positive weights have ratio at most `τ ≥ 1`, one algorithm returns the minimum cut value and a minimum-cut shore with error at most `1/4` within the smaller of an explicit `Õ(n^{3/2}√τ)` budget and `n(n − 1)/2` matrix queries, or of an explicit budget, `Õ(√(mnτ))` for `m ≥ 1`, and `n + 2m` array queries for every neighbour order and a public number `m` of edges (`QuantumQueryProblems.MinimumCut.Upper.theorem_19_matrix`, `Upper.theorem_19_array`; with no query when `m = 0`, `Upper.theorem_19_array_zero`), and also the edges of that cut (`Upper.theorem_19_matrix_edges`, `Upper.theorem_19_array_edges`); it composes FindMinStar, the cut sparsifier and LearnContraction as in Algorithm 6 with the threshold of line 5 corrected to `1 + 3/100` (Theorem 17, `Upper.theorem_17`, `Upper.theorem_17_exact`). The budgets are bounded by closed forms with explicit constants, `470000 n^{3/2}√τ + 5.5·10¹⁰ n^{3/2} λ⁴(8 + log₂ λ)²` with `λ = log₂ n + 3` (matrix) and `1.7·10⁶ √(mnτ) + 1.2·10¹¹ √(mn) μ⁴(9 + log₂ μ)²` with `μ = log₂ n + 4` (array, `m ≥ 1`), and Theorem 19 is restated through them (`Upper.mcBudgetMatrix_le_closed`, `Upper.mcBudgetArray_le_closed`, `Upper.theorem_19_matrix_closed` and its companions). For the paper's additive oracles, in the library's additive model (whose registers have an idle and a blank state), Theorem 19 holds at twice the budget for the XOR matrix oracle and four times for the array slot oracle with public degrees (`Upper.theorem_19_matrix_add`, `Upper.theorem_19_array_add` and their `_edges` forms); on the paper's literal registers the same cost follows from a two-query gadget checked in Lean (`Upper.paperQuery_gadget`), whose assembly is not formalized. Its parts: Lemma 2, for `0 ≤ η < 1`, contracting the atoms of the near-minimum non-star cuts of a graph with weights at most `τ` leaves weight at most `68τn/(1 − η)²` (`QuantumQueryProblems.MinimumCut.Upper.lemma_2`), with Claim 15 in the paper's integer form (`Upper.claim_15`); bounded enumeration (Theorem 11) with `⌊8192(1 + 8√(N(t+1)))⌋` queries at error `1/16`, no logarithmic factor (`Upper.exists_enum_alg`, `Upper.theorem_11`); Proposition 14, the edges of a given minimum cut with error `1/16` in `⌊57344 n√(nτ)⌋` matrix or `⌊286720 √(mnτ)⌋` array queries (`Upper.proposition_14_matrix`, `Upper.proposition_14_array`); and the subroutines of Lemma 18 other than the sparsifier: LearnContraction, the extreme weights and FindMinStar, in both models (`Upper.learnContraction_matrix`, `Upper.findMinStar_matrix`, `Upper.findMinStar_array` with `⌊8192(1 + 40√(n(2m + 1)))⌋` array queries, and their companions); and the cut sparsifier (in place of the paper's Theorem 13, by a forest-packing proof): for `0 < ε ≤ 1` and error `0 < δ ≤ 1`, one algorithm returns a `(1 + ε)`-cut sparsifier of the input graph, every cut both ways, as at most `L k (n − 1)` records of edges with power-of-two multiples of their weights, in the adjacency matrix and in the adjacency array with a public number of edges (`Upper.sparsify_matrix`, `Upper.sparsify_array`; on a table of slots `Upper.Sparsifier.sparsifySlots`), with the constant-accuracy instances of milestone U3 (`Upper.sparsify_matrix_u3`, `Upper.sparsify_array_u3`); its parts are the cut-counting step, the canonical forest packing, one sampling round and learning the packing (`Upper.Sparsifier.card_cutProjections_le`, `Upper.Sparsifier.halfSample_allCuts_packing`, `Upper.Sparsifier.learnPacking`). Correspondence with the paper: [`docs/minimum-cut/PAPER_CORRESPONDENCE.md`](docs/minimum-cut/PAPER_CORRESPONDENCE.md). |

## Conventions

- Each problem is one Lake library target, rooted at `QuantumQueryProblems/<Problem>.lean`,
  with its files under `QuantumQueryProblems/<Problem>/`. Lower and upper bounds live in
  `Lower/` and `Upper/`, with namespaces to match.
- Each problem has a paper correspondence under `docs/<problem>/`, which separates changes of
  statement from changes of proof.
- Checks live in `QuantumQueryProblems/Test/`: for each problem, an axiom audit of every
  declaration and its endpoint statements restated in full. The default build compiles them
  (target `QuantumQueryProblemsChecks`), which runs them, and CI also runs each one directly.
- Constants are explicit. Public declarations have docstrings stating their meaning,
  hypotheses and query costs, and they cite the paper result they formalize.
- Proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
- Results that are not specific to one problem belong in the library.
- The library pin (`rev` in `lakefile.toml`, with `lake-manifest.json`) changes only on `main`,
  in a commit of its own that builds every problem, passes every check, and deletes any copies of
  lemmas the library has absorbed. Problem branches do not move the pin; they get it by merging
  `main`. A problem that needs new library code lands the library change first; then the pin
  moves on `main`, and the branch merges `main`.

## Building

The library and Mathlib are pinned in `lakefile.toml` and `lake-manifest.json`, with Lean and
Mathlib at 4.35.0-rc2.

```sh
lake exe cache get
lake build              # all problems
lake build Triangle     # one problem
```

The dependencies are fetched from their GitHub repositories at the pinned revisions; no local
checkout is needed.

## Checking

`lake build` already runs the checks. To run them directly, after `lake build`:

```sh
lake env lean --trust=0 QuantumQueryProblems/Test/TriangleAxioms.lean
lake env lean --trust=0 QuantumQueryProblems/Test/TriangleEndpoints.lean
```

The axiom audit uses the library's `#audit_axioms_of_modules`. It fails if any declaration
depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, including
`sorryAx`. The endpoint check fails if an endpoint statement changes. CI runs the build and every
check in `QuantumQueryProblems/Test/` on each push to `main` and on every pull request.
