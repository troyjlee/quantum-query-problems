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
| Welded trees pathfinding | `WeldedTrees` | **Lower bound** `Ω((N/n)^{1/3})`, `N = 2^n`, for finding a path from the entrance to the exit of a welded trees graph of height `n`, from Carolan, Childs, Coudron, Gilani, Miloschewsky and Podder, *Algorithmic Wave-Particle Duality: Pathfinding in Welded Trees is Hard*. The algorithm makes `q ≥ 1` queries to the paper's neighbor oracle (one query XORs a whole neighbor label into a word register), on any finite workspace; the input is drawn from the hard distribution `D_sing` (random labels and random edge permutations, conditioned on a weld that is a single cycle), fixed before the algorithm; success means outputting an entrance–exit walk. Theorem 4.1: for every `n ≥ 16` and `2 ≤ ℓ ≤ n − 4`, the average success is at most `10¹² (q/2^{n−ℓ} + q²/2^ℓ + n q³/2^n)` for walks with the color of each edge (`QuantumQueryProblems.WeldedTrees.theorem_4_1_explicit`) and `2·10¹⁵` times the same for walks given by their labels only (`theorem_4_1_labels_explicit`). Theorem 1.1 (`ℓ = ⌊2n/3⌋`): at most `6·10¹⁵ (q/2^{n/3} + n q³/2^n)` for label-only walks (`theorem_1_1_explicit`); hence success `2/3` on average, or on every valid labelled welded trees graph, needs `(2^n/(n + 1))^{1/3}/(18·10¹⁵)` queries (`query_lower_bound_explicit`, `query_lower_bound_worstCase_explicit`). The paper's forms, with an unnamed constant and even `n`, follow (`theorem_4_1`, `theorem_4_1_labels`, `theorem_1_1`, `query_lower_bound`, `query_lower_bound_worstCase`). Theorem 1.1 and its average- and worst-case query bounds also hold for value queries to the table of neighbor labels (constants `48·10¹⁵` and `1/(36·10¹⁵)`: `theorem_1_1_value`, `query_lower_bound_value`, `query_lower_bound_worstCase_value`) and to the adjacency list with neighbors in increasing label order (`1296·10¹⁵` and `1/(108·10¹⁵)`: `theorem_1_1_adjacency`, `query_lower_bound_adjacency`, `query_lower_bound_worstCase_adjacency`), through exact simulations by `2` and `6` word queries per query (the paper notes that a bound with colors implies one for adjacency lists). The proof uses the vendored compressed permutation oracle formalization below. Correspondence with the paper: [`docs/welded-trees/PAPER_CORRESPONDENCE.md`](docs/welded-trees/PAPER_CORRESPONDENCE.md). |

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

## Vendored code

`vendor/kim-cpo/` holds part of Sunyeop Kim's Lean formalization of compressed permutation
oracles (*Improved Soundness for Compressed Permutation Oracles*, IACR ePrint 2026/2135; upstream
commit `5bf7e7a`, MIT license), with the part of the Etingof representation theory formalization
it uses (Apache License 2.0), ported to this toolchain. It provides the per-query estimate for the
compression isometry used by the welded trees work, and is built as the library targets
`QuantumOracle` and `RepresentationTheory` with upstream's module names. The licenses, notices and
provenance are kept in that directory (`README.md`, `THIRD_PARTY_NOTICES.md`), every change made
by the port is listed in `PORT_CHANGES.md`, and `QuantumQueryProblems/Test/KimOracleAxioms.lean`
audits its axioms.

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
