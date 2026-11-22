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
| Four-cycle detection | `FourCycle` | **Lower bound** `Ω(N^{19/18})`, from *A superlinear quantum query lower bound for four-cycle detection* (draft of 19 November 2026), Theorem 1: for `N ≥ 10⁴⁵`, deciding whether an `N`-vertex graph contains a four-cycle with error at most `1/3` on every graph needs at least `N^{19/18}/10⁴⁸` XOR queries in the unordered adjacency model (`QuantumQueryProblems.FourCycle.Lower.detection_lower`), or at least `N^{19/18}/(2·10⁴⁸)` value queries (`detection_lower_std`); the same bounds hold when the graph has two public parts of sizes `N/2` and `N − N/2` and at most one four-cycle (`QuantumQueryProblems.FourCycle.Lower.unique_bipartite_detection_lower` and `unique_bipartite_detection_lower_std`). **Upper bound** `O(N^{5/4})` without logarithmic factors, from *A log-free quantum query upper bound for four-cycle detection* (draft of 19 November 2026), Theorem 1: with `K = 8192(1 + √55)`, four-cycle detection on all graphs on `Fin N` has bounded-error query complexity at most `K·2^{1/4}·N^{5/4}` with the value oracle (`QuantumQueryProblems.FourCycle.Upper.detection_upper_std`) and `2K·2^{1/4}·N^{5/4}` with the XOR oracle (`detection_upper`), witnessed by an explicit algorithm (`exists_queryCount_upper`); on any promise whose four-cycle-free members satisfy `∑_v deg(v)² ≤ N D²` (`D ≥ 1`), at most `K·N·√D`, resp. `2K·N·√D` (`detection_upper_rms_std`, `detection_upper_rms`). Both bounds also hold, with the same constants, in the standard XOR model with the pairs of distinct vertices as indices and no idle query or blank answer (`QuantumQueryProblems.FourCycle.Plain.detection_lower_plain`, `detection_upper_plain`, `detection_upper_rms_plain`), whose query counts equal those of the library's XOR model for every nonempty index type (`plainQueryCounts_eq`). The library has its own directory, [`four-cycle/`](four-cycle/), with its plans, its tests and the correspondence with both papers: [`four-cycle/PAPER_CORRESPONDENCE.md`](four-cycle/PAPER_CORRESPONDENCE.md). |

## Conventions

- Each problem is one Lake library target, rooted at `QuantumQueryProblems/<Problem>.lean`,
  with its files under `QuantumQueryProblems/<Problem>/`. Lower and upper bounds live in
  `Lower/` and `Upper/`, with namespaces to match. Four-cycle detection has its own source
  directory, `four-cycle/` (`srcDir` of the `FourCycle` target), with the same module prefix.
- Each problem has a paper correspondence under `docs/<problem>/`, which separates changes of
  statement from changes of proof.
- Checks live in `QuantumQueryProblems/Test/` (for four-cycle detection, in
  `four-cycle/QuantumQueryProblems/FourCycle/Test/`): for each problem, an axiom audit of every
  declaration and its endpoint statements restated in full. The default build compiles them
  (target `QuantumQueryProblemsChecks`), which runs them, and CI also runs each one directly.
- Constants are explicit. Public declarations have docstrings stating their meaning,
  hypotheses and query costs, and they cite the paper result they formalize.
- Proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
- Results that are not specific to one problem belong in the library.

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
lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/Axioms.lean
lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/Endpoints.lean
```

The axiom audit uses the library's `#audit_axioms_of_modules`. It fails if any declaration
depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, including
`sorryAx`. The endpoint check fails if an endpoint statement changes. CI runs the build and every
check in `QuantumQueryProblems/Test/` and `four-cycle/QuantumQueryProblems/FourCycle/Test/` on
each push to `main` and on every pull request.
