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
| Triangle finding | `Triangle` | **Lower bound** `Ω(N^{13/12})`, from Cornelissen, Gilani and Zhou, *A Quantum Lower Bound for Triangle Finding*: `QuantumQueryProblems.Triangle.Lower.theorem_5_1` (planted triangles in a host graph, with `C₀ = 1`, `C₁ = 2200`) and `QuantumQueryProblems.Triangle.Lower.theorem_1_1` (`N^{13/12}/50000 ≤ t` for `N ≥ 3·10⁸`, unordered adjacency model; `theorem_1_1_std` for the value oracle). |

## Conventions

- Each problem is one Lake library target, rooted at `QuantumQueryProblems/<Problem>.lean`,
  with its files under `QuantumQueryProblems/<Problem>/`. Lower and upper bounds live in
  `Lower/` and `Upper/`, with namespaces to match.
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
