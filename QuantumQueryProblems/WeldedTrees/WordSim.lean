import QuantumQueryProblems.WeldedTrees.WordOracle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Simulating value queries by word-XOR queries (WT9)

An algorithm of the library's standard model makes value queries `|i, ⊥⟩ ↔ |i, y i⟩` (the swap
oracle `oracleMap`, run by `QAlg.state`) to an input `y : ι' → σ`. Suppose every value `y i` is a
fixed function of `k` word answers of another input `x : ι → Hot κ`: `y i = d i (x (e i 0), …,
x (e i (k − 1)))`. Then each value query can be simulated by `2k` word-XOR queries to `x`: `k`
queries compute the answers `x (e i j)` into zeroed scratch words, a basis permutation swaps
`d i (answers)` into the value answer register, and `k` more queries uncompute the scratch words.

`exists_wordSim` states this for an arbitrary algorithm `A`: one algorithm `B` (on a larger finite
workspace, built from `A`, `e` and `d` before any input is fixed) whose output after `2kq` word
queries to `x` is distributed exactly as the output of `A` after `q` value queries to `y`, for
every `q`, every `x` and every relation on outputs.

The welded trees value oracle (`k = 1`) and adjacency-list oracle (`k = 3`) are instances
(`Lower/OracleModels.lean`). This file is generic: it assumes nothing about welded trees.

## Main statements

* `exists_wordSim`: for `0 < k`, an algorithm `B` with
  `Pr[G(out B after 2kq word queries to x)] = Pr[G(out A after q value queries to y)]`.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

variable {ι κ W : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype W] [DecidableEq W]
variable {ι' σ O : Type} [Fintype ι'] [DecidableEq ι'] [Fintype σ] [DecidableEq σ]

/-- **Value queries by word-XOR queries.** Let `e i j` (`j < k`) be word addresses and `d i` a
decoding, so that the value input read from a word input `x` is `i ↦ d i (j ↦ x (e i j))`. For
`0 < k`, every algorithm `A` making value queries (the library's swap oracle) has a simulation `B`
on a larger finite workspace, independent of the input, such that for every `q`, every word input
`x` and every relation `G` on outputs, `B` after `2kq` word-XOR queries to `x` succeeds with the
probability that `A` after `q` value queries succeeds. -/
theorem exists_wordSim {k : ℕ} (hk : 0 < k) (e : ι' → Fin k → ι) (d : ι' → (Fin k → Hot κ) → σ)
    (A : QAlg ι' σ O W) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (B : QAlg ι (Hot κ) O W'),
      ∀ (q : ℕ) (x : ι → Hot κ) (G : O → Prop) [DecidablePred G],
        wordSuccessProb B (2 * k * q) x G =
          goodProb A.readout G (A.state (fun i => d i fun j => x (e i j)) q) := by
  sorry

end QuantumQueryProblems.WeldedTrees
