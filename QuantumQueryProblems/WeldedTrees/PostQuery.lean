import QuantumQueryProblems.WeldedTrees.WordOracle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Classical queries after an algorithm (WT3)

The verifier of [WT26, Algorithm 3.9] runs a pathfinding algorithm, reads its output, and then
makes further queries chosen classically from that output. `exists_postQuery` realizes any such
post-processing as an actual algorithm of the library's model: from an algorithm `A` run with `q`
word-XOR queries, a list `qs o` of at most `K` queries for each output `o`, and an output map
`out`, it gives an algorithm `A'` on a larger finite workspace that makes `q + K` queries and whose
output is distributed as `out o (answers to qs o)` for `o` distributed as the output of `A`.

The algorithm `A'` is built before any input is fixed: it depends on `A`, `q`, `K`, `qs` and
`out` only, and the same `A'` works for every word-XOR input `x`. Its readout and its post-queries
are coherent functions of the measured basis state of `A`, copied into the extra workspace (by
deferred measurement this is the classical procedure); unused query slots are idle. The queries
are non-adaptive given the output, which covers Algorithm 3.9, its relaxed long-output form and
the color recovery for label-only outputs (`Verifier.lean`).

This file is generic: it assumes nothing about welded trees.

## Main statements

* `exists_postQuery`: the algorithm `A'` with `q + K` queries and
  `Pr[G(out A')] = Pr[G(out o (x(qs o)))]` for every input `x` and relation `G`.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

variable {ι κ W O O' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype W] [DecidableEq W]

/-- **Classical queries after an algorithm.** For an algorithm `A` run with `q` word-XOR queries,
a choice of at most `K` further queries `qs o` for each output `o`, and an output map `out` reading
`o` and the answers, there is an algorithm `A'` (on a larger finite workspace, independent of the
input) that makes `q + K` queries and, for every input `x` and every relation `G` on its outputs,
succeeds with the probability that `out o (x (qs o))` satisfies `G` for the output `o` of `A`. -/
theorem exists_postQuery (A : QAlg ι (Hot κ) O W) (q K : ℕ) (qs : O → List ι)
    (hK : ∀ o, (qs o).length ≤ K) (out : O → List (Hot κ) → O') :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (A' : QAlg ι (Hot κ) O' W'),
      ∀ (x : ι → Hot κ) (G : O' → Prop) [DecidablePred G],
        wordSuccessProb A' (q + K) x G =
          wordSuccessProb A q x (fun o => G (out o ((qs o).map x))) := by
  sorry

end QuantumQueryProblems.WeldedTrees
