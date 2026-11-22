import QuantumQueryProblems.WeldedTrees.Upper.Walk
import QuantumQueryComplexity.Quantum.FirstOf
import QuantumQueryComplexity.Quantum.PostQuery
import QuantumQueryComplexity.Quantum.Padding

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees upper bounds: exit finding (statements of milestone UB5)

Exit finding with `O(n)` adjacency-list queries: §3.5 of `docs/welded-trees/UPPER_BOUND_PLAN.md`.
The transducer algorithm of Belovs, Jeffery and Yolcu [BJY23, Theorem 5.5] (the library's
`exists_transducerRoutine_of_realizes`, milestone UB1) runs the `12`-query walk step `−U_reg` of
`Upper/Walk.lean` on the transduction of milestone UB4.

## One trial

* **The walk.** The clock has `K = clockSize n = 320 (n + 1)` values. The routine of
  `exists_walkRoutine`, on the read gadget's parked sector, realizes `S = −U_reg` for every input;
  on a valid instance of positive height it transduces `|s⟩ = |0, ⊥⟩` into `±|t⟩ = ±|⊥, e⟩` with a
  catalyst of squared norm at most `5 (n + 1)` (`exists_regWalk_transduces`). The transducer
  algorithm makes `12 K` queries, and its final state is within
  `2 √(5 (n + 1)) / √K = 1/4` of `±|0⟩_K ⊗ |⊥, e⟩` (`two_mul_sqrt_div_sqrt_clockSize`).
  Measuring the second walk register then gives `e` with probability at least
  `(1 − 1/4)² = 9/16` (`exists_walkAlg`).
* **Verification.** The output `u` is read again classically: three port queries at `u` (the
  library's `QAlg.postQuery`, with the ports `portAddr n (some u)` of the walk), and `u` is kept
  only if `u ≠ 0` and the answers pass the exit test (`exitCheck`). On a valid instance of positive
  height the check accepts exactly the exit (`exitCheck_adjOf`, from UB3's `exitTest_iff`). A trial
  therefore makes `trialBudget n = 12 K + 3` queries, outputs `some e` with probability at least
  `9/16`, and never outputs a wrong label (`exists_exitTrialOnce`).

## Two trials

The library's `firstOf` runs two trials independently and returns the first output that is not
`none`. It fails with probability at most `(7/16)² = 49/256` (`pr_firstOf_none`) and never returns a
wrong label (`bad_firstOf_le`), so it returns `some e` with probability at least `207/256`, with
`exitBudget n = 2 (12 K + 3) = 7680 (n + 1) + 6` queries (`exists_exitTrial`). This is the
**option-valued law** that pathfinding (milestone UB6) composes with `Realizes.bind`: combining
only the `2/3` of the endpoint with the `8/9` of the search would give `16/27 < 2/3`.

At height `0` the exit of a valid instance is always `1` (`eq_one_of_isWeldedTrees_zero`;
`Label 0` has two elements), and the trial that announces `some 1` without a query, padded to
`exitBudget 0`, satisfies the same law. Height `1` has no valid instance. So `exists_exitTrial`
holds at every height.

The endpoint `exit_finding` of milestone UB0 (`Upper/Main.lean`) follows: read `none` as `0`, and
pad the algorithm with idle queries (the library's `padAlg`) from `exitBudget n` to the headline
count `10⁴ (n + 1)` (`exitBudget_le`); `207/256 ≥ 2/3`.

## Main statements

* `clockSize`, `trialBudget`, `exitBudget`, with `exitBudget_eq` and `exitBudget_le`;
  `two_mul_sqrt_div_sqrt_clockSize` (the error `1/4`).
* `exitCheck`, `exitCheck_adjOf`: the verification of a trial's output.
* `exists_walkAlg`: the transducer algorithm with `12 K` queries, probability `≥ 9/16` of `e`.
* `exists_exitTrialOnce`: one verified trial.
* `exists_exitTrial`: two verified trials, at every height.

## Status

Milestone UB5: statements for review; the proofs are `sorry`.
-/

namespace QuantumQueryProblems.WeldedTrees.Upper

open QuantumQueryProblems.WeldedTrees QuantumQueryComplexity

variable {n : ℕ}

/-! ### Budgets -/

/-- **The clock size** `K = 320 (n + 1)` of the transducer algorithm. -/
def clockSize (n : ℕ) : ℕ := 320 * (n + 1)

/-- **The queries of one trial**: `12` per clock value for the walk, then `3` to verify. -/
def trialBudget (n : ℕ) : ℕ := 12 * clockSize n + 3

/-- **The queries of exit finding**: two trials. -/
def exitBudget (n : ℕ) : ℕ := 2 * trialBudget n

/-- `exitBudget n = 7680 (n + 1) + 6`. -/
theorem exitBudget_eq (n : ℕ) : exitBudget n = 7680 * (n + 1) + 6 := by
  sorry

/-- The budget is below the headline count `10⁴ (n + 1)` of `exit_finding`. -/
theorem exitBudget_le (n : ℕ) : exitBudget n ≤ 10 ^ 4 * (n + 1) := by
  sorry

/-- **The error of the transducer algorithm** with a catalyst of squared norm `5 (n + 1)`:
`2 √(5 (n + 1)) / √K = 1/4`. -/
theorem two_mul_sqrt_div_sqrt_clockSize (n : ℕ) :
    2 * Real.sqrt (5 * (n + 1)) / Real.sqrt (clockSize n) = 1 / 4 := by
  sorry

/-! ### Verification -/

/-- **The verification of a trial's output `u`** from the three port answers `s` at `u`: keep `u`
if `u ≠ 0` and the answers pass the exit test, and return `none` otherwise. It is applied to the
answers of three completed reads at `u` (`QAlg.postQuery` with the ports `portAddr n (some u)`). -/
def exitCheck (u : Label n) (s : ReadScratch (Option (Label n)) 3) : Option (Label n) :=
  if u ≠ 0 ∧ ExitPorts s then some u else none

/-- **The check accepts exactly the exit** on a valid instance of positive height. -/
theorem exitCheck_adjOf {F : Label n → Color → Label n} {e : Label n} (hn : 1 ≤ n)
    (hF : IsWeldedTrees n F 0 e) (u : Label n) :
    exitCheck u (readAnswers (portAddr n) (adjOf F) (some u)) = if u = e then some e else none := by
  sorry

/-! ### Exit finding -/

/-- **The transducer algorithm**: at positive height, one algorithm, fixed before the input, with
`12 K` queries outputs the exit of every valid instance with probability at least `9/16`. -/
theorem exists_walkAlg (hn : 1 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (Label n) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        9 / 16 ≤ A.prob (adjOf F) (12 * clockSize n) e := by
  sorry

/-- **One verified trial**: at positive height, a trial with `trialBudget n` queries outputs
`some e` with probability at least `9/16` on every valid instance, and never a wrong label. -/
theorem exists_exitTrialOnce (hn : 1 ≤ n) :
    ∃ T : OTrial (Label n × Fin 3) (Option (Label n)) (Label n), T.q = trialBudget n ∧
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        9 / 16 ≤ T.pr (adjOf F) (some e) ∧ ∀ u, u ≠ e → T.pr (adjOf F) (some u) = 0 := by
  sorry

/-- At height `0` the exit of a valid instance is `1`. -/
theorem eq_one_of_isWeldedTrees_zero {F : Label 0 → Color → Label 0} {e : Label 0}
    (hF : IsWeldedTrees 0 F 0 e) : e = 1 := by
  sorry

/-- **Exit finding, the option-valued law**: at every height, a trial with `exitBudget n` queries
outputs `some e` with probability at least `207/256` on every valid instance, and never a wrong
label. -/
theorem exists_exitTrial (n : ℕ) :
    ∃ T : OTrial (Label n × Fin 3) (Option (Label n)) (Label n), T.q = exitBudget n ∧
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        207 / 256 ≤ T.pr (adjOf F) (some e) ∧ ∀ u, u ≠ e → T.pr (adjOf F) (some u) = 0 := by
  sorry

end QuantumQueryProblems.WeldedTrees.Upper
