import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Public
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Recursion
import QuantumQueryComplexity.Quantum.Simulation

/-!
# Graph collision in `Õ(n^{5/8})` queries

For any known graph on a finite vertex type, `exists_fiveEighths` gives a
fixed-budget quantum algorithm for graph collision. `fiveEighths_real` bounds
its bounded-error query complexity by an explicit constant times
`n^(5/8) (1 + log (n+1))^2101`. The oracle returns the mark on a queried
vertex. `fiveEighths_xor_real` gives the XOR version.

For a prescribed positive error, use `fiveEighths_error` and
`fiveEighthsErrorBudget_le`. For error at most `(n+1)^(-a)`, use `fiveEighths_high_probability` and
`fiveEighthsHighBudget_le`. All statements include the empty graph.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An algorithm on a finite workspace for unrestricted graph collision. -/
theorem exists_fiveEighths :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (fiveEighthsBudget (Fintype.card V))
        id (graphCollision G) (1 / 16) := by
  apply exists_alg_of_double_tests G
  intro H h hn
  exact h.thinTest (card_copySide V false).le (card_copySide V true).le hn

/-- Bounded-error query complexity of graph collision on any finite graph. -/
theorem fiveEighths_boundedErrorQQuery :
    boundedErrorQQuery (graphCollision G) ≤ fiveEighthsBudget (Fintype.card V) := by
  obtain ⟨W, _, _, A, h⟩ := exists_fiveEighths G
  exact qQueryOn_le (h.mono (by norm_num : (1 : ℝ) / 16 ≤ 1 / 3))

/-- **Graph collision in `Õ(n^{5/8})` queries** with an explicit constant
and exponent on the logarithm. -/
theorem fiveEighths_real :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      fiveEighthsConstant * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 8) *
        (1 + Real.log (Fintype.card V + 1)) ^ 2101 :=
  (Nat.cast_le.mpr (fiveEighths_boundedErrorQQuery G)).trans (fiveEighthsBudget_le _)

/-- Converting the algorithm to the XOR oracle costs a factor of two. -/
theorem fiveEighths_xor :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      XorComputesWithErrorOn A (2 * fiveEighthsBudget (Fintype.card V))
        id (graphCollision G) (1 / 16) := by
  obtain ⟨W, _, _, A, h⟩ := exists_fiveEighths G
  exact two_mul_mem_xorQueryCounts_of_std (mem_queryCounts h)

/-- XOR query complexity at the conventional error threshold. -/
theorem fiveEighths_xorQQuery :
    xorQQueryOn id (graphCollision G) (1 / 3) ≤ 2 * fiveEighthsBudget (Fintype.card V) := by
  obtain ⟨W, _, _, A, h⟩ := exists_fiveEighths G
  exact Nat.sInf_le (two_mul_mem_xorQueryCounts_of_std
    (mem_queryCounts (h.mono (by norm_num : (1 : ℝ) / 16 ≤ 1 / 3))))

/-- Real-valued XOR query bound for arbitrary graphs. -/
theorem fiveEighths_xor_real :
    (xorQQueryOn id (graphCollision G) (1 / 3) : ℝ) ≤
      2 * fiveEighthsConstant * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 8) *
        (1 + Real.log (Fintype.card V + 1)) ^ 2101 := by
  refine (Nat.cast_le.mpr (fiveEighths_xorQQuery G)).trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc 2, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (fiveEighthsBudget_le _) (by norm_num)

/-- Amplification to error `2^(-s)` for any positive integer `s`. -/
theorem fiveEighths_amplified {s : ℕ} (hs : 1 ≤ s) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (4 * s * fiveEighthsBudget (Fintype.card V))
        id (graphCollision G) ((1 / 2) ^ s) :=
  exists_alg_amplify (exists_fiveEighths G) hs

/-- For any positive error parameter, the cost grows at most logarithmically
in its reciprocal, as quantified by `fiveEighthsErrorBudget_le`. -/
theorem fiveEighths_error {ε : ℝ} (he : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (fiveEighthsErrorBudget (Fintype.card V) ε)
        id (graphCollision G) ε := by
  obtain ⟨W, fW, dW, A, h⟩ := fiveEighths_amplified G
    (Nat.succ_pos ⌈2 * Real.log (1 / ε)⌉₊)
  exact ⟨W, fW, dW, A, h.mono (amplification_error he)⟩

/-- Graph collision with inverse polynomial error. Its explicit query cost
is bounded in `fiveEighthsHighBudget_le`. -/
theorem fiveEighths_high_probability (a : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (fiveEighthsHighBudget (Fintype.card V) a)
        id (graphCollision G) ((Fintype.card V + 1 : ℝ) ^ (-(a : ℝ))) := by
  have hs : 1 ≤ (a + 1) * levelN (Fintype.card V) :=
    Nat.mul_pos (Nat.succ_pos _) (levelN_pos _)
  obtain ⟨W, fW, dW, A, h⟩ := fiveEighths_amplified G hs
  exact ⟨W, fW, dW, A, h.mono (amplification_error_le _ _)⟩

end QuantumQueryProblems.GraphCollision.Upper
