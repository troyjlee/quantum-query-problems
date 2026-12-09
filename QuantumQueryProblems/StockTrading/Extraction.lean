import QuantumQueryProblems.StockTrading.RawCorrectness
import QuantumQueryComplexity.Quantum.UniformHasDual

/-!
# Bounded-error quantum query extraction
-/

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.StockTrading

open QuantumQueryComplexity

/-- One raw initializer is a bounded-error query theorem in the library's
native oracle model, not just a statement about an adversary certificate. -/
theorem qQuery_dyadicBest {σ : Type} [Fintype σ] [DecidableEq σ] (H : ℕ)
    (ol cl : σ → Bool) (ov cv : σ → ℤ) :
    (qQueryOn id (dyadicBest H ol cl ov cv) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + 9216 * Real.sqrt (2 ^ H) *
        (24 * Real.sqrt ((H : ℝ) + 1))) := by
  exact qQueryOn_third_le_of_hasDualOn_uniform
    (hasDual_dyadicBest H ol cl ov cv).hasDualOn (by positivity)

/-- A certified adaptive transcript needs just one extraction. -/
theorem DescriptorPlan.qQuery_trace {ι σ D O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D] [DecidableEq O] [Nonempty O]
    {p : DescriptorPlan ι σ D O} {c : ℝ} (h : p.Budget c) (hc : 0 ≤ c) :
    (qQueryOn id p.trace (1 / 3) : ℝ) ≤ uniformExtractionConstant * (1 + c) :=
  qQueryOn_third_le_of_hasDualOn_uniform (p.hasDual_trace h).hasDualOn hc

end QuantumQueryProblems.StockTrading
