import QuantumQueryProblems.FourCycle.Lower.StarAverages
import QuantumQueryProblems.FourCycle.Quadratic.SecondOrder

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The standing hypotheses of [Ta, §5] for the four-star operators

For the rectangle-free law `μ = negCB n q` and a rectangle `C`, the four-star operator
`H_C = ∑ⱼ h_C(j) Dⱼ` (`rectOp n q C = (negDist n q).varOp (hC C)`) satisfies the hypotheses
`InteractionBound` of `Quadratic.SecondOrder` (`interactionBound_hC`) with

* `wmax = 4n` (`sum_hC`), and weights `0 ≤ h_C(j) ≤ 2` (`hC_nonneg`, `hC_le_two`, the bound
  `wⱼ ≤ 2` of (17) and (18));
* `G` the event that every vertex has degree at most `D = dThr n q = ⌈4np⌉`, and `b` any bound on
  its failure probability `μ(max_w deg_x(w) > D)` (for instance `2n·exp(−c₀ np)`, by
  `negDist_probOf_maxDegIn_gt`);
* `d = 6D²` (`sum_hC_interact_le`), with `6D² ≤ 4n` and `6pD² ≤ 2/5` when `np ≥ 1` and
  `1000 n² p³ ≤ 1` (`six_mul_dThr_sq_le`, `six_mul_p_mul_dThr_sq_le`).

These are the hypotheses with which `rectAvg_move` applies the library's Lemma 4.6. Every
partial sum of the stars of `C`, with weights between `0` and `h_C`, inherits them
(`InteractionBound.mono`).
-/

namespace QuantumQueryProblems.FourCycle.Quadratic

open QuantumQueryComplexity Finset

variable {n : ℕ} {q : Density}

/-- **The hypotheses of [Ta, §5] for `H_C`.** If `np ≥ 1`, `1000 n² p³ ≤ 1` and
`μ(max_w deg_x(w) > D) ≤ b` with `D = dThr n q`, then for every rectangle `C` the weights `h_C`
satisfy `InteractionBound` with `wmax = 4n`, the event "every degree is at most `D`", the bound
`b` and `d = 6D²`. -/
theorem interactionBound_hC (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {b : ℝ} (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b)
    (C : Rect (Fin n) (Fin n)) :
    InteractionBound (negCB n q) (hC C) (4 * n) (fun x => maxDegIn x ≤ dThr n q) b
      (6 * (dThr n q : ℝ) ^ 2) where
  weight_nonneg := hC_nonneg C
  sum_weight_le := (sum_hC C).le
  prob_le := by
    rw [FinDist.prob_filter_eq_probOf _ (fun x => ¬ maxDegIn x ≤ dThr n q)]
    refine le_of_eq_of_le ?_ hb
    unfold FinDist.probOf
    simp only [not_le]
    rfl
  interact_le i x hx := sum_hC_interact_le q hx C i
  d_nonneg := by positivity
  d_le := six_mul_dThr_sq_le h1 h2
  p_mul_d_le := by
    have := six_mul_p_mul_dThr_sq_le h1 h2
    change q.p * (6 * (dThr n q : ℝ) ^ 2) ≤ 2 / 5
    linarith

end QuantumQueryProblems.FourCycle.Quadratic
