import QuantumQueryProblems.Surjectivity.Lower.Counts
import QuantumQueryProblems.KDistinctness.ApproxDegree.Lower

set_option linter.style.header false

/-! # Amplification for the lower bound

Convert to the sign convention, use the cubic iteration from KDistinctness,
and convert back before symmetrizing. The cost is a constant factor.
-/

namespace QuantumQueryProblems.Surjectivity.Lower

open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

private theorem boost_bound {x δ : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hl : 1 - δ ≤ x) :
    1 - 3 / 2 * δ ^ 2 ≤ boost x ∧ boost x ≤ 1 := by
  have he : 1 - boost x = (1 - x) ^ 2 * ((2 + x) / 2) := by unfold boost; ring
  have h := mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hu)
    (by linarith : 1 - x ≤ δ) 2) (by linarith : (2 + x) / 2 ≤ 3 / 2)
    (by positivity) (sq_nonneg δ)
  constructor
  · linarith
  · linarith [mul_nonneg (sq_nonneg (1 - x)) (show 0 ≤ (2 + x) / 2 by positivity)]

private theorem refine_fourteen {x : ℝ} (hx : |x - 1| ≤ 2 / 3) :
    |refineSign 14 x - 1| ≤ 1 / 24 := by
  obtain ⟨hl, _, hu⟩ := refine_estimate (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num) hx 12
  norm_num at hl
  have h₁ := boost_bound (by linarith) hu (by linarith : 1 - 1 / 3 ≤ refineSign 12 x)
  have h₂ := boost_bound (by linarith [h₁.1]) h₁.2
    (by linarith [h₁.1] : 1 - 1 / 6 ≤ boost (refineSign 12 x))
  change |boost (boost (refineSign 12 x)) - 1| ≤ _
  rw [abs_le]
  constructor <;> linarith [h₂.1, h₂.2]

private theorem refine_bit {u : ℝ} {a : Bool}
    (ha : |u - QuantumQueryComplexity.bit a| ≤ 1 / 3) :
    |1 / 2 * (refineSign 14 (2 * u - 1) + 1) - QuantumQueryComplexity.bit a| ≤ 1 / 40 := by
  cases a
  · rw [QuantumQueryComplexity.bit_false] at ha ⊢
    obtain ⟨hl, hu⟩ := abs_le.mp ha
    have h := refine_fourteen (x := -(2 * u - 1)) (by rw [abs_le]; constructor <;> linarith)
    rw [refine_neg] at h
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  · rw [QuantumQueryComplexity.bit_true] at ha ⊢
    obtain ⟨hl, hu⟩ := abs_le.mp ha
    have h := refine_fourteen (x := 2 * u - 1) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- An error-1/3 approximant on lists supplies an error-1/40 approximant
on the simplex with one reserved label at a cost of at most 3^14 in degree. -/
theorem amplified_counts {N R : ℕ} {ι : Type} [Fintype ι]
    (hR : R = Fintype.card ι + 1) :
    ∃ f : (ι → ℕ) → ℝ, Low coord (3 ^ 14 * approxDegree N R (1 / 3)) f ∧
      ∀ x, size x < N → |f x - full x| ≤ 1 / 40 := by
  obtain ⟨p, hp, ha⟩ := approxDegree_low N R (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hs := refine_low ((hp.scale 2).sub (.const _ 1)) 14
  exact reduce_counts hR ((hs.add (.const _ 1)).scale (1 / 2)) fun x => refine_bit (ha x)

end
end QuantumQueryProblems.Surjectivity.Lower
