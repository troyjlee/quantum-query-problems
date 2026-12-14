import QuantumQueryProblems.ImageSize.Lower.Simplex
import QuantumQueryProblems.KDistinctness.ApproxDegree.Lower

set_option linter.style.header false

/-! # Error reduction before the signed experiment -/

namespace QuantumQueryProblems.ImageSize.Lower

open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

private theorem shrink {x δ : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hl : 1 - δ ≤ x) :
    1 - 3 / 2 * δ ^ 2 ≤ boost x ∧ boost x ≤ 1 := by
  have he : 1 - boost x = (1 - x) ^ 2 * ((2 + x) / 2) := by unfold boost; ring
  have hb := mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hu)
    (by linarith : 1 - x ≤ δ) 2) (by linarith : (2 + x) / 2 ≤ 3 / 2)
    (by positivity) (sq_nonneg δ)
  constructor
  · linarith
  · linarith [mul_nonneg (sq_nonneg (1 - x)) (show 0 ≤ (2 + x) / 2 by positivity)]

private theorem refine_sixteen {x : ℝ} (hx : |x - 1| ≤ 2 / 3) :
    |refineSign 16 x - 1| ≤ 1 / 5000 := by
  obtain ⟨hl, _, hu⟩ := refine_estimate (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num) hx 12
  norm_num at hl
  have ha := shrink (by linarith) hu (by linarith : 1 - 1 / 3 ≤ refineSign 12 x)
  have hb := shrink (by linarith [ha.1]) ha.2
    (by linarith [ha.1] : 1 - 1 / 6 ≤ boost (refineSign 12 x))
  have hc := shrink (by linarith [hb.1]) hb.2
    (by linarith [hb.1] : 1 - 1 / 24 ≤ boost (boost (refineSign 12 x)))
  have hd := shrink (by linarith [hc.1]) hc.2
    (by linarith [hc.1] : 1 - 1 / 384 ≤ boost (boost (boost (refineSign 12 x))))
  change |boost (boost (boost (boost (refineSign 12 x)))) - 1| ≤ _
  rw [abs_le]
  constructor <;> linarith [hd.1, hd.2]

private theorem refine_profile {u : ℝ} {a : Bool}
    (ha : |u - QuantumQueryComplexity.bit a| ≤ 1 / 3) :
    |1 / 2 * (refineSign 16 (2 * u - 1) + 1) - QuantumQueryComplexity.bit a| ≤ 1 / 10000 := by
  cases a
  · rw [QuantumQueryComplexity.bit_false] at ha ⊢
    obtain ⟨hl, hu⟩ := abs_le.mp ha
    have h := refine_sixteen (x := -(2 * u - 1)) (by rw [abs_le]; constructor <;> linarith)
    rw [refine_neg] at h
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  · rw [QuantumQueryComplexity.bit_true] at ha ⊢
    obtain ⟨hl, hu⟩ := abs_le.mp ha
    have h := refine_sixteen (x := 2 * u - 1) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- Sufficient precision for the centered Bernstein experiment, at an
absolute factor in degree. -/
theorem amplify_degree (N R : ℕ) (g : ℕ → Bool) :
    approxDegree N R g (1 / 10000) ≤ 3 ^ 16 * approxDegree N R g (1 / 3) := by
  obtain ⟨p, hp, ha⟩ := approxDegree_low N R g (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hs := refine_low ((hp.scale 2).sub (.const _ 1)) 16
  exact approxDegree_le ((hs.add (.const _ 1)).scale (1 / 2)) (fun x => refine_profile (ha x))

/-- A symmetric polynomial of the required accuracy, starting at the
actual constant-error degree of the input profile. -/
theorem amplified_simplex {R : ℕ} (N m l t : ℕ) (hR : R = m + (l + t) + 1)
    (g : ℕ → Bool) :
    ∃ F : (Fin m → ℕ) → ℝ, Low coord (3 ^ 16 * approxDegree N R g (1 / 3)) F ∧
      CountSymmetric F ∧ ∀ x, size x + l < N →
        |F x - QuantumQueryComplexity.bit (g (t + zeros x))| ≤ 1 / 10000 := by
  obtain ⟨F, hf, hs, ha⟩ := symmetric_simplex N m l t hR
    (by norm_num : (0 : ℝ) ≤ 1 / 10000) g
  exact ⟨F, hf.mono (amplify_degree N R g), hs, ha⟩

end
end QuantumQueryProblems.ImageSize.Lower
