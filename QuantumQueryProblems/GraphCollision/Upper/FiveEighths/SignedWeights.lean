import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.AverageFactor

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Combining tests over a public distribution of restrictions

Each test rejects every negative input. Each positive input has a set of
accepting tests of weight at least `δ`, possibly different for each input.
A dual direct sum pays only the square root of the ratio of the total weight
to `δ`. No behavior is required on the unselected positive pairs.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Signed

open QuantumQueryComplexity Finset Average

variable {V X Y I : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
    [Fintype I] [DecidableEq I]

/-- A weighted direct sum of rectangular certificates, with an arbitrary set
of good choices for each positive input. All children have a common query cap. -/
theorem weightedTests (l : X → V → Bool) (r : Y → V → Bool)
    (w : I → ℝ) (s : Y → Finset I) {q : ℕ}
    (P : I → (V → Bool) → Bool → ℝ)
    (hP : ∀ i, Realizes (id : (V → Bool) → V → Bool) q (P i))
    (hn : ∀ x i, 1 - 1 / 3 ≤ P i (l x) false)
    (hp : ∀ y, ∀ i ∈ s y, 1 - 1 / 3 ≤ P i (r y) true)
    {W δ : ℝ} (hw : ∀ i, 0 ≤ w i) (htot : ∑ i, w i = W)
    (hδ : 0 < δ) (hgood : ∀ y, δ ≤ ∑ i ∈ s y, w i) :
    Factor l r (fun _ _ => 1) (Real.sqrt (W * charge q ^ 2 * (1 / δ))) := by
  choose m u v hf hu hv using fun i =>
    gated l r (fun _ => True) (fun y => i ∈ s y) (hP i)
      (fun x _ => hn x i) (fun y => hp y i)
  simp only [true_and, ite_true] at hf hu
  let z (y : Y) := ∑ i ∈ s y, w i
  have hz (y : Y) : 0 < z y := hδ.trans_le (hgood y)
  have hW : 0 ≤ W := htot ▸ sum_nonneg (fun i _ => hw i)
  refine Factor.balance
    (fun x j (k : Σ i, Fin (m i)) => Real.sqrt (w k.1) * u k.1 x j k.2)
    (fun y j k => (Real.sqrt (w k.1) / z y) * v k.1 y j k.2)
    ?_ (by positivity) (by positivity) ?_ ?_
  · intro x y
    let d (i : I) (j : V) := dot (u i x j) (v i y j)
    trans ∑ j, ∑ i, (w i / z y) * (if l x j = r y j then 0 else d i j)
    · refine sum_congr rfl fun j _ => ?_
      by_cases he : l x j = r y j
      · simp [he]
      simp only [ite_eq_right he, dot, Fintype.sum_sigma, d]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [show Real.sqrt (w i) * u i x j k * (Real.sqrt (w i) / z y * v i y j k) =
        Real.sqrt (w i) ^ 2 / z y * (u i x j k * v i y j k) by ring,
        Real.sq_sqrt (hw i)]
    rw [sum_comm]
    simp only [← mul_sum, d, hf]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem_eq, ← sum_div]
    exact div_self (hz y).ne'
  · intro x
    simp only [dot, Fintype.sum_sigma]
    rw [sum_comm]
    calc
      _ ≤ ∑ i, w i * charge q ^ 2 := by
        apply sum_le_sum
        intro i _
        have h := mul_le_mul_of_nonneg_left (hu i x) (hw i)
        refine le_trans (le_of_eq ?_) h
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        change dot (fun k => Real.sqrt (w i) * u i x j k)
          (fun k => Real.sqrt (w i) * u i x j k) = _
        rw [dot_mul, Real.mul_self_sqrt (hw i)]
      _ = W * charge q ^ 2 := by rw [← sum_mul, htot]
  · intro y
    simp only [dot, Fintype.sum_sigma]
    rw [sum_comm]
    calc
      _ ≤ ∑ i, w i / z y ^ 2 * (if i ∈ s y then 1 else 0) := by
        apply sum_le_sum
        intro i _
        have hi := hw i
        have h := mul_le_mul_of_nonneg_left (hv i y) (show 0 ≤ w i / z y ^ 2 by positivity)
        refine le_trans (le_of_eq ?_) h
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        change dot (fun k => Real.sqrt (w i) / z y * v i y j k)
          (fun k => Real.sqrt (w i) / z y * v i y j k) = _
        rw [dot_mul, ← sq, div_pow, Real.sq_sqrt hi]
      _ = 1 / z y := by
        simp only [mul_ite, mul_one, mul_zero, sum_ite_mem_eq, ← sum_div]
        change z y / z y ^ 2 = 1 / z y
        have := hz y
        field_simp
      _ ≤ 1 / δ := one_div_le_one_div_of_le hδ (hgood y)

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Signed
