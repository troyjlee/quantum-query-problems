import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Rectangles
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.AverageBudget

/-!
# Explicit query bound for all the rectangle families

The logarithmic number of thresholds has a uniform bound L. A count
level and both logarithmic factors are bounded in terms of P alone.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


variable {V : Type} [Fintype V] [DecidableEq V]
variable {A B : Finset V} {P d d' C q t : ℝ} {J L s n : ℕ}

/-- Worst-case query cost, including repetition for the required accuracy. -/
def rectangleTestBudget (n L s : ℕ) (T : ℝ) : ℕ :=
  L ^ 2 * (4 * s * averageTestBudget n T)

theorem rectangle_logs_le (hP : 8 ≤ P) (hL : (L : ℝ) ≤ P) (hn : (n : ℝ) < 2 ^ L) :
    (Average.levels n : ℝ) ≤ 2 * P ∧ Average.logs n ≤ 2 * P := by
  have hl : n + 1 ≤ 2 ^ L := Nat.succ_le_of_lt (by exact_mod_cast hn)
  constructor
  · have h : (Nat.clog 2 (n + 1) : ℝ) ≤ L := by
      exact_mod_cast Nat.clog_le_of_le_pow hl
    unfold Average.levels
    push_cast
    linarith
  · have hl' : (n : ℝ) + 1 ≤ 2 ^ L := by exact_mod_cast hl
    have hle : 2 * (n : ℝ) + 1 ≤ 2 ^ (L+1) := by rw [pow_succ]; linarith
    have h := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h
    have ht : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have h' := h.trans (mul_le_of_le_one_right (by positivity) ht)
    unfold Average.logs
    push_cast at h'
    linarith

theorem RectangleParams.budget_nonneg (param : RectangleParams A B P d d' C q J L) :
    0 ≤ rectangleBudget A P d C J := by
  have := param.large
  have := param.row_degree
  have := param.scale
  unfold rectangleBudget
  positivity

theorem rectangleBudget_eq {m : ℝ} (hm : 0 < m) (ht : 0 < t)
    (mass : (A.card : ℝ) * d = m) (scale : C = m / t ^ 2) :
    rectangleBudget A P d C J = 8 * P ^ (J + 7) * t ^ 2 := by
  unfold rectangleBudget
  rw [mass, scale]
  field_simp
  ring

theorem rectangleTestBudget_le (hP : 8 ≤ P) (hL : (L : ℝ) ≤ P) (hn : (n : ℝ) < 2 ^ L)
    (ht : 1 ≤ t) :
    (rectangleTestBudget n L s (8 * P ^ (J + 7) * t ^ 2) : ℝ) ≤
      10 ^ 22 * s * P ^ (J + 7) * t := by
  have hp : 1 ≤ P := by linarith
  obtain ⟨h1, h2⟩ := rectangle_logs_le hP hL hn
  have hl := Average.one_le_logs n
  have hsqrt : Real.sqrt (Average.negCost n (8 * P ^ (J + 7) * t ^ 2) * Average.levels n)
      ≤ 8 * 10 ^ 16 * P ^ (J + 5) * t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    unfold Average.negCost
    calc
      _ ≤ 10 ^ 32 * (2 * P) ^ 2 * (8 * P ^ (J + 7) * t ^ 2) * (2 * P) := by gcongr
      _ = (8 * 10 ^ 16) ^ 2 * P ^ (J + 10) * t ^ 2 := by ring
      _ ≤ (8 * 10 ^ 16) ^ 2 * P ^ (2 * (J + 5)) * t ^ 2 := by gcongr; omega
      _ = _ := by ring
  have hb : (averageTestBudget n (8 * P ^ (J + 7) * t ^ 2) : ℝ) ≤
      10 ^ 21 * P ^ (J + 5) * t := by
    refine (Nat.floor_le (by positivity)).trans ?_
    have hx : 1 ≤ P ^ (J + 5) * t :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) ht
    linarith only [hsqrt, hx]
  unfold rectangleTestBudget
  push_cast
  calc
    _ ≤ P ^ 2 * (4 * s * (10 ^ 21 * P ^ (J + 5) * t)) := by gcongr
    _ = (4 * 10 ^ 21) * s * P ^ (J + 7) * t := by ring
    _ ≤ _ := by gcongr; norm_num

/-- In the usual parametrization m/C=t² the cost is linear in t. -/
theorem RectangleParams.testBudget_le (param : RectangleParams A B P d d' C q J L)
    {m : ℝ} (hm : 0 < m) (ht : 1 ≤ t)
    (mass : (A.card : ℝ) * d = m) (scale : C = m / t ^ 2) :
    (rectangleTestBudget (Fintype.card V) L s (rectangleBudget A P d C J) : ℝ) ≤
      10 ^ 22 * s * P ^ (J + 7) * t := by
  rw [rectangleBudget_eq hm (by linarith : 0 < t) mass scale]
  exact rectangleTestBudget_le param.large param.logarithm param.levels ht

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
