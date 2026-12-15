import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.PreprocessSampling
import QuantumQueryProblems.GraphCollision.Upper.BipartiteTest

/-!
# Rectangular degree reduction, query budgets

A round with at most R marked high rows samples their neighborhoods at
threshold RD/(2Y). For R at least t⁶/(XY²), its budget is within the
same upper bound as the final rectangular collision test.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


variable {V : Type} [Fintype V] [DecidableEq V]
variable {A B S : Finset V} {X Y R t ε : ℝ}

/-- The sides may have fewer active labels than their declared sizes. -/
structure DegreeParams (A B : Finset V) (X Y t : ℝ) : Prop where
  rows : (A.card : ℝ) ≤ X
  cols : (B.card : ℝ) ≤ Y
  positive : 1 ≤ Y
  smaller : Y ≤ X
  target : 1 ≤ t
  search : X ≤ t ^ 2

def degreeCut (X Y t : ℝ) := X * Y ^ 2 / t ^ 4

def degreeCount (X Y t : ℝ) := t ^ 6 / (X * Y ^ 2)

def degreeThreshold (X Y t R : ℝ) := R * degreeCut X Y t / (2 * Y)

def preprocessStepBudget (n : ℕ) (t ε : ℝ) :=
  ⌈10 ^ 13 * t * (1 + Real.log (2 * n + 1)) * (1 + Real.log (1 / ε))⌉₊

def preprocessBudget (n L : ℕ) (t ε : ℝ) := (L + 1) * preprocessStepBudget n t ε

namespace DegreeParams

variable (h : DegreeParams A B X Y t)
include h

theorem x_pos : 0 < X := lt_of_lt_of_le (by linarith [h.positive]) h.smaller

theorem cut_pos : 0 < degreeCut X Y t := by
  have := h.positive
  have := h.x_pos
  have := h.target
  unfold degreeCut
  positivity

theorem count_large : 1 ≤ degreeCount X Y t := by
  have hX := h.x_pos
  have hY := h.positive
  have hx := h.search
  have hy := h.smaller.trans h.search
  unfold degreeCount
  rw [one_le_div (by positivity)]
  calc
    X * Y ^ 2 ≤ t ^ 2 * (t ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

theorem threshold_pos (hR : degreeCount X Y t ≤ R) : 0 < degreeThreshold X Y t R := by
  have := h.positive
  have := h.cut_pos
  have := h.count_large.trans hR
  unfold degreeThreshold
  positivity

theorem sampling_ratio (hS : S ⊆ A) (hR : degreeCount X Y t ≤ R) :
    Real.sqrt (S.card * R) / degreeThreshold X Y t R ≤ 2 * t := by
  have hX := h.x_pos
  have hY := h.positive
  have ht := h.target
  have hr := h.count_large.trans hR
  have hθ := h.threshold_pos hR
  have ha : (S.card : ℝ) ≤ X := (Nat.cast_le.mpr (card_le_card hS)).trans h.rows
  rw [div_le_iff₀ hθ, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ X * R := by gcongr
    _ = (2 * t * degreeThreshold X Y t R) ^ 2 * (degreeCount X Y t / R) := by
      unfold degreeThreshold degreeCount degreeCut
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _)
      ((div_le_one (by positivity : 0 < R)).mpr hR)

theorem sample_budget (hS : S ⊆ A) (hR : degreeCount X Y t ≤ R)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    sampleNbrBudget (A ∪ B).card S.card R (degreeThreshold X Y t R) ε ≤
      preprocessStepBudget (Fintype.card V) t ε := by
  have ht := h.target
  have hθ := h.threshold_pos hR
  have hr := h.count_large.trans hR
  have hx : ((A ∪ B).card : ℝ) ≤ 2 * t ^ 2 := by
    apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add]
    linarith [h.rows, h.cols, h.smaller, h.search]
  have hsq : Real.sqrt (A ∪ B).card ≤ 2 * t :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hlog : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr hε')
  have hlog' : 0 ≤ Real.log ((A ∪ B).card + (1 : ℝ)) :=
    Real.log_nonneg (by simp)
  have hle : ((A ∪ B).card : ℝ) + 1 ≤ 2 * Fintype.card V + 1 := by
    linarith [Nat.cast_le (α := ℝ) |>.mpr (card_le_univ (A ∪ B)),
      Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  apply Nat.ceil_mono
  have hbase : 10 ^ 5 * (Real.sqrt (A ∪ B).card +
      Real.sqrt (S.card * R) / degreeThreshold X Y t R) ≤ 10 ^ 13 * t := by
    linarith [h.sampling_ratio hS hR]
  gcongr

theorem terminal_budget (hS : S ⊆ A) (hε : 0 < ε) (hε' : ε ≤ 1) :
    bipartiteBudget B.card S.card ⌊degreeCount X Y t⌋₊ ε ≤
      preprocessStepBudget (Fintype.card V) t ε := by
  have ht := h.target
  have hX := h.x_pos
  have hY := h.positive
  have hK := h.count_large
  have ha : (S.card : ℝ) ≤ X := (Nat.cast_le.mpr (card_le_card hS)).trans h.rows
  have hb := h.cols
  have h1 : Real.sqrt B.card ≤ t :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hb.trans (h.smaller.trans h.search)⟩
  have h2 : Real.sqrt S.card ≤ t :=
    Real.sqrt_le_iff.mpr ⟨by positivity, ha.trans h.search⟩
  let M := (B.card : ℝ) ^ 2 * S.card * ⌊degreeCount X Y t⌋₊
  have hM : 0 ≤ M := by unfold M; positivity
  have h3 : M ^ ((1 : ℝ) / 6) ≤ t := by
    apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hM]
    norm_num
    calc
      M ≤ Y ^ 2 * X * degreeCount X Y t := by
        unfold M
        have := Nat.floor_le (by linarith : 0 ≤ degreeCount X Y t)
        gcongr
      _ = t ^ 6 := by unfold degreeCount; field_simp
  have hlog : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr hε')
  have hlog' : 0 ≤ Real.log ((B.card : ℝ) + S.card + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have hle : (B.card : ℝ) + S.card + 1 ≤ 2 * Fintype.card V + 1 := by
    linarith [Nat.cast_le (α := ℝ) |>.mpr (card_le_univ S),
      Nat.cast_le (α := ℝ) |>.mpr (card_le_univ B)]
  have hbase : 10 ^ 12 * (Real.sqrt B.card + Real.sqrt S.card + M ^ ((1 : ℝ) / 6))
      ≤ 10 ^ 13 * t := by linarith
  apply Nat.ceil_mono
  gcongr

end DegreeParams

/-- A common logarithmic allowance gives a linear-in-t budget. -/
theorem preprocessBudget_le {n L : ℕ} {P : ℝ} (ht : 1 ≤ t)
    (hp : 1 ≤ P) (hl : (L : ℝ) ≤ P)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (hn : 1 + Real.log (n + 1) ≤ P) (he : 1 + Real.log (1 / ε) ≤ P) :
    (preprocessBudget n L t ε : ℝ) ≤ 10 ^ 14 * P ^ 3 * t := by
  have hr := Real.log_nonneg ((one_le_div hε).mpr hε')
  have hg : 0 ≤ Real.log (2 * (n : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have hh : 1 + Real.log (2 * (n : ℝ) + 1) ≤ 2 * P := by
    have h := Real.log_le_log (by positivity)
      (show 2 * (n : ℝ) + 1 ≤ (n + 1 : ℝ) ^ 2 by nlinarith)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hstep : (preprocessStepBudget n t ε : ℝ) ≤ 3 * 10 ^ 13 * P ^ 2 * t := by
    unfold preprocessStepBudget
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    have ho : 1 ≤ P ^ 2 * t :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) ht
    calc
      _ ≤ 10 ^ 13 * t * (2 * P) * P + P ^ 2 * t := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ P ^ 2 * t by positivity]
  unfold preprocessBudget
  push_cast
  have hL : (L : ℝ) + 1 ≤ 2 * P := by linarith
  calc
    _ ≤ 2 * P * (3 * 10 ^ 13 * P ^ 2 * t) := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ P ^ 3 * t by positivity]

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
