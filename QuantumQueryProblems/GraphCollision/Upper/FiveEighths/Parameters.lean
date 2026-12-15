import QuantumQueryProblems.GraphCollision.Upper.LeastSquares

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The two choices of precision and the five-eighths scale

We write the row density as `s²`, and `σ` for the slack in the eighth power
of the query budget. Every estimate is valid in both orientations of a piece.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


noncomputable section

/-- The hypotheses after the preliminary degree reduction.
The inequalities on the two caps are symmetric in the orientation. -/
structure Scale (a b m s q t σ : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hm : 0 < m
  hs : 0 < s
  hq : 0 < q
  ht : 0 < t
  hσ : 0 < σ
  hs1 : s ≤ 1
  hq1 : q ≤ 1
  rows : t ^ 2 ≤ s ^ 2 * m
  cols : t ^ 2 ≤ q * m
  sizeA : a ^ 3 * b ^ 2 ≤ σ * t ^ 8
  sizeB : a ^ 2 * b ^ 3 ≤ σ * t ^ 8
  signed : a ^ 2 * b ≤ t ^ 5
  tail : a * b ^ 2 ≤ σ * s * t ^ 5

variable {a b m s q t σ X Y : ℝ}

/-- Conversion of a rectangular budget to the local hypotheses. -/
theorem scale_of_sizes (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hs : 0 < s) (hq : 0 < q) (ht : 0 < t) (hσ : 0 < σ)
    (hs1 : s ≤ 1) (hq1 : q ≤ 1) (hr : t ^ 2 ≤ s ^ 2 * m) (hc : t ^ 2 ≤ q * m)
    (hy : 0 < Y) (hxy : Y ≤ X) (hrect : X ≤ Y ^ 2)
    (hsizes : a ≤ X ∧ b ≤ Y ∨ a ≤ Y ∧ b ≤ X)
    (hm0 : m * t ^ 4 ≤ (X * Y) ^ 2)
    (h8 : X ^ 3 * Y ^ 2 ≤ σ * t ^ 8) (h1 : σ ≤ 1) :
    Scale a b m s q t σ := by
  have hx := hy.trans_le hxy
  have hA : a ≤ X := hsizes.elim And.left fun h => h.1.trans hxy
  have hB : b ≤ X := hsizes.elim (fun h => h.2.trans hxy) And.right
  have hAB : a * b ≤ X * Y := by
    rcases hsizes with ⟨h,k⟩ | ⟨h,k⟩
    · gcongr
    · rw [mul_comm a]
      gcongr
  have h5 : X ^ 2 * Y ≤ t ^ 5 := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
    calc
      _ = (X ^ 3 * Y ^ 2) ^ 5 * X / Y ^ 2 := by field_simp
      _ ≤ (t ^ 8) ^ 5 * Y ^ 2 / Y ^ 2 := by
        have := h8.trans (mul_le_of_le_one_left (by positivity) h1)
        gcongr
      _ = _ := by field_simp
  have h3 : t ^ 3 ≤ s * (X * Y) := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = t ^ 2 * t ^ 4 := by ring
      _ ≤ s ^ 2 * m * t ^ 4 := by gcongr
      _ = s ^ 2 * (m * t ^ 4) := by ring
      _ ≤ s ^ 2 * (X * Y) ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨ha,hb,hm,hs,hq,ht,hσ,hs1,hq1,hr,hc,?_,?_,?_,?_⟩
  · calc
      _ = a * (a * b) ^ 2 := by ring
      _ ≤ X * (X * Y) ^ 2 := by gcongr
      _ = X ^ 3 * Y ^ 2 := by ring
      _ ≤ _ := h8
  · calc
      _ = b * (a * b) ^ 2 := by ring
      _ ≤ X * (X * Y) ^ 2 := by gcongr
      _ = X ^ 3 * Y ^ 2 := by ring
      _ ≤ _ := h8
  · calc
      _ = a * (a * b) := by ring
      _ ≤ X * (X * Y) := by gcongr
      _ = X ^ 2 * Y := by ring
      _ ≤ _ := h5
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < t ^ 3)
    calc
      _ = b * (a * b) * t ^ 3 := by ring
      _ ≤ X * (X * Y) * (s * (X * Y)) := by gcongr
      _ = X ^ 3 * Y ^ 2 * s := by ring
      _ ≤ σ * t ^ 8 * s := by gcongr
      _ = _ := by ring

/-- Precision obtained by deferring the high columns. -/
def crossTolerance (a b m s q : ℝ) := s ^ 2 * q * m ^ 2 / (a * b)

/-- Precision obtained by testing high columns with the signed adversary. -/
def signedTolerance (a b m s t : ℝ) := s * m ^ 2 * t ^ 3 / (a * b) ^ 2

def tolerance (a b m s q t : ℝ) := max (crossTolerance a b m s q) (signedTolerance a b m s t)

namespace Scale

variable (h : Scale a b m s q t σ)
include h

theorem product : (a * b) ^ 5 ≤ σ ^ 2 * t ^ 16 := by
  have ha := h.ha
  have hb := h.hb
  calc
    _ = a ^ 3 * b ^ 2 * (a ^ 2 * b ^ 3) := by ring
    _ ≤ σ * t ^ 8 * (σ * t ^ 8) := mul_le_mul h.sizeA h.sizeB (by positivity)
      (by have := h.hσ; positivity)
    _ = _ := by ring

theorem tol_pos : 0 < tolerance a b m s q t := by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  obtain ⟨ha,hb,hm,hs,hq,ht,_⟩ := h
  unfold signedTolerance
  positivity

theorem threshold : m / t ^ 2 * (a * s / t) ≤ σ * tolerance a b m s q t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) h.hσ.le)
  have hq' : t ^ 2 ≤ m := h.cols.trans (mul_le_of_le_one_left h.hm.le h.hq1)
  have hsize := h.sizeA
  obtain ⟨ha,hb,hm,hs,hq,ht,hσ,_⟩ := h
  unfold signedTolerance
  field_simp
  refine hsize.trans ?_
  calc
    _ = t ^ 2 * (t ^ 6 * σ) := by ring
    _ ≤ m * (t ^ 6 * σ) := by gcongr
    _ = _ := by ring

theorem tail_one : m / a * (m / t ^ 2) ≤ σ * tolerance a b m s q t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) h.hσ.le)
  have hsize := h.tail
  obtain ⟨ha,hb,hm,hs,hq,ht,hσ,_⟩ := h
  unfold signedTolerance
  field_simp
  convert hsize using 1
  ring

theorem mix : crossTolerance a b m s q * signedTolerance a b m s t ≤
    tolerance a b m s q t ^ 2 := by
  have hpos := h.tol_pos
  obtain ⟨ha,hb,hm,hs,hq,ht,hσ,_⟩ := h
  rw [sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _)
    (by unfold signedTolerance; positivity) hpos.le

theorem tail_two :
    (m / a) ^ 2 * q * (m / t ^ 2) ^ 3 * (a * s / t) ^ 2 ≤
      σ ^ 2 * tolerance a b m s q t ^ 3 := by
  have h3 : crossTolerance a b m s q * signedTolerance a b m s t *
      signedTolerance a b m s t ≤ tolerance a b m s q t ^ 3 := by
    rw [pow_succ]
    refine mul_le_mul h.mix (le_max_right _ _) ?_ (sq_nonneg _)
    obtain ⟨ha,hb,hm,hs,hq,ht,hσ,_⟩ := h
    unfold signedTolerance
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
  have hsize := h.product
  have hrow := h.rows
  obtain ⟨ha,hb,hm,hs,hq,ht,hσ,_⟩ := h
  unfold crossTolerance signedTolerance
  field_simp
  rw [mul_pow] at hsize
  refine hsize.trans ?_
  calc
    _ = t ^ 2 * (t ^ 14 * σ ^ 2) := by ring
    _ ≤ s ^ 2 * m * (t ^ 14 * σ ^ 2) := by gcongr
    _ = _ := by ring

theorem energy_one :
    s ^ 2 * (a * s / t) * (m / a * (m / b) * (m / t ^ 2)) ≤
      σ * tolerance a b m s q t ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.mix h.hσ.le)
  have hsize := h.sizeA
  have hcol := h.cols
  obtain ⟨ha,hb,hm,hs,hq,ht,hσ,_⟩ := h
  unfold crossTolerance signedTolerance
  field_simp
  refine hsize.trans ?_
  calc
    _ = t ^ 2 * (t ^ 6 * σ) := by ring
    _ ≤ q * m * (t ^ 6 * σ) := by gcongr
    _ = _ := by ring

theorem energy_two :
    s ^ 2 * (a * s / t) * ((m / a) ^ 2 * (m / t ^ 2)) ≤
      σ * tolerance a b m s q t ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.mix h.hσ.le)
  have hsize := h.sizeB
  have hcol := h.cols
  obtain ⟨ha,hb,hm,hs,hq,ht,hσ,_⟩ := h
  unfold crossTolerance signedTolerance
  field_simp
  refine hsize.trans ?_
  calc
    _ = t ^ 2 * (t ^ 6 * σ) := by ring
    _ ≤ q * m * (t ^ 6 * σ) := by gcongr
    _ = _ := by ring

theorem energy_three :
    s ^ 2 * (a * s / t) * (Real.sqrt ((m / a) ^ 3 * (m / b) * q * (m / t ^ 2) ^ 3)) ≤
      σ * tolerance a b m s q t ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.mix h.hσ.le)
  have hsize := h.product
  have hcol := h.cols
  obtain ⟨ha,hb,hm,hs,hq,ht,hσ,_⟩ := h
  unfold crossTolerance signedTolerance
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  rw [mul_pow] at hsize
  refine hsize.trans ?_
  calc
    _ = t ^ 2 * (t ^ 14 * σ ^ 2) := by ring
    _ ≤ q * m * (t ^ 14 * σ ^ 2) := by gcongr
    _ = _ := by ring

theorem cap (hdirect : t ^ 3 ≤ a * b * s) :
    a * b * s ^ 2 * tolerance a b m s q t ≤ (s ^ 2 * m) ^ 2 := by
  obtain ⟨ha,hb,hm,hs,hq,ht,hσ,hs1,hq1,_⟩ := h
  unfold tolerance crossTolerance signedTolerance
  rw [mul_max_of_nonneg _ _ (by positivity), max_le_iff]
  constructor
  · field_simp
    exact hq1
  · field_simp
    exact hdirect

theorem signed_row :
    a * s ^ 2 * (m / b) * (a * s / t) / (s ^ 2 * m / b) ^ 2 ≤ t ^ 2 := by
  have hsize := h.signed
  have hrow : t ^ 2 ≤ s * m := h.rows.trans
    (mul_le_mul_of_nonneg_right (sq_le h.hs.le h.hs1) h.hm.le)
  obtain ⟨ha,hb,hm,hs,hq,ht,hσ,_⟩ := h
  field_simp
  refine hsize.trans ?_
  calc
    _ = t ^ 2 * t ^ 3 := by ring
    _ ≤ s * m * t ^ 3 := by gcongr
    _ = _ := by ring

theorem signed_error :
    a * s / t * (a * s ^ 2) * signedTolerance a b m s t / (s ^ 2 * m / b) ^ 2 = t ^ 2 := by
  obtain ⟨ha,hb,hm,hs,hq,ht,hσ,_⟩ := h
  unfold signedTolerance
  field_simp

theorem cross_error :
    m / b * (a * s ^ 2) * crossTolerance a b m s q / (s ^ 2 * m / b) ^ 2 = q * m := by
  obtain ⟨ha,hb,hm,hs,hq,ht,hσ,_⟩ := h
  unfold crossTolerance
  field_simp

theorem sampling : a * (a * s ^ 2) / (a * s / t) ^ 2 = t ^ 2 := by
  obtain ⟨ha,hb,hm,hs,hq,ht,hσ,_⟩ := h
  field_simp

end Scale

/-- Main term of the rectangular budget in the nontrivial range. -/
def rectCost (X Y : ℝ) := X ^ ((3 : ℝ) / 8) * Y ^ ((1 : ℝ) / 4)

theorem rectCost_pow (hx : 0 ≤ X) (hy : 0 ≤ Y) : rectCost X Y ^ 8 = X ^ 3 * Y ^ 2 := by
  unfold rectCost
  rw [mul_pow, ← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hy]
  norm_num [show (3 : ℝ) / 8 * 8 = 3 by norm_num, show (1 : ℝ) / 4 * 8 = 2 by norm_num]

theorem rectCost_balanced (hx : 0 ≤ X) : rectCost X X = X ^ ((5 : ℝ) / 8) := by
  unfold rectCost
  rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
  norm_num

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
