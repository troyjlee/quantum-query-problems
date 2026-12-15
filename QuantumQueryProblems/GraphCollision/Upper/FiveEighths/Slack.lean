import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Parameters

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Error and volume accounting with logarithmic slack

Let `W` be the target reduction in the number of exceptional rows.
It is convenient to impose `σ W² ≤ 1`, which is automatic when
`W = P^(4K)` and the query target is multiplied by `P^K`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


noncomputable section

def energyBound (P d d' C q : ℝ) :=
  P ^ 6 * (d * d' * C + d ^ 2 * C + Real.sqrt (d ^ 3 * d' * q * C ^ 3))

def tailBound (P d C q h : ℝ) := P ^ 3 * (d * C + d ^ 2 * q * C ^ 3 / h ^ 2)

variable {a b m s q t σ P W θ η : ℝ}

/-- Adequate slack for the tail and exceptional-row estimates. -/
structure Slack (P W σ : ℝ) : Prop where
  large : 128 ≤ P
  rows : P ^ 70 ≤ W
  margin : σ * W ^ 2 ≤ 1

namespace Slack

variable (h : Slack P W σ)
include h

theorem one : 1 ≤ P := by linarith [h.large]

theorem pos : 0 < P := by linarith [h.large]

theorem pow {i j : ℕ} (hij : i < j) : 128 * P ^ i ≤ P ^ j := by
  calc
    _ ≤ P * P ^ i := mul_le_mul_of_nonneg_right h.large (pow_nonneg h.pos.le _)
    _ = P ^ (i + 1) := (pow_succ' P i).symm
    _ ≤ _ := pow_le_pow_right₀ h.one hij

theorem w_one : 1 ≤ W := (one_le_pow₀ h.one).trans h.rows

theorem small (hs : 0 < σ) {j : ℕ} (hj : j ≤ 70) : P ^ j * σ * W ≤ 1 := by
  have hp := h.pos
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one h.w_one
  calc
    _ ≤ W * σ * W := by
      have := (pow_le_pow_right₀ h.one hj).trans h.rows
      gcongr
    _ = σ * W ^ 2 := by ring
    _ ≤ _ := h.margin

theorem precision (hs : 0 < σ) : 2 * σ * P ^ 63 ≤ 1 := by
  have hp := h.pos
  have hw := h.w_one
  calc
    _ = 2 * P ^ 63 * σ * 1 := by ring
    _ ≤ P ^ 64 * σ * W := by
      have hj : 2 * P ^ 63 ≤ P ^ 64 := by linarith [h.pow (show 63 < 64 by decide), pow_pos hp 63]
      gcongr
    _ ≤ _ := h.small hs (by decide)

theorem tiny (hs : 0 < σ) : 2 * σ ≤ 1 := by
  simpa using (show 2 * σ * 1 ≤ 1 from
    (mul_le_mul_of_nonneg_left (one_le_pow₀ h.one) (by positivity)).trans (h.precision hs))

end Slack

namespace Scale

variable (h : Scale a b m s q t σ)
include h

theorem cutoff (w : Slack P W σ) :
    2 * (m / t ^ 2) ≤ tolerance a b m s q t / (a * s / t) := by
  have ha := h.ha
  have hs := h.hs
  have ht := h.ht
  rw [le_div_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left h.threshold (by norm_num : (0 : ℝ) ≤ 2)).trans
    (by rw [← mul_assoc]; exact mul_le_of_le_one_left h.tol_pos.le (w.tiny h.hσ))

theorem tail_le (w : Slack P W σ) :
    tailBound P (m / a) (m / t ^ 2) q (tolerance a b m s q t / (a * s / t)) ≤
    tolerance a b m s q t / P ^ 60 := by
  set η := tolerance a b m s q t with hη
  have hp := w.pos
  have he : 0 < η := h.tol_pos
  have hσ := h.hσ
  have h2 := h.tail_two
  have ht := h.ht
  have ha := h.ha
  have hs := h.hs
  have hh : (m / a) ^ 2 * q * (m / t ^ 2) ^ 3 / (η / (a * s / t)) ^ 2 ≤ σ * η := by
    calc
      _ = (m / a) ^ 2 * q * (m / t ^ 2) ^ 3 * (a * s / t) ^ 2 / η ^ 2 := by field_simp
      _ ≤ σ ^ 2 * η ^ 3 / η ^ 2 := div_le_div_of_nonneg_right h2 (sq_nonneg _)
      _ = σ ^ 2 * η := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (sq_le hσ.le (by linarith [w.tiny hσ])) he.le
  unfold tailBound
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ P ^ 3 * (σ * η + σ * η) * P ^ 60 := by
      have h1 := h.tail_one
      gcongr
    _ = 2 * σ * P ^ 63 * η := by ring
    _ ≤ _ := mul_le_of_le_one_left he.le (w.precision hσ)

theorem exceptional (w : Slack P W σ) :
    P * s ^ 2 * energyBound P (m / a) (m / b) (m / t ^ 2) q * W ≤
      tolerance a b m s q t ^ 2 / (a * s / t) := by
  have hp := w.pos
  have hw := w.w_one
  have ht := h.ht
  have ha := h.ha
  have hs := h.hs
  have hσ := h.hσ
  have hsum := add_le_add (add_le_add h.energy_one h.energy_two) h.energy_three
  have he : 3 * P ^ 7 * σ * W ≤ 1 := by
    refine le_trans ?_ (w.small hσ (show 8 ≤ 70 by decide))
    have h3 : 3 * P ^ 7 ≤ P ^ 8 := by linarith [w.pow (show 7 < 8 by decide), pow_pos hp 7]
    gcongr
  rw [le_div_iff₀ (by positivity)]
  unfold energyBound
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg _) he)
  convert mul_le_mul_of_nonneg_left hsum (show 0 ≤ P ^ 7 * W by positivity) using 1 <;> ring

theorem low (w : Slack P W σ) (hdirect : t ^ 3 ≤ a * b * s) :
    b * (s ^ 2 * m / b / P ^ 12) +
      Real.sqrt (b * (4 * a * (P * s ^ 2) * (26 * (tolerance a b m s q t / P ^ 60)))) ≤
    s ^ 2 * m / P ^ 10 := by
  have hp := w.pos
  have ha := h.ha
  have hb := h.hb
  have hm := h.hm
  have hs := h.hs
  have h2 : 416 * P ^ 21 ≤ P ^ 60 := by
    linarith [w.pow (show 21 < 22 by decide),w.pow (show 22 < 60 by decide),pow_pos hp 21]
  have hf : b * (s ^ 2 * m / b / P ^ 12) ≤ s ^ 2 * m / P ^ 10 / 2 := by
    rw [← mul_div_assoc, mul_div_cancel₀ _ hb.ne']
    field_simp
    linarith [w.large, le_self_pow₀ w.one (show 2 ≠ 0 by decide)]
  have hg : Real.sqrt (b * (4 * a * (P * s ^ 2) *
      (26 * (tolerance a b m s q t / P ^ 60)))) ≤ s ^ 2 * m / P ^ 10 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have hc := mul_le_mul h2 (h.cap hdirect)
      (by have := h.tol_pos; positivity) (by positivity)
    field_simp
    field_simp at hc
    convert hc using 1
    ring
  exact (add_le_add hf hg).trans (by linarith)

theorem high (w : Slack P W σ) :
    4 * a * (P * s ^ 2) * (26 * (crossTolerance a b m s q / P ^ 60)) /
      (s ^ 2 * m / b / P ^ 12) ^ 2 * (P * (m / b)) ≤ q * m / P ^ 10 := by
  have hp := w.pos
  have ha := h.ha
  have hb := h.hb
  have hm := h.hm
  have hs := h.hs
  have hq := h.hq
  unfold crossTolerance
  field_simp
  exact (show (4 : ℝ) * 26 ≤ P by linarith [w.large]).trans (le_self_pow₀ w.one (by decide))

end Scale

theorem sample_conditions (w : Slack P W σ) (hθ : 4 * P ^ 120 ≤ θ) (he : 0 < η) :
    (η / θ) ^ 2 * (η ^ 2 / θ) ≤ (η ^ 2 / θ / 104) ^ 2 ∧
    4 * (η ^ 2 / θ) ≤ (η / P ^ 60) ^ 2 := by
  have hp := w.pos
  have ht : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have hc : 104 ^ 2 ≤ θ := by
    have h1 : 128 ^ 2 ≤ P ^ 120 := (pow_le_pow_left₀ (by norm_num) w.large 2).trans
      (pow_le_pow_right₀ w.one (by decide))
    linarith
  constructor
  · field_simp
    linarith
  · field_simp
    exact hθ

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
