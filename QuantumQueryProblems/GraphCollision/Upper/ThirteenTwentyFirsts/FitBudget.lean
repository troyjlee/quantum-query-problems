import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Interior

set_option linter.style.header false

/-!
# Volume and query bounds after the quadratic fit

When the preliminary error is small enough, the same fitted counts already
suffice for either a signed test or a column-volume reduction.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Variance

variable {a b l n L : ℕ} {m s q t P ε e : ℝ}

def fitError (a : ℕ) (s P e : ℝ) := errorCap a (P * s ^ 2) (e / P ^ 2000)

theorem fit_error (a : ℕ) (hp : 128 ≤ P) (he : 0 < e) (s : ℝ) :
    fitError a s P e ≤ a * s ^ 2 * e / P ^ 40 := by
  have hp' : 1 ≤ P := by linarith
  have h : 104 ≤ P ^ 1959 := (by linarith : (104 : ℝ) ≤ P).trans (le_self_pow₀ hp' (by decide))
  calc
    _ = 104 * (a * s ^ 2 * e) / P ^ 1999 := by unfold fitError errorCap; field_simp; ring
    _ ≤ P ^ 1959 * (a * s ^ 2 * e) / P ^ 1999 := by gcongr
    _ = _ := by field_simp

namespace Scale

variable (S : Scale a b m s q t)
include S

theorem fit_low (hp : 128 ≤ P) (he : 0 < e) (et : e ≤ tolerance a b m s q t)
    (hd : t ^ 3 ≤ a * (b : ℝ) * s) :
    b * cutoff b m s P + Real.sqrt (b * fitError a s P e) ≤ s ^ 2 * m / P ^ 10 := by
  have hm := S.hm
  have hs := S.hs
  have hb := S.hb
  have hp' : 1 ≤ P := by linarith
  have hpp : 0 < P := by linarith
  have low : Real.sqrt (b * fitError a s P e) ≤ s ^ 2 * m / P ^ 20 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    calc
      _ ≤ b * (a * s ^ 2 * e / P ^ 40) := by gcongr; exact fit_error _ hp he _
      _ = a * (b : ℝ) * s ^ 2 * e / P ^ 40 := by ring
      _ ≤ (s ^ 2 * m) ^ 2 / P ^ 40 := by
        exact div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left et (by positivity)).trans (S.cap hd)) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ b * cutoff b m s P + s ^ 2 * m / P ^ 12 :=
      add_le_add le_rfl (low.trans (by gcongr; norm_num))
    _ = 2 * (s ^ 2 * m / P ^ 12) := by unfold cutoff; field_simp; ring
    _ ≤ P ^ 2 * (s ^ 2 * m / P ^ 12) := by gcongr; nlinarith
    _ = _ := by field_simp

theorem fit_high (hp : 128 ≤ P) (he : 0 < e) (et : e ≤ tolerance a b m s q t)
    (h : ¬ readHigh a b m s q t = true) :
    fitError a s P e / cutoff b m s P ^ 2 * (P * (m / b)) ≤ q * m / P ^ 10 := by
  rw [readHigh,decide_eq_true_eq] at h
  rw [tolerance,max_eq_left (le_of_not_gt h)] at et
  have hm := S.hm
  have hb := S.hb
  have hs := S.hs
  have hq := S.hq
  have hp' : 1 ≤ P := by linarith
  have hpp : 0 < P := by linarith
  calc
    _ ≤ (a * s ^ 2 * e / P ^ 40) / cutoff b m s P ^ 2 * (P * (m / b)) := by
      gcongr
      exact fit_error _ hp he _
    _ = (m / b * (a * s ^ 2) * e / (s ^ 2 * (m / b)) ^ 2) / P ^ 15 := by
      unfold cutoff
      field_simp
    _ ≤ (m / b * (a * s ^ 2) * crossTolerance a b m s q /
        (s ^ 2 * (m / b)) ^ 2) / P ^ 15 := by gcongr
    _ ≤ _ := by rw [S.cross_error]; gcongr; norm_num

theorem fit_signed (hp : 128 ≤ P) (he : 0 < e) (et : e ≤ tolerance a b m s q t)
    (h : readHigh a b m s q t = true) :
    a * s / t * fitError a s P e ≤ gradientTolerance a b m s t P := by
  rw [readHigh,decide_eq_true_eq] at h
  rw [tolerance,max_eq_right h.le] at et
  obtain ⟨ha,hb,hm,hs,_,ht,_⟩ := S
  have hpp : 0 < P := by linarith
  refine (mul_le_mul_of_nonneg_left (fit_error a hp he s) (by positivity)).trans ?_
  calc
    _ ≤ a * s / t * (a * s ^ 2 * signedTolerance a b m s t / P ^ 40) := by gcongr
    _ = _ := by unfold gradientTolerance signedTolerance cubicTolerance; field_simp

theorem fit_budget (o : Overhead n P ε 400 L l)
    (ht : 1 ≤ t) (hb' : (b : ℝ) ≤ t ^ 2) (he : 0 < e) (et : e ≤ tolerance a b m s q t) :
    (if readHigh a b m s q t then
      4 * l * signedTestBudget a b (a * (P * s ^ 2)) (P * (m / b))
        (cutoff b m s P) (a * s / t) (fitError a s P e) (1 / (a * s / t)) else 0) ≤
      estimatorQuota P t := by
  split
  next h =>
    have ha := S.ha
    have hb := S.hb
    have hs := S.hs
    have hm := S.hm
    have ht' := S.ht
    have hp := o.pos
    have h1 := o.one
    have hθ : 0 < a * s / t := by positivity
    have hτ : 0 < cutoff b m s P := by unfold cutoff; positivity
    have hδ : 0 ≤ gradientTolerance a b m s t P := by
      unfold gradientTolerance cubicTolerance
      positivity
    have h0 := S.fit_signed o.large he et h
    have hx := S.cubic_cost le_rfl le_rfl hb' (show 4 ≤ P by linarith [o.large])
    have h2 : signedCost a b (a * (P * s ^ 2)) (P * (m / b)) (cutoff b m s P)
        (a * s / t) (fitError a s P e) (1 / (a * s / t)) ≤ 24 * P ^ 13 * t := by
      unfold signedCost
      rw [show a * (P * s ^ 2) = rowCap a s P by unfold rowCap; ring]
      have h3 : Real.sqrt (9 * (b + a * s / t * fitError a s P e / cutoff b m s P ^ 2)) ≤
          3 * Real.sqrt (b + 4 * (3 * gradientTolerance a b m s t P) / cutoff b m s P ^ 2) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),show Real.sqrt 9 = 3 by norm_num]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add le_rfl
          (div_le_div_of_nonneg_right (by linarith only [hδ,h0]) (sq_nonneg _)))) (by norm_num)
      let r := rowCap a s P
      have h4 : 0 ≤ 2 * (1 / (a * s / t)) * Real.sqrt (a * r) + Real.sqrt a +
          Real.sqrt (r * (P * (m / b)) / (1 / (a * s / t) * cutoff b m s P ^ 2)) := by
        positivity
      unfold cubicCost at hx
      unfold r at h4
      linarith only [hx,h4,h3]
    have hu : (signedTestBudget a b (a * (P * s ^ 2)) (P * (m / b))
        (cutoff b m s P) (a * s / t) (fitError a s P e) (1 / (a * s / t)) : ℝ) ≤
        8192 * (25 * P ^ 13 * t) := by
      unfold signedTestBudget
      refine (Nat.floor_le (by unfold signedCost; positivity)).trans ?_
      linarith only [h2,one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1 (n := 13)) ht]
    have hl := o.amp_le
    rw [← Nat.cast_le (α := ℝ)]
    refine le_trans ?_ (Nat.le_ceil _)
    push_cast
    calc
      _ ≤ 4 * P * (8192 * (25 * P ^ 13 * t)) := by gcongr
      _ = 819200 * P ^ 14 * t := by ring
      _ ≤ P ^ 3 * P ^ 14 * t := by
        gcongr
        exact (by norm_num : (819200 : ℝ) ≤ 128 ^ 3).trans
          (pow_le_pow_left₀ (by norm_num) o.large 3)
      _ ≤ _ := by rw [← pow_add]; gcongr; norm_num
  · exact Nat.zero_le _

end Scale

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
