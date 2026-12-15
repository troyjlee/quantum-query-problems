import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.CubicTest
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Parameters

set_option linter.style.header false

/-!
# Scaling the operational cubic test

The statement allows the graph to shrink after the degree and energy reductions.
All costs use the parameters of the original piece.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset

/-- The row count cap and the thresholds after the last pruning step. -/
def rowCap (a s P : ℝ) := P * (a * s ^ 2)
def cutoff (b m s P : ℝ) := s ^ 2 * (m / b) / P ^ 12
def gradientTolerance (a b m s t P : ℝ) := a * s ^ 2 * cubicTolerance a b m s t / P ^ 40

def scaledBudget (P t : ℝ) (l : ℕ) := 4 * l * ⌈100000 * P ^ 13 * t⌉₊

variable {a b m s q t P : ℝ}

namespace Scale

variable (S : Scale a b m s q t)
include S

theorem gradient_ratio (hp : 0 < P) :
    gradientTolerance a b m s t P / cutoff b m s P ^ 2 = t ^ 2 / P ^ 16 := by
  unfold gradientTolerance cutoff
  rw [S.cubic_eq]
  obtain ⟨_,hb,hm,hs,_⟩ := S
  field_simp

theorem cubic_low (hp : 4 ≤ P) :
    2 * b * cutoff b m s P + 3 * gradientTolerance a b m s t P / cutoff b m s P ^ 2 ≤
      s ^ 2 * m / P ^ 10 := by
  have hp' : 1 ≤ P := by linarith
  have hpp : 0 < P := by linarith
  rw [mul_div_assoc, S.gradient_ratio hpp]
  obtain ⟨_,hb,hm,hs,_,ht,_,_,hr,_⟩ := S
  have h5 : 5 ≤ P ^ 2 := by nlinarith
  calc
    _ ≤ 2 * b * cutoff b m s P + 3 * (s ^ 2 * m / P ^ 12) := by gcongr; norm_num
    _ = 5 * (s ^ 2 * m / P ^ 12) := by unfold cutoff; field_simp; ring
    _ ≤ P ^ 2 * (s ^ 2 * m / P ^ 12) := by gcongr
    _ = _ := by field_simp

theorem cubic_cost {na nb : ℕ} (hA : (na : ℝ) ≤ a) (hB : (nb : ℝ) ≤ b)
    (hb' : b ≤ t ^ 2) (hp : 4 ≤ P) :
    cubicCost na nb (rowCap a s P) (P * (m / b)) (cutoff b m s P)
        (gradientTolerance a b m s t P) (1 / (a * s / t)) ≤ 8 * P ^ 13 * t := by
  have hp' : 1 ≤ P := by linarith
  have hpp : 0 < P := by linarith
  have hrow := S.signed_row
  have hgr := S.gradient_ratio hpp
  have hsa := S.sampling
  obtain ⟨ha,hb,hm,hs,_,ht,_,_,_,has,_⟩ := S
  have hmask : 1 / (a * s / t) * Real.sqrt (na * rowCap a s P) ≤ P ^ 13 * t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by unfold rowCap; positivity)]
    calc
      _ ≤ (1 / (a * s / t)) ^ 2 * (a * rowCap a s P) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA
          (by unfold rowCap; positivity)) (sq_nonneg _)
      _ = P * (a * (a * s ^ 2) / (a * s / t) ^ 2) := by unfold rowCap; ring
      _ = P * t ^ 2 := by rw [hsa]
      _ ≤ (P ^ 13 * t) ^ 2 := by
        rw [mul_pow,← pow_mul]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hp' (by decide)) (sq_nonneg _)
  have hsize : Real.sqrt na ≤ P ^ 13 * t :=
    (Real.sqrt_le_iff.mpr ⟨ht.le,hA.trans has⟩).trans
      (le_mul_of_one_le_left ht.le (one_le_pow₀ hp'))
  have hroot : Real.sqrt (rowCap a s P * (P * (m / b)) /
        (1 / (a * s / t) * cutoff b m s P ^ 2)) ≤ P ^ 13 * t := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _ = (P ^ 13) ^ 2 * (a * s ^ 2 * (m / b) * (a * s / t) /
          (s ^ 2 * (m / b)) ^ 2) := by unfold rowCap cutoff; field_simp
      _ ≤ (P ^ 13) ^ 2 * t ^ 2 := by gcongr
      _ = _ := by ring
  have hres : Real.sqrt (nb + 4 * (3 * gradientTolerance a b m s t P) /
      cutoff b m s P ^ 2) ≤ 4 * (P ^ 13 * t) := by
    have h1 : t ≤ P ^ 13 * t := le_mul_of_one_le_left ht.le (one_le_pow₀ hp')
    apply le_trans _ (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_div_assoc, mul_div_assoc, hgr]
    nlinarith only [hB.trans hb',div_le_self (sq_nonneg t) (one_le_pow₀ hp' (n := 16)),
      sq_nonneg t]
  unfold cubicCost
  linarith only [hmask,hsize,hroot,hres]

theorem cubic_budget {na nb l : ℕ} (hA : (na : ℝ) ≤ a) (hB : (nb : ℝ) ≤ b)
    (hb' : b ≤ t ^ 2) (hp : 4 ≤ P) (ht : 1 ≤ t) :
    cubicBudget na nb (rowCap a s P) (P * (m / b)) (cutoff b m s P)
        (gradientTolerance a b m s t P) (1 / (a * s / t)) l ≤ scaledBudget P t l := by
  refine Nat.mul_le_mul_left _ ?_
  have hc := S.cubic_cost hA hB hb' hp
  have h1 : 1 ≤ P ^ 13 * t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) ht
  apply Nat.floor_le_of_le
  refine le_trans ?_ (Nat.le_ceil _)
  linarith only [hc,h1]

end Scale

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A B : Finset V}

theorem scaled_cubicHighTest (scale : Scale a b m s q t) (bip : FiveEighths.Sides G A B)
    (hA : (A.card : ℝ) ≤ a) (hB : (B.card : ℝ) ≤ b)
    (hb' : b ≤ t ^ 2) (hp : 4 ≤ P) (ht : 1 ≤ t) (hθ : 1 ≤ a * s / t)
    (hdeg : ∀ u ∈ B, (G.degree u : ℝ) ≤ P * (m / b)) {l : ℕ} (hl : 1 ≤ l)
    (w : V → ℝ) :
    FiveEighths.Procedure (scaledBudget P t l) ((1 / 2) ^ l)
      (FitPromise G A B (rowCap a s P) (gradientTolerance a b m s t P) w)
      (FitResult G A B (rowCap a s P) (cutoff b m s P) (s ^ 2 * m / P ^ 10) w) := by
  have hp' : 0 < P := by linarith
  have := scale.ha
  have := scale.hb
  have := scale.hm
  have := scale.hs
  have := scale.ht
  have hτ : 0 < cutoff b m s P := by unfold cutoff; positivity
  have hδ : 0 ≤ gradientTolerance a b m s t P := by
    unfold gradientTolerance cubicTolerance
    positivity
  have hr : 0 ≤ rowCap a s P := by unfold rowCap; positivity
  exact (cubicHighTest G bip w hr (by positivity) hτ hδ (by positivity)
    (one_div_le_one_div_of_le zero_lt_one hθ |>.trans (by norm_num)) hdeg hl).weaken
    (fun _ => id) (fun _ _ _ h => ⟨fun hn => ⟨(h.1 hn).1,(h.1 hn).2.trans
      ((add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2)) hτ.le)
        le_rfl).trans (scale.cubic_low hp))⟩,h.2⟩)
    (scale.cubic_budget hA hB hb' hp ht) le_rfl

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
