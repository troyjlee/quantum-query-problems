import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.PrefixCost
import QuantumQueryProblems.GraphCollision.Lower.Tree.LabelMovement

set_option linter.style.header false

/-!
# Prefix bounds for every query

The costs at an individual edge fit in R⁶√p/H for both kinds of
queries. The numerical estimates for the stack then apply uniformly.
-/

open QuantumQueryComplexity Real Filter
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

open QuantumQueryProblems.GraphCollision.Lower.Tree
open QuantumQueryProblems.GraphCollision.Lower.Tree.Design
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096

variable {z k : ℕ} {p r s : ℝ}

lemma Balanced.point_half (h : Balanced z k (labels z k) p r s) (hz : 6 ≤ z) :
    p ≤ 1 / 2 := by
  have hz' : 1 ≤ z := by omega
  have hR : (6 : ℝ) ≤ radix z k := by exact_mod_cast hz.trans (radix_ge hz' k)
  have hw : (radix z k : ℝ) ≤ width z k := by
    exact_mod_cast (show radix z k ≤ terminal z k from Nat.le_self_pow (by decide) _).trans
      (terminal_le_width hz' k)
  have hR' : 2 * (radix z k : ℝ) ≤ labels z k := by
    rw [labels, Nat.cast_pow]
    nlinarith
  have hd : (0 : ℝ) < labels z k := by linarith
  exact le_of_mul_le_mul_right (h.point_cap.trans (by linarith)) hd

theorem Balanced.movement_bound (h : Balanced z k (labels z k) p r s) (hz : 6 ≤ z)
    (hk : (k : ℝ) ≤ log z) {D : Shape z k} (reg : D.Regular z (labels z k))
    (v : Point z k ⊕ (Path (Alphabet z k) × Terminal z k))
    (i : Fin (k + 1)) (e : D.edges) (ha : D.away v e) :
    ‖D.weightedMovement p r s (threshold z k) v i e‖ ≤ movement z k p (threshold z k i) := by
  have hz' : 1 ≤ z := by omega
  have hR : (6 : ℝ) ≤ radix z k := by exact_mod_cast hz.trans (radix_ge hz' k)
  have hR' : (1 : ℝ) ≤ radix z k := by linarith
  have hzR : (z : ℝ) ≤ radix z k := by exact_mod_cast radix_ge hz' k
  have hkR := (depth_le_base hz' hk).trans hzR
  have hr := h.active_cap.trans (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  have hs := h.label_cap.trans (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  have hi := threshold_pos hz' i
  let R := (radix z k : ℝ)
  have h0 : 0 < R := by unfold R; linarith
  have hp := h.point
  unfold movement
  cases v with
  | inl a =>
    have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast hz'
    have hzk : (z : ℝ) ^ k ≤ R := by
      unfold R
      rw [radix, Nat.cast_pow]
      exact pow_le_pow_right₀ hz1 (by omega)
    have hc : 200 ≤ R ^ 3 := by
      exact le_trans (by norm_num : (200 : ℝ) ≤ 6 ^ 3) (pow_le_pow_left₀ (by norm_num) hR 3)
    have hm : 1 + (k : ℝ) + k * z * r + labels z k * s ≤ 2 * R ^ 2 := by
      unfold R
      nlinarith [h.mean_bound hz hk]
    refine (D.point_movement reg h.point.le (h.point_half hz) h.active.le hr h.label.le hs
      (threshold z k) i hi a e ha).trans ?_
    have hr' := h.active
    have hs' := h.label
    calc
      _ ≤ 100 * R * (2 * R ^ 2) * √p / threshold z k i := by gcongr
      _ = 200 * R ^ 3 * √p / threshold z k i := by ring
      _ ≤ R ^ 3 * R ^ 3 * √p / threshold z k i := by gcongr
      _ = _ := by rw [← pow_add]
  | inr x =>
    have h4 : (4 : ℝ) ^ (k + 1) ≤ R := by
      unfold R
      rw [radix, Nat.cast_pow]
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast show 4 ≤ z by omega) _
    refine (D.label_movement h.point.le (h.point_le hz') h.active.le hr h.label.le hs
      (threshold z k) i hi ha).trans ?_
    calc
      _ ≤ R * (R * R * √p / threshold z k i) := by
        have hf : (5 : ℝ) ≤ R := by unfold R; linarith
        have ho := h.order
        gcongr
      _ = R ^ 3 * √p / threshold z k i := by ring
      _ ≤ _ := by
        have hpw : R ^ 3 ≤ R ^ 6 := pow_le_pow_right₀ hR' (by decide)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpw (by positivity)) hi.le

theorem Balanced.prefix_norm (h : Balanced z k (labels z k) p r s) (hz : 6 ≤ z)
    (hk : (k : ℝ) ≤ log z) {D : Shape z k} (reg : D.Regular z (labels z k))
    (sp : D.Sparse z (labels z k)) (v : Point z k ⊕ (Path (Alphabet z k) × Terminal z k))
    (i : Fin (k + 1)) (l : List (Fin (k + 1))) (t : Path (Alphabet z k)) :
    ‖Tree.stack (Tree.onlyOn (fun e : D.edges => Tree.Shared i t e.1.2.1)
      (D.moving p r s (threshold z k) v i l))‖ ≤ 1 / (((k : ℝ) + 1) * (z : ℝ) ^ k) := by
  have hz' : 1 ≤ z := by omega
  have hi := threshold_pos hz' i
  have hm : 0 ≤ movement z k p (threshold z k i) := by unfold movement; positivity
  exact (D.prefix_bound reg sp h.point.le (h.point_le hz') h.active.le
    (h.active_cap.trans (by norm_num)) h.label.le (h.label_cap.trans (by norm_num))
    (threshold z k) v i (threshold_one hz' i) t l hm (h.movement_bound hz hk reg v i)).trans
    (h.level_sum_bound hz hk i t)

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
