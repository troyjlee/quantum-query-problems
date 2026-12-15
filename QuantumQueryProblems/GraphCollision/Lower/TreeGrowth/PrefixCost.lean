import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Label
import QuantumQueryProblems.GraphCollision.Lower.Tree.Prefix

set_option linter.style.header false

/-!
# Summing the commutators

At a prefix with width A and cutoff H we have H² = R⁴⁰ A. This
absorbs the entire number dA of possible planted labels.
-/

open QuantumQueryComplexity Real Filter
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

open Finset QuantumQueryProblems.GraphCollision.Lower.Tree.Design

private lemma suffix (k : ℕ) (i : Fin (k + 1)) :
    (∑ j : Fin k, if j.val < i.val then 0 else 2 ^ (k - j.val)) + 1 =
      2 ^ (k + 1 - i.val) - 1 := by
  induction k with
  | zero => simp [Fin.eq_zero i]
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simpa using level_sum (k + 1)
    | succ i =>
      rw [Fin.sum_univ_succ]
      simpa only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, Nat.succ_lt_succ_iff,
        ite_true, zero_add, Nat.succ_sub_succ_eq_sub] using ih i

variable {z k : ℕ}

theorem descendants_size (i : Fin (k + 1)) (t : Tree.Path (Alphabet z k)) :
    (descendants i t (Terminal z k)).card =
      labels z k * terminal z k ^ (2 ^ (k + 1 - i.val) - 1) := by
  rw [descendants, card_product, Fintype.card_piFinset, card_univ, terminal_card,
    mul_left_comm, ← suffix, pow_succ, ← prod_pow_eq_pow_sum]
  congr 2
  refine prod_congr rfl fun j _ => ?_
  split
  · simp
  · rw [card_univ, ← capacity_level]
    rfl

theorem threshold_one (hz : 1 ≤ z) (i : Fin (k + 1)) : 1 ≤ threshold z k i :=
  (one_le_pow₀ (by exact_mod_cast hz.trans (radix_ge hz k))).trans (threshold_min hz i)

def movement (z k : ℕ) (p H : ℝ) := (radix z k : ℝ) ^ 6 * √p / H

private theorem numerical {R p Δ d H n : ℝ} (hR : 6 ≤ R) (hp : 0 ≤ p) (hd : 0 < d)
    (hΔ : d ≤ Δ) (hb : p * Δ ≤ R ^ 2) (hH : R ^ 70 ≤ H)
    (hn : R ^ 40 * n = d * H ^ 2) :
    prefixCost d Δ H p (R ^ 6 * √p / H) n ≤ 1 / (R * R) := by
  have hr : 0 < R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hhm : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hdelt : 0 < Δ := hd.trans_le hΔ
  have ha : 2 * (p * Δ) * (p * d) * R ^ 12 ≤ R ^ 34 := by
    have hle := (mul_le_mul_of_nonneg_left hΔ hp).trans hb
    calc
      _ ≤ R * R ^ 2 * R ^ 2 * R ^ 12 := by gcongr; linarith
      _ = R ^ 17 := by ring
      _ ≤ _ := pow_le_pow_right₀ hr1 (by decide)
  have he : √(2 * Δ * n * ((R ^ 6 * √p / H) ^ 2 * p)) ≤ 1 / R ^ 3 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt hp]
    have hen : n = d * H ^ 2 / R ^ 40 := (eq_div_iff (by positivity)).mpr
      ((mul_comm _ _).trans hn)
    rw [hen]
    calc
      _ = (2 * (p * Δ) * (p * d) * R ^ 12) / R ^ 40 := by field_simp
      _ ≤ R ^ 34 / R ^ 40 := div_le_div_of_nonneg_right ha (by positivity)
      _ = _ := by field_simp
  have hs : √(2 * Δ * H * (R ^ 6 * √p / H) ^ 2) ≤ 1 / R ^ 3 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt hp]
    calc
      _ = 2 * (p * Δ) * R ^ 12 / H := by field_simp
      _ ≤ R * R ^ 2 * R ^ 12 / R ^ 70 := by gcongr; linarith
      _ = 1 / R ^ 55 := by field_simp
      _ ≤ _ := by
        rw [div_pow, one_pow, ← pow_mul]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr1 (by decide))
  have hm : √(d * H * (R ^ 6 * √p / H) ^ 2) ≤ 1 / R ^ 3 := by
    refine le_trans ?_ hs
    gcongr
    linarith
  unfold prefixCost
  refine (add_le_add (add_le_add he hm) hs).trans ?_
  field_simp
  linarith

theorem Balanced.level_sum_bound {p r s : ℝ} (h : Balanced z k (labels z k) p r s)
    (hz : 6 ≤ z) (hk : (k : ℝ) ≤ log z) (i : Fin (k + 1)) (t : Tree.Path (Alphabet z k)) :
    prefixCost (labels z k) ((z : ℝ) ^ k * labels z k) (threshold z k i) p
      (movement z k p (threshold z k i)) (descendants i t (Terminal z k)).card ≤
      1 / (((k : ℝ) + 1) * (z : ℝ) ^ k) := by
  have hz' : 1 ≤ z := by omega
  have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hz'
  have hr : (z : ℝ) ≤ radix z k := by exact_mod_cast radix_ge hz' k
  have hd : (0 : ℝ) < labels z k := by exact_mod_cast hz'.trans (label_count_ge hz' k)
  refine (numerical (by exact_mod_cast hz.trans (radix_ge hz' k)) h.point.le hd
    (le_mul_of_one_le_left hd.le (one_le_pow₀ hzr))
    (h.total_mass hz') (threshold_min hz' _) ?_).trans ?_
  · rw [descendants_size, threshold_identity hz', Nat.cast_mul, Nat.cast_pow]
    ring
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul
    ((depth_le_base hz' hk).trans hr) ?_ (by positivity) (by positivity))
  rw [radix, Nat.cast_pow]
  exact pow_le_pow_right₀ hzr (by omega)

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
