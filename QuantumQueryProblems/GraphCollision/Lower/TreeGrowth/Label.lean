import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Threshold

set_option linter.style.header false

/-!
# Scalar cancellation estimates

The factor from the sum of the sibling and terminal charges is R^(-30).
The remaining factors, including the mean number of released indices,
fit inside the available slack.
-/

open Real Filter
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

variable {z k : ℕ} {p r s : ℝ}

lemma depth_le_base (hz : 1 ≤ z) (hk : (k : ℝ) ≤ log z) :
    (k : ℝ) + 1 ≤ z := by
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  linarith [log_le_sub_one_of_pos hz']

lemma Balanced.mean_bound (h : Balanced z k (labels z k) p r s)
    (hz : 6 ≤ z) (hk : (k : ℝ) ≤ log z) :
    (k : ℝ) * z * r + labels z k * s + 2 ≤ (radix z k : ℝ) ^ 2 := by
  have hz' : 1 ≤ z := by omega
  have hz₀ : (6 : ℝ) ≤ z := by exact_mod_cast hz
  have hr : (z : ℝ) ≤ radix z k := by exact_mod_cast radix_ge hz' k
  have hk' := depth_le_base hz' hk
  rw [mul_assoc, h.level_mean, h.terminal_mean]
  have hh := mul_le_mul hk' (log_le_sub_one_of_pos (by linarith : (0 : ℝ) < z))
    (log_nonneg (by linarith)) (by positivity)
  nlinarith [pow_le_pow_left₀ (by positivity) hr 2]

lemma Balanced.total_mass (h : Balanced z k (labels z k) p r s) (hz : 1 ≤ z) :
    p * ((z : ℝ) ^ k * labels z k) ≤ (radix z k : ℝ) ^ 2 := by
  have hk : (z : ℝ) ^ k ≤ radix z k := by
    rw [radix, Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast hz) (by omega)
  rw [mul_left_comm, sq]
  exact mul_le_mul hk h.point_cap (mul_nonneg h.point.le (by positivity)) (by positivity)

lemma fee (hz : 1 ≤ z) (i : Fin (k + 1)) {u Δ : ℝ} (hu : 0 < u) (hΔ : 0 ≤ Δ) :
    (4 * threshold z k i + 1) * (2 * Δ * u / (capacity z k i : ℝ)) ≤
      10 * Δ * u / (radix z k : ℝ) ^ 30 := by
  have hr : (1 : ℝ) ≤ radix z k := by exact_mod_cast hz.trans (radix_ge hz k)
  have hh : 1 ≤ threshold z k i := (one_le_pow₀ hr).trans (threshold_min hz _)
  have hz₀ : 0 < z := hz
  have hc : (0 : ℝ) < capacity z k i := by unfold capacity terminal radix; positivity
  refine (mul_le_mul_of_nonneg_right (show 4 * threshold z k i + 1 ≤
    5 * threshold z k i by linarith) (by positivity)).trans_eq ?_
  unfold threshold
  field_simp
  ring

lemma fees (hz : 1 ≤ z) (k : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (∑ i : Fin k, (4 * threshold z k i.castSucc + 1) *
      (2 * Δ * z / Fintype.card (Alphabet z k i))) +
      (4 * threshold z k (Fin.last k) + 1) *
        (2 * Δ * labels z k / Fintype.card (Terminal z k)) ≤
    ((k : ℝ) + 1) * (10 * Δ * z / (radix z k : ℝ) ^ 30) := by
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hd : (0 : ℝ) < labels z k := by exact_mod_cast hz.trans (label_count_ge hz k)
  rw [add_mul (k : ℝ), one_mul]
  apply add_le_add
  · have ha := Finset.sum_le_sum (s := Finset.univ)
      (fun i (_ : i ∈ Finset.univ) => fee hz (Fin.castSucc (n := k) i)
        (by positivity : (0 : ℝ) < z) hΔ)
    simpa only [capacity_level, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using ha
  · rw [terminal_card, Nat.cast_mul, ← capacity_last, mul_comm (labels z k : ℝ),
      mul_div_mul_right _ _ hd.ne']
    simpa using (fee hz (Fin.last k) zero_lt_one hΔ).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz' (by positivity)) (by positivity))

theorem Balanced.cancellation_budget (h : Balanced z k (labels z k) p r s)
    (hz : 6 ≤ z) (hk : (k : ℝ) ≤ log z) :
    2 * p * ((k : ℝ) * z * r + labels z k * s + 2) ^ 2 *
      ((∑ i : Fin k, (4 * threshold z k i.castSucc + 1) *
        (2 * ((z : ℝ) ^ k * labels z k) * z / Fintype.card (Alphabet z k i))) +
      (4 * threshold z k (Fin.last k) + 1) * (2 * ((z : ℝ) ^ k * labels z k) *
        labels z k / Fintype.card (Terminal z k))) ≤ (1 / (radix z k : ℝ)) ^ 2 := by
  have hz' : 1 ≤ z := by omega
  have hr : (z : ℝ) ≤ radix z k := by exact_mod_cast radix_ge hz' k
  have hr6 : (6 : ℝ) ≤ radix z k := by exact_mod_cast hz.trans (radix_ge hz' k)
  have hR : (0 : ℝ) < radix z k := by linarith
  have hR' : (1 : ℝ) ≤ radix z k := by linarith
  have hp := h.point
  have hs := h.label
  have ha := h.active
  let Δ := (z : ℝ) ^ k * labels z k
  let R := (radix z k : ℝ)
  have hd : 0 ≤ Δ := by unfold Δ; positivity
  have hR0 : 0 < R := hR
  have hk' := (depth_le_base hz' hk).trans hr
  calc
    _ ≤ 2 * p * (R ^ 2) ^ 2 * (((k : ℝ) + 1) * (10 * Δ * z / R ^ 30)) := by
      refine mul_le_mul_of_nonneg_left (fees hz' k hd) (by positivity) |>.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (h.mean_bound hz hk) 2) (by positivity)) (by positivity)
    _ = 20 * (p * Δ) * (R ^ 2) ^ 2 * ((k : ℝ) + 1) * z / R ^ 30 := by ring
    _ ≤ R ^ 2 * R ^ 2 * (R ^ 2) ^ 2 * R * R / R ^ 30 := by
      have h20 : 20 ≤ R ^ 2 := by unfold R; nlinarith
      have ht : p * Δ ≤ R ^ 2 := h.total_mass hz'
      gcongr
    _ = 1 / R ^ 20 := by field_simp
    _ ≤ _ := by
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR' (by decide))

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
