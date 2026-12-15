import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Depth

set_option linter.style.header false

/-!
# The gain from growing depth

All logarithms are natural. The limit coefficient is expressed by quantifying over
all smaller real coefficients, with one threshold for all larger integer input sizes.
-/

open Real Filter
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

def leading : ℝ := 1 / (8 * log 2)

def target (n : ℕ) (c : ℝ) : ℝ := √(n : ℝ) * exp (c * (log (log n)) ^ 2)

def gain (z k : ℕ) : ℝ :=
  √((side z k : ℝ) * (log z / 10) ^ (k + 1)) / 1000

theorem leading_pos : 0 < leading := by
  unfold leading
  have h := log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

theorem log_target {n : ℕ} (hn : 0 < n) (c : ℝ) :
    log (target n c) = log n / 2 + c * (log (log n)) ^ 2 := by
  rw [target,log_mul (by positivity) (by positivity),log_exp,log_sqrt (by positivity)]

theorem log_gain {z k : ℕ} (hz : 1 < z) :
    log (TreeGrowth.gain z k) =
      (log (side z k) + (k + 1 : ℝ) * log (log z / 10)) / 2 - log 1000 := by
  have hz' : 0 < z := by omega
  have hl := log_pos (by exact_mod_cast hz : 1 < (z : ℝ))
  have hs : 0 < side z k := by unfold side; positivity
  rw [gain,log_div (by positivity) (by norm_num),log_sqrt (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  rfl

theorem Choice.log_gain_ge {n z k : ℕ} {δ : ℝ} (h : Choice n z k δ)
    (hz : 1 < z) (hl : 0 ≤ log (log n)) (hδ : δ ≤ 1 / 2) :
    log n / 2 - 1 - log 1000 +
      ((1/2 - δ) / (4 * log 2)) * (log (log n)) ^ 2 ≤ log (TreeGrowth.gain z k) := by
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  have h1 : log (log n) / (2 * log 2) ≤ (k : ℝ) + 1 :=
    (div_le_iff₀' (by positivity)).mpr h.depth_ge
  have h2 := mul_le_mul h1 h.gain (mul_nonneg (sub_nonneg.mpr hδ) hl) (by positivity)
  have h3 : (1/2 - δ) / (4 * log 2) * (log (log n)) ^ 2 =
      (log (log n) / (2 * log 2) * ((1/2 - δ) * log (log n))) / 2 := by
    field_simp
    ring
  rw [log_gain hz,h3]
  linarith [h.retained]

theorem choose_loss {c : ℝ} (hc : c < leading) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ c < (1/2 - δ) / (4 * log 2) := by
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  unfold leading at hc
  rw [lt_div_iff₀ (by positivity)] at hc
  refine ⟨min (1/4) ((1/2 - c * (4 * log 2))/2), lt_min (by norm_num) (by linarith),
    (min_le_left _ _).trans (by norm_num), ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  linarith [min_le_right (1/4 : ℝ) ((1/2 - c * (4 * log 2))/2)]

/-- The exact power gain survives both the integer padding and the factor 1000. -/
theorem eventually_target_le_gain (z₀ : ℕ) {c : ℝ} (hc : c < leading) :
    ∀ᶠ n : ℕ in atTop, ∃ z k : ℕ, z₀ ≤ z ∧ 1 ≤ k ∧ (k : ℝ) ≤ log z ∧
      2 * side z k ≤ n ∧ target n c ≤ gain z k := by
  obtain ⟨δ,hδ,hδ',hc'⟩ := choose_loss hc
  let gap := (1/2 - δ) / (4 * log 2) - c
  have hgap : 0 < gap := sub_pos.mpr hc'
  filter_upwards [choose_eventually (max z₀ 2) hδ,
    tendsto_loglog.eventually (eventually_ge_atTop 1),
    tendsto_loglog.eventually (eventually_ge_atTop ((1 + log 1000) / gap)),
    eventually_gt_atTop 0] with n hn hl hm hp
  obtain ⟨z,k,hz,h⟩ := hn
  obtain ⟨hz₀,hz'⟩ := max_le_iff.mp hz
  have hlog := log_pos (by exact_mod_cast (show 1 < z by omega) : 1 < (z : ℝ))
  have hzp : 0 < z := by omega
  have hs : 0 < side z k := by unfold side; positivity
  refine ⟨z,k,hz₀,h.kpos,h.depth_le,h.size,?_⟩
  rw [← log_le_log_iff (by unfold target; positivity) (by unfold gain; positivity),log_target hp]
  apply le_trans _ (h.log_gain_ge (by omega) (zero_le_one.trans hl) hδ')
  have hsq : log (log n) ≤ (log (log n)) ^ 2 := le_self_pow₀ hl (by decide)
  have hgg := (div_le_iff₀ hgap).mp (hm.trans hsq)
  unfold gap at hgg
  linarith

/-- With a positive coefficient the target dominates any fixed power of the log. -/
theorem eventually_polylog_lt_target {c : ℝ} (hc : 0 < c) (a C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * √(n : ℝ) * (log n) ^ a < target n c := by
  filter_upwards [eventually_gt_atTop 1,
    tendsto_loglog.eventually (eventually_gt_atTop 1),
    tendsto_loglog.eventually (eventually_gt_atTop ((a + |C|) / c))] with n hn hl hm
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlp := log_pos (by exact_mod_cast hn : 1 < (n : ℝ))
  have hCc : C < exp |C| := lt_of_lt_of_le
    (lt_add_of_le_of_pos (le_abs_self C) zero_lt_one) (add_one_le_exp _)
  have hpow : |C| + log (log n) * a < c * (log (log n)) ^ 2 := by
    have hm' := (div_lt_iff₀ hc).mp hm
    have hi := mul_lt_mul_of_pos_right hm' (zero_lt_one.trans hl)
    nlinarith [mul_nonneg (abs_nonneg C) (sub_nonneg.mpr hl.le)]
  rw [target,rpow_def_of_pos hlp,mul_comm C,mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact (mul_lt_mul_of_pos_right hCc (exp_pos _)).trans
    ((exp_add _ _).symm.trans_lt (exp_lt_exp.mpr hpow))

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
