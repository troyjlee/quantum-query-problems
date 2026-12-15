import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Reduction
import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.MoveCost
import QuantumQueryProblems.GraphCollision.Lower.Tree.DirectBound
import QuantumQueryProblems.GraphCollision.Lower.Tree.Assembly
import QuantumQueryProblems.GraphCollision.Lower.Tree.RemovalBound
import QuantumQueryProblems.GraphCollision.Lower.Tree.Cancellation
import QuantumQueryProblems.GraphCollision.Lower.Tree.Intertwine
import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Label
import QuantumQueryProblems.GraphCollision.Lower.Tree.Support
import QuantumQueryProblems.GraphCollision.Lower.Tree.Promise

set_option linter.style.header false

/-!
# Transfer from the local tree estimates to the quantitative lower bound

The design, the input oracle, the numerator and denominator estimates, the
padding and the growth estimate are combined here. The endpoint
theorems are unconditional.
-/

open QuantumQueryComplexity Real Filter
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

variable {z k : ℕ}

open QuantumQueryProblems.GraphCollision.Lower.Tree
open QuantumQueryProblems.GraphCollision.Lower.Tree.Design

lemma Balanced.direct_budget {p r s : ℝ} (h : Balanced z k (labels z k) p r s)
    (hz : 6 ≤ z) (hk : (k : ℝ) ≤ log z) :
    directFee z (labels z k) p s (threshold z k) (Alphabet z k) (Terminal z k) ≤ 3 ^ 2 := by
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
  have hzk : (z : ℝ) ^ k ≤ R := by
    unfold R
    rw [radix,Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast hz') (by omega)
  have hm : labels z k * s + 1 ≤ R ^ 2 := by
    unfold R
    linarith [h.mean_bound hz hk, show (0 : ℝ) ≤ k * z * r by positivity]
  unfold directFee
  refine (mul_le_mul_of_nonneg_left (fees hz' k hd) (by positivity)).trans ?_
  calc
    _ = 640 * (p * Δ) * (labels z k * s + 1) * (z : ℝ)^k * (k + 1) * z / R ^ 30 := by ring
    _ ≤ R ^ 4 * R ^ 2 * R ^ 2 * R * R * R / R ^ 30 := by
      have h640 : 640 ≤ R ^ 4 :=
        (by norm_num : (640 : ℝ) ≤ 6 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hr6 _)
      have ht : p * Δ ≤ R ^ 2 := h.total_mass hz'
      gcongr
    _ = R ^ 11 / R ^ 30 := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hR' (by decide))
    _ ≤ _ := by norm_num

private theorem small_label {p r s : ℝ} (h : Balanced z k (labels z k) p r s)
    (hz : 1 ≤ z) :
    ((z : ℝ) ^ k * labels z k) * ((1 / (radix z k : ℝ)) ^ 2 * p) ≤ 1 := by
  have hk : (z : ℝ) ^ k ≤ radix z k := by
    rw [radix, Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast hz) (by omega)
  have hR : (0 : ℝ) < radix z k := by exact_mod_cast hz.trans (radix_ge hz k)
  calc
    _ = (z : ℝ) ^ k * (p * labels z k) / (radix z k : ℝ) ^ 2 := by field_simp
    _ ≤ radix z k * (radix z k : ℝ) / (radix z k : ℝ) ^ 2 := by
      have := h.point
      gcongr
      exact h.point_cap
    _ = 1 := by field_simp

theorem tree_denominator {D : Shape z k} (hbig : 6 ≤ z)
    (hk : (k : ℝ) ≤ log z)
    (reg : D.Regular z (labels z k)) (sp : D.Sparse z (labels z k)) :
    D.Denominator (plant z k (labels z k)) (activate z) (mark z (labels z k))
      (D.weights (threshold z k)) := by
  have hz : 1 < z := by omega
  have H := balanced_tree hz k
  have hr := H.active_cap.trans (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  have hs := H.label_cap.trans (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  have he := D.removal_le reg sp H.point.le (H.point_le hz.le) H.active.le hr
    H.label.le hs (threshold z k) (threshold_pos hz.le _) (H.deleted_budget hbig)
  have hR : (1 : ℝ) ≤ radix z k := by exact_mod_cast hz.le.trans (radix_ge hz.le k)
  have hcancel := D.cancellation reg sp H.point.le (H.point_le hz.le)
    H.active.le hr H.label.le hs H.balance (threshold_pos hz.le) (by positivity)
    (one_div_le_one_div_of_le zero_lt_one hR |>.trans (by norm_num))
    (small_label H hz.le) (H.cancellation_budget hbig hk)
  exact D.denominator_of_local reg hz.le H.point.le (H.point_le hz.le)
    H.active.le hr H.label.le hs (threshold z k) he hcancel
    (fun v => ⟨D.moving_support H.point.le (H.point_le hz.le) H.active.le hr H.label.le hs _ v,
      (fun i l t _ => H.prefix_norm hbig hk reg sp v i l t), by
        rw [D.direct_eq H.point (H.point_le hz.le) H.active.le hr H.label.le hs]
        exact D.direct_bound reg sp hz.le H.point.le (H.point_le hz.le) H.active.le hr
          H.label.le hs H.order (threshold_pos hz.le) (H.direct_budget hbig hk) v⟩)

theorem tree_certificate {D : Shape z k} (hbig : 6 ≤ z)
    (hk : (k : ℝ) ≤ log z)
    (reg : D.Regular z (labels z k)) (sp : D.Sparse z (labels z k)) :
    Tree.Certificate D.graph (side z k) z k := by
  have hz : 1 < z := by omega
  have H := balanced_tree hz k
  have hd := hz.le.trans (label_count_ge hz.le k)
  have hr := H.active_cap.trans (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  have hb := tree_denominator hbig hk reg sp
  have hc := D.certificate reg H.point.le (H.point_le hz.le) H.active.le hr
    H.label.le H.label_cap hd H.level_mean H.terminal_mean H.balance
    (D.weights (threshold z k)) (D.weights_empty _) hb
  simpa only [Point, Fintype.card_fin] using hc

theorem finite_tree_matrices : FiniteMatrices :=
  ⟨6, fun _ _ hz _ _ hk _ reg sp => tree_certificate hz hk reg sp⟩

open Classical in
/-- Quantitative superpolylogarithmic improvement over the square-root bound. -/
theorem tree_lower {c : ℝ} (hc : c < 1 / (8 * log 2)) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      √(n : ℝ) * exp (c * (log (log n)) ^ 2) ≤ boundedErrorQQuery (graphCollision G) :=
  lower_of_finiteMatrices finite_tree_matrices hc

open Classical in
/-- The lower bound for a scaled signed adversary after adding isolated vertices. -/
theorem tree_score {c : ℝ} (hc : c < 1 / (8 * log 2)) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) ∧
      √(n : ℝ) * exp (c * (log (log n)) ^ 2) ≤ score G := by
  filter_upwards [exists_instance 6 hc] with n hn
  obtain ⟨w, hw⟩ := hn
  refine ⟨w.graph, w.D.bipartite w.embed, w.bound.trans ?_⟩
  have hbig : 6 ≤ w.z := by have := w.big; omega
  have hz : 1 ≤ w.z := by omega
  have hb := tree_denominator hbig w.depth_le w.regular w.sparse
  have b := w.probabilities
  have he := w.D.promise_gain w.embed w.regular b.point.le (b.point_le hz) b.active.le
    (b.active_cap.trans (by norm_num)) b.label.le b.label_cap (hz.trans (label_count_ge hz _))
    b.level_mean b.terminal_mean b.balance (w.D.weights_empty _) hb
  unfold Instance.graph gain
  convert he using 1
  · simp [Point]
  · congr 2

open Classical in
/-- The same graph has the promised lower bound after adding isolated vertices. -/
theorem tree_promise {c : ℝ} (hc : c < 1 / (8 * log 2)) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) ∧
      √(n : ℝ) * exp (c * (log (log n)) ^ 2) ≤ promisedQueries G := by
  filter_upwards [tree_score hc] with n hn
  obtain ⟨G,hb,hg⟩ := hn
  exact ⟨G,hb,hg.trans (score_le_queries _)⟩

open Classical in
theorem tree_superpolylog (a C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      C * √(n : ℝ) * (log n) ^ a < boundedErrorQQuery (graphCollision G) :=
  superpolylog_of_finiteMatrices finite_tree_matrices a C

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
