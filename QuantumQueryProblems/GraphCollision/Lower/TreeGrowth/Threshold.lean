import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Probabilities

set_option linter.style.header false

/-!
# The cutoffs for the branching adversary

Use the branching factor divided by R^30. This normalization works at
the final level as well, with the number of labels divided by d in place
of the branching factor.
-/

open Real Filter
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

variable {z k : ℕ}

def capacity (z k : ℕ) (i : Fin (k + 1)) : ℕ := terminal z k ^ (2 ^ (k - i.val))
def threshold (z k : ℕ) (i : Fin (k + 1)) : ℝ :=
  (capacity z k i : ℝ) / (radix z k : ℝ) ^ 30

theorem capacity_last (z k : ℕ) : capacity z k (Fin.last k) = terminal z k := by
  simp [capacity]

theorem capacity_level (z k : ℕ) (i : Fin k) :
    capacity z k i.castSucc = Fintype.card (Alphabet z k i) := by
  simp [Alphabet, branch_eq, capacity, branch]

theorem terminal_card (z k : ℕ) :
    Fintype.card (Terminal z k) = labels z k * terminal z k := by simp [Terminal]

theorem radix_ge (_hz : 1 ≤ z) (k : ℕ) : z ≤ radix z k :=
  Nat.le_self_pow (by omega) _

theorem radix_le_labels (hz : 1 ≤ z) (k : ℕ) : radix z k ≤ labels z k := by
  have he : radix z k ≤ terminal z k := Nat.le_self_pow (by decide) _
  exact (he.trans (terminal_le_width hz k)).trans (Nat.le_self_pow (by decide) _)

theorem threshold_pos (hz : 1 ≤ z) (i : Fin (k + 1)) : 0 < threshold z k i := by
  unfold threshold capacity terminal radix
  positivity

theorem threshold_min (hz : 1 ≤ z) (i : Fin (k + 1)) :
    (radix z k : ℝ) ^ 70 ≤ threshold z k i := by
  have hR := hz.trans (radix_ge hz k)
  have hR' : (0 : ℝ) < radix z k := by exact_mod_cast hR
  rw [threshold, le_div_iff₀ (by positivity), ← pow_add]
  have ht : terminal z k ≤ capacity z k i := Nat.le_self_pow (by positivity) _
  simpa only [terminal, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr ht

theorem threshold_identity (hz : 1 ≤ z) (i : Fin (k + 1)) :
    (threshold z k i) ^ 2 =
      (radix z k : ℝ) ^ 40 * (terminal z k : ℝ) ^ (2 ^ (k + 1 - i.val) - 1 : ℕ) := by
  have hR : (0 : ℝ) < radix z k := by exact_mod_cast hz.trans (radix_ge hz k)
  have he : k + 1 - i.val = k - i.val + 1 := by omega
  have ht : 1 ≤ 2 ^ (k + 1 - i.val) := Nat.one_le_pow _ _ (by decide)
  have hexp : 2 ^ (k + 1 - i.val) - 1 + 1 = 2 ^ (k - i.val) * 2 := by
    rw [Nat.sub_add_cancel ht, he, pow_succ]
  rw [threshold, capacity, Nat.cast_pow, div_pow, ← pow_mul, div_eq_iff (by positivity),
    ← hexp, pow_succ, mul_right_comm, mul_comm _ ((terminal z k : ℝ) ^ _)]
  unfold terminal
  rw [Nat.cast_pow]
  ring

theorem Balanced.point_le {p r s : ℝ} (b : Balanced z k (labels z k) p r s)
    (hz : 1 ≤ z) : p ≤ 1 := by
  have hd := hz.trans (label_count_ge hz k)
  have hd' : (0 : ℝ) < labels z k := by exact_mod_cast hd
  exact (mul_le_mul_iff_left₀ hd').mp (by
    rw [one_mul]
    exact b.point_cap.trans (Nat.cast_le.mpr (radix_le_labels hz k)))

/-- Cost of the assigned sector of a deleted-point query. -/
theorem Balanced.deleted_budget {p r s : ℝ} (b : Balanced z k (labels z k) p r s)
    (hz : 6 ≤ z) :
    (z : ℝ) ^ k * ((2 * threshold z k (Fin.last k) + 1) *
      (2 * (labels z k : ℝ) ^ 2 / Fintype.card (Terminal z k))) * p ≤ 1 := by
  have hz' : 1 ≤ z := by omega
  have hR : (6 : ℝ) ≤ radix z k := by exact_mod_cast hz.trans (radix_ge hz' k)
  have hR' : (0 : ℝ) < radix z k := by linarith
  have ht : (0 : ℝ) < terminal z k := by rw [terminal, Nat.cast_pow]; positivity
  have hd : (0 : ℝ) < labels z k := by exact_mod_cast hz'.trans (label_count_ge hz' k)
  have hk : (z : ℝ) ^ k ≤ radix z k := by
    rw [radix, Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast hz') (by omega)
  have hh : 1 ≤ threshold z k (Fin.last k) :=
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ radix z k)).trans (threshold_min hz' _)
  have h2 : 2 * threshold z k (Fin.last k) + 1 ≤ 3 * threshold z k (Fin.last k) := by linarith
  have hp := b.point
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity))
      (by positivity)) hp.le) ?_
  rw [threshold, capacity_last, terminal_card, Nat.cast_mul]
  calc
    _ = 6 * (z : ℝ) ^ k * (p * labels z k) / (radix z k : ℝ) ^ 30 := by
      field_simp
      norm_num
    _ ≤ radix z k * (radix z k : ℝ) * radix z k / (radix z k : ℝ) ^ 30 := by
      gcongr
      exact b.point_cap
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity), one_mul, ← sq, ← pow_succ]
      exact pow_le_pow_right₀ (by linarith) (by decide)

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
