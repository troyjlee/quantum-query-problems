import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.AverageFactor
import QuantumQueryProblems.GraphCollision.Upper.BipartiteTest

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Squared costs of rectangular collision tests

A negative input of list counts `k i` uses the cheapest dyadic promise
`2 ^ j - 1 ≥ k i` for each list. This rounds zero to zero and increases every
positive count by a factor of at most two. Only the sum of the counts enters
the final cost bound.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open QuantumQueryComplexity Finset

namespace Average

/-- The number of count promises for each list on an ambient set of size `n`. -/
def levels (n : ℕ) : ℕ := Nat.clog 2 (n + 1) + 1

/-- The mark count covered by a given level. -/
def capacity (j : ℕ) : ℕ := 2 ^ j - 1

lemma le_capacity (k : ℕ) : k ≤ capacity (Nat.clog 2 (k + 1)) := by
  have h := Nat.le_pow_clog (b := 2) (by norm_num) (k + 1)
  unfold capacity
  omega

lemma capacity_le (k : ℕ) : capacity (Nat.clog 2 (k + 1)) ≤ 2 * k := by
  by_cases hk : k = 0
  · simp [capacity, hk]
  have hp := Nat.clog_pos (b := 2) (n := k + 1) (by norm_num) (by omega)
  have h := Nat.pow_pred_clog_lt_self (b := 2) (x := k + 1) (by norm_num) (by omega)
  set j := Nat.clog 2 (k + 1)
  unfold capacity
  rw [show j = j.pred + 1 from (Nat.succ_pred_eq_of_pos hp).symm, pow_succ]
  omega

/-- Common log factor for all the bipartite test budgets. -/
noncomputable def logs (n : ℕ) : ℝ := 1 + Real.log (2 * n + 1)

lemma one_le_logs (n : ℕ) : 1 ≤ logs n := by
  unfold logs
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))

/-- Upper bound on the squared negative cost. -/
noncomputable def negCost (n : ℕ) (T : ℝ) : ℝ := 10 ^ 32 * logs n ^ 2 * T

private noncomputable def mix (R D : ℝ) (k : ℕ) : ℝ :=
  (R ^ 2 * D * k) ^ ((1 : ℝ) / 6)

private lemma mix_six {R D : ℝ} (hD : 0 ≤ D) (k : ℕ) :
    (mix R D k ^ 2) ^ 3 = R ^ 2 * D * k := by
  unfold mix
  rw [← pow_mul, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private lemma bipartite_le {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    {R D : ℝ} (hR : 1 ≤ R) (hD : 1 ≤ D) (har : (a : ℝ) ≤ R) (hbd : (b : ℝ) ≤ D)
    (k : ℕ) :
    charge (bipartiteBudget a b k (1 / 3)) ≤
      10 ^ 15 * (Real.sqrt R + Real.sqrt D + mix R D k) * logs n := by
  have hR0 : 0 ≤ R := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hL := one_le_logs n
  have hL0 : 0 ≤ logs n := by linarith
  have hm0 : 0 ≤ mix R D k := by unfold mix; positivity
  have hL' : 1 + Real.log (a + b + (1 : ℝ)) ≤ logs n := by
    unfold logs
    refine add_le_add le_rfl (Real.log_le_log (by positivity) ?_)
    linarith [show (a : ℝ) ≤ n by exact_mod_cast ha, show (b : ℝ) ≤ n by exact_mod_cast hb]
  have hL1 : 0 ≤ Real.log (a + b + (1 : ℝ)) := by
    apply Real.log_nonneg
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have he : 1 + Real.log (1 / ((1 : ℝ) / 3)) ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 / ((1 : ℝ) / 3) by norm_num)]
  have he0 : 0 ≤ Real.log (1 / ((1 : ℝ) / 3)) := Real.log_nonneg (by norm_num)
  let F := Real.sqrt R + Real.sqrt D + mix R D k
  have hF : 1 ≤ F := by
    have h : Real.sqrt 1 ≤ Real.sqrt R := Real.sqrt_le_sqrt hR
    rw [Real.sqrt_one] at h
    unfold F
    linarith [Real.sqrt_nonneg D]
  have hF' : Real.sqrt a + Real.sqrt b +
      ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6) ≤ F := by
    unfold F mix
    gcongr
  have q : (bipartiteBudget a b k (1 / 3) : ℝ) ≤ 10 ^ 12 * F * logs n * 3 + 1 := by
    unfold bipartiteBudget
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    gcongr
  change 36 * (bipartiteBudget a b k (1 / 3) : ℝ) + 1 ≤ 10 ^ 15 * F * logs n
  linarith only [q, show 1 ≤ F * logs n from one_le_mul_of_one_le_of_one_le hF hL]

private lemma charge_sq_le {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    {R D : ℝ} (hR : 1 ≤ R) (hD : 1 ≤ D) (har : (a : ℝ) ≤ R) (hbd : (b : ℝ) ≤ D)
    (k : ℕ) :
    charge (bipartiteBudget a b k (1 / 3)) ^ 2 ≤
      3 * 10 ^ 30 * logs n ^ 2 * (R + D + mix R D k ^ 2) := by
  have h := pow_le_pow_left₀ (charge_pos _).le (bipartite_le ha hb hR hD har hbd k) 2
  refine h.trans ?_
  have hsq : (Real.sqrt R + Real.sqrt D + mix R D k) ^ 2 ≤ 3 * (R + D + mix R D k ^ 2) := by
    linarith only [Real.sq_sqrt (show 0 ≤ R by linarith), Real.sq_sqrt (show 0 ≤ D by linarith),
      sq_nonneg (Real.sqrt R - Real.sqrt D), sq_nonneg (Real.sqrt R - mix R D k),
      sq_nonneg (Real.sqrt D - mix R D k)]
  rw [mul_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
    (sq_nonneg ((10 : ℝ) ^ 15))) (sq_nonneg (logs n))).trans_eq ?_
  ring

variable {I : Type} [Fintype I]

/-- Sum of squared sixth roots, using a scaled elementary cubic inequality. -/
private lemma mixed_sum_le (k : I → ℕ) {R D M T : ℝ}
    (hR : 1 ≤ R) (hD : 1 ≤ D) (hT : 0 ≤ T)
    (hcost : (Fintype.card I : ℝ) * R ≤ T)
    (hmix : (Fintype.card I : ℝ) ^ 2 * R ^ 2 * D * M ≤ T ^ 3)
    (hmarks : ∑ i, (k i : ℝ) ≤ 2 * M) :
    ∑ i, mix R D (k i) ^ 2 ≤ 3 * T := by
  rcases isEmpty_or_nonempty I with h | h
  · simp only [univ_eq_empty, sum_empty]
    positivity
  let L := (Fintype.card I : ℝ)
  have hL : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  have ht : 0 < T := (mul_pos hL (by linarith : 0 < R)).trans_le hcost
  have hd : 0 ≤ D := by linarith
  have point (i : I) :
      L * T ^ 2 * mix R D (k i) ^ 2 ≤ T ^ 3 + L ^ 3 * R ^ 2 * D * (k i : ℝ) := by
    have hnn : 0 ≤ L * mix R D (k i) ^ 2 := by positivity
    have bound : L * mix R D (k i) ^ 2 * T ^ 2 ≤
        T ^ 3 + (L * mix R D (k i) ^ 2) ^ 3 := by
      rcases le_total (L * mix R D (k i) ^ 2) T with hle | hge
      · linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg T), pow_nonneg hnn 3]
      · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT hge 2) hnn,
          pow_nonneg hT 3]
    rw [mul_pow, mix_six hd] at bound
    linarith only [bound]
  apply le_of_mul_le_mul_left _ (show 0 < L * T ^ 2 by positivity)
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => point i)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left hmarks
    (show 0 ≤ L ^ 3 * R ^ 2 * D by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hmix hL.le
  change L * T ^ 3 + L ^ 3 * R ^ 2 * D * (∑ i, (k i : ℝ)) ≤ _
  change L * (L ^ 2 * R ^ 2 * D * M) ≤ _ at h₂
  linarith only [h₁, h₂]

/-- The aggregate negative cost bound with the actual number of lists. -/
lemma totalCharge_le {n : ℕ} (a b k : I → ℕ)
    (ha : ∀ i, a i ≤ n) (hb : ∀ i, b i ≤ n) {R D M T : ℝ}
    (hR : 1 ≤ R) (hD : 1 ≤ D) (hT : 0 ≤ T)
    (har : ∀ i, (a i : ℝ) ≤ R) (hbd : ∀ i, (b i : ℝ) ≤ D)
    (hrow : (Fintype.card I : ℝ) * R ≤ T)
    (hcol : (Fintype.card I : ℝ) * D ≤ T)
    (hmix : (Fintype.card I : ℝ) ^ 2 * R ^ 2 * D * M ≤ T ^ 3)
    (hmarks : ∑ i, (k i : ℝ) ≤ 2 * M) :
    ∑ i, charge (bipartiteBudget (a i) (b i) (k i) (1 / 3)) ^ 2 ≤ negCost n T := by
  have h₁ := mixed_sum_le k hR hD hT hrow hmix hmarks
  refine (sum_le_sum fun i _ => charge_sq_le (ha i) (hb i) hR hD (har i) (hbd i) (k i)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  unfold negCost
  have h₂ : (Fintype.card I : ℝ) * (R + D) + ∑ i, mix R D (k i) ^ 2 ≤ 5 * T := by
    linarith only [hrow, hcol, h₁]
  refine (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 3 * 10 ^ 30 * logs n ^ 2 by positivity)).trans ?_
  linarith only [show 0 ≤ logs n ^ 2 * T by positivity]

end Average

/-- Query budget for the OR of all lists, at error `1/16`. -/
noncomputable def averageTestBudget (n : ℕ) (T : ℝ) : ℕ :=
  ⌊8192 * (1 + Real.sqrt (Average.negCost n T * Average.levels n))⌋₊

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
