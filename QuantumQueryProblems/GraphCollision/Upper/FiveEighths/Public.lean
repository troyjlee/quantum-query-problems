import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedLift
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Overhead

/-!
# Cost of the five-eighths algorithm on arbitrary graphs

The bipartite double cover has `2n` labels with `n` per side. Thus the overhead
is evaluated at `2n`, while the power `5/8` applies to `n`. The signed isolation
step removes the positive promise at a cost of at most one further logarithm.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity FiveEighths

noncomputable section

/-- Value queries for graph collision at error at most `1/16`. -/
def fiveEighthsBudget (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    isolationBudget (2 * n) ⌈overheadN (2 * n) ^ 700 * (n : ℝ) ^ ((5 : ℝ) / 8)⌉₊

/-- An explicit absolute constant for the power and logarithm bound. -/
def fiveEighthsConstant : ℝ := 10 ^ 6 * 3 * 5 * 65536 ^ 700

namespace FiveEighths

private theorem label_log_le {m n : ℕ} (hm : m ≤ 2 * n) :
    1 + Real.log (↑m + 1) ≤ 2 * (1 + Real.log (n + 1)) := by
  have h : (↑m : ℝ) + 1 ≤ (n + 1 : ℝ) ^ 2 := by
    have hm' := Nat.cast_le (α := ℝ) |>.mpr hm
    push_cast at hm'
    nlinarith
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hh
  push_cast at hh
  linarith

theorem overheadN_label_le {m n : ℕ} (hm : m ≤ 2 * n) :
    overheadN m ≤ 65536 * (1 + Real.log (n + 1)) ^ 3 := by
  have h := label_log_le hm
  have hl : 0 ≤ Real.log (↑m + 1) := Real.log_nonneg (by simp)
  calc
    _ ≤ 8192 * (1 + Real.log (↑m + 1)) ^ 3 := overheadN_le _
    _ ≤ 8192 * (2 * (1 + Real.log (n + 1))) ^ 3 := by gcongr
    _ = _ := by ring

theorem guesses_label_le {m n : ℕ} (hm : m ≤ 2 * n) :
    Real.sqrt (Isolation.guesses m) ≤ 5 * (1 + Real.log (n + 1)) := by
  have hc : m ≤ 2 ^ levelN m :=
    (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hg : (Isolation.guesses m : ℝ) ≤ (levelN m : ℝ) + 1 :=
    by exact_mod_cast Nat.add_le_add_right (Nat.clog_le_of_le_pow hc) 1
  have hg1 : (1 : ℝ) ≤ Isolation.guesses m :=
    by exact_mod_cast Nat.succ_pos (Nat.clog 2 m)
  have h0 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  refine le_trans (Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hg1 (by decide : 2 ≠ 0)⟩) ?_
  linarith [label_log_le hm, levelN_le m]

private theorem rounded_le {x : ℝ} (hx : 1 ≤ x) :
    (⌈x⌉₊ : ℝ) + 1 ≤ 3 * x := by
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)]

private theorem budget_arithmetic {p L t g : ℝ}
    (hp : 1 ≤ p) (ht : 1 ≤ t) (hL : 1 ≤ L) (hg : 0 ≤ g)
    (hpL : p ≤ 65536 * L ^ 3) (hgL : g ≤ 5 * L) :
    10 ^ 6 * ((⌈p ^ 700 * t⌉₊ : ℝ) + 1) * g ≤ fiveEighthsConstant * t * L ^ 2101 := by
  have hr := rounded_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 700) hp) ht)
  have h := zero_le_one.trans hp
  have h' := zero_le_one.trans ht
  have h'' := zero_le_one.trans hL
  calc
    _ ≤ 10 ^ 6 * (3 * (p ^ 700 * t)) * g := by gcongr
    _ ≤ 10 ^ 6 * (3 * ((65536 * L ^ 3) ^ 700 * t)) * (5 * L) := by gcongr
    _ = _ := by
      rw [mul_pow, ← pow_mul, show 3 * 700 = 2100 by decide, pow_succ L 2100]
      unfold fiveEighthsConstant
      ac_rfl

/-- Bound the isolation overhead on at most twice the original number of
labels. This covers both a bipartite graph and a bipartite double cover. -/
theorem isolationBudget_overhead_le_of_le {m n : ℕ} (hm : m ≤ 2 * n) {z : ℝ} (hz : 1 ≤ z) :
    (isolationBudget m ⌈overheadN m ^ 700 * z⌉₊ : ℝ) ≤
      fiveEighthsConstant * z * (1 + Real.log (n + 1)) ^ 2101 := by
  have hL : 1 ≤ 1 + Real.log (n + 1) := le_add_of_nonneg_right (Real.log_nonneg (by simp))
  exact (isolationBudget_le _ _).trans (budget_arithmetic (overheadN_spec _).one hz hL
    (Real.sqrt_nonneg _) (overheadN_label_le hm) (guesses_label_le hm))

/-- Bound the cost of removing the promise on a bipartite graph. -/
theorem isolationBudget_overhead_le (n : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (isolationBudget n ⌈overheadN n ^ 700 * z⌉₊ : ℝ) ≤
      fiveEighthsConstant * z * (1 + Real.log (n + 1)) ^ 2101 :=
  isolationBudget_overhead_le_of_le (by omega) hz

end FiveEighths

/-- Explicit logarithmic overhead, valid for every number of vertices. -/
theorem fiveEighthsBudget_le (n : ℕ) :
    (fiveEighthsBudget n : ℝ) ≤
      fiveEighthsConstant * (n : ℝ) ^ ((5 : ℝ) / 8) * (1 + Real.log (n + 1)) ^ 2101 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fiveEighthsBudget, Real.zero_rpow (by norm_num : ((5 : ℝ) / 8) ≠ 0)]
  rw [fiveEighthsBudget, ite_eq_right hn.ne']
  have ht : 1 ≤ (n : ℝ) ^ ((5 : ℝ) / 8) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  exact isolationBudget_overhead_le_of_le le_rfl ht

namespace FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Apply the promised test to each isolated double cover. This gives a
fixed-budget algorithm even on an empty vertex type. -/
theorem exists_alg_of_double_tests (G : SimpleGraph V) [DecidableRel G.Adj]
    (tests : ∀ H : SimpleGraph (V × Bool),
      Sides H (copySide V false) (copySide V true) → 1 ≤ Fintype.card V →
      ThinTest H (copySide V false) (copySide V true)
        ⌈overheadN (Fintype.card (V × Bool)) ^ 700 *
          (Fintype.card V : ℝ) ^ ((5 : ℝ) / 8)⌉₊) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (fiveEighthsBudget (Fintype.card V))
        id (graphCollision G) (1 / 16) := by
  classical
  unfold fiveEighthsBudget
  split
  next h =>
    refine ⟨Unit, inferInstance, inferInstance, constAlg V Bool false, fun x => ?_⟩
    have hx : graphCollision G x = false := by
      apply Bool.eq_false_iff.mpr
      intro hx
      obtain ⟨u, v, he, _, _⟩ := (graphCollision_eq_true_iff x).mp hx
      have htwo := Fintype.one_lt_card_iff.mpr ⟨u, v, G.ne_of_adj he⟩
      omega
    rw [hx]
    simp [QAlg.prob, constAlg]
  next h =>
    apply exists_alg_of_thinTests G
    intro H hH
    have ht := tests H ((sides_doubleCover G).mono hH) (Nat.pos_of_ne_zero h)
    rw [card_doubleCover_vertices] at ht
    exact ht

/-- Repeating with a linear number of dyadic levels makes the error
at most the prescribed inverse power of `n + 1`. -/
theorem amplification_error_le (n a : ℕ) :
    (1 / 2 : ℝ) ^ ((a + 1) * levelN n) ≤ (n + 1 : ℝ) ^ (-(a : ℝ)) := by
  rw [one_div_pow, Real.rpow_neg (by positivity), Real.rpow_natCast, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc
    _ ≤ ((2 : ℝ) ^ levelN n) ^ a := by
      have h := (levelN_lt n).le
      gcongr
    _ = 2 ^ (a * levelN n) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- Amplification with a logarithmic dependence on the failure parameter. -/
theorem amplification_error {ε : ℝ} (he : 0 < ε) :
    (1 / 2 : ℝ) ^ (⌈2 * Real.log (1 / ε)⌉₊ + 1) ≤ ε := by
  rw [← Real.log_le_log_iff (by positivity) he, Real.log_pow]
  have hhalf : Real.log (1 / 2) ≤ -(1 / 2) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
  refine (mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg _)).trans ?_
  have hexp := Nat.le_ceil (2 * Real.log (1 / ε))
  rw [one_div, Real.log_inv] at hexp ⊢
  push_cast
  linarith

end FiveEighths

/-- Budget for any positive choice of error parameter. -/
def fiveEighthsErrorBudget (n : ℕ) (ε : ℝ) : ℕ :=
  4 * (⌈2 * Real.log (1 / ε)⌉₊ + 1) * fiveEighthsBudget n

theorem fiveEighthsErrorBudget_le (n : ℕ) {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) :
    (fiveEighthsErrorBudget n ε : ℝ) ≤
      8 * (1 + Real.log (1 / ε)) * (fiveEighthsConstant * (n : ℝ) ^ ((5 : ℝ) / 8) *
        (1 + Real.log (n + 1)) ^ 2101) := by
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((le_div_iff₀ he).mpr (by simpa using h1))
  have hc : 4 * ((⌈2 * Real.log (1 / ε)⌉₊ : ℝ) + 1) ≤ 8 * (1 + Real.log (1 / ε)) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log (1 / ε))]
  unfold fiveEighthsErrorBudget
  push_cast
  exact mul_le_mul hc (fiveEighthsBudget_le n) (by positivity) (by positivity)

/-- Budget for error at most `(n + 1) ^ (-a)`. -/
def fiveEighthsHighBudget (n a : ℕ) : ℕ :=
  4 * ((a + 1) * levelN n) * fiveEighthsBudget n

/-- The high probability version costs one more logarithm. -/
theorem fiveEighthsHighBudget_le (n a : ℕ) :
    (fiveEighthsHighBudget n a : ℝ) ≤
      8 * fiveEighthsConstant * (a + 1 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 8) *
        (1 + Real.log (n + 1)) ^ 2102 := by
  have h := fiveEighthsBudget_le n
  have hL := levelN_le n
  have hL' : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  unfold fiveEighthsHighBudget
  push_cast
  calc
    _ ≤ 4 * ((a + 1 : ℝ) * (2 * (1 + Real.log (n + 1)))) *
        (fiveEighthsConstant * (n : ℝ) ^ ((5 : ℝ) / 8) *
          (1 + Real.log (n + 1)) ^ 2101) := by gcongr
    _ = _ := by
      rw [pow_succ _ 2101, show (8 : ℝ) = 4 * 2 by norm_num]
      ac_rfl

end

end QuantumQueryProblems.GraphCollision.Upper
