import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Rectangular

set_option linter.style.header false

/-!
# The unrestricted graph bound from the three local procedures

This file supplies the double-cover reduction and explicit polylogarithmic
bookkeeping. The parameter k controls the local allowance and has to be
fixed independently of the number of vertices. The public endpoints in
`Public` instantiate all three procedures and set k to 4100.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V] {k m n : ℕ}

/-- Cost of the double cover. The zero-vertex case requires no oracle at all. -/
def budget (k n : ℕ) :=
  if n = 0 then 0 else unrestrictedBudget (2 * n) k ((n : ℝ) ^ ((13 : ℝ) / 21))

def constant (k : ℕ) : ℝ := 10 ^ 7 * 10 ^ 7 * 3 * 65536 ^ (k + 600)

def logPower (k : ℕ) : ℕ := 3 * (k + 600) + 2

private theorem one_isolation_le (hm : m ≤ 2 * n) (q : ℕ) :
    (isolationBudget m q : ℝ) + 1 ≤ 10 ^ 7 * ((q : ℝ) + 1) * (1 + Real.log (n + 1)) := by
  have hl : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  have h := mul_le_mul_of_nonneg_left (guesses_label_le hm)
    (show 0 ≤ 10 ^ 6 * ((q : ℝ) + 1) by positivity)
  have h' := (isolationBudget_le m q).trans h
  linarith [show 0 ≤ q * Real.log (n + 1) by positivity,Nat.cast_nonneg (α := ℝ) q]

theorem unrestrictedBudget_le (hm : m ≤ 2 * n) (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (unrestrictedBudget m k t : ℝ) ≤ constant k * t * (1 + Real.log (n + 1)) ^ logPower k := by
  let L := 1 + Real.log (n + 1)
  let p := overheadN m
  let z := totalQuota k p t
  have hl : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by simp))
  have hp : 1 ≤ p := (overheadN_spec m).one
  have h₁ : (z : ℝ) + 1 ≤ 3 * (p ^ (k + 600) * t) := by
    have hc := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp (n := k + 600)) ht
    unfold z totalQuota
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hc)]
  have h₂ : p ≤ 65536 * L ^ 3 := overheadN_label_le hm
  change (isolationBudget m (isolationBudget m z) : ℝ) ≤ constant k * t * L ^ logPower k
  calc
    _ ≤ 10 ^ 7 * ((isolationBudget m z : ℝ) + 1) * L :=
      (le_add_of_nonneg_right zero_le_one).trans (one_isolation_le hm _)
    _ ≤ 10 ^ 7 * (10 ^ 7 * ((z : ℝ) + 1) * L) * L := by
      have := one_isolation_le hm z
      gcongr
    _ ≤ 10 ^ 7 * (10 ^ 7 * (3 * (p ^ (k + 600) * t)) * L) * L := by gcongr
    _ ≤ 10 ^ 7 * (10 ^ 7 * (3 * ((65536 * L ^ 3) ^ (k + 600) * t)) * L) * L := by gcongr
    _ = _ := by
      unfold constant logPower
      rw [mul_pow,← pow_mul,pow_add L _ 2,sq]
      ac_rfl

theorem budget_le (k n : ℕ) :
    (budget k n : ℝ) ≤ constant k * (n : ℝ) ^ ((13 : ℝ) / 21) *
      (1 + Real.log (n + 1)) ^ logPower k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [budget,Real.zero_rpow (by norm_num : ((13 : ℝ) / 21) ≠ 0)]
  rw [budget,ite_eq_right hn.ne']
  exact unrestrictedBudget_le le_rfl _ (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))

/-- A fixed-budget algorithm on the original graph, given just the local
methods on the doubled index type. -/
theorem exists_alg_of_local (methods : LocalMethods (V × Bool) k)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (budget k (Fintype.card V)) id (graphCollision G) (1 / 16) := by
  classical
  unfold budget
  split
  next h =>
    refine ⟨Unit,inferInstance,inferInstance,constAlg V Bool false,fun x => ?_⟩
    have hx : graphCollision G x = false := by
      apply Bool.eq_false_iff.mpr
      intro hx
      obtain ⟨u,v,he,_,_⟩ := (graphCollision_eq_true_iff x).mp hx
      have htwo := Fintype.one_lt_card_iff.mpr ⟨u,v,G.ne_of_adj he⟩
      omega
    rw [hx]
    simp [QAlg.prob,constAlg]
  next h =>
    apply exists_alg_of_thinTests G
    intro H hH
    have s := (sides_doubleCover G).mono hH
    have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Nat.pos_of_ne_zero h
    have shape := shape_of_sizes hn le_rfl
    rw [rectTarget_balanced hn] at shape
    have fit : FitsSides (copySide V false) (copySide V true)
        (Fintype.card V) (Fintype.card V) := .inl ⟨by simp,by simp⟩
    have result := column_isolation s
      (fun _ le => matching_test methods (s.mono le) shape fit) le_rfl
    rw [card_doubleCover_vertices] at result
    exact result

theorem boundedErrorQQuery_of_local (methods : LocalMethods (V × Bool) k)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    boundedErrorQQuery (graphCollision G) ≤ budget k (Fintype.card V) := by
  obtain ⟨W,_,_,A,h⟩ := exists_alg_of_local methods G
  exact qQueryOn_le (h.mono (by norm_num : (1 : ℝ) / 16 ≤ 1 / 3))

/-- The real-valued bound with an explicit logarithmic exponent. -/
theorem thirteenTwentyFirsts_of_local (methods : LocalMethods (V × Bool) k)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      constant k * (Fintype.card V : ℝ) ^ ((13 : ℝ) / 21) *
        (1 + Real.log (Fintype.card V + 1)) ^ logPower k :=
  (Nat.cast_le.mpr (boundedErrorQQuery_of_local methods G)).trans (budget_le _ _)

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
