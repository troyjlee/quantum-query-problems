import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import QuantumQueryProblems.MinimumSTCut.Upper.CheckedEnum

set_option linter.style.header false

/-! Public worst-case budgets for a single-branch floor-half recursion. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper

open MinimumCut.Upper

/-- Any sequence of floor-half recursive calls exhausts the public logarithmic
depth bound. No randomness or correctness assumption is needed for this budget. -/
theorem halving_budget_le (cost : ℕ → ℕ) (stop : ℕ → Prop) (N C : ℕ)
    (hzero : stop 0) (hc0 : cost 0 = 0)
    (hstop : ∀ n ≤ N, stop n → cost n ≤ C)
    (hstep : ∀ n ≤ N, ¬ stop n → cost n ≤ cost (n / 2) + C) :
    cost N ≤ (Nat.log 2 N + 1) * C := by
  have aux (l : ℕ) : ∀ n ≤ N, n < 2 ^ l → cost n ≤ l * C := by
    induction l with
    | zero =>
      intro n _ hn
      simp at hn
      subst n
      simp [hc0]
    | succ l ih =>
      intro n hn hnL
      rw [Nat.succ_mul]
      by_cases h : stop n
      · exact (hstop n hn h).trans (Nat.le_add_left _ _)
      · have hz : n ≠ 0 := by
          intro he
          subst n
          exact h hzero
        have hhalf : n / 2 < 2 ^ l := by
          rw [pow_succ] at hnL
          omega
        exact (hstep n hn h).trans
          (Nat.add_le_add_right (ih (n / 2) ((Nat.div_le_self _ _).trans hn) hhalf) C)
  exact aux _ N le_rfl (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)

/-- A common integer square certificate absorbs all capped enum stages.
At any exact-read node the cost is its local size, bounded by the bottom
threshold or by the full-cap length. -/
theorem checked_halving_budget_le (cost cap repeats : ℕ → ℕ) (bottom N T S B : ℕ)
    (hs : 1 ≤ S) (hB : 1 ≤ B) (hprod : N * (T + 1) ≤ B ^ 2)
    (hcap : ∀ n ≤ N, cap n ≤ min n T)
    (hreps : ∀ n ≤ N, 1 ≤ repeats n ∧ repeats n ≤ S)
    (hstop : ∀ n ≤ N, (n ≤ bottom ∨ cap n = n) → cost n ≤ n)
    (hstep : ∀ n ≤ N, ¬ (n ≤ bottom ∨ cap n = n) →
      cost n ≤ cost (n / 2) + (4 * repeats n * enumBudget n (cap n) + cap n)) :
    cost N ≤ (Nat.log 2 N + 1) * max bottom (294913 * S * B) := by
  apply halving_budget_le cost (fun n => n ≤ bottom ∨ cap n = n)
    (hzero := Or.inl (Nat.zero_le _))
    (hc0 := Nat.le_zero.mp (hstop 0 (Nat.zero_le _) (Or.inl (Nat.zero_le _))))
  · intro n hn hhalt
    apply (hstop n hn hhalt).trans
    rcases hhalt with hb | hc
    · exact hb.trans (le_max_left _ _)
    · have hp : n * (n + 1) ≤ B ^ 2 := calc
        n * (n + 1) = n * (cap n + 1) := by rw [hc]
        _ ≤ N * (T + 1) :=
          Nat.mul_le_mul hn (Nat.add_le_add_right ((hcap n hn).trans (min_le_right _ _)) _)
        _ ≤ B ^ 2 := hprod
      have hb : n ≤ B := by
        have hp' : n * n ≤ B * B := by
          simpa only [pow_two] using
            (Nat.mul_le_mul_left n (Nat.le_succ n)).trans hp
        by_contra! h
        exact (not_le_of_gt (Nat.mul_self_lt_mul_self h)) hp'
      have h1 : 1 ≤ 294913 * S := by
        have hh := Nat.mul_le_mul_left 294913 hs
        omega
      exact hb.trans ((by simpa using Nat.mul_le_mul_right B h1 : B ≤ 294913 * S * B).trans
        (le_max_right _ _))
  · intro n hn hhalt
    apply (hstep n hn hhalt).trans
    apply Nat.add_le_add_left
    apply _root_.le_trans _ (le_max_right _ _)
    have ht := (hcap n hn).trans (min_le_right _ _)
    have hp : n * (cap n + 1) ≤ B ^ 2 :=
      (Nat.mul_le_mul hn (Nat.add_le_add_right ht _)).trans hprod
    exact (checked_enum_budget_le_of_product n (cap n) (repeats n) B
      ((hcap n hn).trans (min_le_left _ _)) (hreps n hn).1 hB hp).trans
      (Nat.mul_le_mul_right B (Nat.mul_le_mul_left _ (hreps n hn).2))

/-- Instantiate the integer certificate by rounding the square root upward. -/
theorem checked_halving_budget_le_sqrt (cost cap repeats : ℕ → ℕ) (bottom N T S : ℕ)
    (hs : 1 ≤ S)
    (hcap : ∀ n ≤ N, cap n ≤ min n T)
    (hreps : ∀ n ≤ N, 1 ≤ repeats n ∧ repeats n ≤ S)
    (hstop : ∀ n ≤ N, (n ≤ bottom ∨ cap n = n) → cost n ≤ n)
    (hstep : ∀ n ≤ N, ¬ (n ≤ bottom ∨ cap n = n) →
      cost n ≤ cost (n / 2) + (4 * repeats n * enumBudget n (cap n) + cap n)) :
    cost N ≤ (Nat.log 2 N + 1) * max bottom (294913 * S * ((N * (T + 1)).sqrt + 1)) := by
  apply checked_halving_budget_le cost cap repeats bottom N T S _ hs (Nat.succ_pos _)
    (Nat.lt_succ_sqrt' _).le hcap hreps hstop hstep

end QuantumQueryProblems.MinimumSTCut.Upper
