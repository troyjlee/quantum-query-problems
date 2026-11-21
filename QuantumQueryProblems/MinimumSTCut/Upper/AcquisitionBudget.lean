import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Sqrt
import QuantumQueryProblems.MinimumSTCut.Upper.CheckedEnum

set_option linter.style.header false

/-! Public integer budgets for the physical degree-bucket acquisition. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper

open MinimumCut.Upper

/-- Hard cap for the known physical length `N` and raw degree bucket `h`. -/
def acquisitionCap (n K N h : ℕ) : ℕ := min N (2340 * n * K / h)

theorem acquisitionCap_eq_floor (n K N h : ℕ) :
    acquisitionCap n K N h = min N ⌊2340 * (n : ℚ) * K / h⌋₊ := by
  unfold acquisitionCap
  rw [Nat.floor_div_natCast]
  norm_cast

theorem acquisitionCap_le (n K N h : ℕ) : acquisitionCap n K N h ≤ N :=
  min_le_left _ _

/-- The product of slot count and cap is of order `n² K`. -/
theorem acquisitionCap_product (n K N h : ℕ) (hslots : N ≤ 2 * n * h) :
    N * acquisitionCap n K N h ≤ 4680 * n ^ 2 * K := by
  calc
    _ ≤ (2 * n * h) * (2340 * n * K / h) :=
      Nat.mul_le_mul hslots (min_le_right _ _)
    _ = (2 * n) * ((2340 * n * K / h) * h) := by ring
    _ ≤ (2 * n) * (2340 * n * K) := by
      apply Nat.mul_le_mul_left
      exact Nat.div_mul_le_self _ _
    _ = _ := by ring

private theorem acquisitionCap_product_succ (n K N h : ℕ)
    (hslots : N ≤ 2 * n * h) (hmax : h ≤ n) (hK : 1 ≤ K) :
    N * (acquisitionCap n K N h + 1) ≤ (69 * n * (K.sqrt + 1)) ^ 2 := by
  have hd : N ≤ 2 * n ^ 2 := by
    calc
      _ ≤ 2 * n * h := hslots
      _ ≤ 2 * n * n := Nat.mul_le_mul_left _ hmax
      _ = _ := by ring
  have hdK : N ≤ 2 * n ^ 2 * K :=
    hd.trans (by simpa using Nat.mul_le_mul_left (2 * n ^ 2) hK)
  calc
    _ ≤ 4680 * n ^ 2 * K + 2 * n ^ 2 * K := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (acquisitionCap_product n K N h hslots) hdK
    _ = 4682 * n ^ 2 * K := by ring
    _ ≤ 69 ^ 2 * n ^ 2 * ((K.sqrt + 1) ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.lt_succ_sqrt' _).le
    _ = _ := by ring

/-- Verified enumeration plus six peel queries per accepted record can be
budgeted together, independently of the stage's observed history. -/
theorem acquisition_with_peel_budget (n K N h repeats : ℕ)
    (hn : 0 < n) (hslots : N ≤ 2 * n * h) (hmax : h ≤ n)
    (hK : 1 ≤ K) (hs : 1 ≤ repeats) :
    4 * repeats * enumBudget N (acquisitionCap n K N h)
      + acquisitionCap n K N h + 6 * acquisitionCap n K N h
      ≤ 294919 * repeats * (69 * n * (K.sqrt + 1)) := by
  let B := 69 * n * (K.sqrt + 1)
  have hB : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (by decide) hn) (Nat.succ_pos _)
  let t := acquisitionCap n K N h
  have hp : N * (t + 1) ≤ B ^ 2 := acquisitionCap_product_succ n K N h hslots hmax hK
  have ht : t ≤ N := acquisitionCap_le _ _ _ _
  have htB : t ≤ B := by
    have h : t * t ≤ B * B := by
      simpa only [pow_two] using (Nat.mul_le_mul ht (Nat.le_succ t)).trans hp
    by_contra! hlt
    exact (not_le_of_gt (Nat.mul_self_lt_mul_self hlt)) h
  change 4 * repeats * enumBudget N t + t + 6 * t ≤ _
  calc
    _ ≤ 294913 * repeats * B + (6 * repeats) * B := by
      apply Nat.add_le_add (checked_enum_budget_le_of_product N t repeats B ht hs hB hp)
      simpa only [Nat.mul_one] using
        (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hs) htB)
    _ = _ := by unfold B; ring

end QuantumQueryProblems.MinimumSTCut.Upper
