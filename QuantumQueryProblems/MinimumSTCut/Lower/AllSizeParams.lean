import QuantumQueryProblems.MinimumSTCut.Lower.HardGraph
import Mathlib.Algebra.Order.Floor.Semiring

set_option linter.style.header false

/-!
# Sizing the four-clique family for arbitrary vertex count and real weight cap

For `n ≥ 33`, choose the largest grid size `4q+1 ≤ n` with `8 ∣ q`.
The largest integral heavy weight usable by the counting proof is
`min q ⌊τ⌋₊`. Rounding both parameters loses at most a factor eight
compared to the lower bound on the embedded grid.
-/

namespace QuantumQueryProblems.MinimumSTCut.Lower

/-- Block size, rounded down to a multiple of eight. -/
def allSizeQ (n : ℕ) : ℕ := 8 * ((n-1) / 32)

/-- Number of vertices on the unpadded grid. -/
abbrev allSizeN₀ (n : ℕ) : ℕ := 4 * allSizeQ n + 1

/-- Legal integral heavy weight. The graph never needs a weight larger than its block size. -/
noncomputable def allSizeW (n : ℕ) (τ : ℝ) : ℕ := min (allSizeQ n) ⌊τ⌋₊

theorem allSizeQ_ge {n : ℕ} (hn : 33 ≤ n) : 8 ≤ allSizeQ n := by
  unfold allSizeQ
  omega

theorem allSizeQ_dvd (n : ℕ) : 8 ∣ allSizeQ n :=
  ⟨(n-1) / 32,rfl⟩

theorem allSizeN₀_le {n : ℕ} (hn : 33 ≤ n) : allSizeN₀ n ≤ n := by
  unfold allSizeN₀ allSizeQ
  omega

theorem allSizeN_le_twice_grid {n : ℕ} (hn : 33 ≤ n) : n ≤ 2 * allSizeN₀ n := by
  unfold allSizeN₀ allSizeQ
  omega

theorem allSizeN_le_eight_blocks {n : ℕ} (hn : 33 ≤ n) : n ≤ 8 * allSizeQ n := by
  unfold allSizeQ
  omega

theorem allSizeW_pos {n : ℕ} {τ : ℝ} (hn : 33 ≤ n) (hτ : 1 ≤ τ) :
    1 ≤ allSizeW n τ := by
  apply le_min
  · exact (by decide : 1 ≤ 8).trans (allSizeQ_ge hn)
  · exact (Nat.one_le_floor_iff _).2 hτ

theorem allSizeW_le_q (n : ℕ) (τ : ℝ) : allSizeW n τ ≤ allSizeQ n :=
  min_le_left _ _

theorem allSizeW_le_tau {n : ℕ} {τ : ℝ} (hτ : 1 ≤ τ) : (allSizeW n τ : ℝ) ≤ τ := by
  have h : allSizeW n τ ≤ ⌊τ⌋₊ := min_le_right _ _
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by linarith : 0 ≤ τ))

/-- Either the core size caps `W`, while `n ≤ 8q`; or the rounded weight caps it, and
`τ < ⌊τ⌋₊ + 1 ≤ 2⌊τ⌋₊`. -/
theorem allSize_min_le_eight_weight {n : ℕ} {τ : ℝ} (hn : 33 ≤ n) (hτ : 1 ≤ τ) :
    min (n:ℝ) τ ≤ 8 * (allSizeW n τ : ℝ) := by
  unfold allSizeW
  by_cases h : allSizeQ n ≤ ⌊τ⌋₊
  · rw [min_eq_left h]
    exact (min_le_left (n:ℝ) τ).trans (by exact_mod_cast allSizeN_le_eight_blocks hn)
  · rw [min_eq_right (le_of_not_ge h)]
    have hfloor : (1:ℝ) ≤ (⌊τ⌋₊ : ℝ) := by
      exact_mod_cast (Nat.one_le_floor_iff τ).2 hτ
    exact (min_le_right (n:ℝ) τ).trans (by linarith [Nat.lt_floor_add_one τ])

/-- Transfer the grid scale `n₀ √(n₀W)/6120` to every `n ≥ 33` and all real `τ ≥ 1`. -/
theorem allSizeScale {n : ℕ} {τ : ℝ} (hn : 33 ≤ n) (hτ : 1 ≤ τ) :
    (n:ℝ) * Real.sqrt ((n:ℝ) * min (n:ℝ) τ) / 48960 ≤
      (allSizeN₀ n : ℝ) * Real.sqrt ((allSizeN₀ n : ℝ) * allSizeW n τ) / 6120 := by
  have hN : (n:ℝ) ≤ 2 * (allSizeN₀ n : ℝ) := by exact_mod_cast allSizeN_le_twice_grid hn
  have hmin : 0 ≤ min (n:ℝ) τ := le_min (Nat.cast_nonneg n) (by linarith)
  have hmul := mul_le_mul hN (allSize_min_le_eight_weight hn hτ) hmin
    (by positivity : 0 ≤ 2 * (allSizeN₀ n : ℝ))
  have hroot : Real.sqrt ((n:ℝ) * min (n:ℝ) τ) ≤
      4 * Real.sqrt ((allSizeN₀ n : ℝ) * allSizeW n τ) := by
    have hr := Real.sqrt_le_sqrt hmul
    rw [show 2*(allSizeN₀ n : ℝ)*(8*(allSizeW n τ : ℝ)) =
        16*((allSizeN₀ n : ℝ)*allSizeW n τ) by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16)] at hr
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
    simpa only [h16] using hr
  have hprod := mul_le_mul hN hroot (Real.sqrt_nonneg _)
    (by positivity : 0 ≤ 2 * (allSizeN₀ n : ℝ))
  linarith only [hprod]

end QuantumQueryProblems.MinimumSTCut.Lower
