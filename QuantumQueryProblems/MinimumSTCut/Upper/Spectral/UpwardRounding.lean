import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.DyadicSampling
import Mathlib.Algebra.Order.Floor.Semiring

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset
open scoped BigOperators

/-- Public denominator `L` (a power of two for fair-bit sampling). -/
noncomputable def roundedNumerator (L : ℕ) (α u : ℝ) : ℕ :=
  ⌈(L : ℝ) * min 1 (α * u)⌉₊

theorem roundedNumerator_le (L : ℕ) (α u : ℝ) : roundedNumerator L α u ≤ L := by
  apply Nat.ceil_le.mpr
  calc
    (L : ℝ) * min 1 (α * u) ≤ (L : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
    _ = (L : ℝ) := mul_one _

theorem roundedNumerator_zero (L : ℕ) (α : ℝ) :
    roundedNumerator L α 0 = 0 := by simp [roundedNumerator]

theorem le_roundedProbability {L : ℕ} (hL : 0 < L) (α u : ℝ) :
    min 1 (α * u) ≤ (roundedNumerator L α u : ℝ) / L := by
  apply (le_div_iff₀ (by exact_mod_cast hL)).mpr
  rw [mul_comm, roundedNumerator]
  exact Nat.le_ceil ((L : ℝ) * min 1 (α * u))

theorem roundedProbability_le {L : ℕ} (hL : 0 < L) {α u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) :
    (roundedNumerator L α u : ℝ) / L ≤ α * u + 1 / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  apply (div_le_iff₀ hL').mpr
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hL'.le
    (le_min zero_le_one (mul_nonneg hα hu)))
  have hm := mul_le_mul_of_nonneg_left (min_le_right 1 (α * u)) hL'.le
  have hz : (α * u + 1 / (L : ℝ)) * L = (L : ℝ) * (α * u) + 1 := by
    rw [add_mul, div_mul_cancel₀ _ hL'.ne', mul_comm (α * u)]
  rw [hz]
  exact hceil.le.trans (add_le_add_left hm 1)

/-- Number of freshly marked positions in the independent coin tuple. -/
def freshMarkCount {n L : ℕ} (k : Fin n → ℕ) (coin : Fin n → Fin L) : ℕ :=
  (univ.filter fun i => (coin i).val < k i).card

theorem freshMarkCount_le {n L : ℕ} (k : Fin n → ℕ) (coin : Fin n → Fin L) :
    freshMarkCount k coin ≤ n := by
  unfold freshMarkCount
  exact (card_filter_le _ _).trans_eq (by simp)

private theorem expect_single_mark {L : ℕ} [NeZero L] (k : ℕ) (hk : k ≤ L) :
    (𝔼 a : Fin L, if a.val < k then (1 : ℝ) else 0) = (k : ℝ) / L := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← Finset.sum_filter]
  simp [card_filter_fin_lt k hk]

theorem expect_freshMarkCount {n L : ℕ} [NeZero L] (k : Fin n → ℕ) (hk : ∀ i, k i ≤ L) :
    (𝔼 coin : Fin n → Fin L, (freshMarkCount k coin : ℝ)) = ∑ i, (k i : ℝ) / L := by
  have hm (coin : Fin n → Fin L) : (freshMarkCount k coin : ℝ) =
      ∑ i, if (coin i).val < k i then (1 : ℝ) else 0 := by
    rw [freshMarkCount, ← Finset.sum_filter]
    simp
  simp only [hm, Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [expect_finTuple_coord i (fun a : Fin L => if a.val < k i then (1 : ℝ) else 0)]
  exact expect_single_mark (k i) (hk i)

/-- Rounding adds at most one to the expected number of retained rows. -/
theorem expect_roundedFreshMarkCount {n L : ℕ} [NeZero L] (hLn : n ≤ L)
    {α : ℝ} (hα : 0 ≤ α) (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (𝔼 coin : Fin n → Fin L, (freshMarkCount (fun i => roundedNumerator L α (u i)) coin : ℝ)) ≤
      α * (∑ i, u i) + 1 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [expect_freshMarkCount _ (fun i => roundedNumerator_le L α (u i))]
  calc
    _ ≤ ∑ i : Fin n, (α * (u i) + 1 / (L : ℝ)) :=
      Finset.sum_le_sum fun i _ => roundedProbability_le hL hα (hu i)
    _ = α * (∑ i, u i) + (n : ℝ) / L := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := add_le_add_right ((div_le_one (by exact_mod_cast hL)).mpr (by exact_mod_cast hLn)) _

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
