import QuantumQueryProblems.GraphCollision.Lower.Tree.Rivals

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Charging forced and excited registers at a single level

A forced register costs its bias divided by a moment bound. A marker
costs a share of the available cutoff, split evenly over the full set of
candidate markers. Summation in the opposite order uses only codegrees.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section


variable {G A : Type} [DecidableEq G] [DecidableEq A] {q μ H B : ℝ}

def siteCost (q μ H : ℝ) (U M : Finset G) (g : G) : ℝ :=
  (if g ∈ U then q / (μ + 2) ^ 2 else 0) +
    if g ∈ M then (2 * H + 1) / M.card else 0

theorem siteCost_nonneg (hq : 0 ≤ q) (hH : 0 < H) (μ : ℝ) (U M : Finset G) (g : G) :
    0 ≤ siteCost q μ H U M g := by
  unfold siteCost
  split_ifs <;> positivity

theorem siteCost_forced (hH : 0 < H) (q μ : ℝ) {U : Finset G} (M : Finset G) {g : G}
    (hg : g ∈ U) : q / (μ + 2) ^ 2 ≤ siteCost q μ H U M g := by
  rw [siteCost, ite_eq_left hg]
  apply le_add_of_nonneg_right
  split <;> positivity

theorem siteCost_marked (hq : 0 ≤ q) (hH : 0 < H) (μ : ℝ) (U : Finset G) {M : Finset G}
    {g : G} (hg : g ∈ M) {l : ℝ} (hl : 0 ≤ l) (hm : (M.card : ℝ) ≤ 2 * H + l) :
    1 / (1 + l) ≤ siteCost q μ H U M g := by
  have hc : (0 : ℝ) < M.card := by exact_mod_cast card_pos.mpr ⟨_,hg⟩
  rw [siteCost, ite_eq_left hg]
  refine le_trans ?_ (le_add_of_nonneg_left (by split <;> positivity))
  rw [div_le_div_iff₀ (by positivity) hc]
  nlinarith

private theorem charge_sum (P : Finset A) (L : A → Finset G) (y : G)
    (hB : 0 ≤ B) (hc : ∀ g, g ≠ y → (((P.filter fun a => g ∈ L a).card) : ℝ) ≤ B)
    (U : Finset G) {C : ℝ} (hC : 0 ≤ C) :
    (∑ a ∈ P, ∑ g ∈ (L a).erase y, if g ∈ U then C else 0) ≤ (U.card * C) * B := by
  have he (a : A) : (∑ g ∈ (L a).erase y, if g ∈ U then C else 0) =
      ∑ g ∈ U, if g ∈ (L a).erase y then C else 0 := by
    rw [← sum_filter, ← sum_filter, filter_mem_eq_inter, filter_mem_eq_inter, inter_comm]
  simp only [he]
  rw [sum_comm, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun g _ => ?_
  by_cases hg : g = y
  · simp [hg,mul_nonneg hC hB]
  simp only [mem_erase,ne_eq,hg,not_false_eq_true,true_and]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_right (hc _ hg) hC

theorem siteCost_sum (P : Finset A) (L : A → Finset G) (y : G) (hB : 0 ≤ B)
    (hc : ∀ g, g ≠ y → ((P.filter fun a => g ∈ L a).card : ℝ) ≤ B)
    (hq : 0 ≤ q) (hH : 0 < H) (U M : Finset G)
    (hu : (U.card : ℝ) * q ≤ (2 * H) * (μ + 2) ^ 2) (hμ : 0 ≤ μ) :
    (∑ a ∈ P, ∑ g ∈ (L a).erase y, siteCost q μ H U M g) ≤ (4 * H + 1) * B := by
  simp only [siteCost, sum_add_distrib]
  refine (add_le_add (charge_sum P L y hB hc U (by positivity))
    (charge_sum P L y hB hc M (by positivity))).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hB
  have hu' : (U.card : ℝ) * (q / (μ + 2) ^ 2) ≤ 2 * H := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact hu
  have hm : (M.card : ℝ) * ((2 * H + 1) / M.card) ≤ 2 * H + 1 := by
    by_cases he : M.card = 0
    · simp only [he,Nat.cast_zero,zero_mul]
      positivity
    rw [mul_div_cancel₀ _ (by exact_mod_cast he : (M.card : ℝ) ≠ 0)]
  linarith

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
