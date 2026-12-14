import QuantumQueryProblems.ImageSize.Lower.Bernstein
import QuantumQueryProblems.ImageSize.Lower.Centering
import Mathlib.LinearAlgebra.Lagrange

set_option linter.style.header false

/-! # The centered polynomial and the dual obstruction

The corrected Bernstein coefficients admit a common polynomial approximation
in the layer number. Interpolation on an arbitrary finite set of integer nodes
annihilates this polynomial. The resulting inequality separates the signed
pairing errors from the high Taylor coefficients.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset Polynomial

noncomputable section

variable {m k J h q : ℕ} {P : ℕ → ℝ[X]}

/-- Corrected coefficient `Q(h)`. -/
def centeredCoeff (m k J h : ℕ) (P : ℕ → ℝ[X]) : ℝ :=
  ∑ i ∈ range (J + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) *
    bernsteinCoeff (m - i) (h - i) (P i)

/-- Corrected polynomial obtained by retaining Taylor orders strictly below `q`. -/
def centeredPart (m k J q : ℕ) (P : ℕ → ℝ[X]) : ℝ[X] :=
  ∑ i ∈ range (J + 1), C ((-1 : ℝ) ^ i * (k.choose i : ℝ)) *
    (bernsteinPart (m - i) q (P i)).comp (X - C (i : ℝ))

/-- A common degree bound, independent of the number of correction terms. -/
theorem natDegree_centeredPart_le (m k J q : ℕ) (P : ℕ → ℝ[X]) :
    (centeredPart m k J q P).natDegree ≤ q - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i _
  refine (natDegree_C_mul_le ..).trans ?_
  rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  exact natDegree_bernsteinPart_le ..

/-- Taylor tail majorant after the signed correction. -/
def taylorRemainder (m k J q h : ℕ) (P : ℕ → ℝ[X]) : ℝ :=
  ∑ i ∈ range (J + 1), (k.choose i : ℝ) *
    ∑ j ∈ Ico q (m - i + 1), |(P i).coeff j| * ((h : ℝ) / m) ^ j

/-- All shifted Bernstein coefficients have a single bound using `h/m`. -/
theorem abs_centeredCoeff_sub_part_le (k : ℕ) (P : ℕ → ℝ[X])
    (hJ : J ≤ h) (hm : h ≤ m) (hq : q ≤ m - J + 1) :
    |centeredCoeff m k J h P - (centeredPart m k J q P).eval (h : ℝ)| ≤
      taylorRemainder m k J q h P := by
  simp only [centeredCoeff, centeredPart, eval_finsetSum, eval_mul, eval_C, eval_comp,
    eval_sub, eval_X, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i hi
  have hi' := mem_range.mp hi
  rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), ← Nat.cast_sub (show i ≤ h by omega)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (abs_bernsteinCoeff_sub_part_le (show h - i ≤ m - i by omega)
    (show q ≤ m - i + 1 by omega) (P i)).trans (sum_le_sum ?_)
  intro j _
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (shifted_ratio_le hm) j) (abs_nonneg _)

/-- Centering directly in terms of a table of product pairings. -/
theorem centeredCoeff_eq_layer {F : ℕ → ℝ}
    (hexp : ∀ i ≤ J, bernsteinCoeff (m - i) (h - i) (P i) = expandedLayer h i F) :
    centeredCoeff m k J h P = centeredLayer h k J F := by
  apply sum_congr rfl
  intro i hi
  rw [hexp i (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- Error contribution of the low orders of the signed product pairings. -/
def pairingError (k J h : ℕ) (G : ℝ) (F : ℕ → ℝ) : ℝ :=
  |F 0 - G| + ∑ j ∈ Ico 1 (J + 1), |Ring.choose ((h : ℝ) - k) j| * |F j|

/-- Pointwise estimate that joins the centering and Taylor arguments. -/
theorem abs_target_sub_part_le {G δ : ℝ} {F : ℕ → ℝ}
    (hJ : J ≤ h) (hk : J ≤ k) (hm : h ≤ m) (hq : q ≤ m - J + 1)
    (hexp : ∀ i ≤ J, bernsteinCoeff (m - i) (h - i) (P i) = expandedLayer h i F)
    (hδ : 0 ≤ δ) (hF : ∀ j, J < j → j ≤ h → |F j| ≤ δ) :
    |G - (centeredPart m k J q P).eval (h : ℝ)| ≤
      pairingError k J h G F + 2 ^ (k + h) * δ + taylorRemainder m k J q h P := by
  refine (abs_sub_le _ (centeredCoeff m k J h P) _).trans
    (add_le_add ?_ (abs_centeredCoeff_sub_part_le k P hJ hm hq))
  rw [abs_sub_comm, centeredCoeff_eq_layer hexp, add_comm]
  refine (abs_sub_le _ _ _).trans
    (add_le_add (abs_centeredLayer_sub_main_le hJ hk hδ hF) ?_)
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ J + 1 by omega), sum_range_one,
    Ring.choose_zero_right, one_mul, add_sub_right_comm]
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  simpa only [abs_mul] using abs_sum_le_sum_abs
    (fun j => Ring.choose ((h : ℝ) - k) j * F j) (Ico 1 (J + 1))

/-- Reciprocal nodal derivatives normalized to weight one at the center. -/
def dualWeight (nodes : Finset ℕ) (k h : ℕ) : ℝ :=
  (∏ i ∈ nodes.erase k, ((k : ℝ) - i)) / ∏ i ∈ nodes.erase h, ((h : ℝ) - i)

/-- The center has unit weight. -/
theorem dualWeight_self (nodes : Finset ℕ) (k : ℕ) : dualWeight nodes k k = 1 := by
  apply div_self
  apply prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hi).1.symm)

/-- The integer-node Lagrange functional kills every polynomial whose degree
is strictly below the number of nodes minus one. -/
theorem sum_dualWeight_eval_eq_zero (nodes : Finset ℕ) (k : ℕ) (p : ℝ[X])
    (hdeg : p.natDegree < nodes.card - 1) :
    ∑ h ∈ nodes, dualWeight nodes k h * p.eval (h : ℝ) = 0 := by
  have hi : Set.InjOn (fun h : ℕ => (h : ℝ)) (nodes : Set ℕ) :=
    Nat.cast_injective.injOn
  have hd : p.degree < nodes.card := degree_le_natDegree.trans_lt (by exact_mod_cast
    (show p.natDegree < nodes.card by omega))
  have hc := Lagrange.coeff_eq_sum hi hd
  rw [coeff_eq_zero_of_natDegree_lt hdeg] at hc
  unfold dualWeight
  simp_rw [div_mul_eq_mul_div, mul_div_assoc]
  rw [← mul_sum, ← hc, mul_zero]

/-- Dual obstruction for any choice of integer nodes. The right side consists
of low-order error, discarded signed pairings and Taylor tails respectively.
A larger correlation rules out the given coefficient and pairing bounds. -/
theorem dual_obstruction (nodes : Finset ℕ) (G δ : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    (hk : J ≤ k) (hcard : q + 1 ≤ nodes.card) (hq : 0 < q) (hqm : q ≤ m - J + 1)
    (hnode : ∀ h ∈ nodes, J ≤ h ∧ h ≤ m)
    (hexp : ∀ h ∈ nodes, ∀ i ≤ J,
      bernsteinCoeff (m - i) (h - i) (P i) = expandedLayer h i (F h))
    (hδ : ∀ h ∈ nodes, 0 ≤ δ h)
    (hF : ∀ h ∈ nodes, ∀ j, J < j → j ≤ h → |F h j| ≤ δ h) :
    |∑ h ∈ nodes, dualWeight nodes k h * G h| ≤
      ∑ h ∈ nodes, |dualWeight nodes k h| *
        (pairingError k J h (G h) (F h) + 2 ^ (k + h) * δ h +
          taylorRemainder m k J q h P) := by
  have hzero := sum_dualWeight_eval_eq_zero nodes k (centeredPart m k J q P)
    ((natDegree_centeredPart_le ..).trans_lt (by omega))
  rw [← sub_zero (∑ h ∈ nodes, dualWeight nodes k h * G h), ← hzero, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro h hh
  obtain ⟨hJ, hm⟩ := hnode h hh
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_target_sub_part_le hJ hk hm hqm (hexp h hh) (hδ h hh) (hF h hh)) (abs_nonneg _)

end
end QuantumQueryProblems.ImageSize.Lower
