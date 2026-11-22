import QuantumQueryProblems.MinimumSTCut.Upper.Atoms
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Split potential and degree-band query caps

The coarse partition's move-independent split budget uses a natural-valued
potential, avoiding subtraction in the termination argument. The marked count
is floored only after a rational weighted-volume estimate.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A balanced split increases this potential; the total never exceeds the vertex count. -/
def splitPotential (t : ℕ) (parts : Finset (Finset V)) : ℕ :=
  ∑ P ∈ parts, min t P.card

theorem splitPotential_le_card (t : ℕ) (P : Partition V) :
    splitPotential t P.parts ≤ Fintype.card V := by
  unfold splitPotential
  calc
    _ ≤ ∑ part ∈ P.parts, part.card := sum_le_sum fun _ _ => min_le_right _ _
    _ = _ := by simpa using P.sum_card_parts

/-- A replacement by two distinct fresh pieces, both of size at least `t`,
increases the natural potential by exactly `t`. -/
theorem splitPotential_replacement (t : ℕ) (parts : Finset (Finset V))
    {P A B : Finset V} (hP : P ∈ parts)
    (hA : A ∉ parts.erase P) (hB : B ∉ parts.erase P) (hAB : A ≠ B)
    (ha : t ≤ A.card) (hb : t ≤ B.card) (hp : t ≤ P.card) :
    splitPotential t (insert A (insert B (parts.erase P))) = splitPotential t parts + t := by
  unfold splitPotential
  have he := sum_erase_add parts (fun Q => min t Q.card) hP
  rw [sum_insert (by simp [hAB, hA]), sum_insert hB, min_eq_left ha, min_eq_left hb]
  rw [min_eq_left hp] at he
  omega

/-- Telescoping lower bound for a sequence of successful splits. -/
theorem splitPotential_chain {t : ℕ} (P : ℕ → Partition V) (k : ℕ)
    (hstep : ∀ j < k, splitPotential t (P j).parts + t ≤ splitPotential t (P (j + 1)).parts) :
    k * t ≤ Fintype.card V := by
  have h (j : ℕ) (hj : j ≤ k) : j * t ≤ splitPotential t (P j).parts := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hstep j (by omega)
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans hs
  exact (h k le_rfl).trans (splitPotential_le_card t (P k))

/-- Taking the ceiling of the rational threshold yields the desired split-count scale
without losing a factor for small bands. -/
theorem splitCount_le {k n : ℕ} {r : ℚ} (hr : 0 < r)
    (hcharge : k * ⌈r / 64⌉₊ ≤ n) :
    (k : ℚ) ≤ 64 * n / r := by
  have ht : r / 64 ≤ (⌈r / 64⌉₊ : ℕ) := Nat.le_ceil _
  have hc : (k : ℚ) * (⌈r / 64⌉₊ : ℕ) ≤ n := by exact_mod_cast hcharge
  have hx := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k)).trans hc
  apply (le_div_iff₀ hr).mpr
  linarith

/-- Boundary of the coarse partition: the two singleton terminal cuts and each
successful split cost at most `K` and `2K`, respectively. The scale bound
`r ≤ n` absorbs the two initial cuts. -/
theorem coarse_weight_cap {n k : ℕ} {r K b : ℚ} (hr : 0 < r) (hrn : r ≤ n)
    (hK : 0 ≤ K) (hk : (k : ℚ) ≤ 64 * n / r)
    (hb : b ≤ 2 * K + 2 * K * k) :
    b ≤ 130 * n * K / r := by
  apply (le_div_iff₀ hr).mpr
  have hk' := (le_div_iff₀ hr).mp hk
  have h₁ := mul_le_mul_of_nonneg_right hb hr.le
  have h₂ := mul_le_mul_of_nonneg_left hrn hK
  have h₃ := mul_le_mul_of_nonneg_left hk' hK
  nlinarith only [h₁, h₂, h₃]

/-- Arithmetic step after obtaining a weighted cover of the residual boundary. -/
theorem residual_weight_cap {n : ℕ} {r K coarse outgoing incidence boundary : ℚ}
    (hcoarse : coarse ≤ 130 * n * K / r) (hout : outgoing ≤ 2 * coarse)
    (hinc : incidence ≤ 4 * outgoing) (hbd : boundary ≤ coarse + incidence) :
    boundary ≤ 1170 * n * K / r := by
  calc
    boundary ≤ 9 * coarse := by linarith
    _ ≤ 9 * (130 * n * K / r) := mul_le_mul_of_nonneg_left hcoarse (by norm_num)
    _ = _ := by ring

variable {E : Type} [DecidableEq E]

/-- A lower bound on each marked edge's weight converts the weighted residual bound
to the actual integer number of marked owner slots. A distinct slot represents
each marked edge, so the advertised slot count can also be used as a cap. -/
theorem mark_card_le_cap (marks residual : Finset E) (w : E → ℚ) {n N : ℕ}
    {r K h : ℚ} (hr : 0 < r) (hh : 0 < h)
    (hw : ∀ e ∈ residual, 0 ≤ w e)
    (hsub : marks ⊆ residual) (hslots : marks.card ≤ N)
    (hlow : ∀ e ∈ marks, h / (2 * r) ≤ w e)
    (hweight : ∑ e ∈ residual, w e ≤ 1170 * n * K / r) :
    marks.card ≤ min N ⌊2340 * n * K / h⌋₊ := by
  refine le_min hslots (Nat.le_floor ?_)
  have hs : (marks.card : ℚ) * (h / (2 * r)) ≤ 1170 * n * K / r := by
    calc
      _ = ∑ e ∈ marks, h / (2 * r) := by simp [nsmul_eq_mul]
      _ ≤ ∑ e ∈ marks, w e := sum_le_sum hlow
      _ ≤ ∑ e ∈ residual, w e := sum_le_sum_of_subset_of_nonneg hsub fun e hm _ => hw e hm
      _ ≤ _ := hweight
  apply (le_div_iff₀ hh).mpr
  have hs' := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2 * r by positivity)
  field_simp [hr.ne'] at hs'
  nlinarith only [hs']

end QuantumQueryProblems.MinimumSTCut.Upper
