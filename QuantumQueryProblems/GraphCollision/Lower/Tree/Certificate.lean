import QuantumQueryProblems.GraphCollision.Lower.Tree.Oracle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The finite tree certificate and its operational consequence

At the empty negative index the positive cutoffs are one, and the correction
vanishes. The planting coefficients, balanced at the planted label, give the
numerator. A uniform denominator of 16 leaves the explicit factor 1/1000 in
the query bound. Relabelled and padded instances have the same bound.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {V W I J E : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype E]

/-- The distinguished entry of the planting matrix in each edge block. -/
def vacuum (p r s : ℝ) (z k d : ℕ) :=
  √p * (√r) ^ k * (√(1 - r)) ^ (k * (z - 1)) * (√(1 - s)) ^ d

theorem vacuum_sq {p r s : ℝ} {z k d : ℕ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : s ≤ 1) (hd : 1 ≤ d)
    (hbal : p * (1 - r) ^ (k * (z - 1)) * (1 - s) ^ (d - 1) = s) :
    vacuum p r s z k d ^ 2 = r ^ k * s * (1 - s) := by
  rw [vacuum, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp, ← pow_mul, pow_mul',
    Real.sq_sqrt hr, ← pow_mul (√(1 - r)), pow_mul', Real.sq_sqrt (sub_nonneg.mpr hr'),
    ← pow_mul (√(1 - s)), pow_mul' (√(1 - s)), Real.sq_sqrt (sub_nonneg.mpr hs)]
  calc
    _ = r ^ k * (p * (1 - r) ^ (k * (z - 1)) * (1 - s) ^ (d - 1)) * (1 - s) := by
      conv_lhs => rhs; rw [← Nat.sub_add_cancel hd, pow_succ]
      ring
    _ = _ := by rw [hbal]

/-- Distinct coordinates of any one column give a lower bound on the operator norm. -/
theorem column_le (A : Matrix I J ℝ) (i : E ↪ I) (j : J) {b : ℝ}
    (h : ∀ e, A (i e) j = b) : (Fintype.card E : ℝ) * b ^ 2 ≤ ‖A‖ ^ 2 := by
  have hm := l2_opNorm_mulVec A (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one, EuclideanSpace.norm_eq] at hm
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  change ∑ a, ‖(A *ᵥ Pi.single j 1) a‖ ^ 2 ≤ _ at hsq
  simp only [mulVec_single_one, col_apply, Real.norm_eq_abs, sq_abs] at hsq
  calc
    _ = ∑ a ∈ univ.map i, A a j ^ 2 := by simp [Finset.sum_map, h]
    _ ≤ ∑ a, A a j ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := hsq

/-- Row tests and an input direction witnessing the vacuum coefficient. -/
def Witness (A : Matrix I J ℝ) (E : Type) [Fintype E] [DecidableEq E] (b : ℝ) : Prop :=
  ∃ (L : Matrix E I ℝ) (R : Matrix J Unit ℝ), ‖L‖ ≤ 1 ∧ ‖R‖ ≤ 1 ∧
    ∀ e, (L * A * R) e () = b

/-- Finite data for the tree matrix. The denominator is in hidden coordinates. -/
def Certificate (G : SimpleGraph V) (N z k : ℕ) : Prop :=
  ∃ (I J E : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype J) (_ : DecidableEq J)
    (_ : Fintype E) (_ : DecidableEq E) (M : Marks V I) (L : Marks V J) (A : Matrix I J ℝ)
    (p r s : ℝ) (d : ℕ),
    M.Positive G ∧ L.Negative G ∧ Fintype.card E = N * z ^ k * d ∧
    0 ≤ p ∧ 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 / 2 ∧ 1 ≤ d ∧
    z * r = Real.log z / 10 ∧ d * s = Real.log z / 10 ∧
    p * (1 - r) ^ (k * (z - 1)) * (1 - s) ^ (d - 1) = s ∧
    Witness A E (vacuum p r s z k d) ∧
    ∀ v, ‖queryDiff M L A v‖ ≤ 16

variable {G : SimpleGraph V} {N z k : ℕ}

theorem numerator {p r s : ℝ} {d : ℕ} (A : Matrix I J ℝ) (i : E ↪ I) (j : J)
    (he : Fintype.card E = N * z ^ k * d)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2)
    (hd : 1 ≤ d) (hzr : z * r = Real.log z / 10) (hds : d * s = Real.log z / 10)
    (hbal : p * (1 - r) ^ (k * (z - 1)) * (1 - s) ^ (d - 1) = s)
    (hv : ∀ e, A (i e) j = vacuum p r s z k d) :
    √((N : ℝ) * (Real.log z / 10) ^ (k + 1)) / 1000 ≤ (1 / 36 : ℝ) * (‖A‖ / 16) := by
  have hbound := column_le A i j hv
  rw [he, vacuum_sq hp hr hr' (by linarith) hd hbal] at hbound
  push_cast at hbound
  have hsq : N * (Real.log z / 10) ^ (k + 1) * (1 - s) ≤ ‖A‖ ^ 2 := by
    rw [pow_succ]
    calc
      _ = (N : ℝ) * (z * r) ^ k * (d * s) * (1 - s) := by rw [hzr, hds]; ring
      _ = N * (z : ℝ) ^ k * d * (r ^ k * s * (1 - s)) := by rw [mul_pow]; ring
      _ ≤ _ := hbound
  have hnn : 0 ≤ (N : ℝ) * (Real.log z / 10) ^ (k + 1) := by rw [← hds]; positivity
  have hh : (N : ℝ) * (Real.log z / 10) ^ (k + 1) ≤ 2 * ‖A‖ ^ 2 := by
    nlinarith [mul_nonneg hnn (sub_nonneg.mpr hs')]
  have hroot : √((N : ℝ) * (Real.log z / 10) ^ (k + 1)) ≤ 3 / 2 * ‖A‖ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg ‖A‖]⟩
  linarith [norm_nonneg A]

variable [DecidableRel G.Adj]

/-- Graph collision lower bound at a finite tree scale. -/
theorem certificate_bound (h : Certificate G N z k) :
    √((N : ℝ) * (Real.log z / 10) ^ (k + 1)) / 1000 ≤ boundedErrorQQuery (graphCollision G) := by
  obtain ⟨I,J,E,fI,dI,fJ,dJ,fE,dE,M,L,A,p,r,s,d,hM,hL,he,hp,hr,hr',hs,hs',hd,
    hzr,hds,hbal,⟨B,R,hB,hR,hv⟩,hden⟩ := h
  have hl := numerator (B * A * R) (Function.Embedding.refl E) () he hp hr hr' hs hs'
    hd hzr hds hbal hv
  refine hl.trans (le_trans ?_
    (query_bound hM hL A (by norm_num) hden))
  gcongr
  exact norm_mul_mul_le hB hR

/-- Relabelling and adding isolated vertices preserve the same bound. -/
theorem certificate_bound_map (h : Certificate G N z k) (e : V ↪ W) :
    √((N : ℝ) * (Real.log z / 10) ^ (k + 1)) / 1000 ≤
      boundedErrorQQuery (graphCollision (G.map e)) := by
  obtain ⟨I,J,E,fI,dI,fJ,dJ,fE,dE,M,L,A,p,r,s,d,hM,hL,he,hp,hr,hr',hs,hs',hd,
    hzr,hds,hbal,⟨B,R,hB,hR,hv⟩,hden⟩ := h
  have hl := numerator (B * A * R) (Function.Embedding.refl E) () he hp hr hr' hs hs'
    hd hzr hds hbal hv
  refine hl.trans (le_trans ?_
    (query_bound_map hM hL A (by norm_num) hden e))
  gcongr
  exact norm_mul_mul_le hB hR

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
