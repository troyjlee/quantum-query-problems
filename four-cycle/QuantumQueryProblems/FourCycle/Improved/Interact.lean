import QuantumQueryProblems.FourCycle.Improved.PairMap
import QuantumQueryComplexity.Quantum.Records.MovingDifference

/-!
# Localized interaction sums for arbitrary vectors (Milestone 4)

The improved lower bound moves differences through partial star sums of the rectangle operator
`H_C = ∑_j h_C(j) D_j`. The localization of the commutator `[Dᵢ, H]` to the interaction
indicators `Λ_{ij}` (the library's `CondBern.Interact` / `interactOp`) is only available in the
library for vectors of the form `Dᵢ g` (`MovingDifference.sum_jNormSq_interactOp_condDiff_le`,
private). This file reproves the underlying sum identity and states the bound for an **arbitrary**
joint vector `h`, which is the form used by the manuscript's equation (5.10)
(`∑_{ℓ ≠ i} w_ℓ ‖Λ_{iℓ} h‖² ≤ d ‖h‖² + w_max b ‖h‖∞²`).

Everything is stated for a general conditional-Bernoulli structure `μ : CondBern ι` on an arbitrary
finite coordinate set `ι` and an arbitrary finite workspace `A`, so that it applies to the negative
law `negDist n q` (via `negCB n q`) with any system of weights.

## Main results

* `jNormSq_interactOp_mul` — `‖Λ_{ij} h‖² = ∑ₓ Λ_{ij}(x) ‖h x‖²` (the library's private identity).
* `sum_jNormSq_interactOp_le` — the localized interaction bound for arbitrary `h`: if the weighted
  interaction of `i` is at most `d` on a good event `G` failing with probability at most `b`, then
  `∑_{j ≠ i} w_j ‖Λ_{ij} h‖² ≤ d ‖h‖² + w_max b ‖h‖∞²`.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity
open scoped Matrix

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- `‖Λ_{ij} h‖² = ∑ₓ Λ_{ij}(x) ‖h x‖²`: the interaction indicator is a diagonal projection.
(The library's `MovingDifference.jNormSq_interactOp_mul`, private, reproved.) -/
theorem jNormSq_interactOp_mul (μ : CondBern ι) (i j : ι) (h : JVec μ.dist.Supp A) :
    jNormSq (μ.interactOp i j * h)
      = ∑ x : μ.dist.Supp, (if μ.Interact i j x.1 then 1 else 0) * qNormSq (h x) := by
  classical
  unfold jNormSq
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : (μ.interactOp i j * h) x
      = ((if μ.Interact i j x.1 then 1 else 0 : ℂ)) • h x := by
    funext a
    simp [CondBern.interactOp, Matrix.diagonal_mul]
  rw [e, qNormSq_smul]
  split_ifs <;> simp

/-- **Localized interaction bound for arbitrary vectors** (the manuscript's (5.10)). Let
`H = ∑_j w_j D_j` with `w_j ≥ 0` and `∑_j w_j ≤ w_max`. If, on a good event `G` (any event, possibly
depending on all coordinates) failing with `μ`-probability at most `b`, the weighted interaction of
`i` with the other coordinates is at most `d`, then for every joint vector `h` on every finite
workspace, `∑_{j ≠ i} w_j ‖Λ_{ij} h‖² ≤ d ‖h‖² + w_max b ‖h‖∞²`. -/
theorem sum_jNormSq_interactOp_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {wmax : ℝ}
    (hW : ∑ j, w j ≤ wmax) (i : ι) (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (h : JVec μ.dist.Supp A) :
    ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.interactOp i j * h)
      ≤ d * jNormSq h + wmax * b * μ.dist.infNormSq h := by
  classical
  have e1 : ∑ j ∈ Finset.univ.erase i, w j * jNormSq (μ.interactOp i j * h)
      = ∑ x : μ.dist.Supp,
          (∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0))
            * qNormSq (h x) := by
    simp only [jNormSq_interactOp_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  have hwmax : 0 ≤ wmax := (Finset.sum_nonneg fun j _ => hw j).trans hW
  have hpt : ∀ x : μ.dist.Supp,
      (∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0)) * qNormSq (h x)
        ≤ d * qNormSq (h x)
          + wmax * (if ¬ G x.1 then qNormSq (h x) else 0) := by
    intro x
    have hq0 := qNormSq_nonneg (h x)
    by_cases hG : G x.1
    · simp only [hG, not_true, ↓reduceIte, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (hd x hG) hq0
    · simp only [hG, not_false_iff, ↓reduceIte]
      have h1 : ∑ j ∈ Finset.univ.erase i, w j * (if μ.Interact i j x.1 then 1 else 0) ≤ wmax :=
        (Finset.sum_le_sum fun j _ => by split_ifs <;> simp [hw j]).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun j _ _ => hw j).trans hW)
      have h2 : wmax * qNormSq (h x)
          ≤ d * qNormSq (h x) + wmax * qNormSq (h x) := by
        have := mul_nonneg hd0 hq0
        linarith
      exact (mul_le_mul_of_nonneg_right h1 hq0).trans h2
  have hjN : jNormSq h = ∑ x : μ.dist.Supp, qNormSq (h x) := rfl
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  have e2 : ∑ x : μ.dist.Supp, (d * qNormSq (h x)
      + wmax * (if ¬ G x.1 then qNormSq (h x) else 0))
      = d * (∑ x : μ.dist.Supp, qNormSq (h x))
        + wmax * ∑ x ∈ Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1, qNormSq (h x) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter]
  rw [hjN, e2]
  have hI := μ.dist.infNormSq_nonneg h
  have hexc := μ.dist.sum_qNormSq_le_prob_mul_infNormSq
    (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) h
  calc d * (∑ x : μ.dist.Supp, qNormSq (h x))
        + wmax * ∑ x ∈ Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1, qNormSq (h x)
      ≤ d * (∑ x : μ.dist.Supp, qNormSq (h x))
          + wmax * (μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1)
            * μ.dist.infNormSq h) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hexc hwmax)
    _ ≤ d * (∑ x : μ.dist.Supp, qNormSq (h x)) + wmax * (b * μ.dist.infNormSq h) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hI) hwmax)
    _ = d * jNormSq h + wmax * b * μ.dist.infNormSq h := by rw [← hjN]; ring

/-- The product of two commuting self-adjoint idempotents is idempotent. -/
private lemma mul_self_of_commute_idem {X : Type} [Fintype X] {P Q : Matrix X X ℂ}
    (hP : P * P = P) (hQ : Q * Q = Q) (h : P * Q = Q * P) : (P * Q) * (P * Q) = P * Q := by
  calc (P * Q) * (P * Q) = P * (Q * (P * Q)) := Matrix.mul_assoc P Q (P * Q)
    _ = P * ((Q * P) * Q) := by rw [Matrix.mul_assoc Q P Q]
    _ = P * ((P * Q) * Q) := by rw [h]
    _ = P * (P * (Q * Q)) := by rw [Matrix.mul_assoc P Q Q]
    _ = (P * P) * (Q * Q) := (Matrix.mul_assoc P P (Q * Q)).symm
    _ = P * Q := by rw [hP, hQ]

/-- **The interaction-projection identity.** For the commuting self-adjoint idempotents
`Λ_{ij}` and `D_i`, the real part of the quadratic form `⟨g, Λ_{ij} D_i g⟩` is exactly
`‖Λ_{ij} D_i g‖²`. -/
theorem re_jInner_interactOp_condDiff_mul (μ : CondBern ι) (i j : ι)
    (g : JVec μ.dist.Supp A) :
    (jInner g (μ.interactOp i j * (μ.dist.condDiff i * g))).re
      = jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g)) := by
  have hL : (μ.interactOp i j)ᴴ = μ.interactOp i j := (μ.interactOp_isHermitian i j).eq
  have hD : (μ.dist.condDiff i)ᴴ = μ.dist.condDiff i := (μ.dist.condDiff_isHermitian i).eq
  have hcomm : μ.dist.condDiff i * μ.interactOp i j = μ.interactOp i j * μ.dist.condDiff i :=
    ((μ.commute_interactOp_condDiff_left i j).eq).symm
  set P : Matrix μ.dist.Supp μ.dist.Supp ℂ := μ.interactOp i j * μ.dist.condDiff i with hPdef
  have hPh : Pᴴ = P := by
    rw [hPdef, Matrix.conjTranspose_mul, hL, hD, hcomm]
  have hPP : P * P = P := by
    refine mul_self_of_commute_idem (μ.interactOp_mul_self i j)
      (μ.dist.condDiff_mul_self i) hcomm.symm
  have e1 : jInner g (μ.interactOp i j * (μ.dist.condDiff i * g)) = jInner (P * g) g := by
    rw [← Matrix.mul_assoc, jInner_mul_right, hPh]
  have e2 : jInner (P * g) (P * g) = jInner (P * g) g := by
    rw [jInner_mul_right, hPh, ← Matrix.mul_assoc, hPP]
  have hR : μ.interactOp i j * (μ.dist.condDiff i * g) = P * g := by
    rw [hPdef, Matrix.mul_assoc]
  calc (jInner g (μ.interactOp i j * (μ.dist.condDiff i * g))).re
      = (jInner (P * g) g).re := by rw [e1]
    _ = (jInner (P * g) (P * g)).re := by rw [e2]
    _ = jNormSq (P * g) := by rw [jInner_self, Complex.ofReal_re]
    _ = jNormSq (μ.interactOp i j * (μ.dist.condDiff i * g)) := by rw [hR]

end QuantumQueryProblems.FourCycle.Improved
