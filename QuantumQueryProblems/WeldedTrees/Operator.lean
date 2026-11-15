import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Operator tools ([WT26, Lemmas 2.1–2.4])

Finite-dimensional forms of the four operator facts of [WT26, §2] ("Useful statements"), for
complex finite-dimensional inner product spaces, with `‖·‖` the operator norm induced by the
inner product (`ContinuousLinearMap` operator norm). They are used later in the welded trees
analysis: Lemma 2.1 in Proposition 4.12, Lemma 2.2 in Lemma 4.10, Lemma 2.3 in Proposition 4.12,
Lemma 2.4 in Lemma 4.6.

* `norm_sum_orthogonal_blocks` ([WT26, Lemma 2.1]): an operator that is the sum of blocks
  `O i = P i O i P i` on mutually orthogonal ranges `P i` has norm `max_i ‖O i‖`. (The direct sum
  `H = H₁ ⊕ ⋯ ⊕ H_k` of the paper is described by the orthogonal projectors `P i`; the blocks need
  not cover the whole space.)
* `norm_starProjection_map_sub_le` ([WT26, Lemma 2.2], [CCL16, Theorem 1.1]): perturbation of
  the projectors onto images under a contraction with bounded lifts. The constant must be
  nonnegative (the paper has `c > 0`).
* `norm_commutator_sum_le` ([WT26, Lemma 2.3], after [Bha96, Theorem IX.5.11]).
* `polar_comparison` ([WT26, Lemma 2.4], after [Li95, Lemma 1]), in the case `Π = Π' = 1`, which
  is the only case used in [WT26] once (18) is taken from Kim's formalization (Lemma 4.6 applies it
  with `Π = Π' = 1`, `κ = 1/2`). The inverse square root `K^{-1/2}` of `K = V†V` is described by
  its defining property: `S` is positive and `S K S = 1` (positive square roots are unique, so `S`
  is `K^{-1/2}`). The paper's second error term `(δ†V − V†δ)` is kept literally.
-/

noncomputable section

open scoped InnerProductSpace

namespace QuantumQueryProblems.WeldedTrees.Operator

open ContinuousLinearMap

-- `CompleteSpace` follows from `FiniteDimensional`; it is listed because the adjoint and the star
-- structure on `E →L[ℂ] E` are stated for complete spaces.
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]

/-- **[WT26, Lemma 2.1].** Let `P i` be mutually orthogonal orthogonal projectors and `O i`
operators acting inside their ranges (`O i = P i O i P i`). Then `‖∑ i, O i‖ = max_i ‖O i‖` (an
empty family gives `0`). -/
theorem norm_sum_orthogonal_blocks {ι : Type*} [Fintype ι] (P O : ι → E →L[ℂ] E)
    (hP : ∀ i, IsStarProjection (P i)) (hPP : ∀ i k, i ≠ k → P i * P k = 0)
    (hO : ∀ i, O i = P i * O i * P i) :
    ‖∑ i, O i‖ = ⨆ i, ‖O i‖ := by
  sorry

/-- **[WT26, Lemma 2.2]** ([CCL16, Theorem 1.1]). Let `G` be a contraction and `S, S'` subspaces of
its domain such that every `z ∈ G S` has a preimage `f ∈ S` with `‖f‖ ≤ c ‖z‖`, and likewise for
`S'`. Then `‖Π_{GS} − Π_{GS'}‖ ≤ c ‖Π_S − Π_{S'}‖`. -/
theorem norm_starProjection_map_sub_le (G : E →L[ℂ] F) (hG : ‖G‖ ≤ 1)
    (S S' : Submodule ℂ E) (c : ℝ) (hc : 0 ≤ c)
    (hS : ∀ z ∈ S.map (G : E →ₗ[ℂ] F), ∃ f ∈ S, G f = z ∧ ‖f‖ ≤ c * ‖z‖)
    (hS' : ∀ z ∈ S'.map (G : E →ₗ[ℂ] F), ∃ f ∈ S', G f = z ∧ ‖f‖ ≤ c * ‖z‖) :
    ‖(S.map (G : E →ₗ[ℂ] F)).starProjection - (S'.map (G : E →ₗ[ℂ] F)).starProjection‖ ≤
      c * ‖S.starProjection - S'.starProjection‖ := by
  sorry

/-- **[WT26, Lemma 2.3]** (after [Bha96, Theorem IX.5.11]). Let `T b` be self-adjoint operators
with `T b T c = 0` for `b ≠ c`, and `P`, `Pb b` orthogonal projectors with `[T b, Pb b] = 0`. Then
`‖[P, ∑ b, T b]‖ ≤ 2 (∑ b, ‖T b‖² ‖P − Pb b‖²)^{1/2}`. -/
theorem norm_commutator_sum_le {ι : Type*} [Fintype ι] (T : ι → E →L[ℂ] E)
    (P : E →L[ℂ] E) (Pb : ι → E →L[ℂ] E)
    (hT : ∀ b, IsSelfAdjoint (T b)) (hTT : ∀ b c, b ≠ c → T b * T c = 0)
    (hP : IsStarProjection P) (hPb : ∀ b, IsStarProjection (Pb b))
    (hcomm : ∀ b, Commute (T b) (Pb b)) :
    ‖P * (∑ b, T b) - (∑ b, T b) * P‖ ≤
      2 * Real.sqrt (∑ b, ‖T b‖ ^ 2 * ‖P - Pb b‖ ^ 2) := by
  sorry

/-- **[WT26, Lemma 2.4]** (after [Li95, Lemma 1]), case `Π = Π' = 1`. Let `V : E → F` be a
contraction with `K = V†V ⪰ κ > 0` (that is, `‖V v‖² ≥ κ ‖v‖²`), `S = K^{-1/2}` (given as the
positive operator with `S K S = 1`), `I = V S`, `T` and `U` self-adjoint, and `δ = T V − V U`.
Then `I` is an isometry and
`‖T I − I U‖ ≤ ‖δ‖ / κ^{1/2} + ‖δ†V − V†δ‖ / (2 κ^{3/2})`. -/
theorem polar_comparison (V : E →L[ℂ] F) (hV : ‖V‖ ≤ 1) (κ : ℝ) (hκ : 0 < κ)
    (hK : ∀ v, κ * ‖v‖ ^ 2 ≤ ‖V v‖ ^ 2)
    (S : E →L[ℂ] E) (hS : S.IsPositive) (hSK : S ∘L (adjoint V ∘L V) ∘L S = 1)
    (T : F →L[ℂ] F) (U : E →L[ℂ] E) (hT : IsSelfAdjoint T) (hU : IsSelfAdjoint U) :
    adjoint (V ∘L S) ∘L (V ∘L S) = 1 ∧
      ‖T ∘L (V ∘L S) - (V ∘L S) ∘L U‖ ≤
        ‖T ∘L V - V ∘L U‖ / Real.sqrt κ +
          ‖adjoint (T ∘L V - V ∘L U) ∘L V - adjoint V ∘L (T ∘L V - V ∘L U)‖ /
            (2 * κ ^ ((3 : ℝ) / 2)) := by
  sorry

end QuantumQueryProblems.WeldedTrees.Operator
