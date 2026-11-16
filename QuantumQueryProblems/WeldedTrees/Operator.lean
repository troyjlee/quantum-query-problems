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


set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace

namespace QuantumQueryProblems.WeldedTrees.Operator

open ContinuousLinearMap

-- `CompleteSpace` follows from `FiniteDimensional`; it is listed because the adjoint and the star
-- structure on `E →L[ℂ] E` are stated for complete spaces.
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]

-- `CompleteSpace` follows from `FiniteDimensional`; it is listed because the adjoint and the star

-- structure on `E →L[ℂ] E` are stated for complete spaces.

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- Pythagoras for a finite family of pairwise orthogonal vectors. -/
theorem norm_sum_sq_eq_sum_norm_sq_of_inner_eq_zero {ι : Type*} [Fintype ι] (w : ι → E)
    (hw : ∀ i k, i ≠ k → ⟪w i, w k⟫_ℂ = 0) :
    ‖∑ i, w i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  have h : ∀ x : E, ‖x‖ ^ 2 = RCLike.re ⟪x, x⟫_ℂ := fun x => by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i (fun k _ hk => hw i k (Ne.symm hk))
    (fun hi => absurd (Finset.mem_univ i) hi), h]

omit [FiniteDimensional ℂ E] in
/-- If `P` is self-adjoint and `P Q = 0`, the ranges of `P` and `Q` are orthogonal. -/
theorem inner_apply_apply_eq_zero_of_mul_eq_zero {P Q : E →L[ℂ] E} (hP : IsSelfAdjoint P)
    (hPQ : P * Q = 0) (x y : E) : ⟪P x, Q y⟫_ℂ = 0 := by
  rw [← coe_coe P, hP.isSymmetric, coe_coe, ← mul_apply_eq_comp, hPQ, zero_apply,
    inner_zero_right]

omit [FiniteDimensional ℂ E] in
/-- Bessel's inequality for mutually orthogonal orthogonal projectors: `∑ i, ‖P i v‖² ≤ ‖v‖²`. -/
theorem sum_norm_sq_apply_le_of_isStarProjection {ι : Type*} [Fintype ι]
    (P : ι → E →L[ℂ] E) (hP : ∀ i, IsStarProjection (P i))
    (hPP : ∀ i k, i ≠ k → P i * P k = 0) (v : E) :
    ∑ i, ‖P i v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  set w := ∑ i, P i v with hw_def
  have hw : ‖w‖ ^ 2 = ∑ i, ‖P i v‖ ^ 2 :=
    norm_sum_sq_eq_sum_norm_sq_of_inner_eq_zero _ fun i k hik =>
      inner_apply_apply_eq_zero_of_mul_eq_zero (hP i).isSelfAdjoint (hPP i k hik) v v
  have hre : ∑ i, ‖P i v‖ ^ 2 = RCLike.re ⟪v, w⟫_ℂ := by
    rw [hw_def, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← coe_coe (P i), (hP i).isSelfAdjoint.isSymmetric,
      coe_coe, ← mul_apply_eq_comp, (hP i).isIdempotentElem.eq]
  have hle : ‖w‖ * ‖w‖ ≤ ‖v‖ * ‖w‖ := by
    rw [← sq, hw, hre]
    exact re_inner_le_norm v w
  have hwv : ‖w‖ ≤ ‖v‖ := by
    rcases (norm_nonneg w).eq_or_lt with h0 | hpos
    · rw [← h0]; exact norm_nonneg v
    · exact le_of_mul_le_mul_right hle hpos
  rw [← hw]
  exact pow_le_pow_left₀ (norm_nonneg _) hwv 2

/-- **[WT26, Lemma 2.1].** Let `P i` be mutually orthogonal orthogonal projectors and `O i`
operators acting inside their ranges (`O i = P i O i P i`). Then `‖∑ i, O i‖ = max_i ‖O i‖` (an
empty family gives `0`). -/
theorem norm_sum_orthogonal_blocks {ι : Type*} [Fintype ι] (P O : ι → E →L[ℂ] E)
    (hP : ∀ i, IsStarProjection (P i)) (hPP : ∀ i k, i ≠ k → P i * P k = 0)
    (hO : ∀ i, O i = P i * O i * P i) :
    ‖∑ i, O i‖ = ⨆ i, ‖O i‖ := by
  -- `P i` kills the blocks `O k`, `k ≠ i`, and fixes `O i` on both sides.
  have hPO : ∀ i k, i ≠ k → P i * O k = 0 := fun i k hik => by
    rw [hO k, ← mul_assoc, ← mul_assoc, hPP i k hik, zero_mul, zero_mul]
  have hPOi : ∀ i, P i * O i = O i := fun i => by
    conv_lhs => rw [hO i, ← mul_assoc, ← mul_assoc, (hP i).isIdempotentElem.eq]
    exact (hO i).symm
  have hOPi : ∀ i, O i * P i = O i := fun i => by
    conv_lhs => rw [hO i, mul_assoc, (hP i).isIdempotentElem.eq]
    exact (hO i).symm
  have hPsum : ∀ i, P i * ∑ k, O k = O i := fun i => by
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun k _ hk => hPO i k (Ne.symm hk))
      (fun hi => absurd (Finset.mem_univ i) hi), hPOi]
  have hbdd : BddAbove (Set.range fun i => ‖O i‖) := (Set.finite_range _).bddAbove
  have hM : 0 ≤ ⨆ i, ‖O i‖ := Real.iSup_nonneg fun i => norm_nonneg _
  refine le_antisymm (opNorm_le_bound _ hM fun v => ?_) ?_
  · -- `≤`: the vectors `O i v` are mutually orthogonal, and `‖O i v‖ ≤ M ‖P i v‖`.
    have hsq : ‖(∑ i, O i) v‖ ^ 2 ≤ ((⨆ i, ‖O i‖) * ‖v‖) ^ 2 := by
      have horth : ∀ i k, i ≠ k → ⟪O i v, O k v⟫_ℂ = 0 := fun i k hik => by
        rw [← hPOi i, ← hPOi k, mul_apply_eq_comp, mul_apply_eq_comp]
        exact inner_apply_apply_eq_zero_of_mul_eq_zero (hP i).isSelfAdjoint (hPP i k hik) _ _
      rw [sum_apply, norm_sum_sq_eq_sum_norm_sq_of_inner_eq_zero _ horth, mul_pow]
      calc ∑ i, ‖O i v‖ ^ 2 ≤ ∑ i, ((⨆ i, ‖O i‖) * ‖P i v‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            rw [← hOPi i, mul_apply_eq_comp]
            exact (O i).le_opNorm_of_le le_rfl |>.trans
              (mul_le_mul_of_nonneg_right (le_ciSup hbdd i) (norm_nonneg _))
        _ = (⨆ i, ‖O i‖) ^ 2 * ∑ i, ‖P i v‖ ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => mul_pow _ _ _
        _ ≤ (⨆ i, ‖O i‖) ^ 2 * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_norm_sq_apply_le_of_isStarProjection P hP hPP v)
              (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  · -- `≥`: `O i = P i (∑ k, O k)` and `‖P i‖ ≤ 1`.
    rcases isEmpty_or_nonempty ι with hι | hι
    · rw [Real.iSup_of_isEmpty]
      exact norm_nonneg _
    · refine ciSup_le fun i => ?_
      calc ‖O i‖ = ‖P i * ∑ k, O k‖ := by rw [hPsum]
        _ ≤ ‖P i‖ * ‖∑ k, O k‖ := norm_mul_le _ _
        _ ≤ 1 * ‖∑ k, O k‖ :=
            mul_le_mul_of_nonneg_right ((hP i).norm_le) (norm_nonneg _)
        _ = ‖∑ k, O k‖ := one_mul _

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ F] [CompleteSpace F] in
/-- Step 2 of [WT26, Lemma 2.2]: a vector `z ∈ G S` is at distance at most
`c ‖Π_S − Π_{S'}‖ ‖z‖` from `G S'`. -/
theorem norm_sub_starProjection_map_le (G : E →L[ℂ] F) (hG : ‖G‖ ≤ 1)
    (S S' : Submodule ℂ E) [S.HasOrthogonalProjection] [S'.HasOrthogonalProjection]
    [(S'.map (G : E →ₗ[ℂ] F)).HasOrthogonalProjection] (c : ℝ)
    (hS : ∀ z ∈ S.map (G : E →ₗ[ℂ] F), ∃ f ∈ S, G f = z ∧ ‖f‖ ≤ c * ‖z‖)
    {z : F} (hz : z ∈ S.map (G : E →ₗ[ℂ] F)) :
    ‖z - (S'.map (G : E →ₗ[ℂ] F)).starProjection z‖ ≤
      c * ‖S.starProjection - S'.starProjection‖ * ‖z‖ := by
  obtain ⟨f, hfS, rfl, hf⟩ := hS z hz
  have hmem : G (S'.starProjection f) ∈ S'.map (G : E →ₗ[ℂ] F) :=
    Submodule.mem_map_of_mem (S'.starProjection_apply_mem f)
  calc ‖G f - (S'.map (G : E →ₗ[ℂ] F)).starProjection (G f)‖
      ≤ ‖G f - G (S'.starProjection f)‖ := by
        rw [Submodule.starProjection_minimal]
        exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
          (⟨G (S'.starProjection f), hmem⟩ : S'.map (G : E →ₗ[ℂ] F))
    _ = ‖G ((S.starProjection - S'.starProjection) f)‖ := by
        rw [sub_apply, Submodule.starProjection_eq_self_iff.mpr hfS, map_sub]
    _ ≤ ‖G‖ * (‖S.starProjection - S'.starProjection‖ * ‖f‖) :=
        G.le_opNorm_of_le ((S.starProjection - S'.starProjection).le_opNorm f)
    _ ≤ 1 * (‖S.starProjection - S'.starProjection‖ * (c * ‖G f‖)) := by
        gcongr
    _ = c * ‖S.starProjection - S'.starProjection‖ * ‖G f‖ := by ring

omit [FiniteDimensional ℂ F] [CompleteSpace F] in
/-- Step 1 of [WT26, Lemma 2.2]: if every `z ∈ K` satisfies `‖z − Π_{K'} z‖ ≤ a ‖z‖`, then
`‖Π_K (1 − Π_{K'})‖ ≤ a`. -/
theorem norm_starProjection_sub_starProjection_le {K K' : Submodule ℂ F}
    [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection] {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ z ∈ K, ‖z - K'.starProjection z‖ ≤ a * ‖z‖) (w : F) :
    ‖K.starProjection (w - K'.starProjection w)‖ ≤ a * ‖w - K'.starProjection w‖ := by
  set u := w - K'.starProjection w
  have hu : u ∈ K'ᗮ := K'.sub_starProjection_mem_orthogonal w
  set z := K.starProjection u with hz_def
  have hz : z ∈ K := K.starProjection_apply_mem u
  have hzz : ‖z‖ ^ 2 = RCLike.re ⟪z - K'.starProjection z, u⟫_ℂ := by
    rw [inner_sub_left, Submodule.inner_right_of_mem_orthogonal (K'.starProjection_apply_mem z) hu,
      sub_zero, hz_def, K.re_inner_starProjection_eq_normSq, K.starProjection_apply,
      Submodule.norm_coe]
  have hle : ‖z‖ * ‖z‖ ≤ a * ‖u‖ * ‖z‖ := by
    rw [← sq, hzz]
    calc RCLike.re ⟪z - K'.starProjection z, u⟫_ℂ ≤ ‖z - K'.starProjection z‖ * ‖u‖ :=
          re_inner_le_norm _ _
      _ ≤ a * ‖z‖ * ‖u‖ := mul_le_mul_of_nonneg_right (h z hz) (norm_nonneg _)
      _ = a * ‖u‖ * ‖z‖ := by ring
  rcases (norm_nonneg z).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right hle hpos

/-- **[WT26, Lemma 2.2]** ([CCL16, Theorem 1.1]). Let `G` be a contraction and `S, S'` subspaces of
its domain such that every `z ∈ G S` has a preimage `f ∈ S` with `‖f‖ ≤ c ‖z‖`, and likewise for
`S'`. Then `‖Π_{GS} − Π_{GS'}‖ ≤ c ‖Π_S − Π_{S'}‖`. -/
theorem norm_starProjection_map_sub_le (G : E →L[ℂ] F) (hG : ‖G‖ ≤ 1)
    (S S' : Submodule ℂ E) (c : ℝ) (hc : 0 ≤ c)
    (hS : ∀ z ∈ S.map (G : E →ₗ[ℂ] F), ∃ f ∈ S, G f = z ∧ ‖f‖ ≤ c * ‖z‖)
    (hS' : ∀ z ∈ S'.map (G : E →ₗ[ℂ] F), ∃ f ∈ S', G f = z ∧ ‖f‖ ≤ c * ‖z‖) :
    ‖(S.map (G : E →ₗ[ℂ] F)).starProjection - (S'.map (G : E →ₗ[ℂ] F)).starProjection‖ ≤
      c * ‖S.starProjection - S'.starProjection‖ := by
  set K := S.map (G : E →ₗ[ℂ] F)
  set K' := S'.map (G : E →ₗ[ℂ] F)
  set δ := ‖S.starProjection - S'.starProjection‖
  have hcδ : 0 ≤ c * δ := mul_nonneg hc (norm_nonneg _)
  -- `(Π_K − Π_{K'}) v = Π_K (1 − Π_{K'}) v − (1 − Π_K) Π_{K'} v`, two orthogonal pieces.
  refine opNorm_le_bound _ hcδ fun v => ?_
  have h1 : ‖K.starProjection (v - K'.starProjection v)‖ ≤ c * δ * ‖v - K'.starProjection v‖ :=
    norm_starProjection_sub_starProjection_le hcδ
      (fun z hz => norm_sub_starProjection_map_le G hG S S' c hS hz) v
  have h2 : ‖K'.starProjection v - K.starProjection (K'.starProjection v)‖ ≤
      c * δ * ‖K'.starProjection v‖ := by
    have := norm_sub_starProjection_map_le G hG S' S c hS' (K'.starProjection_apply_mem v)
    rwa [norm_sub_rev S'.starProjection] at this
  have hsplit : (K.starProjection - K'.starProjection) v =
      K.starProjection (v - K'.starProjection v) +
        -(K'.starProjection v - K.starProjection (K'.starProjection v)) := by
    rw [sub_apply, map_sub]; abel
  have horth : ⟪K.starProjection (v - K'.starProjection v),
      -(K'.starProjection v - K.starProjection (K'.starProjection v))⟫_ℂ = 0 := by
    rw [inner_neg_right, Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem _)
      (K.sub_starProjection_mem_orthogonal _), neg_zero]
  have hpyth : ‖v‖ ^ 2 = ‖K'.starProjection v‖ ^ 2 + ‖v - K'.starProjection v‖ ^ 2 := by
    rw [K'.norm_sq_eq_add_norm_sq_starProjection v, K'.starProjection_orthogonal_val]
  have hsq : ‖(K.starProjection - K'.starProjection) v‖ ^ 2 ≤ (c * δ * ‖v‖) ^ 2 := by
    rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_neg,
      ← sq, ← sq, mul_pow, hpyth, mul_add, add_comm (_ * _ ^ 2)]
    exact add_le_add (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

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
  -- With `Y = ∑ b, T b (P - Pb b)`, the commutator is `Y† - Y`.
  have hD : ∀ b, IsSelfAdjoint (P - Pb b) := fun b => hP.isSelfAdjoint.sub (hPb b).isSelfAdjoint
  set Y : E →L[ℂ] E := ∑ b, T b * (P - Pb b) with hY
  have hcommY : P * (∑ b, T b) - (∑ b, T b) * P = star Y - Y := by
    rw [hY, star_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul, (hT b).star_eq, (hD b).star_eq, sub_mul, mul_sub, (hcomm b).eq]
    abel
  -- `‖Y v‖² = ∑ b, ‖T b ((P - Pb b) v)‖²`, as the `T b` have mutually orthogonal ranges.
  set s := ∑ b, ‖T b‖ ^ 2 * ‖P - Pb b‖ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun b _ => by positivity
  have hYle : ‖Y‖ ≤ Real.sqrt s := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have horth : ∀ b c, b ≠ c → ⟪T b ((P - Pb b) v), T c ((P - Pb c) v)⟫_ℂ = 0 :=
      fun b c hbc => inner_apply_apply_eq_zero_of_mul_eq_zero (hT b) (hTT b c hbc) _ _
    have hsq : ‖Y v‖ ^ 2 ≤ (Real.sqrt s * ‖v‖) ^ 2 := by
      rw [hY, sum_apply, mul_pow, Real.sq_sqrt hs0, hs, Finset.sum_mul]
      simp only [mul_apply_eq_comp]
      rw [norm_sum_sq_eq_sum_norm_sq_of_inner_eq_zero _ horth]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (((T b).le_opNorm_of_le ((P - Pb b).le_opNorm v)).trans_eq (mul_assoc _ _ _).symm) 2
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  rw [hcommY, two_mul]
  calc ‖star Y - Y‖ ≤ ‖star Y‖ + ‖Y‖ := norm_sub_le _ _
    _ = ‖Y‖ + ‖Y‖ := by rw [norm_star]
    _ ≤ Real.sqrt s + Real.sqrt s := add_le_add hYle hYle

-- `CompleteSpace` follows from `FiniteDimensional`; it is listed because the adjoint and the star

-- structure on `E →L[ℂ] E` are stated for complete spaces.

/-- A self-adjoint operator on a nontrivial finite-dimensional complex inner product space has a
unit eigenvector whose eigenvalue has absolute value equal to the operator norm. -/
theorem exists_unit_eigenvector_norm_eq_of_isSelfAdjoint [Nontrivial E] (Y : E →L[ℂ] E)
    (hY : IsSelfAdjoint Y) : ∃ v : E, ‖v‖ = 1 ∧ ∃ z : ℂ, Y v = z • v ∧ ‖z‖ = ‖Y‖ := by
  have hne : (spectrum ℂ Y).Nonempty := by
    obtain ⟨μ, hμ⟩ : ∃ μ, Module.End.HasEigenvalue (Y : E →ₗ[ℂ] E) μ :=
      ⟨_, hY.isSymmetric.hasEigenvalue_iSup_of_finiteDimensional⟩
    exact ⟨μ, by rw [ContinuousLinearMap.spectrum_eq]; exact hμ.mem_spectrum⟩
  obtain ⟨z, hz, hzn⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hne
  rw [ContinuousLinearMap.spectralRadius_eq_nnnorm Y hY, ENNReal.coe_inj] at hzn
  rw [ContinuousLinearMap.spectrum_eq] at hz
  obtain ⟨w, hw⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
  have hw0 : w ≠ 0 := hw.2
  have hYw : Y w = z • w := hw.apply_eq_smul
  refine ⟨((‖w‖ : ℂ)⁻¹) • w, ?_, z, ?_, congrArg NNReal.toReal hzn⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  · rw [map_smul, hYw, smul_comm]

/-- A skew-adjoint operator (`X† = -X`) on a nontrivial finite-dimensional complex inner product
space has a unit eigenvector whose eigenvalue has absolute value equal to the operator norm. -/
theorem exists_unit_eigenvector_norm_eq_of_adjoint_eq_neg [Nontrivial E] (X : E →L[ℂ] E)
    (hX : adjoint X = -X) : ∃ v : E, ‖v‖ = 1 ∧ ∃ μ : ℂ, X v = μ • v ∧ ‖μ‖ = ‖X‖ := by
  have hY : IsSelfAdjoint (Complex.I • X) := by
    rw [isSelfAdjoint_iff', map_smulₛₗ, hX]
    simp
  obtain ⟨v, hv, z, hz, hzn⟩ := exists_unit_eigenvector_norm_eq_of_isSelfAdjoint _ hY
  refine ⟨v, hv, -Complex.I * z, ?_, ?_⟩
  · have h : X v = (-Complex.I) • ((Complex.I • X) v) := by simp [smul_smul]
    rw [h, hz, smul_smul]
  · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, hzn, norm_smul, Complex.norm_I, one_mul]

/-- The commutator estimate behind [WT26, Lemma 2.4]: let `K` be self-adjoint, `S` positive with
`S K S = 1` (so `S = K^{-1/2}`), with `√κ ‖S v‖ ≤ ‖v‖` (that is, `K ⪰ κ`), and `U` self-adjoint.
Then `‖U S − S U‖ ≤ ‖K U − U K‖ / (2 κ^{3/2})`. -/
theorem norm_commutator_le_of_mul_mul_eq_one (K S U : E →L[ℂ] E) (κ : ℝ) (hκ : 0 < κ)
    (hK : IsSelfAdjoint K) (hS : S.IsPositive) (hSK : S ∘L K ∘L S = 1) (hU : IsSelfAdjoint U)
    (hSv : ∀ v, Real.sqrt κ * ‖S v‖ ≤ ‖v‖) :
    ‖U ∘L S - S ∘L U‖ ≤ ‖K ∘L U - U ∘L K‖ / (2 * κ ^ ((3 : ℝ) / 2)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim (U ∘L S - S ∘L U) 0, norm_zero]
    positivity
  have hS' : IsSelfAdjoint S := hS.isSelfAdjoint
  -- algebra in the ring `E →L[ℂ] E`
  have h1 : S * (K * S) = 1 := hSK
  have h2 : S * K * S = 1 := by
    have h := congrArg star h1
    rwa [star_mul, star_mul, hS'.star_eq, hK.star_eq, star_one] at h
  have hSKeq : S * K = K * S := by
    calc S * K = S * K * (S * (K * S)) := by rw [h1, mul_one]
      _ = (S * K * S) * (K * S) := by noncomm_ring
      _ = K * S := by rw [h2, one_mul]
  set A := K * S with hAdef
  have hSA : S * A = 1 := h1
  have hAS : A * S = 1 := by rw [← hSKeq]; exact h2
  have hAsa : adjoint A = A := by
    rw [← star_eq_adjoint, hAdef, star_mul, hS'.star_eq, hK.star_eq, hSKeq]
  have hSadj : adjoint S = S := hS'.adjoint_eq
  set X := U * S - S * U with hXdef
  set C := K * U - U * K with hCdef
  have hXadj : adjoint X = -X := by
    rw [← star_eq_adjoint, hXdef, star_sub, star_mul, star_mul, hS'.star_eq, hU.star_eq]
    abel
  have hSCS : S * C * S = A * X + X * A := by
    have e1 : S * C * S = (S * K) * U * S - S * U * (K * S) := by
      rw [hCdef]; noncomm_ring
    have e2 : A * X + X * A = A * U * S - (A * S) * U + U * (S * A) - S * U * A := by
      rw [hXdef]; noncomm_ring
    rw [e1, e2, hSKeq, hAS, hSA]
    noncomm_ring
  -- a unit eigenvector of the skew-adjoint `X`
  obtain ⟨v, hv, μ, hXv, hμ⟩ := exists_unit_eigenvector_norm_eq_of_adjoint_eq_neg X hXadj
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hAself : ∀ x y : E, ⟪x, A y⟫_ℂ = ⟪A x, y⟫_ℂ := fun x y => by
    rw [← adjoint_inner_right, hAsa]
  have hSself : ∀ x y : E, ⟪x, S y⟫_ℂ = ⟪S x, y⟫_ℂ := fun x y => by
    rw [← adjoint_inner_right, hSadj]
  -- the eigenvalue of the skew-adjoint `X` is purely imaginary
  have hconj : (starRingEnd ℂ) μ = -μ := by
    have e1 : ⟪v, X v⟫_ℂ = μ := by rw [hXv, inner_smul_right, hvv, mul_one]
    have e2 : ⟪v, X v⟫_ℂ = -(starRingEnd ℂ) μ := by
      rw [← adjoint_inner_left, hXadj, neg_apply, hXv, inner_neg_left, inner_smul_left, hvv,
        mul_one]
    linear_combination e1.symm.trans e2
  -- `⟨S v, C S v⟩ = ⟨v, (A X + X A) v⟩ = 2 μ ⟨v, A v⟩`
  have hkey : ⟪S v, C (S v)⟫_ℂ = 2 * μ * ⟪v, A v⟫_ℂ := by
    have e0 : ⟪S v, C (S v)⟫_ℂ = ⟪v, (S * C * S) v⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hSself]
    have e1 : ⟪v, A (X v)⟫_ℂ = μ * ⟪v, A v⟫_ℂ := by
      rw [hAself, hXv, inner_smul_right, ← hAself]
    have e2 : ⟪v, X (A v)⟫_ℂ = μ * ⟪v, A v⟫_ℂ := by
      rw [← adjoint_inner_left, hXadj, neg_apply, hXv, inner_neg_left, inner_smul_left, hconj]
      ring
    rw [e0, hSCS, add_apply, mul_apply_eq_comp A X, mul_apply_eq_comp X A, inner_add_right, e1,
      e2]
    ring
  -- Cauchy–Schwarz for the positive form `⟨x, S y⟩`: `1 ≤ ⟨v, A v⟩ ⟨S v, v⟩`
  set a := RCLike.re ⟪v, A v⟫_ℂ with ha
  set s := RCLike.re ⟪S v, v⟫_ℂ with hs
  have hquad : ∀ t : ℝ, 0 ≤ a * (t * t) + (-2) * t + s := by
    intro t
    have h := hS.re_inner_nonneg_left (v - (t : ℂ) • A v)
    have hSAv : S (A v) = v := by rw [← mul_apply_eq_comp, hSA, one_apply_eq_self]
    have hSvAv : ⟪S v, A v⟫_ℂ = 1 := by
      rw [hAself, ← mul_apply_eq_comp, hAS, one_apply_eq_self, hvv]
    rw [map_sub, map_smul, hSAv, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hSvAv, hvv] at h
    simp only [Complex.conj_ofReal, mul_one, map_sub, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    rw [ha, hs, RCLike.re_to_complex, RCLike.re_to_complex]
    linarith
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  have has : 1 ≤ a * s := by nlinarith
  have hs0 : 0 ≤ s := hS.re_inner_nonneg_left v
  have hsn : s ≤ ‖S v‖ :=
    (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rw [hv, mul_one]))
  have ham : a ≤ ‖⟪v, A v⟫_ℂ‖ := RCLike.re_le_norm _
  have ha0 : 0 ≤ a := by nlinarith
  have hmn : 1 ≤ ‖⟪v, A v⟫_ℂ‖ * ‖S v‖ := has.trans (mul_le_mul ham hsn hs0 (norm_nonneg _))
  have hnorm_key : 2 * ‖μ‖ * ‖⟪v, A v⟫_ℂ‖ ≤ ‖C‖ * ‖S v‖ ^ 2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (S v) (C (S v))
    rw [hkey, norm_mul, norm_mul, Complex.norm_two] at h
    calc 2 * ‖μ‖ * ‖⟪v, A v⟫_ℂ‖ ≤ ‖S v‖ * ‖C (S v)‖ := h
      _ ≤ ‖S v‖ * (‖C‖ * ‖S v‖) := by gcongr; exact le_opNorm _ _
      _ = ‖C‖ * ‖S v‖ ^ 2 := by ring
  -- conclusion, with `κ^{3/2} = (√κ)^3` and `√κ ‖S v‖ ≤ 1`
  have hr : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hrn : Real.sqrt κ * ‖S v‖ ≤ 1 := by simpa [hv] using hSv v
  have h32 : κ ^ ((3 : ℝ) / 2) = Real.sqrt κ ^ 3 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hκ, Real.rpow_one,
      ← Real.sqrt_eq_rpow, pow_succ, Real.sq_sqrt hκ.le]
  change ‖X‖ ≤ ‖C‖ / (2 * κ ^ ((3 : ℝ) / 2))
  rw [h32, ← hμ, le_div_iff₀ (by positivity)]
  calc ‖μ‖ * (2 * Real.sqrt κ ^ 3)
      ≤ ‖μ‖ * (2 * Real.sqrt κ ^ 3) * (‖⟪v, A v⟫_ℂ‖ * ‖S v‖) :=
        le_mul_of_one_le_right (by positivity) hmn
    _ = (2 * ‖μ‖ * ‖⟪v, A v⟫_ℂ‖) * (Real.sqrt κ ^ 3 * ‖S v‖) := by ring
    _ ≤ (‖C‖ * ‖S v‖ ^ 2) * (Real.sqrt κ ^ 3 * ‖S v‖) := by gcongr
    _ = ‖C‖ * (Real.sqrt κ * ‖S v‖) ^ 3 := by ring
    _ ≤ ‖C‖ * 1 := by gcongr; exact pow_le_one₀ (by positivity) hrn
    _ = ‖C‖ := mul_one _

-- The proof does not need `[FiniteDimensional ℂ F]` (only `[CompleteSpace F]`), which the

-- frozen statement keeps; silence the unused-section-variable linter for this declaration.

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
  have hSadj : adjoint S = S := hS.isSelfAdjoint.adjoint_eq
  -- `I = V S` is an isometry: `I† I = S V† V S = 1`
  have hiso : adjoint (V ∘L S) ∘L (V ∘L S) = 1 := by
    rw [adjoint_comp, hSadj]
    exact hSK
  refine ⟨hiso, ?_⟩
  have hnorm : ∀ v, ‖V (S v)‖ = ‖v‖ := (norm_map_iff_adjoint_comp_self (V ∘L S)).mpr hiso
  -- `√κ ‖S v‖ ≤ ‖v‖`
  have hSv : ∀ v, Real.sqrt κ * ‖S v‖ ≤ ‖v‖ := by
    intro v
    have h : (Real.sqrt κ * ‖S v‖) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hκ.le, ← hnorm v]
      exact hK (S v)
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h
  have hKsa : IsSelfAdjoint (adjoint V ∘L V) := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]
  set δ := T ∘L V - V ∘L U with hδ
  -- `T I − I U = δ S + V (U S − S U)`
  have hdecomp : T ∘L (V ∘L S) - (V ∘L S) ∘L U = δ ∘L S + V ∘L (U ∘L S - S ∘L U) := by
    rw [hδ, sub_comp, comp_sub]
    simp only [comp_assoc]
    abel
  -- `δ†V − V†δ = K U − U K` with `K = V†V`
  have hcomm : adjoint δ ∘L V - adjoint V ∘L δ =
      (adjoint V ∘L V) ∘L U - U ∘L (adjoint V ∘L V) := by
    rw [hδ, map_sub, adjoint_comp, adjoint_comp, hT.adjoint_eq, hU.adjoint_eq, sub_comp,
      comp_sub]
    simp only [comp_assoc]
    abel
  have hδS : ‖δ ∘L S‖ ≤ ‖δ‖ / Real.sqrt κ := by
    have hr : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    refine opNorm_le_bound _ (by positivity) fun v => ?_
    rw [comp_apply, div_mul_eq_mul_div, le_div_iff₀ hr]
    calc ‖δ (S v)‖ * Real.sqrt κ ≤ ‖δ‖ * ‖S v‖ * Real.sqrt κ := by
          gcongr
          exact le_opNorm _ _
      _ = ‖δ‖ * (Real.sqrt κ * ‖S v‖) := by ring
      _ ≤ ‖δ‖ * ‖v‖ := by gcongr; exact hSv v
  have hVX : ‖V ∘L (U ∘L S - S ∘L U)‖ ≤ ‖U ∘L S - S ∘L U‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hV)
  have hX := norm_commutator_le_of_mul_mul_eq_one (adjoint V ∘L V) S U κ hκ hKsa hS hSK hU hSv
  rw [hdecomp, hcomm]
  exact (norm_add_le _ _).trans (add_le_add hδS (hVX.trans hX))

end QuantumQueryProblems.WeldedTrees.Operator
