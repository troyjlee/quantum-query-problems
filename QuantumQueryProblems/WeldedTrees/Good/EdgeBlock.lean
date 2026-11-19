import QuantumQueryProblems.WeldedTrees.Good.Sectors

/-!
# EdgeBlock (WT5)

Proof-only tools for WT5, Lemma 4.6: the block form of `pC_edge` on `H₀ ⊕ H₁` and the operator
estimate of [WT26, (64)] via Lemma 2.4.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! From worker OP. -/

section

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- `‖v - P_K v‖ ≤ ‖v‖`. -/
private theorem op_norm_sub_starProjection_le (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (v : E) : ‖v - K.starProjection v‖ ≤ ‖v‖ := by
  have h := K.norm_sq_eq_add_norm_sq_starProjection v
  rw [K.starProjection_orthogonal_val] at h
  have h' : ‖v - K.starProjection v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h]; nlinarith [sq_nonneg ‖K.starProjection v‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- **The commutator of the insertion operator with the good projectors** [WT26, proof of
Lemma 4.6]: if `J` maps `K₀` into `K₁` and `J†` maps `K₁` into `K₀` up to `ε`, then
`‖P_{K₁} J − J P_{K₀}‖ ≤ ε` (the two error pieces map orthogonal spaces to orthogonal spaces). -/
theorem norm_starProjection_comp_sub_comp_starProjection_le (J : E →L[ℂ] E)
    (K₀ K₁ : Submodule ℂ E) {ε : ℝ} (hε : 0 ≤ ε)
    (hins : ‖(1 - K₁.starProjection) ∘L J ∘L K₀.starProjection‖ ≤ ε)
    (hdel : ‖(1 - K₀.starProjection) ∘L adjoint J ∘L K₁.starProjection‖ ≤ ε) :
    ‖K₁.starProjection ∘L J - J ∘L K₀.starProjection‖ ≤ ε := by
  have hadj : adjoint ((1 - K₀.starProjection) ∘L adjoint J ∘L K₁.starProjection) =
      K₁.starProjection ∘L J ∘L (1 - K₀.starProjection) := by
    simp only [adjoint_comp, adjoint_adjoint, map_sub, adjoint_one,
      (isSelfAdjoint_starProjection K₀).adjoint_eq, (isSelfAdjoint_starProjection K₁).adjoint_eq]
    rfl
  set P₀ := K₀.starProjection with hP₀
  set P₁ := K₁.starProjection with hP₁
  have hdel' : ‖P₁ ∘L J ∘L (1 - P₀)‖ ≤ ε := by
    rw [← hadj, adjoint.norm_map]
    exact hdel
  refine opNorm_le_bound _ hε fun v => ?_
  set a := P₁ (J (v - P₀ v)) with ha
  set b := J (P₀ v) - P₁ (J (P₀ v)) with hb
  have hsplit : (P₁ ∘L J - J ∘L P₀) v = a + -b := by
    simp only [ha, hb, sub_apply, comp_apply, map_sub]
    abel
  have horth : ⟪a, -b⟫_ℂ = 0 := by
    rw [inner_neg_right, Submodule.inner_right_of_mem_orthogonal (K₁.starProjection_apply_mem _)
      (K₁.sub_starProjection_mem_orthogonal _), neg_zero]
  have hPP : P₀ (P₀ v) = P₀ v :=
    Submodule.starProjection_eq_self_iff.mpr (K₀.starProjection_apply_mem v)
  have hb' : ‖b‖ ≤ ε * ‖P₀ v‖ := by
    have : b = ((1 - P₁) ∘L J ∘L P₀) (P₀ v) := by
      simp only [hb, comp_apply, hPP, sub_apply, one_apply_eq_self]
    rw [this]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hins (norm_nonneg _))
  have ha' : ‖a‖ ≤ ε * ‖v - P₀ v‖ := by
    have : a = (P₁ ∘L J ∘L (1 - P₀)) (v - P₀ v) := by
      simp only [ha, comp_apply, sub_apply, one_apply_eq_self,
        map_sub, hPP, sub_self, map_zero, sub_zero]
    rw [this]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hdel' (norm_nonneg _))
  have hv : ‖v‖ ^ 2 = ‖P₀ v‖ ^ 2 + ‖v - P₀ v‖ ^ 2 := by
    rw [K₀.norm_sq_eq_add_norm_sq_starProjection v, K₀.starProjection_orthogonal_val]
  have hsq : ‖(P₁ ∘L J - J ∘L P₀) v‖ ^ 2 ≤ (ε * ‖v‖) ^ 2 := by
    rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_neg,
      mul_pow, hv]
    have h1 : ‖a‖ * ‖a‖ ≤ (ε * ‖v - P₀ v‖) ^ 2 := by
      rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) ha' 2
    have h2 : ‖b‖ * ‖b‖ ≤ (ε * ‖P₀ v‖) ^ 2 := by
      rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hb' 2
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- `2 (1/2)^{3/2} = 1/√2`, the constant of [WT26, Lemma 2.4] at `κ = 1/2`. -/
private theorem op_two_mul_half_rpow : 2 * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
  have hκ : (0 : ℝ) < 1 / 2 := by norm_num
  have h32 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt (1 / 2) ^ 3 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hκ, Real.rpow_one,
      ← Real.sqrt_eq_rpow, pow_succ, Real.sq_sqrt hκ.le]
  rw [h32, one_div, Real.sqrt_inv]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  exact h2.symm

variable [CompleteSpace E]

/-- **The polar comparison in the block setting** [WT26, Lemma 2.4 with `κ = 1/2`, as used in the
proof of Lemma 4.6]: let `S` be positive with `S (J†J + 1 − Q₀) S = 1` and `‖S‖ ≤ √2`, `‖J‖ ≤ 1`,
and let `P₀ ≤ Q₀`. Then `‖P₁ (J S) − (J S) P₀‖ ≤ 3√2 ‖P₁ J − J P₀‖`. -/
theorem norm_comp_polar_sub_comp_polar_le (J S Q₀ P₀ P₁ : E →L[ℂ] E) (hP₀ : IsSelfAdjoint P₀)
    (hP₁ : IsSelfAdjoint P₁) (hQ₀ : IsSelfAdjoint Q₀) (hQP : Q₀ ∘L P₀ = P₀)
    (hS : S.IsPositive) (hSK : S ∘L (adjoint J ∘L J + (1 - Q₀)) ∘L S = 1)
    (hSb : ∀ v, ‖S v‖ ≤ Real.sqrt 2 * ‖v‖) (hJ : ‖J‖ ≤ 1) :
    ‖P₁ ∘L (J ∘L S) - (J ∘L S) ∘L P₀‖ ≤ 3 * Real.sqrt 2 * ‖P₁ ∘L J - J ∘L P₀‖ := by
  set δ := P₁ ∘L J - J ∘L P₀ with hδ
  have hPQ : P₀ ∘L Q₀ = P₀ := by
    have h := congrArg adjoint hQP
    rwa [adjoint_comp, hP₀.adjoint_eq, hQ₀.adjoint_eq] at h
  have hdecomp : P₁ ∘L (J ∘L S) - (J ∘L S) ∘L P₀ = δ ∘L S + J ∘L (P₀ ∘L S - S ∘L P₀) := by
    rw [hδ, sub_comp, comp_sub]
    simp only [comp_assoc]
    abel
  set K := adjoint J ∘L J + (1 - Q₀) with hK
  have hKsa : IsSelfAdjoint K := by
    rw [hK, isSelfAdjoint_iff', map_add, map_sub, adjoint_comp, adjoint_adjoint, adjoint_one,
      hQ₀.adjoint_eq]
  have hcomm : K ∘L P₀ - P₀ ∘L K = adjoint δ ∘L J - adjoint J ∘L δ := by
    rw [hK, hδ, map_sub, adjoint_comp, adjoint_comp, hP₀.adjoint_eq, hP₁.adjoint_eq]
    simp only [add_comp, comp_add, sub_comp, comp_sub, one_def, id_comp, comp_id, hQP, hPQ]
    simp only [comp_assoc]
    abel
  have hSv : ∀ v, Real.sqrt (1 / 2) * ‖S v‖ ≤ ‖v‖ := by
    intro v
    have h1 : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc Real.sqrt (1 / 2) * ‖S v‖ ≤ Real.sqrt (1 / 2) * (Real.sqrt 2 * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hSb v) (Real.sqrt_nonneg _)
      _ = ‖v‖ := by rw [← mul_assoc, h1, one_mul]
  have hX := Operator.norm_commutator_le_of_mul_mul_eq_one K S P₀ (1 / 2) (by norm_num) hKsa hS
    hSK hP₀ hSv
  rw [op_two_mul_half_rpow, div_inv_eq_mul, hcomm] at hX
  have hS2 : ‖S‖ ≤ Real.sqrt 2 := opNorm_le_bound _ (Real.sqrt_nonneg _) hSb
  have hC : ‖adjoint δ ∘L J - adjoint J ∘L δ‖ ≤ 2 * ‖δ‖ := by
    calc ‖adjoint δ ∘L J - adjoint J ∘L δ‖ ≤ ‖adjoint δ ∘L J‖ + ‖adjoint J ∘L δ‖ :=
          norm_sub_le _ _
      _ ≤ ‖adjoint δ‖ * ‖J‖ + ‖adjoint J‖ * ‖δ‖ :=
          add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
      _ ≤ ‖δ‖ * 1 + 1 * ‖δ‖ := by
          rw [adjoint.norm_map, adjoint.norm_map]
          gcongr
      _ = 2 * ‖δ‖ := by ring
  rw [hdecomp]
  calc ‖δ ∘L S + J ∘L (P₀ ∘L S - S ∘L P₀)‖ ≤ ‖δ ∘L S‖ + ‖J ∘L (P₀ ∘L S - S ∘L P₀)‖ :=
        norm_add_le _ _
    _ ≤ ‖δ‖ * ‖S‖ + ‖J‖ * ‖P₀ ∘L S - S ∘L P₀‖ :=
        add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _ ≤ ‖δ‖ * Real.sqrt 2 + 1 * ((2 * ‖δ‖) * Real.sqrt 2) := by
        gcongr
        exact hX.trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
    _ = 3 * Real.sqrt 2 * ‖δ‖ := by ring

/-- **The block computation** [WT26, (64)]: let `U` be self-adjoint and norm preserving, `Q₀` a
self-adjoint contraction fixing `K₀`, `V = U Q₀`, and suppose that on `K₁` the operator `U` acts
as `[V, 1 − V V†]` (that is, `U z = z + V† z − V V† z`). If `‖P_{K₁} V − V P_{K₀}‖ ≤ c`, then
`U (z₀ + z₁)` is within `c (‖z₀‖ + 3 ‖z₁‖)` of `K₀ + K₁` for `z₀ ∈ K₀`, `z₁ ∈ K₁`. -/
theorem exists_edgeBlock_approx_of_norm_le (U Q₀ : E →L[ℂ] E) (K₀ K₁ : Submodule ℂ E) {c : ℝ}
    (hU : IsSelfAdjoint U) (hUn : ∀ v, ‖U v‖ = ‖v‖) (hQ₀ : IsSelfAdjoint Q₀)
    (hQn : ∀ v, ‖Q₀ v‖ ≤ ‖v‖) (hK₀ : ∀ v ∈ K₀, Q₀ v = v)
    (hU₁ : ∀ z ∈ K₁, U z = z + Q₀ (U z) - U (Q₀ (U z)))
    (hΔ : ‖K₁.starProjection ∘L (U ∘L Q₀) - (U ∘L Q₀) ∘L K₀.starProjection‖ ≤ c)
    {z₀ z₁ : E} (hz₀ : z₀ ∈ K₀) (hz₁ : z₁ ∈ K₁) :
    ∃ w₀ ∈ K₀, ∃ w₁ ∈ K₁, ‖U (z₀ + z₁) - (w₀ + w₁)‖ ≤ c * (‖z₀‖ + 3 * ‖z₁‖) := by
  set Δ := K₁.starProjection ∘L (U ∘L Q₀) - (U ∘L Q₀) ∘L K₀.starProjection with hΔdef
  set y := Q₀ (U z₁) with hy
  have hP₀z : K₀.starProjection z₀ = z₀ := Submodule.starProjection_eq_self_iff.mpr hz₀
  have hP₁z : K₁.starProjection z₁ = z₁ := Submodule.starProjection_eq_self_iff.mpr hz₁
  have hP₀y : K₀.starProjection (K₀.starProjection y) = K₀.starProjection y :=
    Submodule.starProjection_eq_self_iff.mpr (K₀.starProjection_apply_mem y)
  have hQP₀y : Q₀ (K₀.starProjection y) = K₀.starProjection y :=
    hK₀ _ (K₀.starProjection_apply_mem y)
  refine ⟨K₀.starProjection y, K₀.starProjection_apply_mem y,
    K₁.starProjection (U z₀ + z₁ - U y), K₁.starProjection_apply_mem _, ?_⟩
  -- the three error terms
  have hadjΔ : adjoint Δ =
      (Q₀ ∘L U) ∘L K₁.starProjection - K₀.starProjection ∘L (Q₀ ∘L U) := by
    simp only [hΔdef, map_sub, adjoint_comp, hU.adjoint_eq, hQ₀.adjoint_eq,
      (isSelfAdjoint_starProjection K₀).adjoint_eq, (isSelfAdjoint_starProjection K₁).adjoint_eq]
  have e1 : y - K₀.starProjection y = adjoint Δ z₁ := by
    rw [hadjΔ]
    simp only [sub_apply, comp_apply, hP₁z, hy]
  have e2 : U z₀ - K₁.starProjection (U z₀) = -(Δ z₀) := by
    simp only [hΔdef, sub_apply, comp_apply, hK₀ z₀ hz₀, hP₀z]
    abel
  have e3 : U (K₀.starProjection y) - K₁.starProjection (U (K₀.starProjection y)) =
      -(Δ (K₀.starProjection y)) := by
    simp only [hΔdef, sub_apply, comp_apply, hQP₀y, hP₀y]
    abel
  have hsplit : U (z₀ + z₁) - (K₀.starProjection y + K₁.starProjection (U z₀ + z₁ - U y)) =
      (y - K₀.starProjection y) + (U z₀ - K₁.starProjection (U z₀)) -
        ((U (K₀.starProjection y) - K₁.starProjection (U (K₀.starProjection y))) +
          (U (y - K₀.starProjection y) - K₁.starProjection (U (y - K₀.starProjection y)))) := by
    rw [map_add, hU₁ z₁ hz₁, ← hy]
    simp only [map_sub, map_add, hP₁z]
    abel
  have hΔa : ‖adjoint Δ‖ ≤ c := by rw [adjoint.norm_map]; exact hΔ
  have hyn : ‖y‖ ≤ ‖z₁‖ := (hQn _).trans (hUn z₁).le
  have h1 : ‖y - K₀.starProjection y‖ ≤ c * ‖z₁‖ := by
    rw [e1]; exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hΔa (norm_nonneg _))
  have h2 : ‖U z₀ - K₁.starProjection (U z₀)‖ ≤ c * ‖z₀‖ := by
    rw [e2, norm_neg]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg _))
  have hc : 0 ≤ c := (norm_nonneg _).trans hΔ
  have h3 : ‖U (K₀.starProjection y) - K₁.starProjection (U (K₀.starProjection y))‖ ≤
      c * ‖z₁‖ := by
    rw [e3, norm_neg]
    refine (le_opNorm _ _).trans ?_
    exact mul_le_mul hΔ ((K₀.norm_starProjection_apply_le y).trans hyn) (norm_nonneg _) hc
  have h4 : ‖U (y - K₀.starProjection y) - K₁.starProjection (U (y - K₀.starProjection y))‖ ≤
      c * ‖z₁‖ :=
    (op_norm_sub_starProjection_le K₁ _).trans ((hUn _).trans_le h1)
  rw [hsplit]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  linarith

/-- **The operator part of [WT26, Lemma 4.6]**: let `U` be a self-adjoint involution, `Q₀` an
orthogonal projector fixing `K₀`, and `J`, `S` with `U Q₀ = J S` (so `V = U Q₀ = J (J†J)^{-1/2}`
on `Ran Q₀`), where `S` is positive, `S = 1` on `Ran(1 − Q₀)`, `‖S‖ ≤ √2` (`J†J ⪰ 1/2` on `Ran Q₀`)
and `‖J‖ ≤ 1`; and suppose `U z = z + V† z − V V† z` on `K₁`. If `J` maps `K₀` into `K₁` and `J†`
maps `K₁` into `K₀` up to `ε`, then `U (z₀ + z₁)` is within `3√2 ε (‖z₀‖ + 3‖z₁‖)` of
`K₀ + K₁`. -/
theorem exists_edgeBlock_approx (U J S Q₀ : E →L[ℂ] E) (K₀ K₁ : Submodule ℂ E) {ε : ℝ}
    (hε : 0 ≤ ε) (hU : IsSelfAdjoint U) (hUU : ∀ v, U (U v) = v) (hQ₀ : IsStarProjection Q₀)
    (hK₀ : ∀ v ∈ K₀, Q₀ v = v) (hS : S.IsPositive) (hS1 : S ∘L (1 - Q₀) = 1 - Q₀)
    (hSb : ∀ v, ‖S v‖ ≤ Real.sqrt 2 * ‖v‖) (hUQ : U ∘L Q₀ = J ∘L S) (hJ : ∀ v, ‖J v‖ ≤ ‖v‖)
    (hU₁ : ∀ z ∈ K₁, U z = z + Q₀ (U z) - U (Q₀ (U z)))
    (hins : ‖(1 - K₁.starProjection) ∘L J ∘L K₀.starProjection‖ ≤ ε)
    (hdel : ‖(1 - K₀.starProjection) ∘L adjoint J ∘L K₁.starProjection‖ ≤ ε)
    {z₀ z₁ : E} (hz₀ : z₀ ∈ K₀) (hz₁ : z₁ ∈ K₁) :
    ∃ w₀ ∈ K₀, ∃ w₁ ∈ K₁,
      ‖U (z₀ + z₁) - (w₀ + w₁)‖ ≤ 3 * Real.sqrt 2 * ε * (‖z₀‖ + 3 * ‖z₁‖) := by
  have hQsa : IsSelfAdjoint Q₀ := hQ₀.isSelfAdjoint
  have hSsa : IsSelfAdjoint S := hS.isSelfAdjoint
  have hUU' : U ∘L U = 1 := by ext1 v; exact hUU v
  have hUn : ∀ v, ‖U v‖ = ‖v‖ := by
    refine (norm_map_iff_adjoint_comp_self U).mpr ?_
    rw [hU.adjoint_eq, hUU']
  have hQn : ∀ v, ‖Q₀ v‖ ≤ ‖v‖ := fun v =>
    (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hQ₀.norm_le)
  have hQQ : Q₀ ∘L Q₀ = Q₀ := hQ₀.isIdempotentElem.eq
  -- `S (J†J + 1 − Q₀) S = 1`
  have hSK : S ∘L (adjoint J ∘L J + (1 - Q₀)) ∘L S = 1 := by
    have h1 : S ∘L (adjoint J ∘L J) ∘L S = Q₀ := by
      have h := congrArg (fun T => adjoint T ∘L T) hUQ
      simp only [adjoint_comp, hU.adjoint_eq, hQsa.adjoint_eq, hSsa.adjoint_eq] at h
      calc S ∘L (adjoint J ∘L J) ∘L S = (S ∘L adjoint J) ∘L (J ∘L S) := rfl
        _ = (Q₀ ∘L U) ∘L (U ∘L Q₀) := h.symm
        _ = Q₀ ∘L (U ∘L U) ∘L Q₀ := rfl
        _ = Q₀ := by rw [hUU', one_def, id_comp, hQQ]
    have h2 : (1 - Q₀) ∘L S = 1 - Q₀ := by
      have h := congrArg adjoint hS1
      rwa [adjoint_comp, map_sub, adjoint_one, hQsa.adjoint_eq, hSsa.adjoint_eq] at h
    rw [add_comp, comp_add, h1, h2, hS1]
    abel
  have hQP : Q₀ ∘L K₀.starProjection = K₀.starProjection := by
    ext1 v; exact hK₀ _ (K₀.starProjection_apply_mem v)
  have hJn : ‖J‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => (hJ v).trans (one_mul _).symm.le
  have hδ := norm_starProjection_comp_sub_comp_starProjection_le J K₀ K₁ hε hins hdel
  have hΔ := norm_comp_polar_sub_comp_polar_le J S Q₀ K₀.starProjection K₁.starProjection
    (isSelfAdjoint_starProjection K₀) (isSelfAdjoint_starProjection K₁) hQsa hQP hS hSK hSb hJn
  rw [← hUQ] at hΔ
  have hc : ‖K₁.starProjection ∘L (U ∘L Q₀) - (U ∘L Q₀) ∘L K₀.starProjection‖ ≤
      3 * Real.sqrt 2 * ε :=
    hΔ.trans (mul_le_mul_of_nonneg_left hδ (by positivity))
  exact exists_edgeBlock_approx_of_norm_le U Q₀ K₀ K₁ hU hUn hQsa hQn hK₀ hU₁ hc hz₀ hz₁

end

/-! From worker OP. -/

section

variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- A basis vector under a diagonal projector. -/
private theorem op_diagProj_single {Y : Type*} [Fintype Y] (P : Y → Prop) (p : Y) :
    diagProj P (EuclideanSpace.single p (1 : ℂ)) =
      if P p then EuclideanSpace.single p 1 else 0 := by
  ext q
  rw [diagProj_apply]
  by_cases hq : q = p
  · subst hq; split_ifs <;> simp
  · split_ifs <;> simp [hq]

/-- `pC_edge` on a basis vector: the selected operator applied to it. -/
private theorem op_edgeComp_single (p : QB n W × DbReg (regSize n ℓ)) :
    edgeComp n ℓ W (EuclideanSpace.single p 1) =
      (match queryOf p.1 with
        | none => ContinuousLinearMap.id ℂ _
        | some (l, α) =>
          match labelInv p.2 l with
          | none => ContinuousLinearMap.id ℂ _
          | some v =>
            match edgeInstr (ℓ := ℓ) v α with
            | some ⟨j, inv, x⟩ => compressReg (QB n W) j inv x
            | none => ContinuousLinearMap.id ℂ _) (EuclideanSpace.single p 1) := by
  rw [edgeComp, basisCtrl_apply, Finset.sum_eq_single p]
  · simp only [op_diagProj_single, ↓reduceIte]
    rfl
  · intro b _ hb
    simp only [op_diagProj_single, Ne.symm hb, ↓reduceIte, map_zero]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- **`pC_edge` on a basis vector with a permuted queried edge** is the compression of that edge's
register. -/
theorem edgeComp_single_eq_compressReg_of_edgeQ {p : QB n W × DbReg (regSize n ℓ)}
    {l : Label n} {α : Color} {j : Reg ℓ} {inv : Bool} {x : Fin (regSize n ℓ j)}
    (hq : queryOf p.1 = some (l, α)) (he : edgeQ p.2 l α = some ⟨j, inv, x⟩) :
    edgeComp n ℓ W (EuclideanSpace.single p 1) =
      compressReg (QB n W) j inv x (EuclideanSpace.single p 1) := by
  rw [op_edgeComp_single]
  simp only [hq]
  unfold edgeQ at he
  rcases hv : labelInv p.2 l with _ | v
  · simp [hv] at he
  · simp only [hv] at he ⊢
    rw [he]

/-- **`pC_edge` on a basis vector without a permuted queried edge** is the identity. -/
theorem edgeComp_single_eq_self_of_edgeQ {p : QB n W × DbReg (regSize n ℓ)}
    (h : ∀ l α, queryOf p.1 = some (l, α) → edgeQ p.2 l α = none) :
    edgeComp n ℓ W (EuclideanSpace.single p 1) = EuclideanSpace.single p 1 := by
  rw [op_edgeComp_single]
  rcases hq : queryOf p.1 with _ | ⟨l, α⟩
  · rfl
  · have he := h l α hq
    simp only
    unfold edgeQ at he
    rcases hv : labelInv p.2 l with _ | v
    · rfl
    · simp only [hv] at he ⊢
      rw [he]
      rfl

/-- The database `D` with the record at `e` deleted in the view `inv` of edge register `b`. -/
private def op_eraseView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e : Fin (regSize n ℓ (some b))) : DbReg (regSize n ℓ) :=
  Function.update D (some b)
    (if inv then ((D (some b)).inverse.erase e).inverse else (D (some b)).erase e)

private theorem op_regView_setView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e f : Fin (regSize n ℓ (some b))) :
    regView (setView D b inv e f) b inv = (regView D b inv).set e f := by
  cases inv <;> simp [regView, setView]

private theorem op_regView_eraseView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e : Fin (regSize n ℓ (some b))) :
    regView (op_eraseView D b inv e) b inv = (regView D b inv).erase e := by
  cases inv <;> simp [regView, op_eraseView]

private theorem op_setView_none (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e f : Fin (regSize n ℓ (some b))) : setView D b inv e f none = D none := by
  simp [setView]

private theorem op_eraseView_none (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e : Fin (regSize n ℓ (some b))) : op_eraseView D b inv e none = D none := by
  simp [op_eraseView]

/-- The edge query reads only the label register. -/
private theorem op_edgeQ_congr {D D' : DbReg (regSize n ℓ)} (h : D' none = D none) (l : Label n)
    (α : Color) : edgeQ D' l α = edgeQ D l α := by
  unfold edgeQ
  rw [labelInv_congr h]

private theorem op_size_regView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool) :
    (regView D b inv).size = (D (some b)).size := by
  cases inv <;> simp [regView]

omit [DecidableEq W] in
/-- GOODOPS's compression formula at the concrete algorithm register (instance-normalized). -/
private theorem op_compressAt_none (j : Reg ℓ) (x : Fin (regSize n ℓ j)) (z : QB n W)
    (D : DbReg (regSize n ℓ)) (hx : (D j).lookup x = none) :
    compressAt (regSize n ℓ) (QB n W) j x (EuclideanSpace.single (z, D) 1) =
      (((Real.sqrt ((regSize n ℓ j - (D j).size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ y ∈ Finset.univ.filter (fun y => y ∉ (D j).image),
          EuclideanSpace.single (z, Function.update D j ((D j).set x y)) 1 := by
  convert compressAt_single_of_lookup_eq_none (s := regSize n ℓ) (X := QB n W) j x z D hx

omit [DecidableEq W] in
/-- GOODOPS's compression formula at the concrete algorithm register (instance-normalized). -/
private theorem op_compressAt_some (j : Reg ℓ) (x : Fin (regSize n ℓ j)) (z : QB n W)
    (D : DbReg (regSize n ℓ)) {y₀ : Fin (regSize n ℓ j)} (hx : (D j).lookup x = some y₀) :
    compressAt (regSize n ℓ) (QB n W) j x (EuclideanSpace.single (z, D) 1) =
      (((Real.sqrt ((regSize n ℓ j - ((D j).erase x).size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          EuclideanSpace.single (z, Function.update D j ((D j).erase x)) 1 +
        EuclideanSpace.single (z, D) 1 -
        ((((regSize n ℓ j - ((D j).erase x).size : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
          ∑ y ∈ Finset.univ.filter (fun y => y ∉ ((D j).erase x).image),
            EuclideanSpace.single (z, Function.update D j (((D j).erase x).set x y)) 1 := by
  convert compressAt_single_of_lookup_eq_some (s := regSize n ℓ) (X := QB n W) j x z D hx

private theorem op_flipReg_apply (j : Reg ℓ) (D : DbReg (regSize n ℓ)) :
    flipReg (n := n) j D = Function.update D j (D j).inverse := rfl

omit [DecidableEq W] in
private theorem op_flipLift_single (j : Reg ℓ) (z : QB n W)
    (D : DbReg (regSize n ℓ)) :
    Query.linearLift ((Equiv.refl (QB n W)).prodCongr (flipReg j))
        (EuclideanSpace.single (z, D) 1) =
      EuclideanSpace.single (z, flipReg j D) 1 := by
  rw [Query.linearLift_single]
  rfl

omit [DecidableEq W] in
/-- **The compression of an edge register on a basis state with the queried point unrecorded**
(in the view `inv`): `|z, D⟩ ↦ (s − |C|)^{-1/2} ∑_{f free} |z, D[e ↦ f]⟩`. -/
private theorem op_compressReg_single_none (z : QB n W)
    (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool) (e : Fin (regSize n ℓ (some b)))
    (h : (regView D b inv).lookup e = none) :
    compressReg (QB n W) (some b) inv e (EuclideanSpace.single (z, D) 1) =
      (((Real.sqrt ((regSize n ℓ (some b) - (regView D b inv).size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ y ∈ Finset.univ.filter (fun y => y ∉ (regView D b inv).image),
          EuclideanSpace.single (z, setView D b inv e y) 1 := by
  cases inv
  · simp only [regView, setView, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [compressReg_false]
    exact op_compressAt_none _ _ _ _ h
  · have h' : ((flipReg (some b) D) (some b)).lookup e = none := by
      simpa [op_flipReg_apply, regView] using h
    rw [compressReg_true, op_flipLift_single, op_compressAt_none _ _ _ _ h', map_smul, map_sum]
    simp only [op_flipLift_single, op_flipReg_apply, Function.update_self,
      Function.update_idem, regView, setView, ↓reduceIte]

omit [DecidableEq W] in
/-- The compression of an edge register on a basis state with the queried point recorded. -/
private theorem op_compressReg_single_some_aux (z : QB n W)
    (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool) (e : Fin (regSize n ℓ (some b)))
    {f₀ : Fin (regSize n ℓ (some b))} (h : (regView D b inv).lookup e = some f₀) :
    compressReg (QB n W) (some b) inv e (EuclideanSpace.single (z, D) 1) =
      (((Real.sqrt ((regSize n ℓ (some b) - ((regView D b inv).erase e).size : ℕ) : ℝ))⁻¹ :
          ℝ) : ℂ) • EuclideanSpace.single (z, op_eraseView D b inv e) 1 +
        EuclideanSpace.single (z, D) 1 -
        ((((regSize n ℓ (some b) - ((regView D b inv).erase e).size : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
          ∑ y ∈ Finset.univ.filter (fun y => y ∉ ((regView D b inv).erase e).image),
            EuclideanSpace.single (z, setView (op_eraseView D b inv e) b inv e y) 1 := by
  cases inv
  · simp only [regView, setView, op_eraseView, Bool.false_eq_true, ↓reduceIte,
      Function.update_self, Function.update_idem] at h ⊢
    rw [compressReg_false]
    exact op_compressAt_some _ _ _ _ h
  · have h' : ((flipReg (some b) D) (some b)).lookup e = some f₀ := by
      simpa [op_flipReg_apply, regView] using h
    rw [compressReg_true, op_flipLift_single, op_compressAt_some _ _ _ _ h', map_sub, map_add,
      map_smul, map_smul, map_sum]
    simp only [op_flipLift_single, op_flipReg_apply, Function.update_self,
      Function.update_idem, regView, setView, op_eraseView, ↓reduceIte, Database.inverse_inverse,
      Function.update_eq_self]

omit [DecidableEq W] in
/-- **The compression of an edge register on a basis state with the queried point recorded**, in
the block form `|D⟩ ↦ |D⟩ + c (|D⁻⟩ − pC |D⁻⟩)` with `D⁻` the database with that record deleted
and `c = (s − |C⁻|)^{-1/2}` [WT26, Observation 2.5]. -/
private theorem op_compressReg_single_some (z : QB n W)
    (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool) (e : Fin (regSize n ℓ (some b)))
    {f₀ : Fin (regSize n ℓ (some b))} (h : (regView D b inv).lookup e = some f₀) :
    compressReg (QB n W) (some b) inv e (EuclideanSpace.single (z, D) 1) =
      EuclideanSpace.single (z, D) 1 +
        (((Real.sqrt ((regSize n ℓ (some b) - ((regView D b inv).erase e).size : ℕ) : ℝ))⁻¹ :
          ℝ) : ℂ) • (EuclideanSpace.single (z, op_eraseView D b inv e) 1 -
            compressReg (QB n W) (some b) inv e
              (EuclideanSpace.single (z, op_eraseView D b inv e) 1)) := by
  have hnone : (regView (op_eraseView D b inv e) b inv).lookup e = none := by
    simp only [op_regView_eraseView, lookup_erase, ↓reduceIte]
  rw [op_compressReg_single_some_aux z D b inv e h,
    op_compressReg_single_none z _ b inv e hnone, op_regView_eraseView, smul_sub, smul_smul]
  set a : ℝ := ((regSize n ℓ (some b) - ((regView D b inv).erase e).size : ℕ) : ℝ)
  have ha : (((Real.sqrt a)⁻¹ : ℝ) : ℂ) * (((Real.sqrt a)⁻¹ : ℝ) : ℂ) = ((a⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [ha]
  abel

/-- The coordinates of `J`. -/
private theorem op_edgeJ_single_apply (p q : QB n W × DbReg (regSize n ℓ)) :
    edgeJ n ℓ W (EuclideanSpace.single p 1) q = edgeJEntry q.1 q.2 p.1 p.2 := by
  change ∑ p' : QB n W × DbReg (regSize n ℓ),
    edgeJEntry q.1 q.2 p'.1 p'.2 * EuclideanSpace.single p (1 : ℂ) p' = _
  rw [Finset.sum_eq_single p]
  · simp
  · intro p' _ hp'
    simp [hp']
  · intro h; exact absurd (Finset.mem_univ p) h

/-- Setting the queried record to different values gives different databases. -/
private theorem op_setView_injective (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e : Fin (regSize n ℓ (some b))) : Function.Injective (setView D b inv e) := by
  intro f₁ f₂ h
  have h' := congrArg (fun D' => (regView D' b inv).lookup e) h
  simp only [op_regView_setView, lookup_set, ↓reduceIte, Option.some.injEq] at h'
  exact h'

/-- A sum of distinct basis vectors at a coordinate. -/
private theorem op_sum_single_apply {Y ι : Type*} (A : Finset ι) (g : ι → Y)
    (hg : Function.Injective g) (q : Y) :
    (∑ y ∈ A, EuclideanSpace.single (g y) (1 : ℂ)) q = if ∃ y ∈ A, q = g y then 1 else 0 := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.single_apply]
  split_ifs with h
  · obtain ⟨y, hy, rfl⟩ := h
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'
      simp [hg.ne (Ne.symm hy')]
    · intro h; exact absurd hy h
  · refine Finset.sum_eq_zero fun y hy => ?_
    have hq : q ≠ g y := fun hq => h ⟨y, hy, hq⟩
    simp only [hq, ↓reduceIte]

/-- **`J` on a basis state of `H₀`**: `J|x, D⟩ = |E_b|^{-1/2} ∑_{f free} |x, D[e ↦ f]⟩`. -/
private theorem op_edgeJ_single {p : QB n W × DbReg (regSize n ℓ)} {l : Label n} {α : Color}
    {b : EdgeClass ℓ} {inv : Bool} {e : Fin (regSize n ℓ (some b))}
    (hq : queryOf p.1 = some (l, α)) (he : edgeQ p.2 l α = some ⟨some b, inv, e⟩)
    (hl : (regView p.2 b inv).lookup e = none) :
    edgeJ n ℓ W (EuclideanSpace.single p 1) =
      (((Real.sqrt ((edgeSet n ℓ b).card : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ y ∈ Finset.univ.filter (fun y => y ∉ (regView p.2 b inv).image),
          EuclideanSpace.single (p.1, setView p.2 b inv e y) 1 := by
  ext q
  rw [op_edgeJ_single_apply, PiLp.smul_apply,
    op_sum_single_apply _ (fun y => (p.1, setView p.2 b inv e y))
      (fun y₁ y₂ h => op_setView_injective p.2 b inv e (congrArg Prod.snd h))]
  unfold edgeJEntry
  simp only [hq, he, hl, true_and, Finset.mem_filter, Finset.mem_univ, smul_eq_mul]
  by_cases h : ∃ y, y ∉ (regView p.2 b inv).image ∧ q = (p.1, setView p.2 b inv e y)
  · obtain ⟨y, hy, rfl⟩ := h
    have h1 : (p.1, setView p.2 b inv e y).1 = p.1 ∧ ∃ f, f ∉ (regView p.2 b inv).image ∧
        (p.1, setView p.2 b inv e y).2 = setView p.2 b inv e f := ⟨rfl, y, hy, rfl⟩
    have h2 : ∃ f, f ∉ (regView p.2 b inv).image ∧
        (p.1, setView p.2 b inv e y) = (p.1, setView p.2 b inv e f) := ⟨y, hy, rfl⟩
    simp only [h1, h2, and_self, ↓reduceIte, mul_one]
  · have h1 : ¬ (q.1 = p.1 ∧ ∃ f, f ∉ (regView p.2 b inv).image ∧
        q.2 = setView p.2 b inv e f) := by
      rintro ⟨h1, y, hy, h2⟩
      exact h ⟨y, hy, Prod.ext h1 h2⟩
    simp only [h1, h, ↓reduceIte, mul_zero]

omit [Fintype W] [DecidableEq W] in
/-- `H₀` and `H₁` are disjoint. -/
private theorem op_not_edgeAbsentQ_of_edgePresentQ {p : QB n W × DbReg (regSize n ℓ)}
    (hP : EdgePresentQ p) : ¬ EdgeAbsentQ p := by
  rintro ⟨l', α', hq', b', inv', e', he', hn⟩
  obtain ⟨l, α, hq, b, inv, e, f, he, hf⟩ := hP
  rw [hq'] at hq
  simp only [Option.some.injEq, Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  rw [he'] at he
  simp only [Option.some.injEq, Sigma.mk.injEq] at he
  obtain ⟨rfl, h2⟩ := he
  simp only [heq_eq_eq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  rw [hn] at hf
  exact Option.some_ne_none f hf.symm

/-- An edge query is a query of an edge register. -/
private theorem op_edgeQ_eq_some {D : DbReg (regSize n ℓ)} {l : Label n} {α : Color} {j : Reg ℓ}
    {inv : Bool} {x : Fin (regSize n ℓ j)} (h : edgeQ D l α = some ⟨j, inv, x⟩) :
    ∃ b, j = some b := by
  unfold edgeQ at h
  rcases hv : labelInv D l with _ | v
  · simp [hv] at h
  · simp only [hv] at h
    exact edgeInstr_eq_some h

omit [Fintype W] [DecidableEq W] in
/-- Recording the queried edge gives a database of `H₁`. -/
private theorem op_edgePresentQ_setView {x : QB n W} {D : DbReg (regSize n ℓ)} {l : Label n}
    {α : Color} {b : EdgeClass ℓ} {inv : Bool} {e : Fin (regSize n ℓ (some b))}
    (hq : queryOf x = some (l, α)) (he : edgeQ D l α = some ⟨some b, inv, e⟩)
    (f : Fin (regSize n ℓ (some b))) : EdgePresentQ (x, setView D b inv e f) := by
  refine ⟨l, α, hq, b, inv, e, f, ?_, ?_⟩
  · rw [op_edgeQ_congr (op_setView_none D b inv e f)]
    exact he
  · simp only [op_regView_setView, lookup_set, ↓reduceIte]

omit [Fintype W] [DecidableEq W] in
/-- Deleting the queried edge gives a database of `H₀`. -/
private theorem op_edgeAbsentQ_eraseView {x : QB n W} {D : DbReg (regSize n ℓ)} {l : Label n}
    {α : Color} {b : EdgeClass ℓ} {inv : Bool} {e : Fin (regSize n ℓ (some b))}
    (hq : queryOf x = some (l, α)) (he : edgeQ D l α = some ⟨some b, inv, e⟩) :
    EdgeAbsentQ (x, op_eraseView D b inv e) := by
  refine ⟨l, α, hq, b, inv, e, ?_, ?_⟩
  · rw [op_edgeQ_congr (op_eraseView_none D b inv e)]
    exact he
  · simp only [op_regView_eraseView, lookup_erase, ↓reduceIte]

/-- The record count after updating one register. -/
private theorem op_totalSize_update (D : DbReg (regSize n ℓ)) (j : Reg ℓ)
    (X : Database (regSize n ℓ j)) :
    totalSize (Function.update D j X) + (D j).size = totalSize D + X.size := by
  unfold totalSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _
    (Finset.mem_univ j), Function.update_self]
  have h : ∑ i ∈ Finset.univ.erase j, (Function.update D j X i).size =
      ∑ i ∈ Finset.univ.erase j, (D i).size :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h]
  ring

/-- Deleting a recorded queried edge removes one record. -/
private theorem op_totalSize_eraseView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e : Fin (regSize n ℓ (some b))) {f : Fin (regSize n ℓ (some b))}
    (hf : (regView D b inv).lookup e = some f) :
    totalSize (op_eraseView D b inv e) + 1 = totalSize D := by
  have h1 := op_totalSize_update D (some b)
    (if inv then ((D (some b)).inverse.erase e).inverse else (D (some b)).erase e)
  have h2 : (if inv then ((D (some b)).inverse.erase e).inverse else (D (some b)).erase e).size =
      ((regView D b inv).erase e).size := by
    cases inv <;> simp [regView]
  have h3 : ((regView D b inv).erase e).size + 1 = (D (some b)).size := by
    have hmem : e ∈ (regView D b inv).domain :=
      (Database.mem_domain _ _).mpr ⟨f, (Database.lookup_eq_some _ _ _).mp hf⟩
    rw [← op_size_regView D b inv, Database.size, Database.size, Database.erase_domain,
      Finset.card_erase_of_mem hmem]
    have := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  unfold op_eraseView
  omega

omit [Fintype W] in
/-- `J` maps into `H₁`: its matrix entries vanish outside `H₁`. -/
private theorem op_edgePresentQ_of_edgeJEntry_ne_zero {p q : QB n W × DbReg (regSize n ℓ)}
    (h : edgeJEntry q.1 q.2 p.1 p.2 ≠ 0) : EdgePresentQ q := by
  unfold edgeJEntry at h
  split at h
  · exact absurd rfl h
  · rename_i l α hq
    split at h
    · rename_i b inv e he
      split_ifs at h with hc
      · obtain ⟨h1, -, f, -, h2⟩ := hc
        have hq' : q = (p.1, setView p.2 b inv e f) := Prod.ext h1 h2
        rw [hq']
        exact op_edgePresentQ_setView hq he f
      · exact absurd rfl h
    · exact absurd rfl h

/-- `J v` is supported on `H₁`. -/
theorem supportedOn_edgePresentQ_edgeJ (v : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    SupportedOn (EdgePresentQ (n := n) (ℓ := ℓ) (W := W)) (edgeJ n ℓ W v) := by
  intro q hq
  change ∑ p : QB n W × DbReg (regSize n ℓ), edgeJEntry q.1 q.2 p.1 p.2 * v p = 0
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h : edgeJEntry q.1 q.2 p.1 p.2 = 0
  · rw [h, zero_mul]
  · exact absurd (op_edgePresentQ_of_edgeJEntry_ne_zero h) hq

end

/-! From worker OP. -/

section

variable {Y : Type*} [Fintype Y]

/-- A vector is the combination of the basis vectors. -/
private theorem op_eq_sum_single (z : EuclideanSpace ℂ Y) :
    z = ∑ p, z p • EuclideanSpace.single p (1 : ℂ) := by
  ext q
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [PiLp.single_apply]

omit [Fintype Y] in
/-- Two operators agreeing on the basis vectors of a set agree on vectors supported there. -/
private theorem op_apply_eq_of_single [Finite Y] (A B : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y)
    (P : Y → Prop) (h : ∀ p, P p → A (EuclideanSpace.single p 1) = B (EuclideanSpace.single p 1))
    {z : EuclideanSpace ℂ Y} (hz : SupportedOn P z) : A z = B z := by
  have := Fintype.ofFinite Y
  rw [op_eq_sum_single z, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul]
  by_cases hp : P p
  · rw [h p hp]
  · rw [hz p hp, zero_smul, zero_smul]

omit [Fintype Y] in
/-- Two operators agreeing on the basis vectors are equal. -/
private theorem op_ext_single [Finite Y] (A B : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y)
    (h : ∀ p, A (EuclideanSpace.single p 1) = B (EuclideanSpace.single p 1)) : A = B :=
  ContinuousLinearMap.ext fun _ =>
    op_apply_eq_of_single A B (fun _ => True) (fun p _ => h p) fun _ h => absurd trivial h

/-- The real diagonal operator `|p⟩ ↦ d(p) |p⟩`. -/
private def op_diag (d : Y → ℝ) : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun y => (d y : ℂ) * ψ y
      map_add' := fun ψ φ => by
        ext y
        simp [mul_add]
      map_smul' := fun c ψ => by
        ext y
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

private theorem op_diag_apply (d : Y → ℝ) (ψ : EuclideanSpace ℂ Y) (y : Y) :
    op_diag d ψ y = (d y : ℂ) * ψ y := rfl

private theorem op_diag_single (d : Y → ℝ) (p : Y) :
    op_diag d (EuclideanSpace.single p 1) = (d p : ℂ) • EuclideanSpace.single p 1 := by
  ext q
  rw [op_diag_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hq : q = p
  · subst hq; simp
  · simp [hq]

private theorem op_diag_diag (d d' : Y → ℝ) (ψ : EuclideanSpace ℂ Y) :
    op_diag d (op_diag d' ψ) = op_diag (fun y => d y * d' y) ψ := by
  ext y
  simp only [op_diag_apply, Complex.ofReal_mul]
  ring

private theorem op_diag_one (ψ : EuclideanSpace ℂ Y) : op_diag (fun _ => 1) ψ = ψ := by
  ext y
  simp [op_diag_apply]

private theorem op_isPositive_diag (d : Y → ℝ) (hd : ∀ y, 0 ≤ d y) : (op_diag d).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · change ⟪op_diag d x, y⟫_ℂ = ⟪x, op_diag d y⟫_ℂ
    simp only [PiLp.inner_apply, op_diag_apply, RCLike.inner_apply, map_mul,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, PiLp.inner_apply, map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [op_diag_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonneg (hd i) (mul_self_nonneg (x i).re),
      mul_nonneg (hd i) (mul_self_nonneg (x i).im)]

private theorem op_norm_diag_le (d : Y → ℝ) {c : ℝ} (hc : 0 ≤ c) (hd : ∀ y, |d y| ≤ c)
    (ψ : EuclideanSpace ℂ Y) : ‖op_diag d ψ‖ ≤ c * ‖ψ‖ := by
  have hsq : ‖op_diag d ψ‖ ^ 2 ≤ (c * ‖ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [op_diag_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd y) 2) (by positivity)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

end

/-! From worker OP. -/

section

variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- **`pC_edge` on a basis state of `H₀` is a multiple of `J`**:
`pC_edge |x, D⟩ = (s/(s − |C_b|))^{1/2} J |x, D⟩`. -/
private theorem op_edgeComp_single_eq_smul_edgeJ {p : QB n W × DbReg (regSize n ℓ)} {l : Label n}
    {α : Color} {b : EdgeClass ℓ} {inv : Bool} {e : Fin (regSize n ℓ (some b))}
    (hq : queryOf p.1 = some (l, α)) (he : edgeQ p.2 l α = some ⟨some b, inv, e⟩)
    (hl : (regView p.2 b inv).lookup e = none) :
    edgeComp n ℓ W (EuclideanSpace.single p 1) =
      ((Real.sqrt ((edgeSet n ℓ b).card : ℝ) *
          (Real.sqrt (((edgeSet n ℓ b).card - (regView p.2 b inv).size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        edgeJ n ℓ W (EuclideanSpace.single p 1) := by
  obtain ⟨x, D⟩ := p
  rw [edgeComp_single_eq_compressReg_of_edgeQ hq he, op_compressReg_single_none x D b inv e hl,
    op_edgeJ_single hq he hl, smul_smul, ← Complex.ofReal_mul]
  congr 2
  have hs : 0 < Real.sqrt ((edgeSet n ℓ b).card : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fin.pos e))
  field_simp

/-- `pC_edge` maps a basis state of `H₀` into `H₁`. -/
private theorem op_supportedOn_edgeComp_single_absent {p : QB n W × DbReg (regSize n ℓ)}
    (hp : EdgeAbsentQ p) :
    SupportedOn (EdgePresentQ (n := n) (ℓ := ℓ) (W := W))
      (edgeComp n ℓ W (EuclideanSpace.single p 1)) := by
  obtain ⟨l, α, hq, b, inv, e, he, hl⟩ := hp
  intro q hq'
  rw [op_edgeComp_single_eq_smul_edgeJ hq he hl, PiLp.smul_apply,
    supportedOn_edgePresentQ_edgeJ _ q hq', smul_zero]

/-- **The block structure on `H₀`** [WT26, proof of Lemma 4.6]: on a basis state of `H₀` with few
records, `pC_edge = c J` with `1 ≤ c ≤ √2` (`J†J = |A(I)|/s ∈ [1/2, 1]`). -/
private theorem op_exists_edgeComp_single_absent {p : QB n W × DbReg (regSize n ℓ)}
    (hp : EdgeAbsentQ p) (hs : ∀ b : EdgeClass ℓ, 2 * totalSize p.2 ≤ (edgeSet n ℓ b).card) :
    ∃ c : ℝ, 1 ≤ c ∧ c ≤ Real.sqrt 2 ∧
      edgeComp n ℓ W (EuclideanSpace.single p 1) =
        (c : ℂ) • edgeJ n ℓ W (EuclideanSpace.single p 1) := by
  obtain ⟨l, α, hq, b, inv, e, he, hl⟩ := hp
  have hv : (regView p.2 b inv).size ≤ totalSize p.2 := by
    rw [op_size_regView, totalSize]
    exact Finset.single_le_sum (f := fun j => (p.2 j).size) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ (some b))
  refine ⟨_, ?_, ?_, op_edgeComp_single_eq_smul_edgeJ hq he hl⟩
  all_goals
    set s := (edgeSet n ℓ b).card
    set v := (regView p.2 b inv).size
    have hs0 : 0 < s := Fin.pos e
    have h2v : 2 * v ≤ s := (Nat.mul_le_mul_left 2 hv).trans (hs b)
    have hvs : v ≤ s := by omega
    have ha : ((s - v : ℕ) : ℝ) = (s : ℝ) - v := Nat.cast_sub hvs
    have ha0 : 0 < Real.sqrt ((s - v : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have h2v' : (2 * v : ℝ) ≤ s := by exact_mod_cast h2v
    rw [← div_eq_mul_inv]
  · rw [one_le_div ha0]
    exact Real.sqrt_le_sqrt (by rw [ha]; linarith)
  · rw [div_le_iff₀ ha0, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by rw [ha]; linarith)

/-- **The block structure on `H₁`** [WT26, (4) and Observation 2.5]: on a basis state of `H₁`,
`pC_edge |I'⟩ = |I'⟩ + c (|I⟩ − pC_edge |I⟩)` with `I ∈ H₀` the database with the queried record
deleted. -/
private theorem op_edgeComp_single_present {p : QB n W × DbReg (regSize n ℓ)}
    (hp : EdgePresentQ p) :
    ∃ (p' : QB n W × DbReg (regSize n ℓ)) (c : ℂ), EdgeAbsentQ p' ∧
      totalSize p'.2 + 1 = totalSize p.2 ∧
      edgeComp n ℓ W (EuclideanSpace.single p 1) = EuclideanSpace.single p 1 +
        c • (EuclideanSpace.single p' 1 - edgeComp n ℓ W (EuclideanSpace.single p' 1)) := by
  obtain ⟨x, D⟩ := p
  obtain ⟨l, α, hq, b, inv, e, f, he, hf⟩ := hp
  have he' : edgeQ (op_eraseView D b inv e) l α = some ⟨some b, inv, e⟩ := by
    rw [op_edgeQ_congr (op_eraseView_none D b inv e)]
    exact he
  refine ⟨(x, op_eraseView D b inv e),
    (((Real.sqrt ((regSize n ℓ (some b) - ((regView D b inv).erase e).size : ℕ) : ℝ))⁻¹ :
      ℝ) : ℂ), op_edgeAbsentQ_eraseView hq he,
    op_totalSize_eraseView D b inv e hf, ?_⟩
  rw [edgeComp_single_eq_compressReg_of_edgeQ hq he,
    edgeComp_single_eq_compressReg_of_edgeQ (p := (x, op_eraseView D b inv e)) hq he']
  exact op_compressReg_single_some x D b inv e hf

/-- `pC_edge` is the identity on basis states outside `H₀ ∪ H₁`. -/
private theorem op_edgeComp_single_other {p : QB n W × DbReg (regSize n ℓ)}
    (h0 : ¬ EdgeAbsentQ p) (h1 : ¬ EdgePresentQ p) :
    edgeComp n ℓ W (EuclideanSpace.single p 1) = EuclideanSpace.single p 1 := by
  refine edgeComp_single_eq_self_of_edgeQ fun l α hq => ?_
  by_contra hne
  obtain ⟨⟨j, inv, x⟩, hj⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨b, rfl⟩ := op_edgeQ_eq_some hj
  rcases hl : (regView p.2 b inv).lookup x with _ | f
  · exact h0 ⟨l, α, hq, b, inv, x, hj, hl⟩
  · exact h1 ⟨l, α, hq, b, inv, x, f, hj, hl⟩

/-- **The polar decomposition of `pC_edge` on `H₀`** [WT26, proof of Lemma 4.6]: with `Q₀` the
projector onto `H₀` with at most `t` records and `J₀ = J Q₀`, there is a positive `S` (`S = 1`
off `H₀`, `‖S‖ ≤ √2`; it is `(J₀†J₀)^{-1/2}` on `H₀`) with `pC_edge Q₀ = J₀ S`; and `‖J₀‖ ≤ 1`. -/
private theorem op_exists_polar {t : ℕ} (hs : ∀ b : EdgeClass ℓ, 2 * t ≤ (edgeSet n ℓ b).card) :
    ∃ S : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
        EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)),
      S.IsPositive ∧
      S ∘L (1 - diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
          EdgeAbsentQ p ∧ totalSize p.2 ≤ t)) =
        1 - diagProj (fun p : QB n W × DbReg (regSize n ℓ) => EdgeAbsentQ p ∧ totalSize p.2 ≤ t) ∧
      (∀ v, ‖S v‖ ≤ Real.sqrt 2 * ‖v‖) ∧
      edgeComp n ℓ W ∘L diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
          EdgeAbsentQ p ∧ totalSize p.2 ≤ t) =
        (edgeJ n ℓ W ∘L diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
          EdgeAbsentQ p ∧ totalSize p.2 ≤ t)) ∘L S ∧
      ∀ v, ‖(edgeJ n ℓ W ∘L diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
          EdgeAbsentQ p ∧ totalSize p.2 ≤ t)) v‖ ≤ ‖v‖ := by
  set P : QB n W × DbReg (regSize n ℓ) → Prop := fun p => EdgeAbsentQ p ∧ totalSize p.2 ≤ t
    with hP
  have hc : ∀ p, ∃ c : ℝ, P p → 1 ≤ c ∧ c ≤ Real.sqrt 2 ∧
      edgeComp n ℓ W (EuclideanSpace.single p 1) =
        (c : ℂ) • edgeJ n ℓ W (EuclideanSpace.single p 1) := by
    intro p
    by_cases hp : P p
    · obtain ⟨c, hc⟩ := op_exists_edgeComp_single_absent hp.1
        fun b => (Nat.mul_le_mul_left 2 hp.2).trans (hs b)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose σ hσ using hc
  set d : QB n W × DbReg (regSize n ℓ) → ℝ := fun p => if P p then σ p else 1 with hd
  have h12 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hd1 : ∀ p, 1 ≤ d p := fun p => by
    simp only [hd]
    split_ifs with hp
    · exact (hσ p hp).1
    · exact le_rfl
  have hd2 : ∀ p, d p ≤ Real.sqrt 2 := fun p => by
    simp only [hd]
    split_ifs with hp
    · exact (hσ p hp).2.1
    · exact h12
  have hST : ∀ v, op_diag d (op_diag (fun p => (d p)⁻¹) v) = v := by
    intro v
    rw [op_diag_diag]
    have h : (fun p => d p * (d p)⁻¹) = fun _ => (1 : ℝ) :=
      funext fun p => mul_inv_cancel₀ (zero_lt_one.trans_le (hd1 p)).ne'
    rw [h, op_diag_one]
  have hUQ : edgeComp n ℓ W ∘L diagProj P = (edgeJ n ℓ W ∘L diagProj P) ∘L op_diag d := by
    refine op_ext_single _ _ fun p => ?_
    simp only [ContinuousLinearMap.comp_apply, op_diag_single, map_smul, op_diagProj_single]
    by_cases hp : P p
    · simp only [hp, ↓reduceIte, hd]
      exact (hσ p hp).2.2
    · simp only [hp, ↓reduceIte, map_zero, smul_zero]
  refine ⟨op_diag d, op_isPositive_diag d fun p => zero_le_one.trans (hd1 p), ?_,
    op_norm_diag_le d (Real.sqrt_nonneg 2) fun p => by
      rw [abs_of_nonneg (zero_le_one.trans (hd1 p))]; exact hd2 p, hUQ, fun v => ?_⟩
  · refine op_ext_single _ _ fun p => ?_
    simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
      op_diagProj_single]
    by_cases hp : P p
    · simp only [hp, ↓reduceIte, sub_self, map_zero]
    · simp only [hp, ↓reduceIte, sub_zero, op_diag_single, hd, Complex.ofReal_one, one_smul]
  · have h1 : (edgeJ n ℓ W ∘L diagProj P) v =
        edgeComp n ℓ W (diagProj P (op_diag (fun p => (d p)⁻¹) v)) := by
      conv_lhs => rw [← hST v]
      rw [← ContinuousLinearMap.comp_apply _ (op_diag d), ← hUQ,
        ContinuousLinearMap.comp_apply]
    have hT : ‖op_diag (fun p => (d p)⁻¹) v‖ ≤ 1 * ‖v‖ :=
      op_norm_diag_le _ zero_le_one (fun p => by
        rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (hd1 p)))]
        exact inv_le_one_of_one_le₀ (hd1 p)) v
    rw [h1, norm_edgeComp]
    exact (norm_diagProj_le _ _).trans (hT.trans (one_mul _).le)

/-- **`pC_edge` on `H₁`** acts as `[V, 1 − V V†]` with `V = pC_edge Q₀`: for `z` supported on `H₁`
with at most `t + 1` records, `pC_edge z = z + Q₀ pC_edge z − pC_edge Q₀ pC_edge z`. -/
private theorem op_edgeComp_present {t : ℕ}
    {z : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hz : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      EdgePresentQ p ∧ totalSize p.2 ≤ t + 1) z) :
    edgeComp n ℓ W z = z + diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
        EdgeAbsentQ p ∧ totalSize p.2 ≤ t) (edgeComp n ℓ W z) -
      edgeComp n ℓ W (diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
        EdgeAbsentQ p ∧ totalSize p.2 ≤ t) (edgeComp n ℓ W z)) := by
  set Q := diagProj (fun p : QB n W × DbReg (regSize n ℓ) => EdgeAbsentQ p ∧ totalSize p.2 ≤ t)
    with hQ
  have h := op_apply_eq_of_single (edgeComp n ℓ W)
    (ContinuousLinearMap.id ℂ _ + Q ∘L edgeComp n ℓ W - edgeComp n ℓ W ∘L Q ∘L edgeComp n ℓ W)
    _ (fun p hp => ?_) hz
  · simpa only [add_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
  obtain ⟨p', c, hA, hsz, hU⟩ := op_edgeComp_single_present hp.1
  have hQp : Q (EuclideanSpace.single p 1) = 0 := by
    rw [hQ, op_diagProj_single]
    simp only [op_not_edgeAbsentQ_of_edgePresentQ hp.1, false_and, ↓reduceIte]
  have hQp' : Q (EuclideanSpace.single p' 1) = EuclideanSpace.single p' 1 := by
    have h' : totalSize p'.2 ≤ t := by have := hp.2; omega
    rw [hQ, op_diagProj_single]
    simp only [hA, h', and_self, ↓reduceIte]
  have hQU : Q (edgeComp n ℓ W (EuclideanSpace.single p' 1)) = 0 :=
    diagProj_eq_zero_of_supportedOn (op_supportedOn_edgeComp_single_absent hA)
      fun q hq h' => op_not_edgeAbsentQ_of_edgePresentQ hq h'.1
  have hQ' : Q (EuclideanSpace.single p 1 +
      c • (EuclideanSpace.single p' 1 - edgeComp n ℓ W (EuclideanSpace.single p' 1))) =
      c • EuclideanSpace.single p' 1 := by
    rw [map_add, map_smul, map_sub, hQp, hQp', hQU, zero_add, sub_zero]
  simp only [add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [hU, hQ', map_smul, smul_sub]
  abel

/-- `pC_edge` is the identity on vectors supported outside `H₀ ∪ H₁`. -/
private theorem op_edgeComp_other {z : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hz : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      ¬ EdgeAbsentQ p ∧ ¬ EdgePresentQ p) z) : edgeComp n ℓ W z = z :=
  op_apply_eq_of_single (edgeComp n ℓ W) (ContinuousLinearMap.id ℂ _) _
    (fun _ hp => op_edgeComp_single_other hp.1 hp.2) hz

/-- The vectors supported on a set of basis states. -/
private def op_suppSub {Y : Type*} [Fintype Y] (P : Y → Prop) :
    Submodule ℂ (EuclideanSpace ℂ Y) where
  carrier := {v | SupportedOn P v}
  add_mem' := fun {a b} ha hb q hq => by
    have ha' : SupportedOn P a := ha
    have hb' : SupportedOn P b := hb
    simp [ha' q hq, hb' q hq]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c v hv q hq => by
    have hv' : SupportedOn P v := hv
    simp [hv' q hq]

/-- A diagonal projector is a star projection. -/
private theorem op_isStarProjection_diagProj {Y : Type*} [Fintype Y] (P : Y → Prop) :
    IsStarProjection (diagProj P) :=
  ⟨ContinuousLinearMap.ext fun ψ => diagProj_diagProj_self P ψ, isSelfAdjoint_diagProj P⟩

omit [DecidableEq W] in
/-- A good vector with at most `t` records is supported on the databases with at most `t`
records. -/
private theorem op_supportedOn_size {B : Finset (Pt n)} {t : ℕ}
    {z : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hz : z ∈ goodSpaceW (QB n W) ℓ B t) :
    SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => totalSize p.2 ≤ t) z := by
  have h := congrArg (fun T => T z) (diagProj_size_comp_goodProjW (X := QB n W) (ℓ := ℓ) B t)
  simp only [ContinuousLinearMap.comp_apply, goodProjW,
    Submodule.starProjection_eq_self_iff.mpr hz] at h
  intro q hq
  rw [← h, diagProj_apply]
  simp only [hq, ↓reduceIte]

omit [DecidableEq W] in
private theorem op_goodSpaceW_mono {B : Finset (Pt n)} {t t' : ℕ} (htt : t ≤ t')
    {z : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hz : z ∈ goodSpaceW (QB n W) ℓ B t) : z ∈ goodSpaceW (QB n W) ℓ B t' :=
  mem_goodSpaceW_iff.mpr fun x => goodSpace_mono B htt (mem_goodSpaceW_iff.mp hz x)

omit [DecidableEq W] in
/-- A projection by a query-dependent database predicate that is constant on the support of every
canonical good vector keeps the good space. -/
private theorem op_diagProj_query_mem_goodSpaceW {t : ℕ}
    (R : Label n → Color → DbReg (regSize n ℓ) → Prop)
    (hR : ∀ l α (D : Desc n) (ϕ ψ : Fin D.m → Pt n) (I J : DbReg (regSize n ℓ)),
      GoodAsg ℓ (bdPts n ℓ) D ϕ → GoodAsg ℓ (bdPts n ℓ) D ψ → IsDbOf D.H ϕ I →
        IsDbOf D.H ψ J → (R l α I ↔ R l α J))
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t) :
    diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
      ∃ l α, queryOf p.1 = some (l, α) ∧ R l α p.2) ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t := by
  have hsum : diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
      ∃ l α, queryOf p.1 = some (l, α) ∧ R l α p.2) ψ =
      ∑ lα : Label n × Color, diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
        queryOf p.1 = some lα) (diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
          R lα.1 lα.2 p.2) ψ) := by
    ext q
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [diagProj_apply]
    rcases hq : queryOf q.1 with _ | ⟨l₀, α₀⟩
    · simp
    · rw [Finset.sum_eq_single (l₀, α₀)]
      · simp
      · intro lα _ hne
        have h' : ¬ (some (l₀, α₀) = some lα) := fun h => hne (Option.some.inj h).symm
        simp only [h', ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  exact Submodule.sum_mem _ fun lα _ =>
    diagProj_fst_mem_goodSpaceW (bdPts n ℓ) t (fun x => queryOf x = some lα)
      (diagProj_mem_goodSpaceW_of_const (hR lα.1 lα.2) hψ)

omit [DecidableEq W] in
/-- The projection onto `H₀` keeps the good space. -/
private theorem op_diagProj_absent_mem (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t) :
    diagProj (EdgeAbsentQ (n := n) (ℓ := ℓ) (W := W)) ψ ∈
      goodSpaceW (QB n W) ℓ (bdPts n ℓ) t :=
  op_diagProj_query_mem_goodSpaceW (fun l α D => EdgeAbsent l α D)
    (fun l α _ _ _ _ _ hϕ hψ hI hJ => edgeAbsent_const hn hℓ2 hℓn hϕ hψ hI hJ l α) hψ

omit [DecidableEq W] in
/-- The projection onto `H₁` keeps the good space. -/
private theorem op_diagProj_present_mem (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t) :
    diagProj (EdgePresentQ (n := n) (ℓ := ℓ) (W := W)) ψ ∈
      goodSpaceW (QB n W) ℓ (bdPts n ℓ) t :=
  op_diagProj_query_mem_goodSpaceW (fun l α D => EdgePresent l α D)
    (fun l α _ _ _ _ _ hϕ hψ hI hJ => edgePresent_const hn hℓ2 hℓn hϕ hψ hI hJ l α) hψ

end

/-! From worker OP. -/

section

variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- **[WT26, Lemma 4.6] from the two estimates (63)**: if `J` maps `G(t) ∩ H₀` into `G(t + 1)` and
`J†` maps `G(t + 1) ∩ H₁` into `G(t)`, both up to `ε`, then
`‖(1 − Π^{good}_{t+1}) pC_edge Π^{good}_t‖ ≤ 12 √2 ε`. The proof is the block computation of
[WT26, proof of Lemma 4.6]: `pC_edge` is the identity outside `H₀ ∪ H₁` and the block operator
`[[0, V†], [V, 1 − V V†]]` on `H₀ ⊕ H₁` with `V = J (J†J)^{-1/2}`, and Lemma 2.4 compares `V` with
`J`. -/
theorem norm_edgeComp_goodProjW_le_of_estimates (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {t : ℕ} (h8 : 8 * t ≤ 2 ^ (n - ℓ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hins : ∀ ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t,
      SupportedOn (EdgeAbsentQ (n := n) (ℓ := ℓ) (W := W)) ψ →
      ∃ φ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1), ‖edgeJ n ℓ W ψ - φ‖ ≤ ε * ‖ψ‖)
    (hdel : ∀ ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1),
      SupportedOn (EdgePresentQ (n := n) (ℓ := ℓ) (W := W)) ψ →
      ∃ φ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t,
        ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψ - φ‖ ≤ ε * ‖ψ‖) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 1)) ∘L edgeComp n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ 12 * Real.sqrt 2 * ε := by
  have hs : ∀ b : EdgeClass ℓ, 2 * t ≤ (edgeSet n ℓ b).card := fun b => by
    have := card_edgeSet_ge hn hℓ2 hℓn b
    omega
  set Q₀ := diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
    EdgeAbsentQ p ∧ totalSize p.2 ≤ t) with hQ₀
  obtain ⟨S, hS, hS1, hSb, hUQ, hJ⟩ := op_exists_polar (n := n) (ℓ := ℓ) (W := W) hs
  set K₀ := goodSpaceW (QB n W) ℓ (bdPts n ℓ) t ⊓
    op_suppSub (EdgeAbsentQ (n := n) (ℓ := ℓ) (W := W)) with hK₀def
  set K₁ := goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) ⊓
    op_suppSub (EdgePresentQ (n := n) (ℓ := ℓ) (W := W)) with hK₁def
  have hK₀ : ∀ v ∈ K₀, Q₀ v = v := by
    intro v hv
    refine diagProj_eq_self_of_supportedOn (Q := fun p : QB n W × DbReg (regSize n ℓ) =>
      EdgeAbsentQ p ∧ totalSize p.2 ≤ t) (fun q hq => ?_) fun _ h => h
    by_cases hA : EdgeAbsentQ q
    · exact op_supportedOn_size hv.1 q fun h => hq ⟨hA, h⟩
    · exact hv.2 q hA
  have hU₁ : ∀ z ∈ K₁, edgeComp n ℓ W z =
      z + Q₀ (edgeComp n ℓ W z) - edgeComp n ℓ W (Q₀ (edgeComp n ℓ W z)) := by
    intro z hz
    refine op_edgeComp_present fun q hq => ?_
    by_cases hP : EdgePresentQ q
    · exact op_supportedOn_size hz.1 q fun h => hq ⟨hP, h⟩
    · exact hz.2 q hP
  have hins' : ‖(1 - K₁.starProjection) ∘L (edgeJ n ℓ W ∘L Q₀) ∘L K₀.starProjection‖ ≤ ε := by
    refine norm_sub_comp_starProjection_le K₀ K₁ _ hε fun z hz => ?_
    obtain ⟨φ, hφ, hb⟩ := hins z hz.1 hz.2
    refine ⟨diagProj (EdgePresentQ (n := n) (ℓ := ℓ) (W := W)) φ,
      ⟨op_diagProj_present_mem hn hℓ2 hℓn hφ, fun q hq => ?_⟩, ?_⟩
    · rw [diagProj_apply]
      simp only [hq, ↓reduceIte]
    · have h1 : (edgeJ n ℓ W ∘L Q₀) z =
          diagProj (EdgePresentQ (n := n) (ℓ := ℓ) (W := W)) (edgeJ n ℓ W z) := by
        rw [ContinuousLinearMap.comp_apply, hK₀ z hz,
          diagProj_eq_self_of_supportedOn (supportedOn_edgePresentQ_edgeJ z) fun _ h => h]
      rw [h1, ← map_sub]
      exact (norm_diagProj_le _ _).trans hb
  have hdel' : ‖(1 - K₀.starProjection) ∘L ContinuousLinearMap.adjoint (edgeJ n ℓ W ∘L Q₀) ∘L
      K₁.starProjection‖ ≤ ε := by
    refine norm_sub_comp_starProjection_le K₁ K₀ _ hε fun z hz => ?_
    obtain ⟨φ, hφ, hb⟩ := hdel z hz.1 hz.2
    have hQφ : Q₀ φ = diagProj (EdgeAbsentQ (n := n) (ℓ := ℓ) (W := W)) φ := by
      ext q
      simp only [hQ₀, diagProj_apply]
      by_cases hA : EdgeAbsentQ q
      · by_cases hsz : totalSize q.2 ≤ t
        · simp only [hA, hsz, and_self, ↓reduceIte]
        · simp only [hA, hsz, and_false, ↓reduceIte, op_supportedOn_size hφ q hsz]
      · simp only [hA, false_and, ↓reduceIte]
    refine ⟨Q₀ φ, ⟨by rw [hQφ]; exact op_diagProj_absent_mem hn hℓ2 hℓn hφ, fun q hq => ?_⟩, ?_⟩
    · rw [hQ₀, diagProj_apply]
      simp only [hq, false_and, ↓reduceIte]
    · rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_diagProj _).adjoint_eq,
        ContinuousLinearMap.comp_apply, ← map_sub]
      exact (norm_diagProj_le _ _).trans hb
  refine norm_sub_comp_starProjection_le _ _ _ (by positivity) fun z hz => ?_
  set z₀ := diagProj (EdgeAbsentQ (n := n) (ℓ := ℓ) (W := W)) z with hz₀def
  set z₁ := diagProj (EdgePresentQ (n := n) (ℓ := ℓ) (W := W)) z with hz₁def
  have hz₁G : z₁ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t := op_diagProj_present_mem hn hℓ2 hℓn hz
  have hz₀ : z₀ ∈ K₀ := ⟨op_diagProj_absent_mem hn hℓ2 hℓn hz, fun q hq => by
    rw [hz₀def, diagProj_apply]
    simp only [hq, ↓reduceIte]⟩
  have hz₁ : z₁ ∈ K₁ := ⟨op_goodSpaceW_mono (Nat.le_succ t) hz₁G, fun q hq => by
    rw [hz₁def, diagProj_apply]
    simp only [hq, ↓reduceIte]⟩
  set r := z - z₀ - z₁ with hrdef
  have hr : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      ¬ EdgeAbsentQ p ∧ ¬ EdgePresentQ p) r := by
    intro q hq
    simp only [hrdef, hz₀def, hz₁def, PiLp.sub_apply, diagProj_apply]
    by_cases hA : EdgeAbsentQ q
    · have hP : ¬ EdgePresentQ q := fun h => op_not_edgeAbsentQ_of_edgePresentQ h hA
      simp only [hA, hP, ↓reduceIte, sub_self]
    · have hP : EdgePresentQ q := by
        by_contra hP
        exact hq ⟨hA, hP⟩
      simp only [hA, hP, ↓reduceIte, sub_zero, sub_self]
  have hrG : r ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) :=
    op_goodSpaceW_mono (Nat.le_succ t) (sub_mem (sub_mem hz hz₀.1) hz₁G)
  obtain ⟨w₀, hw₀, w₁, hw₁, hb⟩ := exists_edgeBlock_approx (edgeComp n ℓ W) (edgeJ n ℓ W ∘L Q₀) S
    Q₀ K₀ K₁ hε isSelfAdjoint_edgeComp (fun v => edgeComp_edgeComp v)
    (op_isStarProjection_diagProj _) hK₀ hS hS1 hSb hUQ hJ hU₁ hins' hdel' hz₀ hz₁
  refine ⟨w₀ + w₁ + r, add_mem (add_mem (op_goodSpaceW_mono (Nat.le_succ t) hw₀.1) hw₁.1) hrG,
    ?_⟩
  have hz_eq : z = z₀ + z₁ + r := by
    rw [hrdef]
    abel
  have hUr : edgeComp n ℓ W r = r := op_edgeComp_other hr
  have h0 : ‖z₀‖ ≤ ‖z‖ := norm_diagProj_le _ _
  have h1 : ‖z₁‖ ≤ ‖z‖ := norm_diagProj_le _ _
  calc ‖edgeComp n ℓ W z - (w₀ + w₁ + r)‖ = ‖edgeComp n ℓ W (z₀ + z₁) - (w₀ + w₁)‖ := by
        conv_lhs => rw [hz_eq]
        rw [map_add, hUr]
        congr 1
        abel
    _ ≤ 3 * Real.sqrt 2 * ε * (‖z₀‖ + 3 * ‖z₁‖) := hb
    _ ≤ 3 * Real.sqrt 2 * ε * (4 * ‖z‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 12 * Real.sqrt 2 * ε * ‖z‖ := by ring

end

end QuantumQueryProblems.WeldedTrees.Good
