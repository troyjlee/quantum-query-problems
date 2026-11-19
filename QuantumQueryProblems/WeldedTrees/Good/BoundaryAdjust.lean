import QuantumQueryProblems.WeldedTrees.Good.Preservation

/-!
# Boundary adjustment (WT6)

Proof-only tools for [WT26, Lemma 4.10]: the comparison of the good projectors for an admissible
boundary set `B` and its enlargement `B ∪ R`.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! From worker L410. -/

section
variable {n ℓ : ℕ}

/-! ### Operator tools -/

/-- The orthogonal projection onto `K` is at least as close to `z` as any point of `K`. -/
private theorem l410_norm_sub_starProjection_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : Submodule ℂ E) [K.HasOrthogonalProjection] (z w : E)
    (hw : w ∈ K) : ‖z - K.starProjection z‖ ≤ ‖z - w‖ := by
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨w, hw⟩ : K)

/-- **Two projectors from two directional distances**: if every vector of `K` is within `a ‖z‖`
of `K'` and conversely, then `‖Π_K − Π_{K'}‖ ≤ a`. -/
theorem norm_starProjection_sub_le_of_near {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (K K' : Submodule ℂ E) {a : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ z ∈ K, ∃ w ∈ K', ‖z - w‖ ≤ a * ‖z‖) (h2 : ∀ z ∈ K', ∃ w ∈ K, ‖z - w‖ ≤ a * ‖z‖) :
    ‖K.starProjection - K'.starProjection‖ ≤ a := by
  have h1' : ∀ z ∈ K, ‖z - K'.starProjection z‖ ≤ a * ‖z‖ := fun z hz => by
    obtain ⟨w, hw, h⟩ := h1 z hz
    exact (l410_norm_sub_starProjection_le K' z w hw).trans h
  have h2' : ∀ z ∈ K', ‖z - K.starProjection z‖ ≤ a * ‖z‖ := fun z hz => by
    obtain ⟨w, hw, h⟩ := h2 z hz
    exact (l410_norm_sub_starProjection_le K z w hw).trans h
  refine ContinuousLinearMap.opNorm_le_bound _ ha fun v => ?_
  have e1 : ‖K.starProjection (v - K'.starProjection v)‖ ≤ a * ‖v - K'.starProjection v‖ :=
    Operator.norm_starProjection_sub_starProjection_le ha h1' v
  have e2 : ‖K'.starProjection v - K.starProjection (K'.starProjection v)‖ ≤
      a * ‖K'.starProjection v‖ := h2' _ (K'.starProjection_apply_mem v)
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
  have hsq : ‖(K.starProjection - K'.starProjection) v‖ ^ 2 ≤ (a * ‖v‖) ^ 2 := by
    rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_neg,
      ← sq, ← sq, mul_pow, hpyth, mul_add, add_comm (_ * _ ^ 2)]
    exact add_le_add (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) e1 2)
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) e2 2)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- **Quadrature over commuting constraints** (the tensor step of [WT26, proof of Lemma 4.10]):
if the projections onto the subspaces `K i` preserve each other's ranges and `x` is within `d i`
of every `K i`, then some vector of all `K i` is within `(∑ d i²)^{1/2}` of `x` (the product of
the projections; `‖(1 − P₁ ⋯ P_k) x‖² ≤ ∑ ‖(1 − P_i) x‖²` for orthogonal projections). -/
theorem exists_forall_mem_near {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {ι : Type*} (s : Finset ι) (K : ι → Submodule ℂ E)
    (hK : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z ∈ K j, (K i).starProjection z ∈ K j)
    (x : E) (d : ι → ℝ) (hd : ∀ i ∈ s, ∃ y ∈ K i, ‖x - y‖ ≤ d i) :
    ∃ y, (∀ i ∈ s, y ∈ K i) ∧ ‖x - y‖ ^ 2 ≤ ∑ i ∈ s, d i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨y', hy', hle⟩ := ih
      (fun i hi j hj hij => hK i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi => hd i (Finset.mem_insert_of_mem hi))
    obtain ⟨ya, hya, hda⟩ := hd a (Finset.mem_insert_self a s)
    refine ⟨(K a).starProjection y', fun i hi => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (K i).starProjection_apply_mem y'
      · exact hK a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi)) y' (hy' i hi)
    · have hsplit : x - (K a).starProjection y' =
          (x - (K a).starProjection x) + (K a).starProjection (x - y') := by
        rw [map_sub]; abel
      have horth : ⟪x - (K a).starProjection x, (K a).starProjection (x - y')⟫_ℂ = 0 :=
        Submodule.inner_left_of_mem_orthogonal ((K a).starProjection_apply_mem _)
          ((K a).sub_starProjection_mem_orthogonal x)
      have h1 : ‖x - (K a).starProjection x‖ ≤ d a :=
        (l410_norm_sub_starProjection_le _ x ya hya).trans hda
      have h2 : ‖(K a).starProjection (x - y')‖ ≤ ‖x - y'‖ := (K a).norm_starProjection_apply_le _
      have h1' := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2' := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [Finset.sum_insert ha, hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
        horth, ← sq, ← sq]
      linarith

/-- Vectors with disjoint supports are orthogonal. -/
private theorem l410_inner_eq_zero_of_disjoint {Y : Type*} [Fintype Y] {u v : EuclideanSpace ℂ Y}
    (h : ∀ y, u y = 0 ∨ v y = 0) : ⟪u, v⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rcases h y with h | h <;> simp [h]

/-- Pythagoras for a family of vectors supported on the fibers of a key function. -/
theorem norm_sum_sq_of_supportedOn_fiber {Y K : Type*} [Fintype Y] [Fintype K] (κ : Y → K)
    (v : K → EuclideanSpace ℂ Y) (hv : ∀ k y, v k y ≠ 0 → κ y = k) :
    ‖∑ k, v k‖ ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
  refine Operator.norm_sum_sq_eq_sum_norm_sq_of_inner_eq_zero v fun i k hik =>
    l410_inner_eq_zero_of_disjoint fun y => ?_
  by_contra h
  rw [not_or] at h
  exact hik ((hv i y h.1).symm.trans (hv k y h.2))

end

/-! From worker L410. -/

section
variable {n ℓ m : ℕ}

/-! ### Coefficient spaces glued along the boundary patterns -/

/-- **Gluing along the boundary patterns of `B₀`** (proof-only): the functions that agree, on the
assignments with boundary pattern `A` for `B₀`, with an element of `S A`. -/
def bdGlue {X : Type} [Fintype X] (B₀ : Finset (Pt n))
    (S : Finset (Fin m) → Submodule ℂ ((Fin m → Pt n) → EuclideanSpace ℂ X)) :
    Submodule ℂ ((Fin m → Pt n) → EuclideanSpace ℂ X) where
  carrier := {g | ∃ h : Finset (Fin m) → (Fin m → Pt n) → EuclideanSpace ℂ X,
    (∀ A, h A ∈ S A) ∧ ∀ ϕ, g ϕ = h (bdSet B₀ ϕ) ϕ}
  add_mem' := by
    rintro g g' ⟨h, hh, hg⟩ ⟨h', hh', hg'⟩
    exact ⟨h + h', fun A => add_mem (hh A) (hh' A), fun ϕ => by simp [hg, hg']⟩
  zero_mem' := ⟨0, fun _ => zero_mem _, fun _ => rfl⟩
  smul_mem' := by
    rintro a g ⟨h, hh, hg⟩
    exact ⟨a • h, fun A => Submodule.smul_mem _ a (hh A), fun ϕ => by simp [hg]⟩

/-- **The constraint space of one component for the boundary `B₀`** (proof-only,
[WT26, proof of Lemma 4.10]): the weighted vectors `√(μ^{ref}) g` (unnormalized reference weight)
of the functions `g` that satisfy, on each boundary pattern `A` of `B₀`, the coefficient constraint
`compCoef H A c X` of the component of `c` (and nothing on the other components). -/
def bdCompSpace (ℓ : ℕ) (H : AbsForest n m) (B₀ : Finset (Pt n)) (c : Fin m) (X : Type)
    [Fintype X] : Submodule ℂ (EuclideanSpace ℂ ((Fin m → Pt n) × X)) :=
  (bdGlue B₀ fun A => compCoef H A c X).map (weightMap (refWeight ℓ H) X)

/-- The reference mass `Z_F = ∑_{ψ : F^{bd}(ψ) = F} μ^{ref}(ψ)` (unnormalized) of a boundary
pattern. -/
def bdMass (ℓ : ℕ) (H : AbsForest n m) (B₀ : Finset (Pt n)) (F : Finset (Fin m)) : ℝ :=
  ∑ ψ, if bdSet B₀ ψ = F then refWeight ℓ H ψ else 0

variable {X : Type} [Fintype X]

theorem condDist_eq_div_bdMass (H : AbsForest n m) (B₀ : Finset (Pt n)) (F : Finset (Fin m))
    (ϕ : Fin m → Pt n) : condDist ℓ H B₀ F ϕ =
      (if bdSet B₀ ϕ = F then refWeight ℓ H ϕ else 0) / bdMass ℓ H B₀ F := rfl

theorem bdMass_nonneg (H : AbsForest n m) (B₀ : Finset (Pt n)) (F : Finset (Fin m)) :
    0 ≤ bdMass ℓ H B₀ F :=
  Finset.sum_nonneg fun ψ _ => by split_ifs <;> simp [refWeight_nonneg]

theorem refWeight_le_bdMass (H : AbsForest n m) (B₀ : Finset (Pt n)) {ϕ : Fin m → Pt n} :
    refWeight ℓ H ϕ ≤ bdMass ℓ H B₀ (bdSet B₀ ϕ) := by
  have h := Finset.single_le_sum (f := fun ψ => if bdSet B₀ ψ = bdSet B₀ ϕ then
    refWeight ℓ H ψ else 0) (fun ψ _ => by split_ifs <;> simp [refWeight_nonneg])
    (Finset.mem_univ ϕ)
  unfold bdMass
  simpa only [ite_true] using h

/-- A diagonal projection in the assignment acts on the weighted vector through the function. -/
theorem diagProj_weightMap (P : (Fin m → Pt n) → Prop) (μ : (Fin m → Pt n) → ℝ)
    (g : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    diagProj (fun p : (Fin m → Pt n) × X => P p.1) (weightMap μ X g) =
      weightMap μ X (fun ϕ => if P ϕ then g ϕ else 0) := by
  ext ⟨ϕ, x⟩
  rw [diagProj_apply]
  change _ = ((Real.sqrt (μ ϕ) : ℝ) : ℂ) * (if P ϕ then g ϕ else 0) x
  by_cases h : P ϕ
  · simp only [h, ite_true]; rfl
  · simp [h]

/-- **The normalized weight as the reference weight**: `√(condDist) f = √(μ^{ref}) g` with
`g = 1[F^{bd} = F] Z_F^{-1/2} f`. -/
theorem weightMap_condDist_eq (H : AbsForest n m) (B₀ : Finset (Pt n)) (F : Finset (Fin m))
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    weightMap (condDist ℓ H B₀ F) X f = weightMap (refWeight ℓ H) X (fun ϕ =>
      if bdSet B₀ ϕ = F then (((Real.sqrt (bdMass ℓ H B₀ F))⁻¹ : ℝ) : ℂ) • f ϕ else 0) := by
  ext ⟨ϕ, x⟩
  change ((Real.sqrt (condDist ℓ H B₀ F ϕ) : ℝ) : ℂ) * f ϕ x =
    ((Real.sqrt (refWeight ℓ H ϕ) : ℝ) : ℂ) *
      (if bdSet B₀ ϕ = F then (((Real.sqrt (bdMass ℓ H B₀ F))⁻¹ : ℝ) : ℂ) • f ϕ else 0) x
  rw [condDist_eq_div_bdMass]
  by_cases h : bdSet B₀ ϕ = F
  · simp only [h, ite_true, PiLp.smul_apply, smul_eq_mul]
    rw [Real.sqrt_div (refWeight_nonneg H ϕ), div_eq_mul_inv]
    push_cast
    ring
  · simp [h]

/-- **The sector of a boundary pattern in the reference weight**: cutting `√(μ^{ref}) g` to the
pattern `F` of `B` gives `√(condDist) Z_F^{1/2} g`. -/
theorem diagProj_bdSet_weightMap (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (g : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    diagProj (fun p : (Fin m → Pt n) × X => bdSet B p.1 = F) (weightMap (refWeight ℓ H) X g) =
      weightMap (condDist ℓ H B F) X
        (fun ϕ => ((Real.sqrt (bdMass ℓ H B F) : ℝ) : ℂ) • g ϕ) := by
  ext ⟨ϕ, x⟩
  rw [diagProj_apply]
  change _ = ((Real.sqrt (condDist ℓ H B F ϕ) : ℝ) : ℂ) *
    (((Real.sqrt (bdMass ℓ H B F) : ℝ) : ℂ) • g ϕ) x
  rw [condDist_eq_div_bdMass]
  by_cases h : bdSet B ϕ = F
  · have hle := refWeight_le_bdMass (ℓ := ℓ) H B (ϕ := ϕ)
    rw [h] at hle
    simp only [h, ite_true, PiLp.smul_apply, smul_eq_mul]
    change ((Real.sqrt (refWeight ℓ H ϕ) : ℝ) : ℂ) * g ϕ x = _
    rcases (bdMass_nonneg (ℓ := ℓ) H B F).lt_or_eq with hZ | hZ
    · rw [Real.sqrt_div (refWeight_nonneg H ϕ)]
      have hs : ((Real.sqrt (bdMass ℓ H B F) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hZ).ne'
      push_cast
      rw [← mul_assoc, div_mul_cancel₀ _ hs]
    · have h0 : refWeight ℓ H ϕ = 0 := le_antisymm (hZ ▸ hle) (refWeight_nonneg H ϕ)
      rw [h0]
      simp
  · simp [h]

/-- Coefficient vectors satisfy the constraint of every component. -/
theorem coefSub_le_bdCompSpace (H : AbsForest n m) (B₀ : Finset (Pt n)) (F : Finset (Fin m))
    (c : Fin m) : coefSub ℓ H B₀ F X ≤ bdCompSpace ℓ H B₀ c X := by
  rintro _ ⟨f, hf, rfl⟩
  rw [weightMap_condDist_eq]
  refine Submodule.mem_map_of_mem ⟨fun A => if A = F then
    (((Real.sqrt (bdMass ℓ H B₀ F))⁻¹ : ℝ) : ℂ) • f else 0, fun A => ?_, fun ϕ => ?_⟩
  · dsimp only
    split_ifs with h
    · subst h
      exact Submodule.smul_mem _ _ (Submodule.mem_iInf _ |>.mp hf c)
    · exact zero_mem _
  · by_cases h : bdSet B₀ ϕ = F <;> simp [h]

/-- The constraint space depends only on the component. -/
theorem bdCompSpace_congr (H : AbsForest n m) (B₀ : Finset (Pt n)) {c d : Fin m}
    (h : H.comp c = H.comp d) : bdCompSpace ℓ H B₀ c X = bdCompSpace ℓ H B₀ d X := by
  simp only [bdCompSpace, compCoef_congr h]

end

/-! From worker L410. -/

section
variable {n ℓ m : ℕ} {X : Type} [Fintype X]

/-! ### Boundary patterns inside the constraint spaces -/

/-- **The old boundary hits are a function of the enlarged fixed data** (Codex, review of WT6):
multiplying an element of `compCoef H A c X` by the indicator that the `B`-hits inside `A` form
the set `F` keeps it in `compCoef H A c X` (inside the component the hits lie in the chosen tree
component, whose placement is fixed data; outside it the indicator is a function of the outside).
-/
theorem compCoef_ite_filter_mem (H : AbsForest n m) (A : Finset (Fin m)) (c : Fin m)
    (B : Finset (Pt n)) (F : Finset (Fin m)) {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ compCoef H A c X) :
    (fun ϕ => if A.filter (fun u => ϕ u ∈ B) = F then f ϕ else 0) ∈ compCoef H A c X := by
  -- the condition, split along the component
  have hsplit : ∀ ϕ : Fin m → Pt n, A.filter (fun u => ϕ u ∈ B) = F ↔
      (∀ u ∈ H.comp c, (u ∈ A ∧ ϕ u ∈ B ↔ u ∈ F)) ∧
        (∀ u ∉ H.comp c, (u ∈ A ∧ ϕ u ∈ B ↔ u ∈ F)) := by
    intro ϕ
    rw [Finset.ext_iff]
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨fun u _ => h u, fun u _ => h u⟩,
      fun h u => if hu : u ∈ H.comp c then h.1 u hu else h.2 u hu⟩
  -- the outside factor
  obtain ⟨θ, hθ⟩ := exists_fun_outside (H := H) (c := c)
    (fun ϕ => if ∀ u ∉ H.comp c, (u ∈ A ∧ ϕ u ∈ B ↔ u ∈ F) then (1 : ℂ) else 0) (by
      intro ϕ ψ h
      have : (∀ u ∉ H.comp c, (u ∈ A ∧ ϕ u ∈ B ↔ u ∈ F)) ↔
          (∀ u ∉ H.comp c, (u ∈ A ∧ ψ u ∈ B ↔ u ∈ F)) :=
        forall_congr' fun u => imp_congr_right fun hu => by rw [h u hu]
      simp only [this])
  -- the inside factor
  have hin : (fun ϕ => if ∀ u ∈ H.comp c, (u ∈ A ∧ ϕ u ∈ B ↔ u ∈ F) then f ϕ else 0) ∈
      compCoef H A c X := by
    by_cases hne : (A ∩ H.comp c).Nonempty
    · rw [mem_compCoef_of_nonempty hne] at hf ⊢
      obtain ⟨g, hg, hfg⟩ := hf
      set a₀ := (A ∩ H.comp c).min' hne
      let Θ : FixedData n m → Prop := fun d =>
        ∀ u ∈ H.comp c, ((u ∈ A ∧ ∃ y ∈ B, d.2 u = some y) ↔ u ∈ F)
      refine ⟨fun ϕ => (if Θ (fixedData H ϕ a₀) then (1 : ℂ) else 0) • g ϕ,
        FixedFun.smul_fixed hg (fun d _ => if Θ d then 1 else 0), fun ϕ => ?_⟩
      by_cases hsub : A ∩ H.comp c ⊆ treeComp H ϕ a₀
      · have hiff : (∀ u ∈ H.comp c, (u ∈ A ∧ ϕ u ∈ B ↔ u ∈ F)) ↔ Θ (fixedData H ϕ a₀) := by
          refine forall_congr' fun u => imp_congr_right fun hu => ?_
          by_cases huA : u ∈ A
          · have hfix : u ∈ fixSet H ϕ a₀ :=
              treeComp_subset_fixSet H ϕ a₀ (hsub (Finset.mem_inter.mpr ⟨huA, hu⟩))
            simp only [huA, true_and, fixedData, hfix, ite_true, Option.some.injEq,
              exists_eq_right']
          · simp only [huA, false_and]
        simp only [hfg ϕ, hiff]
        split_ifs <;> simp
      · simp only [hfg ϕ, hsub, ite_false, ite_self]
    · have hAU : ∀ u ∈ H.comp c, u ∉ A := fun u hu huA => hne ⟨u, Finset.mem_inter.mpr ⟨huA, hu⟩⟩
      have hconst : ∀ ϕ : Fin m → Pt n, (∀ u ∈ H.comp c, (u ∈ A ∧ ϕ u ∈ B ↔ u ∈ F)) ↔
          ∀ u ∈ H.comp c, u ∉ F := fun ϕ =>
        forall_congr' fun u => imp_congr_right fun hu => by simp [hAU u hu]
      have := Submodule.smul_mem _ (if ∀ u ∈ H.comp c, u ∉ F then (1 : ℂ) else 0) hf
      convert this using 1
      funext ϕ
      simp only [hconst, Pi.smul_apply]
      split_ifs <;> simp
  have := compCoef_smul_outside θ hin
  convert this using 1
  funext ϕ
  rw [← hθ ϕ]
  by_cases h1 : ∀ u ∈ H.comp c, (u ∈ A ∧ ϕ u ∈ B ↔ u ∈ F)
  · by_cases h2 : ∀ u ∉ H.comp c, (u ∈ A ∧ ϕ u ∈ B ↔ u ∈ F)
    · rw [ite_eq_left ((hsplit ϕ).2 ⟨h1, h2⟩), ite_eq_left h2, ite_eq_left h1, one_smul]
    · rw [ite_eq_right fun h => h2 ((hsplit ϕ).1 h).2, ite_eq_right h2, zero_smul]
  · rw [ite_eq_right fun h => h1 ((hsplit ϕ).1 h).1, ite_eq_right h1, smul_zero]

/-- **Cutting the glued space to an old boundary pattern**: for `B ⊆ B₀`, multiplying an element
of `bdGlue B₀ (compCoef · c)` by `1[F^{bd}_B = F]` keeps it there. -/
theorem ite_bdSet_mem_bdGlue (H : AbsForest n m) {B B₀ : Finset (Pt n)} (hBB : B ⊆ B₀)
    (c : Fin m) (F : Finset (Fin m)) {g : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hg : g ∈ bdGlue B₀ (fun A => compCoef H A c X)) :
    (fun ϕ => if bdSet B ϕ = F then g ϕ else 0) ∈ bdGlue B₀ (fun A => compCoef H A c X) := by
  obtain ⟨h, hh, hgh⟩ := hg
  refine ⟨fun A ϕ => if A.filter (fun u => ϕ u ∈ B) = F then h A ϕ else 0,
    fun A => compCoef_ite_filter_mem H A c B F (hh A), fun ϕ => ?_⟩
  have he : (bdSet B₀ ϕ).filter (fun u => ϕ u ∈ B) = bdSet B ϕ := by
    ext u
    simp only [bdSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hBB h, h⟩⟩
  simp only [he, hgh ϕ]

/-- **The constraint spaces are invariant under the patterns of a smaller boundary.** -/
theorem diagProj_bdSet_mem_bdCompSpace (H : AbsForest n m) {B B₀ : Finset (Pt n)}
    (hBB : B ⊆ B₀) (c : Fin m) (F : Finset (Fin m)) {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hξ : ξ ∈ bdCompSpace ℓ H B₀ c X) :
    diagProj (fun p : (Fin m → Pt n) × X => bdSet B p.1 = F) ξ ∈ bdCompSpace ℓ H B₀ c X := by
  obtain ⟨g, hg, rfl⟩ := hξ
  have h := ite_bdSet_mem_bdGlue H hBB c F hg
  rw [diagProj_weightMap (fun ϕ => bdSet B ϕ = F)]
  refine Submodule.mem_map_of_mem ?_
  convert h

theorem condDist_nonneg (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (ϕ : Fin m → Pt n) : 0 ≤ condDist ℓ H B F ϕ := by
  rw [condDist_eq_div_bdMass]
  exact div_nonneg (by split_ifs <;> simp [refWeight_nonneg]) (bdMass_nonneg H B F)

theorem bdSet_eq_of_condDist_pos {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {ϕ : Fin m → Pt n} (h : 0 < condDist ℓ H B F ϕ) : bdSet B ϕ = F := by
  by_contra hne
  rw [condDist_eq_div_bdMass] at h
  simp [hne] at h

/-- **A vector of a constraint space on one old pattern**, in the normalized weight of the pattern.
-/
theorem exists_eq_weightMap_condDist (H : AbsForest n m) (B B₀ : Finset (Pt n)) (c : Fin m)
    (F : Finset (Fin m)) {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hξ : ξ ∈ bdCompSpace ℓ H B₀ c X)
    (hs : SupportedOn (fun p : (Fin m → Pt n) × X => bdSet B p.1 = F) ξ) :
    ∃ g ∈ bdGlue B₀ (fun A => compCoef H A c X), ξ = weightMap (condDist ℓ H B F) X g := by
  obtain ⟨g, hg, rfl⟩ := hξ
  refine ⟨fun ϕ => ((Real.sqrt (bdMass ℓ H B F) : ℝ) : ℂ) • g ϕ,
    Submodule.smul_mem _ _ hg, ?_⟩
  rw [← diagProj_bdSet_weightMap]
  exact (diagProj_eq_self_of_supportedOn hs fun _ h => h).symm

/-- The same for the old boundary itself: the function is in `compCoef H F c X`. -/
theorem exists_eq_weightMap_condDist_compCoef (H : AbsForest n m) (B : Finset (Pt n)) (c : Fin m)
    (F : Finset (Fin m)) {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hξ : ξ ∈ bdCompSpace ℓ H B c X)
    (hs : SupportedOn (fun p : (Fin m → Pt n) × X => bdSet B p.1 = F) ξ) :
    ∃ f ∈ compCoef H F c X, ξ = weightMap (condDist ℓ H B F) X f := by
  obtain ⟨g, ⟨h, hh, hgh⟩, rfl⟩ := exists_eq_weightMap_condDist H B B c F hξ hs
  refine ⟨h F, hh F, weightMap_congr (condDist_nonneg H B F) fun ϕ hϕ => ?_⟩
  rw [hgh ϕ, bdSet_eq_of_condDist_pos hϕ]

/-- **Back to the constraint space**: a glued function weighted by the normalized weight of an old
pattern. -/
theorem weightMap_condDist_mem_bdCompSpace (H : AbsForest n m) {B B₀ : Finset (Pt n)}
    (hBB : B ⊆ B₀) (c : Fin m) (F : Finset (Fin m)) {g : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hg : g ∈ bdGlue B₀ (fun A => compCoef H A c X)) :
    weightMap (condDist ℓ H B F) X g ∈ bdCompSpace ℓ H B₀ c X := by
  rw [weightMap_condDist_eq]
  refine Submodule.mem_map_of_mem ?_
  have := Submodule.smul_mem _ (((Real.sqrt (bdMass ℓ H B F))⁻¹ : ℝ) : ℂ)
    (ite_bdSet_mem_bdGlue H hBB c F hg)
  convert this using 1
  funext ϕ
  simp only [Pi.smul_apply]
  split_ifs <;> simp

/-- The same for an element of `compCoef H F c X` and the old boundary. -/
theorem weightMap_condDist_mem_bdCompSpace_of_compCoef (H : AbsForest n m) (B : Finset (Pt n))
    (c : Fin m) (F : Finset (Fin m)) {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ compCoef H F c X) :
    weightMap (condDist ℓ H B F) X f ∈ bdCompSpace ℓ H B c X := by
  have hg : (fun ϕ => if bdSet B ϕ = F then f ϕ else 0) ∈ bdGlue B (fun A => compCoef H A c X) :=
    ⟨fun A => if A = F then f else 0, fun A => by
      dsimp only
      split_ifs with h
      · exact h ▸ hf
      · exact zero_mem _, fun ϕ => by by_cases h : bdSet B ϕ = F <;> simp [h]⟩
  have := weightMap_condDist_mem_bdCompSpace H (subset_refl B) c F hg (ℓ := ℓ)
  convert this using 1
  exact weightMap_congr (condDist_nonneg H B F) fun ϕ hϕ => by
    simp only [bdSet_eq_of_condDist_pos hϕ, ite_true]

end

/-! From worker L410. -/

section
variable {n ℓ m : ℕ} {X : Type} [Fintype X]

/-! ### The tensor structure of the constraint spaces -/

/-- The placement `b` on `U` and `ϕ` elsewhere. -/
private def l410Merge (U : Finset (Fin m)) (ϕ b : Fin m → Pt n) : Fin m → Pt n :=
  fun v => if v ∈ U then b v else ϕ v

/-- Coefficient spaces are stable under a linear map applied to the values. -/
theorem compCoef_map_values_mem {H : AbsForest n m} {F : Finset (Fin m)} {c : Fin m}
    (M : EuclideanSpace ℂ X →ₗ[ℂ] EuclideanSpace ℂ X) {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ compCoef H F c X) : (fun ϕ => M (f ϕ)) ∈ compCoef H F c X := by
  by_cases hc : (F ∩ H.comp c).Nonempty
  · obtain ⟨g, ⟨h, hh⟩, hfg⟩ := (mem_compCoef_of_nonempty hc).mp hf
    refine (mem_compCoef_of_nonempty hc).mpr ⟨fun ϕ => M (g ϕ),
      ⟨fun d o => M (h d o), fun ϕ => congrArg M (hh ϕ)⟩, fun ϕ => ?_⟩
    rw [hfg ϕ]
    split_ifs <;> simp
  · obtain ⟨g, hg, hfg⟩ := (mem_compCoef_of_not_nonempty hc).mp hf
    refine (mem_compCoef_of_not_nonempty hc).mpr ⟨fun u ϕ => M (g u ϕ), fun u => ?_,
      fun ϕ => by rw [hfg ϕ, map_sum]⟩
    obtain ⟨h, hh⟩ := hg u
    exact ⟨fun d o => M (h d o), fun ϕ => congrArg M (hh ϕ)⟩

/-- The scalar functions of the placement of the component of `c` whose products with constant
vectors are coefficient functions. -/
private def l410LocCoef (H : AbsForest n m) (F : Finset (Fin m)) (c : Fin m) (X : Type)
    [Fintype X] : Submodule ℂ ((Fin m → Pt n) → ℂ) where
  carrier := {a | (∀ ϕ ψ : Fin m → Pt n, (∀ v ∈ H.comp c, ϕ v = ψ v) → a ϕ = a ψ) ∧
    ∀ e : EuclideanSpace ℂ X, (fun ϕ => a ϕ • e) ∈ compCoef H F c X}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun ϕ ψ h => by simp [ha ϕ ψ h, hb ϕ ψ h], fun e => ?_⟩
    have := add_mem (ha' e) (hb' e)
    convert this using 1
    funext ϕ
    simp [add_smul]
  zero_mem' := ⟨fun _ _ _ => rfl, fun e => by
    simp only [Pi.zero_apply, zero_smul]; exact zero_mem _⟩
  smul_mem' := by
    rintro z a ⟨ha, ha'⟩
    refine ⟨fun ϕ ψ h => by simp [ha ϕ ψ h], fun e => ?_⟩
    have := Submodule.smul_mem _ z (ha' e)
    convert this using 1
    funext ϕ
    simp [mul_smul]

/-- An element of `l410LocCoef` times a function of the outside is a coefficient function. -/
private theorem l410_locCoef_smul_mem {H : AbsForest n m} {F : Finset (Fin m)} {c : Fin m}
    {a : (Fin m → Pt n) → ℂ} (ha : a ∈ l410LocCoef H F c X)
    {s : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hs : ∀ ϕ ψ : Fin m → Pt n, (∀ v ∉ H.comp c, ϕ v = ψ v) → s ϕ = s ψ) :
    (fun ϕ => a ϕ • s ϕ) ∈ compCoef H F c X := by
  have hexp : (fun ϕ => a ϕ • s ϕ) = ∑ j : X, fun ϕ =>
      (s ϕ j) • (a ϕ • EuclideanSpace.single j (1 : ℂ)) := by
    funext ϕ
    ext i
    rw [Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp [mul_comm]
  rw [hexp]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨θ, hθ⟩ := exists_fun_outside (H := H) (c := c) (fun ϕ => s ϕ j)
    (fun ϕ ψ h => by rw [hs ϕ ψ h])
  convert compCoef_smul_outside θ (ha.2 (EuclideanSpace.single j 1)) using 1
  funext ϕ
  rw [hθ ϕ]

/-- The embedding of scalar functions on the fiber `Fib` with the weight `α`. -/
private def l410Emb (Fib : Finset (Fin m → Pt n)) (α : (Fin m → Pt n) → ℝ) :
    ((Fin m → Pt n) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin m → Pt n) where
  toFun a := WithLp.toLp 2 fun ψ => if ψ ∈ Fib then ((Real.sqrt (α ψ) : ℝ) : ℂ) * a ψ else 0
  map_add' a b := by ext ψ; simp only [PiLp.add_apply, Pi.add_apply]; split_ifs <;> ring
  map_smul' z a := by
    ext ψ
    simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private theorem l410_inner_emb {Fib : Finset (Fin m → Pt n)} {α : (Fin m → Pt n) → ℝ}
    (hα : ∀ ψ, 0 ≤ α ψ) (a b : (Fin m → Pt n) → ℂ) :
    ⟪l410Emb Fib α a, l410Emb Fib α b⟫_ℂ =
      ∑ ψ ∈ Fib, ((α ψ : ℝ) : ℂ) * (starRingEnd ℂ (a ψ) * b ψ) := by
  rw [PiLp.inner_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Fib)]
  have h2 : ∑ ψ ∈ Finset.univ.filter (fun ψ => ψ ∉ Fib),
      ⟪(l410Emb Fib α a) ψ, (l410Emb Fib α b) ψ⟫_ℂ = 0 :=
    Finset.sum_eq_zero fun ψ hψ => by
      simp [l410Emb, (Finset.mem_filter.mp hψ).2]
  rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  simp only [l410Emb, LinearMap.coe_mk, AddHom.coe_mk, hψ, ite_true, RCLike.inner_apply,
    map_mul, Complex.conj_ofReal]
  have h : ((Real.sqrt (α ψ) : ℝ) : ℂ) * ((Real.sqrt (α ψ) : ℝ) : ℂ) = ((α ψ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hα ψ)]
  linear_combination (b ψ * (starRingEnd ℂ) (a ψ)) * h

/-- **Regrouping a sum over the placements** by the outside and the fiber. -/
private theorem l410_sum_regroup {M : Type*} [AddCommMonoid M] (U : Finset (Fin m))
    (ϕs : Fin m → Pt n) (G : (Fin m → Pt n) → M) :
    ∑ ϕ, G ϕ = ∑ r ∈ Finset.univ.filter (fun r : Fin m → Pt n => ∀ v ∈ U, r v = ϕs v),
      ∑ ψ ∈ Finset.univ.filter (fun ψ : Fin m → Pt n => ∀ v ∉ U, ψ v = ϕs v),
        G (l410Merge U r ψ) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => l410Merge U p.1 p.2)
    (fun ϕ => (fun v => if v ∈ U then ϕs v else ϕ v, fun v => if v ∈ U then ϕ v else ϕs v))
    (fun _ _ => Finset.mem_univ _) (fun ϕ _ => ?_) (fun p hp => ?_) (fun ϕ _ => ?_)
    (fun _ _ => rfl)
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun v hv => by simp [hv], fun v hv => by simp [hv]⟩
  · obtain ⟨hr, hψ⟩ := Finset.mem_product.mp hp
    have hr' := (Finset.mem_filter.mp hr).2
    have hψ' := (Finset.mem_filter.mp hψ).2
    ext v
    · by_cases hv : v ∈ U
      · simp [hv, hr' v hv]
      · simp [l410Merge, hv]
    · by_cases hv : v ∈ U
      · simp [l410Merge, hv]
      · simp [hv, hψ' v hv]
  · funext v
    by_cases hv : v ∈ U <;> simp [l410Merge, hv]

/-- **The projection onto the coefficient space of one component is local** (tensor structure,
[WT26, Section 4.1], `S = ⊗_i S_{i,F_i}`): on a vector `√μ (χ · s)` with `χ` a scalar function of
the placement of the component `U_c = H.comp c` and `s` a function of the placement outside `U_c`
(`μ = condDist ℓ H B₀ F`), the projection onto `√μ (compCoef H F c X)` acts on `χ` alone: it is
`√μ (χ' · s)` for a scalar function `χ'` of the placement of `U_c` that does not depend on `s`, and
`χ' · s ∈ compCoef H F c X` for every such `s`.

Proof: `μ(ϕ) = α(ϕ|_{U_c}) β(ϕ|_{U_c^c}) / Z` (`condDist_eq_compWeight`, `compWeight_congr`).
If `μ = 0` take `χ' = 0`. Otherwise fix `ϕs` with `μ(ϕs) > 0` and its fiber `Fib` (the placements
agreeing with `ϕs` outside `U_c`). Choose `χ'` in the space of `U_c`-local scalars whose products
with constant vectors are coefficient functions (then `χ' s ∈ compCoef H F c X` for every function
`s` of the outside, by expanding `s` in a basis and `compCoef_smul_outside`) with `√α χ'` on `Fib`
the orthogonal projection of `√α χ`. Regrouping the sum over the placements by the outside `r` and
the fiber (`μ = α β / Z`), `⟪√μ (χ − χ') s, √μ f⟫` is a sum over `r` of `β(r)/Z` times the
`α`-inner product on `Fib` of `χ − χ'` with the `U_c`-local scalar `ψ ↦ ⟪s(r), f(ψ on U_c, r)⟫`,
which lies in that space (`compCoef_comp`, `compCoef_map_values_mem`), so it vanishes.
-/
theorem exists_local_starProjection_compCoef (H : AbsForest n m) (B₀ : Finset (Pt n))
    (F : Finset (Fin m)) (c : Fin m) {χ : (Fin m → Pt n) → ℂ}
    (hχ : ∀ ϕ ψ : Fin m → Pt n, (∀ v ∈ H.comp c, ϕ v = ψ v) → χ ϕ = χ ψ) :
    ∃ χ' : (Fin m → Pt n) → ℂ, (∀ ϕ ψ : Fin m → Pt n, (∀ v ∈ H.comp c, ϕ v = ψ v) →
        χ' ϕ = χ' ψ) ∧
      ∀ s : (Fin m → Pt n) → EuclideanSpace ℂ X,
        (∀ ϕ ψ : Fin m → Pt n, (∀ v ∉ H.comp c, ϕ v = ψ v) → s ϕ = s ψ) →
        (fun ϕ => χ' ϕ • s ϕ) ∈ compCoef H F c X ∧
          ((compCoef H F c X).map (weightMap (condDist ℓ H B₀ F) X)).starProjection
            (weightMap (condDist ℓ H B₀ F) X (fun ϕ => χ ϕ • s ϕ)) =
              weightMap (condDist ℓ H B₀ F) X (fun ϕ => χ' ϕ • s ϕ) := by
  set U := H.comp c with hUdef
  have hμ := condDist_nonneg (ℓ := ℓ) H B₀ F
  by_cases hzero : ∀ ϕ, condDist ℓ H B₀ F ϕ = 0
  · have hw0 : ∀ g : (Fin m → Pt n) → EuclideanSpace ℂ X,
        weightMap (condDist ℓ H B₀ F) X g = 0 := fun g => by
      ext p
      simp [weightMap, hzero]
    refine ⟨0, fun _ _ _ => rfl, fun s _ =>
      ⟨by simp only [Pi.zero_apply, zero_smul]; exact zero_mem _, ?_⟩⟩
    rw [hw0, hw0, map_zero]
  push Not at hzero
  obtain ⟨ϕs, hϕs⟩ := hzero
  have hϕs' : 0 < condDist ℓ H B₀ F ϕs := lt_of_le_of_ne (hμ ϕs) (Ne.symm hϕs)
  -- the product structure of the weight
  have hU : ∀ u v, u ∈ U → H.graph.Adj u v → v ∈ U := fun _ _ hu h => mem_comp_of_adj hu h
  have hUc : ∀ u v, u ∈ Uᶜ → H.graph.Adj u v → v ∈ Uᶜ := fun u v hu h => by
    rw [Finset.mem_compl] at hu ⊢
    exact fun hv => hu (mem_comp_of_adj hv h.symm)
  set α : (Fin m → Pt n) → ℝ := compWeight ℓ H B₀ F U with hαdef
  set β : (Fin m → Pt n) → ℝ := compWeight ℓ H B₀ F Uᶜ with hβdef
  set Zd : ℝ := ∑ ψ, (if bdSet B₀ ψ = F then refWeight ℓ H ψ else 0) with hZd
  have hfac : ∀ ϕ, condDist ℓ H B₀ F ϕ = α ϕ * β ϕ / Zd := fun ϕ => condDist_eq_compWeight hU ϕ
  have hα0 : ∀ ϕ, 0 ≤ α ϕ := fun ϕ => compWeight_nonneg H B₀ F U ϕ
  have hαloc : ∀ ϕ ψ : Fin m → Pt n, (∀ v ∈ U, ϕ v = ψ v) → α ϕ = α ψ :=
    fun ϕ ψ h => compWeight_congr hU h
  have hβloc : ∀ ϕ ψ : Fin m → Pt n, (∀ v ∉ U, ϕ v = ψ v) → β ϕ = β ψ :=
    fun ϕ ψ h => compWeight_congr hUc fun v hv => h v (Finset.mem_compl.mp hv)
  -- the fiber of `ϕs` and the scalar coefficient space
  set Fib := Finset.univ.filter (fun ψ : Fin m → Pt n => ∀ v ∉ U, ψ v = ϕs v) with hFib
  set ι := l410Emb Fib α
  set 𝒜 := l410LocCoef H F c X
  set K := 𝒜.map ι
  obtain ⟨χ', hχ'𝒜, hχ'ι⟩ := Submodule.mem_map.mp (K.starProjection_apply_mem (ι χ))
  have horth : ∀ b ∈ 𝒜, ∑ ψ ∈ Fib, ((α ψ : ℝ) : ℂ) * (starRingEnd ℂ ((χ ψ - χ' ψ)) * b ψ) = 0 := by
    intro b hb
    have h := K.starProjection_inner_eq_zero (ι χ) (ι b) (Submodule.mem_map_of_mem hb)
    rw [← hχ'ι, ← map_sub, l410_inner_emb hα0] at h
    simpa using h
  refine ⟨χ', hχ'𝒜.1, fun s hs => ⟨l410_locCoef_smul_mem hχ'𝒜 hs, ?_⟩⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_map_of_mem (l410_locCoef_smul_mem hχ'𝒜 hs)) fun w hw => ?_
  obtain ⟨f, hf, rfl⟩ := hw
  rw [← map_sub, inner_weightMap hμ]
  rw [l410_sum_regroup U ϕs]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hr' := (Finset.mem_filter.mp hr).2
  -- on the fiber over `r`
  set b : (Fin m → Pt n) → ℂ := fun ψ => ⟪s r, f (l410Merge U r ψ)⟫_ℂ with hbdef
  have hb : b ∈ 𝒜 := by
    refine ⟨fun ϕ ψ h => ?_, fun e => ?_⟩
    · simp only [hbdef]
      congr 2
      funext v
      by_cases hv : v ∈ U
      · simp [l410Merge, hv, h v hv]
      · simp [l410Merge, hv]
    · have hfr : (fun ψ => f (l410Merge U r ψ)) ∈ compCoef H F c X := by
        refine compCoef_comp (fun ψ => l410Merge U r ψ) (fun ψ v hv => by
          have hv' : v ∈ U := hv
          simp [l410Merge, hv']) (fun ψ ψ' _ => ?_) hf
        rw [outside_eq_iff]
        intro v hv
        have hv' : v ∉ U := hv
        simp [l410Merge, hv']
      have := compCoef_map_values_mem ((LinearMap.toSpanSingleton ℂ _ e).comp
        (innerₛₗ ℂ (s r))) hfr
      convert this using 1
      funext ψ
      rfl
  have hterm : ∀ ψ ∈ Fib, ((condDist ℓ H B₀ F (l410Merge U r ψ) : ℝ) : ℂ) *
      ⟪((fun ϕ => χ ϕ • s ϕ) - fun ϕ => χ' ϕ • s ϕ) (l410Merge U r ψ),
        f (l410Merge U r ψ)⟫_ℂ =
      ((β r / Zd : ℝ) : ℂ) * (((α ψ : ℝ) : ℂ) * (starRingEnd ℂ ((χ ψ - χ' ψ)) * b ψ)) := by
    intro ψ hψ
    have hψ' := (Finset.mem_filter.mp hψ).2
    have h1 : ∀ v ∈ U, l410Merge U r ψ v = ψ v := fun v hv => by simp [l410Merge, hv]
    have h2 : ∀ v ∉ U, l410Merge U r ψ v = r v := fun v hv => by simp [l410Merge, hv]
    rw [hfac, hαloc _ ψ h1, hβloc _ r h2]
    simp only [Pi.sub_apply]
    rw [hχ _ ψ h1, hχ'𝒜.1 _ ψ h1, hs _ r h2, ← sub_smul, inner_smul_left]
    simp only [hbdef]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, horth b hb, mul_zero]

/-- The placement `ϕ` on `U` and a fixed point elsewhere. -/
private def l410Rep (U : Finset (Fin m)) (ϕ : Fin m → Pt n) : Fin m → Pt n :=
  fun v => if v ∈ U then ϕ v else ⟨0, Nat.two_pow_pos _⟩

omit [Fintype X] in
/-- Decomposition of a function along the placements of `U`. -/
private theorem l410_decomp_along (U : Finset (Fin m)) (g : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    g = ∑ b ∈ Finset.univ.image (l410Rep U), fun ϕ =>
      (if ∀ v ∈ U, ϕ v = b v then (1 : ℂ) else 0) • g (l410Merge U ϕ b) := by
  funext ϕ
  rw [Finset.sum_apply, Finset.sum_eq_single (l410Rep U ϕ)]
  · have h1 : ∀ v ∈ U, ϕ v = l410Rep U ϕ v := fun v hv => by simp [l410Rep, hv]
    have h2 : l410Merge U ϕ (l410Rep U ϕ) = ϕ := by
      funext v; by_cases hv : v ∈ U <;> simp [l410Merge, l410Rep, hv]
    rw [ite_eq_left h1, h2, one_smul]
  · intro b hb hne
    obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hb
    have : ¬ ∀ v ∈ U, ϕ v = l410Rep U b' v := fun h => hne (by
      funext v
      by_cases hv : v ∈ U
      · simp [l410Rep, hv, h v hv]
      · simp [l410Rep, hv])
    rw [ite_eq_right this, zero_smul]
  · intro h
    exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ ϕ)) h

/-- **The projection onto the coefficient space of one component, on any weighted function.** -/
private theorem l410_starProjection_eq (H : AbsForest n m) (B₀ : Finset (Pt n))
    (F : Finset (Fin m)) (c : Fin m) (g : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ∃ χ' : (Fin m → Pt n) → (Fin m → Pt n) → ℂ,
      (∀ b ϕ ψ, (∀ v ∈ H.comp c, ϕ v = ψ v) → χ' b ϕ = χ' b ψ) ∧
      (fun ϕ => ∑ b ∈ Finset.univ.image (l410Rep (H.comp c)),
        χ' b ϕ • g (l410Merge (H.comp c) ϕ b)) ∈ compCoef H F c X ∧
      ((compCoef H F c X).map (weightMap (condDist ℓ H B₀ F) X)).starProjection
          (weightMap (condDist ℓ H B₀ F) X g) =
        weightMap (condDist ℓ H B₀ F) X (fun ϕ => ∑ b ∈ Finset.univ.image (l410Rep (H.comp c)),
          χ' b ϕ • g (l410Merge (H.comp c) ϕ b)) := by
  have hloc : ∀ b : Fin m → Pt n, ∀ ϕ ψ : Fin m → Pt n, (∀ v ∈ H.comp c, ϕ v = ψ v) →
      (if ∀ v ∈ H.comp c, ϕ v = b v then (1 : ℂ) else 0) =
        (if ∀ v ∈ H.comp c, ψ v = b v then (1 : ℂ) else 0) := by
    intro b ϕ ψ h
    have : (∀ v ∈ H.comp c, ϕ v = b v) ↔ (∀ v ∈ H.comp c, ψ v = b v) :=
      forall_congr' fun v => imp_congr_right fun hv => by rw [h v hv]
    simp only [this]
  have hs : ∀ b : Fin m → Pt n, ∀ ϕ ψ : Fin m → Pt n, (∀ v ∉ H.comp c, ϕ v = ψ v) →
      g (l410Merge (H.comp c) ϕ b) = g (l410Merge (H.comp c) ψ b) := by
    intro b ϕ ψ h
    congr 1
    funext v
    by_cases hv : v ∈ H.comp c
    · simp [l410Merge, hv]
    · simp [l410Merge, hv, h v hv]
  choose χ' hχ' hF1 using fun b => exists_local_starProjection_compCoef (ℓ := ℓ) (X := X) H B₀ F c
    (hloc b)
  refine ⟨χ', hχ', ?_, ?_⟩
  · have : (fun ϕ => ∑ b ∈ Finset.univ.image (l410Rep (H.comp c)),
        χ' b ϕ • g (l410Merge (H.comp c) ϕ b)) = ∑ b ∈ Finset.univ.image (l410Rep (H.comp c)),
          (fun ϕ => χ' b ϕ • g (l410Merge (H.comp c) ϕ b)) := by
      funext ϕ; rw [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun b _ => (hF1 b _ (hs b)).1
  · conv_lhs => rw [l410_decomp_along (H.comp c) g]
    rw [map_sum, map_sum]
    have : (fun ϕ => ∑ b ∈ Finset.univ.image (l410Rep (H.comp c)),
        χ' b ϕ • g (l410Merge (H.comp c) ϕ b)) = ∑ b ∈ Finset.univ.image (l410Rep (H.comp c)),
          (fun ϕ => χ' b ϕ • g (l410Merge (H.comp c) ϕ b)) := by
      funext ϕ; rw [Finset.sum_apply]
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun b _ => (hF1 b _ (hs b)).2

/-- Disjoint components. -/
private theorem l410_not_mem_comp_of_not_mem {H : AbsForest n m} {c d v : Fin m}
    (hcd : d ∉ H.comp c) (hv : v ∈ H.comp c) : v ∉ H.comp d := fun hv' => by
  have e1 := comp_eq_of_mem hv
  have e2 := comp_eq_of_mem hv'
  exact hcd (e1 ▸ e2 ▸ mem_comp_self H d)

/-- **The product structure, one step**: for `d` outside the component of `c`, the projection for
`c` keeps the constraint of `d` (and lands in the constraint of `c`). -/
private theorem l410_starProjection_compCoef_mem (H : AbsForest n m) (B₀ : Finset (Pt n))
    (F : Finset (Fin m)) {c : Fin m} (g : (Fin m → Pt n) → EuclideanSpace ℂ X) (J : Finset (Fin m))
    (hJ : ∀ d ∈ J, d ∉ H.comp c → g ∈ compCoef H F d X) :
    ∃ g', (g' ∈ compCoef H F c X ∧ ∀ d ∈ J, d ∉ H.comp c → g' ∈ compCoef H F d X) ∧
      ((compCoef H F c X).map (weightMap (condDist ℓ H B₀ F) X)).starProjection
          (weightMap (condDist ℓ H B₀ F) X g) = weightMap (condDist ℓ H B₀ F) X g' := by
  obtain ⟨χ', hχ', hmem, heq⟩ := l410_starProjection_eq (ℓ := ℓ) H B₀ F c g
  refine ⟨_, ⟨hmem, fun d hd hcd => ?_⟩, heq⟩
  have hsum : (fun ϕ => ∑ b ∈ Finset.univ.image (l410Rep (H.comp c)),
      χ' b ϕ • g (l410Merge (H.comp c) ϕ b)) = ∑ b ∈ Finset.univ.image (l410Rep (H.comp c)),
        (fun ϕ => χ' b ϕ • g (l410Merge (H.comp c) ϕ b)) := by
    funext ϕ; rw [Finset.sum_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun b _ => ?_
  have hgd : (fun ϕ => g (l410Merge (H.comp c) ϕ b)) ∈ compCoef H F d X := by
    refine compCoef_comp (fun ϕ => l410Merge (H.comp c) ϕ b) (fun ϕ v hv => ?_)
      (fun ϕ ψ h => ?_) (hJ d hd hcd)
    · have : v ∉ H.comp c := fun hvc => l410_not_mem_comp_of_not_mem hcd hvc hv
      simp [l410Merge, this]
    · rw [outside_eq_iff] at h ⊢
      intro v hv
      by_cases hvc : v ∈ H.comp c
      · simp [l410Merge, hvc]
      · simp [l410Merge, hvc, h v hv]
  obtain ⟨θ, hθ⟩ := exists_fun_outside (H := H) (c := d) (χ' b) (fun ϕ ψ h =>
    hχ' b ϕ ψ fun v hv => h v (l410_not_mem_comp_of_not_mem hcd hv))
  convert compCoef_smul_outside θ hgd using 1
  funext ϕ
  rw [hθ ϕ]

/-- **(T1) per pattern**: the projections onto the coefficient spaces of two components
commute. -/
theorem starProjection_compCoef_map_mem (H : AbsForest n m) (B₀ : Finset (Pt n))
    (F : Finset (Fin m)) {c d : Fin m} (hcd : d ∉ H.comp c)
    {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hξ : ξ ∈ (compCoef H F d X).map (weightMap (condDist ℓ H B₀ F) X)) :
    ((compCoef H F c X).map (weightMap (condDist ℓ H B₀ F) X)).starProjection ξ ∈
      (compCoef H F d X).map (weightMap (condDist ℓ H B₀ F) X) := by
  obtain ⟨g, hg, rfl⟩ := hξ
  obtain ⟨g', ⟨-, hg'⟩, heq⟩ := l410_starProjection_compCoef_mem (ℓ := ℓ) (c := c) H B₀ F g {d}
    (fun d' hd' _ => by rw [Finset.mem_singleton.mp hd']; exact hg)
  rw [heq]
  exact Submodule.mem_map_of_mem (hg' d (Finset.mem_singleton_self d) hcd)

/-- The conditional distribution of a forest without vertices. -/
private theorem l410_condDist_zero (H : AbsForest n 0) (B₀ : Finset (Pt n)) (F : Finset (Fin 0))
    (ϕ : Fin 0 → Pt n) : condDist ℓ H B₀ F ϕ = 1 := by
  have hw : ∀ ψ : Fin 0 → Pt n, refWeight ℓ H ψ = 1 := fun ψ => by
    unfold refWeight
    rw [Finset.eq_empty_of_isEmpty H.edges, Finset.prod_empty]
  have hbd : ∀ ψ : Fin 0 → Pt n, bdSet B₀ ψ = F := fun ψ => Subsingleton.elim _ _
  rw [condDist_eq_div_bdMass, ite_eq_left (hbd ϕ), hw ϕ]
  unfold bdMass
  simp only [hbd, hw, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp

/-- **(T2) per pattern**: a weighted vector satisfying the constraint of every component is a
coefficient vector. -/
theorem mem_coefSub_of_forall_mem_compCoef_map (H : AbsForest n m) (B₀ : Finset (Pt n))
    (F : Finset (Fin m)) {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hξ : ∀ c, ξ ∈ (compCoef H F c X).map (weightMap (condDist ℓ H B₀ F) X)) :
    ξ ∈ coefSub ℓ H B₀ F X := by
  -- `ξ` is a weighted function
  have h0 : ∃ g : (Fin m → Pt n) → EuclideanSpace ℂ X, ξ = weightMap (condDist ℓ H B₀ F) X g := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      refine ⟨fun ϕ => WithLp.toLp 2 fun x => ξ (ϕ, x), ?_⟩
      ext ⟨ϕ, x⟩
      change ξ (ϕ, x) = ((Real.sqrt (condDist ℓ H B₀ F ϕ) : ℝ) : ℂ) * ξ (ϕ, x)
      rw [l410_condDist_zero, Real.sqrt_one, Complex.ofReal_one, one_mul]
    · obtain ⟨g, -, hg⟩ := hξ ⟨0, hmpos⟩
      exact ⟨g, hg.symm⟩
  -- add the constraints one vertex at a time
  have key : ∀ J : Finset (Fin m), ∃ g, (∀ d ∈ J, g ∈ compCoef H F d X) ∧
      ξ = weightMap (condDist ℓ H B₀ F) X g := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      obtain ⟨g, hg⟩ := h0
      exact ⟨g, fun _ h => absurd h (Finset.notMem_empty _), hg⟩
    | insert c J hcJ ih =>
      obtain ⟨g, hgJ, hξg⟩ := ih
      obtain ⟨g', ⟨hg'c, hg'J⟩, heq⟩ := l410_starProjection_compCoef_mem (ℓ := ℓ) (c := c)
        H B₀ F g J (fun d hd _ => hgJ d hd)
      have hfix : ((compCoef H F c X).map (weightMap (condDist ℓ H B₀ F) X)).starProjection ξ =
          ξ := Submodule.starProjection_eq_self_iff.mpr (hξ c)
      refine ⟨g', fun d hd => ?_, by rw [← hfix, hξg, heq]⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact hg'c
      · by_cases hdc : d ∈ H.comp c
        · rw [compCoef_congr (comp_eq_of_mem hdc)]
          exact hg'c
        · exact hg'J d hd hdc
  obtain ⟨g, hg, hξg⟩ := key Finset.univ
  rw [hξg]
  exact Submodule.mem_map_of_mem (Submodule.mem_iInf _ |>.mpr fun c => hg c (Finset.mem_univ c))

/-- `ξ` is the sum of its boundary sectors. -/
private theorem l410_sum_diagProj_bdSet (B₀ : Finset (Pt n))
    (ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) :
    ξ = ∑ F, diagProj (fun p : (Fin m → Pt n) × X => bdSet B₀ p.1 = F) ξ := by
  ext p
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [diagProj_apply]
  rw [Finset.sum_ite_eq]
  simp

/-- **The component projections commute** (tensor structure, [WT26, proof of Lemma 4.10]): the
orthogonal projection onto the constraint space of the component of `c` preserves the constraint
space of every other component (pattern by pattern, `starProjection_compCoef_map_mem`). -/
theorem starProjection_bdCompSpace_mem (H : AbsForest n m) (B₀ : Finset (Pt n)) {c d : Fin m}
    (hcd : d ∉ H.comp c) {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hξ : ξ ∈ bdCompSpace ℓ H B₀ d X) :
    (bdCompSpace ℓ H B₀ c X).starProjection ξ ∈ bdCompSpace ℓ H B₀ d X := by
  rw [l410_sum_diagProj_bdSet B₀ ξ, map_sum]
  refine Submodule.sum_mem _ fun F _ => ?_
  set ξF := diagProj (fun p : (Fin m → Pt n) × X => bdSet B₀ p.1 = F) ξ
  have hsupp : ∀ v : EuclideanSpace ℂ ((Fin m → Pt n) × X),
      SupportedOn (fun p : (Fin m → Pt n) × X => bdSet B₀ p.1 = F)
        (diagProj (fun p : (Fin m → Pt n) × X => bdSet B₀ p.1 = F) v) :=
    fun v p hp => by rw [diagProj_apply, ite_eq_right hp]
  have hξF : ξF ∈ bdCompSpace ℓ H B₀ d X :=
    diagProj_bdSet_mem_bdCompSpace H (subset_refl B₀) d F hξ
  obtain ⟨f, hf, hξFf⟩ := exists_eq_weightMap_condDist_compCoef H B₀ d F hξF (hsupp ξ)
  set K := (compCoef H F c X).map (weightMap (condDist ℓ H B₀ F) X)
  have hcomm := starProjection_comp_diagProj_comm (bdCompSpace ℓ H B₀ c X)
    (fun p : (Fin m → Pt n) × X => bdSet B₀ p.1 = F)
    (fun v hv => diagProj_bdSet_mem_bdCompSpace H (subset_refl B₀) c F hv)
  have heq : (bdCompSpace ℓ H B₀ c X).starProjection ξF = K.starProjection ξF := by
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
    · have hP : (bdCompSpace ℓ H B₀ c X).starProjection ξF =
          diagProj (fun p : (Fin m → Pt n) × X => bdSet B₀ p.1 = F)
            ((bdCompSpace ℓ H B₀ c X).starProjection ξF) := by
        have := congrArg (fun T => T ξF) hcomm
        simp only [ContinuousLinearMap.comp_apply] at this
        rw [← this]
        congr 1
        ext p
        simp only [ξF, diagProj_apply]
        split_ifs <;> rfl
      obtain ⟨f', hf', he⟩ := exists_eq_weightMap_condDist_compCoef H B₀ c F
        ((bdCompSpace ℓ H B₀ c X).starProjection_apply_mem ξF) (hP ▸ hsupp _)
      rw [he]
      exact Submodule.mem_map_of_mem hf'
    · obtain ⟨f', hf', rfl⟩ := hw
      exact (bdCompSpace ℓ H B₀ c X).starProjection_inner_eq_zero ξF _
        (weightMap_condDist_mem_bdCompSpace_of_compCoef H B₀ c F hf')
  rw [heq]
  obtain ⟨f'', hf'', he''⟩ := starProjection_compCoef_map_mem H B₀ F hcd
    (hξFf ▸ Submodule.mem_map_of_mem hf : ξF ∈ (compCoef H F d X).map _)
  rw [← he'']
  exact weightMap_condDist_mem_bdCompSpace_of_compCoef H B₀ d F hf''

/-- **The intersection of the component constraints is the coefficient space** (tensor structure,
[WT26, Section 4.1]: `S = ⊗_i S_{i, F_i}`; pattern by pattern,
`mem_coefSub_of_forall_mem_compCoef_map`). -/
theorem mem_iSup_coefSub_of_forall_mem_bdCompSpace (H : AbsForest n m) (B₀ : Finset (Pt n))
    {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)} (hξ : ∀ c, ξ ∈ bdCompSpace ℓ H B₀ c X) :
    ξ ∈ ⨆ F, coefSub ℓ H B₀ F X := by
  rw [l410_sum_diagProj_bdSet B₀ ξ]
  refine Submodule.sum_mem _ fun F _ => Submodule.mem_iSup_of_mem F ?_
  refine mem_coefSub_of_forall_mem_compCoef_map H B₀ F fun c => ?_
  have hc := diagProj_bdSet_mem_bdCompSpace H (subset_refl B₀) c F (hξ c)
  obtain ⟨f, hf, he⟩ := exists_eq_weightMap_condDist_compCoef H B₀ c F hc
    (fun p hp => by rw [diagProj_apply, ite_eq_right hp])
  rw [he]
  exact Submodule.mem_map_of_mem hf

/-! ### Components -/

/-- The least vertices of the connected components. -/
private def l410Reps (H : AbsForest n m) : Finset (Fin m) :=
  Finset.univ.filter fun c => ∀ u ∈ H.comp c, c ≤ u

private theorem l410_mem_comp_symm {H : AbsForest n m} {u v : Fin m} (h : v ∈ H.comp u) :
    u ∈ H.comp v := by
  rw [comp_eq_of_mem h]
  exact mem_comp_self H u

private theorem l410_exists_rep (H : AbsForest n m) (u : Fin m) :
    ∃ c ∈ l410Reps H, H.comp u = H.comp c := by
  have hne : (H.comp u).Nonempty := ⟨u, mem_comp_self H u⟩
  have hc : (H.comp u).min' hne ∈ H.comp u := Finset.min'_mem _ hne
  refine ⟨(H.comp u).min' hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩,
    (comp_eq_of_mem hc).symm⟩
  rw [comp_eq_of_mem hc] at hw
  exact Finset.min'_le _ _ hw

private theorem l410_not_mem_comp_of_reps {H : AbsForest n m} {c d : Fin m}
    (hc : c ∈ l410Reps H) (hd : d ∈ l410Reps H) (hcd : c ≠ d) : d ∉ H.comp c := by
  intro h
  have h1 : c ≤ d := (Finset.mem_filter.mp hc).2 d h
  have h2 : d ≤ c := (Finset.mem_filter.mp hd).2 c (l410_mem_comp_symm h)
  exact hcd (le_antisymm h1 h2)

private theorem l410_sum_card_reps_le (H : AbsForest n m) :
    ∑ c ∈ l410Reps H, (H.comp c).card ≤ m := by
  rw [← Finset.card_biUnion]
  · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  · intro c hc d hd hcd
    refine Finset.disjoint_left.mpr fun u hu hu' => ?_
    have e1 := comp_eq_of_mem hu
    have e2 := comp_eq_of_mem hu'
    exact l410_not_mem_comp_of_reps hc hd hcd (e1 ▸ e2 ▸ mem_comp_self H d)

/-- **From the components to the forest** [WT26, proof of Lemma 4.10]: if every vector of the
constraint space of each component for `B₁` is within `κ |U_c| ‖ξ‖²` (squared) of the
constraint space for `B₂`, then every coefficient vector for `B₁` is within `κ m ‖ξ‖²` of the
coefficient vectors for `B₂`. -/
theorem exists_near_iSup_coefSub (H : AbsForest n m) (B₁ B₂ : Finset (Pt n)) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hD : ∀ c, ∀ ξ ∈ bdCompSpace ℓ H B₁ c X, ∃ η ∈ bdCompSpace ℓ H B₂ c X,
      ‖ξ - η‖ ^ 2 ≤ κ * (H.comp c).card * ‖ξ‖ ^ 2)
    {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)} (hξ : ξ ∈ ⨆ F, coefSub ℓ H B₁ F X) :
    ∃ η ∈ ⨆ F, coefSub ℓ H B₂ F X, ‖ξ - η‖ ^ 2 ≤ κ * m * ‖ξ‖ ^ 2 := by
  have hξc : ∀ c, ξ ∈ bdCompSpace ℓ H B₁ c X := fun c =>
    (iSup_le fun F => coefSub_le_bdCompSpace H B₁ F c) hξ
  obtain ⟨y, hy, hle⟩ := exists_forall_mem_near (l410Reps H) (fun c => bdCompSpace ℓ H B₂ c X)
    (fun c hc d hd hcd z hz => starProjection_bdCompSpace_mem H B₂
      (l410_not_mem_comp_of_reps hc hd hcd) hz) ξ
    (fun c => Real.sqrt (κ * (H.comp c).card) * ‖ξ‖) (fun c _ => by
      obtain ⟨η, hη, h⟩ := hD c ξ (hξc c)
      refine ⟨η, hη, ?_⟩
      rw [← Real.sqrt_sq (norm_nonneg (ξ - η)), ← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_mul
        (by positivity)]
      exact Real.sqrt_le_sqrt h)
  refine ⟨y, mem_iSup_coefSub_of_forall_mem_bdCompSpace H B₂ fun u => ?_, ?_⟩
  · obtain ⟨c, hc, he⟩ := l410_exists_rep H u
    rw [bdCompSpace_congr H B₂ he]
    exact hy c hc
  · refine hle.trans ?_
    have hs : ∑ c ∈ l410Reps H, (Real.sqrt (κ * (H.comp c).card) * ‖ξ‖) ^ 2 =
        κ * (∑ c ∈ l410Reps H, ((H.comp c).card : ℝ)) * ‖ξ‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hs]
    have hcard : (∑ c ∈ l410Reps H, ((H.comp c).card : ℝ)) ≤ m := by
      exact_mod_cast l410_sum_card_reps_le H
    gcongr

end

/-! From worker L410. -/

section
variable {n ℓ m : ℕ} {X : Type} [Fintype X]

/-! ### Components with an old boundary vertex -/

/-- **A vertex placed in `R` outside the chosen tree component** ([WT26, Lemma 4.3] summed over
the points of `R`): for a function `k` of the fixed data of `u` (and the outside of the
component), vanishing unless `F ∩ U_u ⊆ C^tree_u`, the weighted mass of `k` where a given vertex
`a` of the component is placed in `R` outside `C^tree_u` is at most `8 |R| / N` of its total
mass. -/
theorem sum_hit_off_treeComp_le (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n)
    (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m)) {c u : Fin m}
    (hu : u ∈ H.comp c) {k : (Fin m → Pt n) → EuclideanSpace ℂ X} (hk : FixedFun H c u k)
    (hkF : ∀ ϕ, k ϕ ≠ 0 → F ∩ H.comp u ⊆ treeComp H ϕ u) {a : Fin m} (ha : a ∈ H.comp u) :
    ∑ ϕ, (if a ∉ treeComp H ϕ u ∧ ϕ a ∈ R then condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 else 0) ≤
      8 * R.card / 2 ^ n * ∑ ϕ, condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 := by
  refine sum_ite_le_of_fixedFun hu hk (fun ϕ => a ∉ treeComp H ϕ u ∧ ϕ a ∈ R) _
    fun ϕ₀ hk0 => ?_
  have hF := hkF ϕ₀ hk0
  have hμ := condDist_nonneg (ℓ := ℓ) H B F
  have hS0 : 0 ≤ ∑ ϕ, if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0 :=
    Finset.sum_nonneg fun ϕ _ => by split_ifs <;> simp [hμ ϕ]
  have hc0 : (0 : ℝ) ≤ 8 * R.card / 2 ^ n := by positivity
  have htc : ∀ ϕ, FixedEv H ϕ₀ u ϕ → treeComp H ϕ u = treeComp H ϕ₀ u :=
    fun ϕ h => congrArg Prod.fst h.1
  by_cases hat : a ∈ treeComp H ϕ₀ u
  · rw [Finset.sum_eq_zero fun ϕ _ => ite_eq_right fun h => absurd ((htc ϕ h.1).symm ▸ hat) h.2.1]
    exact mul_nonneg hc0 hS0
  by_cases haf : a ∈ fixSet H ϕ₀ u
  · have hw : ϕ₀ a ∈ weldPts n := weld_of_mem_fixSet haf hat
    rw [Finset.sum_eq_zero fun ϕ _ => ite_eq_right fun h => by
      have hϕa : ϕ a = ϕ₀ a := (fixedEv_iff.mp h.1).1 a haf
      exact absurd hw (Finset.mem_sdiff.mp (hR (hϕa ▸ h.2.2))).2]
    exact mul_nonneg hc0 hS0
  have hpt : ∀ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ (a ∉ treeComp H ϕ u ∧ ϕ a ∈ R) then
      condDist ℓ H B F ϕ else 0) ≤
      ∑ x ∈ R, (if FixedEv H ϕ₀ u ϕ ∧ ϕ a = x then condDist ℓ H B F ϕ else 0) := by
    intro ϕ
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem (ϕ a) h.2.2 fun x _ hx => ite_eq_right fun h' =>
        absurd h'.2.symm hx]
      rw [ite_eq_left ⟨h.1, rfl⟩]
    · exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hμ ϕ]
  calc ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ (a ∉ treeComp H ϕ u ∧ ϕ a ∈ R) then
        condDist ℓ H B F ϕ else 0)
      ≤ ∑ ϕ, ∑ x ∈ R, (if FixedEv H ϕ₀ u ϕ ∧ ϕ a = x then condDist ℓ H B F ϕ else 0) :=
        Finset.sum_le_sum fun ϕ _ => hpt ϕ
    _ = ∑ x ∈ R, ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ ϕ a = x then condDist ℓ H B F ϕ else 0) :=
        Finset.sum_comm
    _ ≤ ∑ _x ∈ R, 8 / 2 ^ n * ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0) :=
        Finset.sum_le_sum fun x _ => lemma_4_3_point hn hℓ2 hℓn hB H hm F ϕ₀ u hF ha haf x
    _ = 8 * R.card / 2 ^ n * ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Some vertex of the component placed in `R` outside the chosen tree component**: the union
bound over the vertices of `sum_hit_off_treeComp_le`, `ε_c = 8 |U_c| |R| / N`. -/
theorem sum_exists_hit_off_treeComp_le (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n)
    (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m)) {c u : Fin m}
    (hu : u ∈ H.comp c) {k : (Fin m → Pt n) → EuclideanSpace ℂ X} (hk : FixedFun H c u k)
    (hkF : ∀ ϕ, k ϕ ≠ 0 → F ∩ H.comp u ⊆ treeComp H ϕ u) :
    ∑ ϕ, (if ∃ a ∈ H.comp c, a ∉ treeComp H ϕ u ∧ ϕ a ∈ R then
        condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 else 0) ≤
      8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n * ∑ ϕ, condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 := by
  have hμ := condDist_nonneg (ℓ := ℓ) H B F
  have hcomp : H.comp u = H.comp c := comp_eq_of_mem hu
  calc ∑ ϕ, (if ∃ a ∈ H.comp c, a ∉ treeComp H ϕ u ∧ ϕ a ∈ R then
        condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 else 0)
      ≤ ∑ ϕ, ∑ a ∈ H.comp c, (if a ∉ treeComp H ϕ u ∧ ϕ a ∈ R then
        condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 else 0) := by
        refine Finset.sum_le_sum fun ϕ _ => ?_
        split_ifs with h
        · obtain ⟨a, ha, hE⟩ := h
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun a =>
            if a ∉ treeComp H ϕ u ∧ ϕ a ∈ R then condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 else 0)
            (fun b _ => by split_ifs; exacts [mul_nonneg (hμ ϕ) (sq_nonneg _), le_rfl]) ha)
          rw [ite_eq_left hE]
        · exact Finset.sum_nonneg fun b _ => by
            split_ifs; exacts [mul_nonneg (hμ ϕ) (sq_nonneg _), le_rfl]
    _ = ∑ a ∈ H.comp c, ∑ ϕ, (if a ∉ treeComp H ϕ u ∧ ϕ a ∈ R then
        condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 else 0) := Finset.sum_comm
    _ ≤ ∑ _a ∈ H.comp c, 8 * R.card / 2 ^ n * ∑ ϕ, condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 :=
        Finset.sum_le_sum fun a ha => sum_hit_off_treeComp_le hn hℓ2 hℓn hB hR H hm F hu hk hkF
          (hcomp ▸ ha)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Equal fixed data give equal placements on the tree component. -/
private theorem l410_eq_of_fixedData_eq {H : AbsForest n m} {ϕ ϕ' : Fin m → Pt n} {u v : Fin m}
    (hW : fixedData H ϕ u = fixedData H ϕ' u) (hv : v ∈ treeComp H ϕ u) : ϕ v = ϕ' v := by
  have htc : treeComp H ϕ u = treeComp H ϕ' u := congrArg Prod.fst hW
  have h := congrFun (congrArg Prod.snd hW) v
  have h1 := treeComp_subset_fixSet H ϕ u hv
  have h2 := treeComp_subset_fixSet H ϕ' u (htc ▸ hv)
  simpa [fixedData, h1, h2] using h

/-- **[WT26, proof of Lemma 4.10], a component meeting the old boundary, from `B` to `B ∪ R`**:
on an old boundary pattern `F` with `F ∩ U_c ≠ ∅`, the coefficient function `f` of the component
(a function of `W^fix_{c₀}`, `c₀` the least vertex of `F ∩ U_c`, vanishing unless
`F ∩ U_c ⊆ C^tree_{c₀}`) is approximated by its cut `1[R-hits of U_c ⊆ C^tree_{c₀}] f`, which
satisfies the constraint for `B ∪ R`, with squared error at most `ε_c ‖f‖²`,
`ε_c = 8 |U_c| |R| / N`.

Proof: the cut is a glued function: on the enlarged pattern `A ⊇ F` (where `A ∩ U_c` is
`F ∩ U_c` plus the `R`-hits), take `1[A ∩ U_c ⊆ C^tree_{a}] 1[c₀ ∈ C^tree_a] G(W^fix_a)` with
`a` the least vertex of `A ∩ U_c` and `f = 1[...] G(W^fix_{c₀})` (on that event
`W^fix_a = W^fix_{c₀}`, `fixedData_eq_of_mem`); on the support of `condDist ℓ H B F` it equals
the cut. The error is `1[some a ∈ U_c ∖ C^tree_{c₀} has ϕ(a) ∈ R] f`; union bound over `a` and,
for each `a`, `sum_ite_le_of_fixedFun` with `lemma_4_3_point` summed over the points of `R`
(`8 |R| / N`); a vertex of `S^fix_{c₀} ∖ C^tree_{c₀}` is in `V_weld` (`weld_of_mem_fixSet`), so
not in `R`. -/
theorem exists_near_union_of_nonempty (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n)
    (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) {F : Finset (Fin m)} {c : Fin m}
    (hF : (F ∩ H.comp c).Nonempty) {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ compCoef H F c X) :
    ∃ g ∈ bdGlue (B ∪ R) (fun A => compCoef H A c X),
      ‖weightMap (condDist ℓ H B F) X f - weightMap (condDist ℓ H B F) X g‖ ^ 2 ≤
        8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n *
          ‖weightMap (condDist ℓ H B F) X f‖ ^ 2 := by
  obtain ⟨g₀, ⟨G, hG⟩, hfg⟩ := (mem_compCoef_of_nonempty hF).mp hf
  set c₀ := (F ∩ H.comp c).min' hF with hc₀def
  have hc₀F : c₀ ∈ F ∩ H.comp c := Finset.min'_mem _ hF
  have hc₀ : c₀ ∈ H.comp c := (Finset.mem_inter.mp hc₀F).2
  have hcomp₀ : H.comp c₀ = H.comp c := comp_eq_of_mem hc₀
  have hfix : FixedFun H c c₀ f := fixedFun_of_det fun ϕ ϕ' hW ho => by
    have htc : treeComp H ϕ c₀ = treeComp H ϕ' c₀ := congrArg Prod.fst hW
    rw [hfg ϕ, hfg ϕ', hG ϕ, hG ϕ', hW, ho, htc]
  have hfF : ∀ ϕ, f ϕ ≠ 0 → F ∩ H.comp c₀ ⊆ treeComp H ϕ c₀ := fun ϕ h => by
    rw [hcomp₀]
    by_contra hs
    exact h (by rw [hfg ϕ, ite_eq_right hs])
  -- the glued function
  let gl : Finset (Fin m) → (Fin m → Pt n) → EuclideanSpace ℂ X := fun A ϕ =>
    if hne : (A ∩ H.comp c).Nonempty then
      (if A ∩ H.comp c ⊆ treeComp H ϕ ((A ∩ H.comp c).min' hne) ∧
          c₀ ∈ treeComp H ϕ ((A ∩ H.comp c).min' hne) then
        G (fixedData H ϕ ((A ∩ H.comp c).min' hne)) (outside H c ϕ) else 0)
    else 0
  have hglmem : ∀ A, gl A ∈ compCoef H A c X := by
    intro A
    by_cases hne : (A ∩ H.comp c).Nonempty
    · rw [mem_compCoef_of_nonempty hne]
      refine ⟨fun ϕ => if c₀ ∈ treeComp H ϕ ((A ∩ H.comp c).min' hne) then
        G (fixedData H ϕ ((A ∩ H.comp c).min' hne)) (outside H c ϕ) else 0, ?_, fun ϕ => ?_⟩
      · refine fixedFun_of_det fun ϕ ϕ' hW ho => ?_
        have htc : treeComp H ϕ ((A ∩ H.comp c).min' hne) =
            treeComp H ϕ' ((A ∩ H.comp c).min' hne) := congrArg Prod.fst hW
        rw [htc, hW, ho]
      · simp only [gl]
        rw [dite_eq_left hne]
        by_cases h1 : A ∩ H.comp c ⊆ treeComp H ϕ ((A ∩ H.comp c).min' hne) <;>
          by_cases h2 : c₀ ∈ treeComp H ϕ ((A ∩ H.comp c).min' hne) <;> simp [h1, h2]
    · have h0 : gl A = 0 := by funext ϕ; simp [gl, hne]
      rw [h0]
      exact zero_mem _
  refine ⟨fun ϕ => gl (bdSet (B ∪ R) ϕ) ϕ, ⟨gl, hglmem, fun _ => rfl⟩, ?_⟩
  have hμ := condDist_nonneg (ℓ := ℓ) H B F
  have hagree : ∀ ϕ, 0 < condDist ℓ H B F ϕ → gl (bdSet (B ∪ R) ϕ) ϕ =
      if ∀ a ∈ H.comp c, ϕ a ∈ R → a ∈ treeComp H ϕ c₀ then f ϕ else 0 := by
    intro ϕ hϕ
    have hbd : bdSet B ϕ = F := bdSet_eq_of_condDist_pos hϕ
    have hAiff : ∀ u, u ∈ bdSet (B ∪ R) ϕ ↔ ϕ u ∈ B ∨ ϕ u ∈ R := fun u => by
      simp [bdSet]
    have hFiff : ∀ u, u ∈ F ↔ ϕ u ∈ B := fun u => by rw [← hbd]; simp [bdSet]
    have hc₀A : c₀ ∈ bdSet (B ∪ R) ϕ ∩ H.comp c :=
      Finset.mem_inter.mpr ⟨(hAiff c₀).2 (Or.inl ((hFiff c₀).1 (Finset.mem_inter.mp hc₀F).1)),
        hc₀⟩
    have hne : (bdSet (B ∪ R) ϕ ∩ H.comp c).Nonempty := ⟨c₀, hc₀A⟩
    have ha'A := Finset.min'_mem _ hne
    simp only [gl]
    rw [dite_eq_left hne, hfg ϕ, hG ϕ]
    by_cases hsub : bdSet (B ∪ R) ϕ ∩ H.comp c ⊆
        treeComp H ϕ ((bdSet (B ∪ R) ϕ ∩ H.comp c).min' hne)
    · have hc₀t := hsub hc₀A
      have htc := treeComp_eq_of_mem hc₀t
      have hW := fixedData_eq_of_mem hc₀t
      have hcut : ∀ a ∈ H.comp c, ϕ a ∈ R → a ∈ treeComp H ϕ c₀ := fun u hu hR' =>
        htc ▸ hsub (Finset.mem_inter.mpr ⟨(hAiff u).2 (Or.inr hR'), hu⟩)
      have hFsub : F ∩ H.comp c ⊆ treeComp H ϕ c₀ := fun u hu =>
        htc ▸ hsub (Finset.mem_inter.mpr ⟨(hAiff u).2 (Or.inl ((hFiff u).1
          (Finset.mem_inter.mp hu).1)), (Finset.mem_inter.mp hu).2⟩)
      rw [ite_eq_left ⟨hsub, hc₀t⟩, ite_eq_left hcut, ite_eq_left hFsub, hW]
    · rw [ite_eq_right fun h => hsub h.1]
      by_cases hcut : ∀ a ∈ H.comp c, ϕ a ∈ R → a ∈ treeComp H ϕ c₀
      · rw [ite_eq_left hcut]
        refine (ite_eq_right fun hFsub => hsub ?_).symm
        have hAsub : bdSet (B ∪ R) ϕ ∩ H.comp c ⊆ treeComp H ϕ c₀ := fun u hu => by
          obtain ⟨huA, huc⟩ := Finset.mem_inter.mp hu
          rcases (hAiff u).1 huA with hB' | hR'
          · exact hFsub (Finset.mem_inter.mpr ⟨(hFiff u).2 hB', huc⟩)
          · exact hcut u huc hR'
        rw [treeComp_eq_of_mem (hAsub ha'A)]
        exact hAsub
      · rw [ite_eq_right hcut]
  rw [weightMap_congr hμ hagree, ← map_sub, norm_sq_weightMap hμ, norm_sq_weightMap hμ]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun ϕ _ => ?_))
    (sum_exists_hit_off_treeComp_le hn hℓ2 hℓn hB hR H hm F hc₀ hfix hfF)
  by_cases hcut : ∀ a ∈ H.comp c, ϕ a ∈ R → a ∈ treeComp H ϕ c₀
  · have hn' : ¬ ∃ a ∈ H.comp c, a ∉ treeComp H ϕ c₀ ∧ ϕ a ∈ R :=
      fun ⟨a, ha, h1, h2⟩ => h1 (hcut a ha h2)
    simp only [Pi.sub_apply]
    rw [ite_eq_left hcut, sub_self, ite_eq_right hn', norm_zero]
    simp
  · have hy : ∃ a ∈ H.comp c, a ∉ treeComp H ϕ c₀ ∧ ϕ a ∈ R := by
      push Not at hcut
      obtain ⟨a, ha, h1, h2⟩ := hcut
      exact ⟨a, ha, h2, h1⟩
    simp only [Pi.sub_apply]
    rw [ite_eq_right hcut, sub_zero, ite_eq_left hy]

/-- **[WT26, proof of Lemma 4.10], a component meeting the old boundary, from `B ∪ R` to `B`**:
on an old pattern `F` with `F ∩ U_c ≠ ∅`, a function satisfying the constraint of `U_c` for
`B ∪ R` is, on the support of `condDist ℓ H B F`, the cut `1[R-hits of U_c ⊆ C^tree_{c₀}] k`
of a function `k ∈ compCoef H F c X` (`c₀` the least vertex of `F ∩ U_c`; on the pattern the
enlarged pattern of `U_c` is `F ∩ U_c` plus the `R`-hits, which lie in the chosen tree component
`C^tree_{c₀}`, so `k` is read off from the glued functions `1[A ∩ U_c ⊆ C^tree_a] G_A(W^fix_a)`
with `A ∩ U_c` the hits recorded in `W^fix_{c₀}`). With `y = √μ k` and `x = √μ g`: `x` is the
cut of `y`, `‖y − x‖² ≤ ε_c ‖y‖²` (as in `exists_near_union_of_nonempty`), and
`‖y‖² = ‖x‖² + ‖y − x‖²`, so `‖x − y‖² ≤ ε_c/(1 − ε_c) ‖x‖² ≤ 2 ε_c ‖x‖²` if `ε_c ≤ 1/2`
(otherwise take `f = 0`). -/
theorem exists_near_of_union_of_nonempty (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n)
    (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) {F : Finset (Fin m)} {c : Fin m}
    (hF : (F ∩ H.comp c).Nonempty) {g : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hg : g ∈ bdGlue (B ∪ R) (fun A => compCoef H A c X)) :
    ∃ f ∈ compCoef H F c X,
      ‖weightMap (condDist ℓ H B F) X g - weightMap (condDist ℓ H B F) X f‖ ^ 2 ≤
        2 * (8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n) *
          ‖weightMap (condDist ℓ H B F) X g‖ ^ 2 := by
  obtain ⟨hfun, hhfun, hgh⟩ := hg
  set c₀ := (F ∩ H.comp c).min' hF with hc₀def
  have hc₀F : c₀ ∈ F ∩ H.comp c := Finset.min'_mem _ hF
  have hc₀ : c₀ ∈ H.comp c := (Finset.mem_inter.mp hc₀F).2
  have hcomp₀ : H.comp c₀ = H.comp c := comp_eq_of_mem hc₀
  -- the enlarged pattern read off from the fixed data of `c₀` and the outside
  let Ah : (Fin m → Pt n) → Finset (Fin m) := fun ϕ =>
    (treeComp H ϕ c₀).filter (fun u => ϕ u ∈ B ∪ R) ∪
      (bdSet (B ∪ R) ϕ).filter (fun u => u ∉ H.comp c)
  let k₁ : (Fin m → Pt n) → EuclideanSpace ℂ X := fun ϕ =>
    if c₀ ∈ Ah ϕ then hfun (Ah ϕ) ϕ else 0
  have htc_sub : ∀ ϕ, treeComp H ϕ c₀ ⊆ H.comp c := fun ϕ =>
    (treeComp_subset_fixSet H ϕ c₀).trans ((fixSet_subset_comp H ϕ c₀).trans hcomp₀.le)
  have hAh_comp : ∀ ϕ, Ah ϕ ∩ H.comp c ⊆ treeComp H ϕ c₀ := fun ϕ u hu => by
    obtain ⟨huA, huc⟩ := Finset.mem_inter.mp hu
    rcases Finset.mem_union.mp huA with h | h
    · exact (Finset.mem_filter.mp h).1
    · exact absurd huc (Finset.mem_filter.mp h).2
  have hk₁det : ∀ ϕ ϕ', fixedData H ϕ c₀ = fixedData H ϕ' c₀ → outside H c ϕ = outside H c ϕ' →
      k₁ ϕ = k₁ ϕ' := by
    intro ϕ ϕ' hW ho
    have htc : treeComp H ϕ c₀ = treeComp H ϕ' c₀ := congrArg Prod.fst hW
    have hout := outside_eq_iff.mp ho
    have hAh : Ah ϕ = Ah ϕ' := by
      ext u
      simp only [Ah, Finset.mem_union, Finset.mem_filter, bdSet, Finset.mem_univ, true_and]
      by_cases hu : u ∈ treeComp H ϕ c₀
      · have hu' : u ∈ treeComp H ϕ' c₀ := htc ▸ hu
        have huc : u ∈ H.comp c := htc_sub ϕ hu
        rw [l410_eq_of_fixedData_eq hW hu]
        simp [hu, hu', huc]
      · have hu' : u ∉ treeComp H ϕ' c₀ := htc ▸ hu
        by_cases huc : u ∈ H.comp c
        · simp [hu, hu', huc]
        · simp [hu, hu', huc, hout u huc]
    simp only [k₁, hAh]
    by_cases hc : c₀ ∈ Ah ϕ'
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hne : (Ah ϕ' ∩ H.comp c).Nonempty := ⟨c₀, Finset.mem_inter.mpr ⟨hc, hc₀⟩⟩
      obtain ⟨G, ⟨G', hG'⟩, hGA⟩ := (mem_compCoef_of_nonempty hne).mp (hhfun (Ah ϕ'))
      set a := (Ah ϕ' ∩ H.comp c).min' hne
      have ha' : a ∈ treeComp H ϕ' c₀ := hAh_comp ϕ' (Finset.min'_mem _ hne)
      have ha : a ∈ treeComp H ϕ c₀ := htc ▸ ha'
      have e1 : treeComp H ϕ a = treeComp H ϕ' a := by
        rw [treeComp_eq_of_mem ha, treeComp_eq_of_mem ha', htc]
      have e2 : fixedData H ϕ a = fixedData H ϕ' a := by
        rw [fixedData_eq_of_mem ha, fixedData_eq_of_mem ha', hW]
      rw [hGA ϕ, hGA ϕ', hG' ϕ, hG' ϕ', e1, e2, ho]
    · rw [ite_eq_right hc, ite_eq_right hc]
  have hk₁fix : FixedFun H c c₀ k₁ := fixedFun_of_det hk₁det
  let k : (Fin m → Pt n) → EuclideanSpace ℂ X := fun ϕ =>
    if F ∩ H.comp c ⊆ treeComp H ϕ c₀ then k₁ ϕ else 0
  have hk : k ∈ compCoef H F c X := (mem_compCoef_of_nonempty hF).mpr ⟨k₁, hk₁fix, fun _ => rfl⟩
  have hkfix : FixedFun H c c₀ k := fixedFun_of_det fun ϕ ϕ' hW ho => by
    have htc : treeComp H ϕ c₀ = treeComp H ϕ' c₀ := congrArg Prod.fst hW
    simp only [k, htc, hk₁det ϕ ϕ' hW ho]
  have hkF : ∀ ϕ, k ϕ ≠ 0 → F ∩ H.comp c₀ ⊆ treeComp H ϕ c₀ := fun ϕ h => by
    rw [hcomp₀]
    by_contra hs
    exact h (by simp only [k]; rw [ite_eq_right hs])
  have hμ := condDist_nonneg (ℓ := ℓ) H B F
  -- on the old pattern, `g` is the cut of `k`
  have hagree : ∀ ϕ, 0 < condDist ℓ H B F ϕ →
      g ϕ = if ∀ a ∈ H.comp c, ϕ a ∈ R → a ∈ treeComp H ϕ c₀ then k ϕ else 0 := by
    intro ϕ hϕ
    have hbd : bdSet B ϕ = F := bdSet_eq_of_condDist_pos hϕ
    have hAiff : ∀ u, u ∈ bdSet (B ∪ R) ϕ ↔ ϕ u ∈ B ∨ ϕ u ∈ R := fun u => by simp [bdSet]
    have hFiff : ∀ u, u ∈ F ↔ ϕ u ∈ B := fun u => by rw [← hbd]; simp [bdSet]
    have hc₀A : c₀ ∈ bdSet (B ∪ R) ϕ ∩ H.comp c :=
      Finset.mem_inter.mpr ⟨(hAiff c₀).2 (Or.inl ((hFiff c₀).1 (Finset.mem_inter.mp hc₀F).1)),
        hc₀⟩
    have hne : (bdSet (B ∪ R) ϕ ∩ H.comp c).Nonempty := ⟨c₀, hc₀A⟩
    obtain ⟨G, -, hGA⟩ := (mem_compCoef_of_nonempty hne).mp (hhfun (bdSet (B ∪ R) ϕ))
    have ha'A := Finset.min'_mem _ hne
    rw [hgh ϕ, hGA ϕ]
    by_cases hFsub : F ∩ H.comp c ⊆ treeComp H ϕ c₀
    · by_cases hcut : ∀ a ∈ H.comp c, ϕ a ∈ R → a ∈ treeComp H ϕ c₀
      · -- the enlarged pattern is the one read off from the fixed data
        have hAsub : bdSet (B ∪ R) ϕ ∩ H.comp c ⊆ treeComp H ϕ c₀ := fun u hu => by
          obtain ⟨huA, huc⟩ := Finset.mem_inter.mp hu
          rcases (hAiff u).1 huA with hB' | hR'
          · exact hFsub (Finset.mem_inter.mpr ⟨(hFiff u).2 hB', huc⟩)
          · exact hcut u huc hR'
        have hAeq : Ah ϕ = bdSet (B ∪ R) ϕ := by
          ext u
          simp only [Ah, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · exact (hAiff u).2 (by simpa using h)
            · exact h
          · intro hu
            by_cases huc : u ∈ H.comp c
            · exact Or.inl ⟨hAsub (Finset.mem_inter.mpr ⟨hu, huc⟩),
                by simpa using (hAiff u).1 hu⟩
            · exact Or.inr ⟨hu, huc⟩
        have hc₀Ah : c₀ ∈ Ah ϕ := hAeq ▸ (Finset.mem_inter.mp hc₀A).1
        have hsub' := hAsub ha'A
        rw [ite_eq_left hcut]
        simp only [k, k₁]
        rw [ite_eq_left hFsub, ite_eq_left hc₀Ah, hAeq, hGA ϕ]
      · rw [ite_eq_right hcut]
        refine ite_eq_right fun hsub => hcut fun u huc hR' => ?_
        have hc₀t := hsub hc₀A
        rw [treeComp_eq_of_mem hc₀t]
        exact hsub (Finset.mem_inter.mpr ⟨(hAiff u).2 (Or.inr hR'), huc⟩)
    · have hk0 : k ϕ = 0 := by simp only [k]; rw [ite_eq_right hFsub]
      rw [hk0, ite_self]
      refine ite_eq_right fun hsub => hFsub fun u hu => ?_
      have hc₀t := hsub hc₀A
      rw [treeComp_eq_of_mem hc₀t]
      exact hsub (Finset.mem_inter.mpr ⟨(hAiff u).2 (Or.inl ((hFiff u).1
        (Finset.mem_inter.mp hu).1)), (Finset.mem_inter.mp hu).2⟩)
  -- the norms
  set ε : ℝ := 8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n with hε
  have hε0 : 0 ≤ ε := by positivity
  set cut : (Fin m → Pt n) → Prop := fun ϕ => ∀ a ∈ H.comp c, ϕ a ∈ R → a ∈ treeComp H ϕ c₀
  set P := ∑ ϕ, (if cut ϕ then condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 else 0) with hP
  set E := ∑ ϕ, (if ∃ a ∈ H.comp c, a ∉ treeComp H ϕ c₀ ∧ ϕ a ∈ R then
    condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 else 0) with hE
  have hiff : ∀ ϕ, ¬ cut ϕ ↔ ∃ a ∈ H.comp c, a ∉ treeComp H ϕ c₀ ∧ ϕ a ∈ R := fun ϕ => by
    simp only [cut, not_forall, exists_prop]
    exact ⟨fun ⟨a, ha, h1, h2⟩ => ⟨a, ha, h2, h1⟩, fun ⟨a, ha, h1, h2⟩ => ⟨a, ha, h2, h1⟩⟩
  have hwg : weightMap (condDist ℓ H B F) X g =
      weightMap (condDist ℓ H B F) X (fun ϕ => if cut ϕ then k ϕ else 0) :=
    weightMap_congr hμ hagree
  have hPn : ‖weightMap (condDist ℓ H B F) X g‖ ^ 2 = P := by
    rw [hwg, norm_sq_weightMap hμ]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    split_ifs <;> simp
  have hEn : ‖weightMap (condDist ℓ H B F) X g - weightMap (condDist ℓ H B F) X k‖ ^ 2 = E := by
    rw [hwg, ← map_sub, norm_sq_weightMap hμ]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    by_cases h : cut ϕ
    · rw [ite_eq_right ((hiff ϕ).not.mp (not_not.mpr h))]
      simp [h]
    · rw [ite_eq_left ((hiff ϕ).mp h)]
      simp [h]
  have hkn : ∑ ϕ, condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 = P + E := by
    rw [hP, hE, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    by_cases h : cut ϕ
    · rw [ite_eq_left h, ite_eq_right ((hiff ϕ).not.mp (not_not.mpr h)), add_zero]
    · rw [ite_eq_right h, ite_eq_left ((hiff ϕ).mp h), zero_add]
  have hEle : E ≤ ε * (P + E) := by
    rw [← hkn]
    exact sum_exists_hit_off_treeComp_le hn hℓ2 hℓn hB hR H hm F hc₀ hkfix hkF
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun ϕ _ => by
    split_ifs; exacts [mul_nonneg (hμ ϕ) (sq_nonneg _), le_rfl]
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun ϕ _ => by
    split_ifs; exacts [mul_nonneg (hμ ϕ) (sq_nonneg _), le_rfl]
  by_cases hsmall : ε ≤ 1 / 2
  · refine ⟨k, hk, ?_⟩
    rw [hEn, hPn]
    nlinarith
  · refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, sub_zero, hPn]
    nlinarith

/-! ### Components without an old boundary vertex: the space `K` and the cuts `Π₀`, `Π₁` -/

/-- `v` is the least vertex of its tree component, and that tree component meets `R`. -/
def TreeHitRep (H : AbsForest n m) (R : Finset (Pt n)) (ϕ : Fin m → Pt n) (v : Fin m) : Prop :=
  (∀ u ∈ treeComp H ϕ v, v ≤ u) ∧ ∃ u ∈ treeComp H ϕ v, ϕ u ∈ R

/-- **The space `K`** [WT26, proof of Lemma 4.10] of the component of `c`: sums of functions of
`W^fix_v` (and of the outside of the component) supported where `v` is the least vertex of its
tree component and that tree component meets `R`. -/
def hitCoef (H : AbsForest n m) (R : Finset (Pt n)) (c : Fin m) (X : Type) [Fintype X] :
    Submodule ℂ ((Fin m → Pt n) → EuclideanSpace ℂ X) :=
  Submodule.span ℂ {f | ∃ v ∈ H.comp c, ∃ g, FixedFun H c v g ∧
    ∀ ϕ, f ϕ = if TreeHitRep H R ϕ v then g ϕ else 0}

/-- **`Π₀`** [WT26, proof of Lemma 4.10]: no vertex of the component of `c` is placed in `R`. -/
def noHitProj (H : AbsForest n m) (R : Finset (Pt n)) (c : Fin m) (X : Type) [Fintype X] :
    EuclideanSpace ℂ ((Fin m → Pt n) × X) →L[ℂ] EuclideanSpace ℂ ((Fin m → Pt n) × X) :=
  diagProj fun p : (Fin m → Pt n) × X => ∀ u ∈ H.comp c, p.1 u ∉ R

/-- **`Π₁`** [WT26, proof of Lemma 4.10]: the vertices of the component of `c` placed in `R` form a
nonempty set inside one tree component. -/
def oneHitProj (H : AbsForest n m) (R : Finset (Pt n)) (c : Fin m) (X : Type) [Fintype X] :
    EuclideanSpace ℂ ((Fin m → Pt n) × X) →L[ℂ] EuclideanSpace ℂ ((Fin m → Pt n) × X) :=
  diagProj fun p : (Fin m → Pt n) × X =>
    (∃ u ∈ H.comp c, p.1 u ∈ R) ∧ ∃ v, ∀ u ∈ H.comp c, p.1 u ∈ R → u ∈ treeComp H p.1 v

/-- `TreeHitRep` is a function of the fixed data. -/
private theorem l410_fixedFun_ite_treeHitRep {H : AbsForest n m} {R : Finset (Pt n)} {c v : Fin m}
    {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : FixedFun H c v g) :
    FixedFun H c v (fun ϕ => if TreeHitRep H R ϕ v then g ϕ else 0) := by
  let Θ : FixedData n m → Prop := fun d =>
    (∀ u ∈ d.1, v ≤ u) ∧ ∃ u ∈ d.1, ∃ y ∈ R, d.2 u = some y
  have hΘ : ∀ ϕ, TreeHitRep H R ϕ v ↔ Θ (fixedData H ϕ v) := by
    intro ϕ
    refine and_congr Iff.rfl (exists_congr fun u => ?_)
    refine ⟨fun ⟨hu, hR⟩ => ⟨hu, ϕ u, hR, ?_⟩, fun ⟨hu, y, hy, he⟩ => ⟨hu, ?_⟩⟩
    · simp [fixedData, treeComp_subset_fixSet H ϕ v hu]
    · have hfix := treeComp_subset_fixSet H ϕ v hu
      simp only [fixedData, hfix, ite_true, Option.some.injEq] at he
      exact he ▸ hy
  obtain ⟨k, hk⟩ := FixedFun.smul_fixed hg (fun d _ => if Θ d then (1 : ℂ) else 0)
  refine ⟨k, fun ϕ => ?_⟩
  dsimp only at hk ⊢
  rw [← hk ϕ, hΘ ϕ]
  split_ifs <;> simp

/-- **`K ⊆ S`**: on an old pattern with `F ∩ U_c = ∅`. -/
theorem hitCoef_le_compCoef (H : AbsForest n m) (R : Finset (Pt n)) {F : Finset (Fin m)}
    {c : Fin m} (hF : F ∩ H.comp c = ∅) : hitCoef H R c X ≤ compCoef H F c X := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨v, hv, g, hg, hfg⟩
  have hne : ¬ (F ∩ H.comp c).Nonempty := by rw [hF]; exact Finset.not_nonempty_empty
  refine (mem_compCoef_of_not_nonempty hne).mpr ⟨fun u => if u = v then f else fun _ => 0,
    fun u => ?_, fun ϕ => ?_⟩
  · by_cases huv : u = v
    · subst huv
      simp only [ite_true]
      obtain ⟨k, hk⟩ := l410_fixedFun_ite_treeHitRep (R := R) hg
      dsimp only at hk
      exact ⟨k, fun ϕ => by rw [hfg ϕ, hk ϕ]⟩
    · simp only [huv, ite_false]
      exact FixedFun.zero H c u
  · rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (fun h => absurd hv h)]
    simp

/-- **`Π₀ K = 0`**. -/
theorem noHitProj_eq_zero_of_mem_hitCoef (H : AbsForest n m) (R : Finset (Pt n)) (c : Fin m)
    (μ : (Fin m → Pt n) → ℝ) {h : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hh : h ∈ (hitCoef H R c X).map (weightMap μ X)) : noHitProj H R c X h = 0 := by
  obtain ⟨k, hk, rfl⟩ := hh
  have hvan : ∀ ϕ, (∀ u ∈ H.comp c, ϕ u ∉ R) → k ϕ = 0 := by
    induction hk using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨v, hv, g, -, hfg⟩ := hf
      intro ϕ hϕ
      rw [hfg ϕ, ite_eq_right]
      rintro ⟨-, u, hu, hR⟩
      have hu' : u ∈ H.comp c := by
        have := fixSet_subset_comp H ϕ v (treeComp_subset_fixSet H ϕ v hu)
        rwa [comp_eq_of_mem hv] at this
      exact hϕ u hu' hR
    | zero => intro ϕ _; rfl
    | add f f' _ _ hf hf' => intro ϕ hϕ; simp [hf ϕ hϕ, hf' ϕ hϕ]
    | smul a f _ hf => intro ϕ hϕ; simp [hf ϕ hϕ]
  unfold noHitProj
  rw [diagProj_weightMap (fun ϕ => ∀ u ∈ H.comp c, ϕ u ∉ R)]
  convert map_zero (weightMap μ X) using 2
  funext ϕ
  split_ifs with h
  · exact hvan ϕ h
  · rfl

/-- The coefficient space of a component depends on the pattern only inside the component. -/
theorem compCoef_eq_of_inter_eq (H : AbsForest n m) {A A' : Finset (Fin m)} (c : Fin m)
    (h : A ∩ H.comp c = A' ∩ H.comp c) : compCoef H A c X = compCoef H A' c X := by
  unfold compCoef
  rw [h]

/-- **The elements of `K`** are sums `∑_{v ∈ U_c} 1[TreeHitRep v] g_v` with `g_v` functions of
`W^fix_v` and the outside. -/
theorem exists_hitCoef_repr {H : AbsForest n m} {R : Finset (Pt n)} {c : Fin m}
    {k : (Fin m → Pt n) → EuclideanSpace ℂ X} (hk : k ∈ hitCoef H R c X) :
    ∃ gv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X, (∀ v, FixedFun H c v (gv v)) ∧
      ∀ ϕ, k ϕ = ∑ v ∈ H.comp c, if TreeHitRep H R ϕ v then gv v ϕ else 0 := by
  induction hk using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v₀, hv₀, g, hg, hfg⟩ := hf
    refine ⟨fun v => if v = v₀ then g else fun _ => 0, fun v => ?_, fun ϕ => ?_⟩
    · by_cases hv : v = v₀
      · subst hv; simpa using hg
      · simp only [hv, ite_false]; exact FixedFun.zero H c v
    · rw [Finset.sum_eq_single v₀ (fun v _ hv => by simp [hv]) (fun h => absurd hv₀ h), hfg ϕ]
      simp
  | zero => exact ⟨fun _ _ => 0, fun v => FixedFun.zero H c v, fun ϕ => by simp⟩
  | add f f' _ _ hf hf' =>
    obtain ⟨gv, hgv, hf⟩ := hf
    obtain ⟨gv', hgv', hf'⟩ := hf'
    refine ⟨fun v => gv v + gv' v, fun v => FixedFun.add (hgv v) (hgv' v), fun ϕ => ?_⟩
    rw [Pi.add_apply, hf ϕ, hf' ϕ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  | smul a f _ hf =>
    obtain ⟨gv, hgv, hf⟩ := hf
    refine ⟨fun v ϕ => a • gv v ϕ, fun v => FixedFun.smul_fixed (hgv v) (fun _ _ => a),
      fun ϕ => ?_⟩
    rw [Pi.smul_apply, hf ϕ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp

/-- On an old pattern missing the component, the enlarged pattern of the component is the set of
`R`-hits. -/
private theorem l410_mem_bdSet_union_inter_iff {H : AbsForest n m} {B R : Finset (Pt n)}
    {F : Finset (Fin m)} {c : Fin m} (hF : F ∩ H.comp c = ∅) {ϕ : Fin m → Pt n}
    (hbd : bdSet B ϕ = F) (u : Fin m) :
    u ∈ bdSet (B ∪ R) ϕ ∩ H.comp c ↔ u ∈ H.comp c ∧ ϕ u ∈ R := by
  have hnoB : u ∈ H.comp c → ϕ u ∉ B := fun hu hB' => by
    have : u ∈ F ∩ H.comp c := Finset.mem_inter.mpr ⟨by rw [← hbd]; simp [bdSet, hB'], hu⟩
    rw [hF] at this
    exact absurd this (Finset.notMem_empty u)
  simp only [Finset.mem_inter, bdSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd h1 (hnoB h2)
    · exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr h2, h1⟩

/-- `TreeHitRep` read off from the fixed data of a vertex of the same tree component. -/
private theorem l410_treeHitRep_iff {H : AbsForest n m} {R : Finset (Pt n)} {ϕ : Fin m → Pt n}
    {a v : Fin m} (hva : v ∈ treeComp H ϕ a) :
    (v ∈ (fixedData H ϕ a).1 ∧ (∀ u ∈ (fixedData H ϕ a).1, v ≤ u) ∧
      ∃ u ∈ (fixedData H ϕ a).1, ∃ y ∈ R, (fixedData H ϕ a).2 u = some y) ↔
      TreeHitRep H R ϕ v := by
  have htc : treeComp H ϕ v = treeComp H ϕ a := treeComp_eq_of_mem hva
  change (v ∈ treeComp H ϕ a ∧ (∀ u ∈ treeComp H ϕ a, v ≤ u) ∧
    ∃ u ∈ treeComp H ϕ a, ∃ y ∈ R, (fixedData H ϕ a).2 u = some y) ↔ _
  unfold TreeHitRep
  rw [htc]
  refine ⟨fun ⟨_, h1, u, hu, y, hy, he⟩ => ⟨h1, u, hu, ?_⟩,
    fun ⟨h1, u, hu, hR'⟩ => ⟨hva, h1, u, hu, ϕ u, hR', ?_⟩⟩
  · have := treeComp_subset_fixSet H ϕ a hu
    simp only [fixedData, this, ite_true, Option.some.injEq] at he
    exact he ▸ hy
  · have := treeComp_subset_fixSet H ϕ a hu
    simp [fixedData, this]

/-- Distinct hit representatives have disjoint tree components. -/
private theorem l410_disjoint_treeComp_of_treeHitRep {H : AbsForest n m} {R : Finset (Pt n)}
    {ϕ : Fin m → Pt n} {w₁ w₂ : Fin m} (h₁ : TreeHitRep H R ϕ w₁) (h₂ : TreeHitRep H R ϕ w₂)
    (hne : w₁ ≠ w₂) : Disjoint (treeComp H ϕ w₁) (treeComp H ϕ w₂) := by
  refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => hne ?_
  have e : treeComp H ϕ w₁ = treeComp H ϕ w₂ :=
    (treeComp_eq_of_mem ha₁).symm.trans (treeComp_eq_of_mem ha₂)
  exact le_antisymm (h₁.1 w₂ (e ▸ mem_treeComp_self H ϕ w₂))
    (h₂.1 w₁ (e.symm ▸ mem_treeComp_self H ϕ w₁))

/-- Every vertex placed in `R` lies in the tree component of a hit representative. -/
private theorem l410_exists_treeHitRep {H : AbsForest n m} {R : Finset (Pt n)} {c : Fin m}
    {ϕ : Fin m → Pt n} {u : Fin m} (hu : u ∈ H.comp c) (hR : ϕ u ∈ R) :
    ∃ w ∈ H.comp c, TreeHitRep H R ϕ w ∧ u ∈ treeComp H ϕ w := by
  have hne : (treeComp H ϕ u).Nonempty := ⟨u, mem_treeComp_self H ϕ u⟩
  set w := (treeComp H ϕ u).min' hne with hwdef
  have hw : w ∈ treeComp H ϕ u := Finset.min'_mem _ hne
  have htc : treeComp H ϕ w = treeComp H ϕ u := treeComp_eq_of_mem hw
  have huc : H.comp u = H.comp c := comp_eq_of_mem hu
  have huw : u ∈ treeComp H ϕ w := by rw [htc]; exact mem_treeComp_self H ϕ u
  refine ⟨w, huc ▸ fixSet_subset_comp H ϕ u (treeComp_subset_fixSet H ϕ u hw),
    ⟨fun x hx => Finset.min'_le _ _ (htc ▸ hx), u, huw, hR⟩, huw⟩

/-- `‖f‖²` against a function of `W^fix_a` splits over a weld decomposition rooted at `a`. -/
private theorem l410_sum_weldDecomp_sq {H : AbsForest n m} {B : Finset (Pt n)}
    {F : Finset (Fin m)} {a : Fin m} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    {fv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X} (h : IsWeldDecomp ℓ H B F a f fv)
    (ψ : FixedData n m → (Fin m → Option (Pt n)) → ℝ) :
    ∑ ϕ, condDist ℓ H B F ϕ * ψ (fixedData H ϕ a) (outside H a ϕ) * ‖f ϕ‖ ^ 2 =
      ∑ v ∈ H.comp a, ∑ ϕ, condDist ℓ H B F ϕ * ψ (fixedData H ϕ a) (outside H a ϕ) *
        ‖fv v ϕ‖ ^ 2 := by
  have hμ := condDist_nonneg (ℓ := ℓ) H B F
  apply Complex.ofReal_injective
  push_cast
  have hinner : ∀ x : EuclideanSpace ℂ X, ((‖x‖ : ℂ) ^ 2) = ⟪x, x⟫_ℂ := fun x =>
    (inner_self_eq_norm_sq_to_K x).symm
  simp only [hinner]
  have hpt : ∀ ϕ, ((condDist ℓ H B F ϕ : ℝ) : ℂ) * (ψ (fixedData H ϕ a) (outside H a ϕ) : ℂ) *
      ⟪f ϕ, f ϕ⟫_ℂ = ∑ v ∈ H.comp a, ∑ w ∈ H.comp a, ((condDist ℓ H B F ϕ : ℝ) : ℂ) *
        (ψ (fixedData H ϕ a) (outside H a ϕ) : ℂ) * ⟪fv v ϕ, fv w ϕ⟫_ℂ := by
    intro ϕ
    rcases (hμ ϕ).lt_or_eq with hϕ | hϕ
    · rw [h.1 ϕ hϕ, sum_inner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [inner_sum, Finset.mul_sum]
    · simp [← hϕ]
  rw [Finset.sum_congr rfl fun ϕ _ => hpt ϕ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single v (fun w hw hwv => by
    have := weldDecomp_orthogonal h hv hw (Ne.symm hwv)
      (fun d o => ((ψ d o : ℝ) : ℂ))
    simpa only [mul_assoc] using this) (fun h' => absurd hv h')]

/-- Across the weld at the parent edge of `v ≠ a`, the root is not in the tree component of `v`. -/
private theorem l410_root_not_mem_treeComp {H : AbsForest n m} {ϕ : Fin m → Pt n} {a v : Fin m}
    (hv : v ∈ H.comp a) (hva : v ≠ a) (hw : CrossesWeld H ϕ a v) : a ∉ treeComp H ϕ v := by
  obtain ⟨p, hp, hp1, hp2⟩ := hw
  intro ha
  exact root_not_mem_desc hv hva
    ((mem_desc_iff_of_mem_treeComp hv hp ⟨hp1, hp2⟩ ha).2 (mem_desc_self hv))

/-- **[WT26, (70)]**: on an old pattern `F` with `F ∩ U_c = ∅`, a coefficient vector of the
component orthogonal to `K` has at most `ε_c ‖g‖²` (squared) outside `Π₀`.

Proof: `1 − Π₀ ≤ ∑_{a ∈ U_c} Q_a`, `Q_a = 1[ϕ(a) ∈ R]`. For each `a`, decompose `g = √μ f` by
Lemma 4.4 rooted at `a` (`lemma_4_4`, `F ∩ U_c = ∅`): `f = f_a + ∑_{v ≠ a} f_v`. `Q_a f_a` is a
function of `W^fix_a` vanishing unless the tree component of `a` meets `R`, so `√μ Q_a f_a ∈ K`
(represent it at the least vertex of `C^tree_a`, `fixedData_eq_of_mem`); with `g ⊥ K` and the
orthogonality of the decomposition after multiplication by the function `Q_a` of `W^fix_a`
(`weldDecomp_orthogonal`), `‖√μ Q_a f_a‖ = 0` and `‖Q_a g‖² = ∑_{v ≠ a} ‖√μ Q_a f_v‖²`. For
`v ≠ a` with `f_v ≠ 0` the edge to the parent of `v` is a weld, so `a ∉ C^tree_v`; if
`a ∈ S^fix_v` then `ϕ(a) ∈ V_weld` (`weld_of_mem_fixSet`), else `sum_ite_le_of_fixedFun` with
`lemma_4_3_point` gives `‖√μ Q_a f_v‖² ≤ 8|R|/N ‖√μ f_v‖²`; and `∑_v ‖√μ f_v‖² = ‖g‖²`. -/
theorem norm_sub_noHitProj_sq_le (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n)
    (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) {F : Finset (Fin m)} {c : Fin m}
    (hF : F ∩ H.comp c = ∅) {g : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hg : g ∈ (compCoef H F c X).map (weightMap (condDist ℓ H B F) X))
    (hgK : g ∈ ((hitCoef H R c X).map (weightMap (condDist ℓ H B F) X))ᗮ) :
    ‖g - noHitProj H R c X g‖ ^ 2 ≤ 8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n * ‖g‖ ^ 2 := by
  obtain ⟨f, hf, rfl⟩ := hg
  have hμ := condDist_nonneg (ℓ := ℓ) H B F
  -- one vertex
  have hper : ∀ a ∈ H.comp c, ∑ ϕ, (if ϕ a ∈ R then condDist ℓ H B F ϕ * ‖f ϕ‖ ^ 2 else 0) ≤
      8 * R.card / 2 ^ n * ∑ ϕ, condDist ℓ H B F ϕ * ‖f ϕ‖ ^ 2 := by
    intro a hac
    have hca : H.comp a = H.comp c := comp_eq_of_mem hac
    have hFa : Disjoint F (H.comp a) := by
      rw [hca]; exact Finset.disjoint_iff_inter_eq_empty.mpr hF
    have hfa : f ∈ compCoef H F a X := by rw [compCoef_congr hca]; exact hf
    obtain ⟨fv, hdec, -⟩ := lemma_4_4 (ℓ := ℓ) H B F a hFa hfa
    have hout : outside H a = outside H c := by
      funext ϕ v; simp only [outside, hca]
    let q : FixedData n m → (Fin m → Option (Pt n)) → ℝ := fun d _ =>
      if ∃ y ∈ R, d.2 a = some y then 1 else 0
    have hq : ∀ ϕ, q (fixedData H ϕ a) (outside H a ϕ) = if ϕ a ∈ R then 1 else 0 := by
      intro ϕ
      have hfa' : a ∈ fixSet H ϕ a := treeComp_subset_fixSet H ϕ a (mem_treeComp_self H ϕ a)
      simp [q, fixedData, hfa']
    -- the term at the root vanishes on `ϕ(a) ∈ R`, as `g ⊥ K`
    let Qa : (Fin m → Pt n) → EuclideanSpace ℂ X := fun ϕ => if ϕ a ∈ R then fv a ϕ else 0
    have hQaK : Qa ∈ hitCoef H R c X := by
      have hrepr : Qa = ∑ v ∈ H.comp c, (fun ϕ => if TreeHitRep H R ϕ v then
          (if a ∈ treeComp H ϕ v ∧ ϕ a ∈ R then fv a ϕ else 0) else 0) := by
        funext ϕ
        rw [Finset.sum_apply]
        by_cases haR : ϕ a ∈ R
        · obtain ⟨w, hwc, hw, haw⟩ := l410_exists_treeHitRep hac haR
          rw [Finset.sum_eq_single w (fun v hv hvw => ?_) (fun h' => absurd hwc h')]
          · simp [Qa, hw, haw, haR]
          · by_cases ht : TreeHitRep H R ϕ v
            · have hav : a ∉ treeComp H ϕ v := fun hav => Finset.disjoint_left.mp
                (l410_disjoint_treeComp_of_treeHitRep ht hw hvw) hav haw
              simp [ht, hav]
            · simp [ht]
        · simp [Qa, haR]
      rw [hrepr]
      refine Submodule.sum_mem _ fun v hv => Submodule.subset_span ⟨v, hv, _, ?_, fun ϕ => rfl⟩
      refine fixedFun_of_det fun ϕ ϕ' hW ho => ?_
      have htc : treeComp H ϕ v = treeComp H ϕ' v := congrArg Prod.fst hW
      by_cases hav : a ∈ treeComp H ϕ v
      · have hav' : a ∈ treeComp H ϕ' v := htc ▸ hav
        have e1 : ϕ a = ϕ' a := l410_eq_of_fixedData_eq hW hav
        have e2 : fixedData H ϕ a = fixedData H ϕ' a := by
          rw [fixedData_eq_of_mem hav, fixedData_eq_of_mem hav', hW]
        have e3 : fv a ϕ = fv a ϕ' :=
          (hdec.2.1 a (mem_comp_self H a)).apply_eq e2 (by rw [hout]; exact ho)
        simp only [hav, hav', e1, e3, true_and]
      · have hav' : a ∉ treeComp H ϕ' v := htc ▸ hav
        simp [hav, hav']
    have hA : ∑ ϕ, condDist ℓ H B F ϕ * (if ϕ a ∈ R then (1 : ℝ) else 0) * ‖fv a ϕ‖ ^ 2 = 0 := by
      have h0 : ⟪weightMap (condDist ℓ H B F) X f, weightMap (condDist ℓ H B F) X Qa⟫_ℂ = 0 :=
        Submodule.inner_left_of_mem_orthogonal (Submodule.mem_map_of_mem hQaK) hgK
      rw [inner_weightMap hμ] at h0
      have hexp : ∀ ϕ, ((condDist ℓ H B F ϕ : ℝ) : ℂ) * ⟪f ϕ, Qa ϕ⟫_ℂ = ∑ v ∈ H.comp a,
          ((condDist ℓ H B F ϕ : ℝ) : ℂ) * (((if ϕ a ∈ R then (1 : ℝ) else 0) : ℝ) : ℂ) *
            ⟪fv v ϕ, fv a ϕ⟫_ℂ := by
        intro ϕ
        rcases (hμ ϕ).lt_or_eq with hϕ | hϕ
        · rw [hdec.1 ϕ hϕ, sum_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases haR : ϕ a ∈ R
          · simp [Qa, haR]
          · simp [Qa, haR]
        · simp [← hϕ]
      rw [Finset.sum_congr rfl fun ϕ _ => hexp ϕ, Finset.sum_comm,
        Finset.sum_eq_single a (fun v hv hva => by
          have := weldDecomp_orthogonal hdec hv (mem_comp_self H a) hva
            (fun d o => ((q d o : ℝ) : ℂ))
          simpa only [hq, mul_assoc] using this) (fun h' => absurd (mem_comp_self H a) h')] at h0
      apply Complex.ofReal_injective
      push_cast
      rw [← h0]
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      rw [inner_self_eq_norm_sq_to_K]
      split_ifs <;> simp
    -- split over the decomposition
    have hsplit := l410_sum_weldDecomp_sq hdec q
    have hsplit1 := l410_sum_weldDecomp_sq hdec (fun _ _ => 1)
    simp only [hq, mul_one] at hsplit hsplit1
    have hC : ∀ v ∈ H.comp a, v ≠ a → ∑ ϕ, condDist ℓ H B F ϕ * (if ϕ a ∈ R then (1 : ℝ) else 0) *
        ‖fv v ϕ‖ ^ 2 ≤ 8 * R.card / 2 ^ n * ∑ ϕ, condDist ℓ H B F ϕ * ‖fv v ϕ‖ ^ 2 := by
      intro v hv hva
      have hva' : H.comp v = H.comp a := comp_eq_of_mem hv
      have hfh := sum_hit_off_treeComp_le hn hℓ2 hℓn hB hR H hm F hv (hdec.2.1 v hv)
        (fun ϕ _ => by rw [hva', hca, hF]; exact Finset.empty_subset _)
        (hva' ▸ mem_comp_self H a : a ∈ H.comp v)
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun ϕ _ => ?_)) hfh
      by_cases h0 : fv v ϕ = 0
      · simp [h0]
      · have hnt := l410_root_not_mem_treeComp hv hva (hdec.2.2.1 v hv hva ϕ h0)
        by_cases haR : ϕ a ∈ R <;> simp [haR, hnt]
    have hnonneg : ∀ v, 0 ≤ ∑ ϕ, condDist ℓ H B F ϕ * ‖fv v ϕ‖ ^ 2 := fun v =>
      Finset.sum_nonneg fun ϕ _ => mul_nonneg (hμ ϕ) (sq_nonneg _)
    have hc0 : (0 : ℝ) ≤ 8 * R.card / 2 ^ n := by positivity
    calc ∑ ϕ, (if ϕ a ∈ R then condDist ℓ H B F ϕ * ‖f ϕ‖ ^ 2 else 0)
        = ∑ ϕ, condDist ℓ H B F ϕ * (if ϕ a ∈ R then (1 : ℝ) else 0) * ‖f ϕ‖ ^ 2 :=
          Finset.sum_congr rfl fun ϕ _ => by split_ifs <;> simp
      _ = ∑ v ∈ H.comp a, ∑ ϕ, condDist ℓ H B F ϕ * (if ϕ a ∈ R then (1 : ℝ) else 0) *
            ‖fv v ϕ‖ ^ 2 := hsplit
      _ = ∑ v ∈ (H.comp a).erase a, ∑ ϕ, condDist ℓ H B F ϕ *
            (if ϕ a ∈ R then (1 : ℝ) else 0) * ‖fv v ϕ‖ ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (mem_comp_self H a), hA, zero_add]
      _ ≤ ∑ v ∈ (H.comp a).erase a, 8 * R.card / 2 ^ n *
            ∑ ϕ, condDist ℓ H B F ϕ * ‖fv v ϕ‖ ^ 2 :=
          Finset.sum_le_sum fun v hv => hC v (Finset.mem_of_mem_erase hv)
            (Finset.ne_of_mem_erase hv)
      _ ≤ ∑ v ∈ H.comp a, 8 * R.card / 2 ^ n * ∑ ϕ, condDist ℓ H B F ϕ * ‖fv v ϕ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun v _ _ => mul_nonneg hc0 (hnonneg v)
      _ = 8 * R.card / 2 ^ n * ∑ ϕ, condDist ℓ H B F ϕ * ‖f ϕ‖ ^ 2 := by
          rw [← Finset.mul_sum, hsplit1]
  -- union bound
  unfold noHitProj
  rw [diagProj_weightMap (fun ϕ => ∀ u ∈ H.comp c, ϕ u ∉ R), ← map_sub, norm_sq_weightMap hμ,
    norm_sq_weightMap hμ]
  calc _ ≤ ∑ ϕ, ∑ a ∈ H.comp c, (if ϕ a ∈ R then condDist ℓ H B F ϕ * ‖f ϕ‖ ^ 2 else 0) := by
        refine Finset.sum_le_sum fun ϕ _ => ?_
        simp only [Pi.sub_apply]
        by_cases h0 : ∀ u ∈ H.comp c, ϕ u ∉ R
        · rw [ite_eq_left h0, sub_self, norm_zero]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          exact Finset.sum_nonneg fun a _ => by
            split_ifs; exacts [mul_nonneg (hμ ϕ) (sq_nonneg _), le_rfl]
        · rw [ite_eq_right h0, sub_zero]
          push Not at h0
          obtain ⟨a, ha, haR⟩ := h0
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun a =>
            if ϕ a ∈ R then condDist ℓ H B F ϕ * ‖f ϕ‖ ^ 2 else 0)
            (fun b _ => by split_ifs; exacts [mul_nonneg (hμ ϕ) (sq_nonneg _), le_rfl]) ha)
          rw [ite_eq_left haR]
    _ = ∑ a ∈ H.comp c, ∑ ϕ, (if ϕ a ∈ R then condDist ℓ H B F ϕ * ‖f ϕ‖ ^ 2 else 0) :=
        Finset.sum_comm
    _ ≤ ∑ _a ∈ H.comp c, 8 * R.card / 2 ^ n * ∑ ϕ, condDist ℓ H B F ϕ * ‖f ϕ‖ ^ 2 :=
        Finset.sum_le_sum hper
    _ = 8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n * ∑ ϕ, condDist ℓ H B F ϕ * ‖f ϕ‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **[WT26, (71)]**: on an old pattern `F` with `F ∩ U_c = ∅`, a vector of `K` has at most
`4 ε_c ‖h‖²` (squared) outside `Π₁` (the paper: `2ε/(1 − ε)`; for `ε_c > 1/2` the bound is
trivial).

Proof: write `h = √μ ∑_v h_v` with `h_v = 1[TreeHitRep v] k_v(W^fix_v, outside)` (span induction).
At `ϕ`, the nonzero terms are indexed by the least vertices of the tree components meeting `R`;
with `k(ϕ)` their number, outside `Π₁` (and `Π₀`, where `h = 0`) `k ≥ 2`, and
`|h|² ≤ k ∑ |h_v|² ≤ 2 (k − 1) ∑ |h_v|²`. For `h_v ≠ 0`, `k − 1` is at most the number of vertices
`a ∈ U_c ∖ C^tree_v` with `ϕ(a) ∈ R`; given `W^fix_v` and the outside, each has probability at
most `8|R|/N` (`lemma_4_3_point` for `a ∉ S^fix_v`; `ϕ(a) ∈ V_weld` for
`a ∈ S^fix_v ∖ C^tree_v`), so `∑ μ (k − 1) |h_v|² ≤ ε_c ‖√μ h_v‖²` (`sum_ite_le_of_fixedFun`).
Hence `‖h − Π₁ h‖² ≤ 2 ε_c ∑_v ‖√μ h_v‖²`, and on `Π₁` only one term is nonzero, so
`‖h‖² ≥ ‖Π₁ h‖² = ∑_v ‖Π₁ √μ h_v‖² ≥ (1 − ε_c) ∑_v ‖√μ h_v‖²`. -/
theorem norm_sub_oneHitProj_sq_le (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n)
    (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) {F : Finset (Fin m)} {c : Fin m}
    (hF : F ∩ H.comp c = ∅) {h : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hh : h ∈ (hitCoef H R c X).map (weightMap (condDist ℓ H B F) X)) :
    ‖h - oneHitProj H R c X h‖ ^ 2 ≤
      4 * (8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n) * ‖h‖ ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := hh
  obtain ⟨gv, hgv, hkrep⟩ := exists_hitCoef_repr hk
  have hμ : ∀ ϕ, 0 ≤ condDist ℓ H B F ϕ := condDist_nonneg H B F
  set ε : ℝ := 8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n with hε
  have hε0 : 0 ≤ ε := by positivity
  set P1 : (Fin m → Pt n) → Prop := fun ϕ => (∃ u ∈ H.comp c, ϕ u ∈ R) ∧
    ∃ v, ∀ u ∈ H.comp c, ϕ u ∈ R → u ∈ treeComp H ϕ v with hP1def
  let hv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X := fun v ϕ =>
    if TreeHitRep H R ϕ v then gv v ϕ else 0
  have hvfix : ∀ v, FixedFun H c v (hv v) := fun v => l410_fixedFun_ite_treeHitRep (hgv v)
  have hvF : ∀ v ∈ H.comp c, ∀ ϕ, hv v ϕ ≠ 0 → F ∩ H.comp v ⊆ treeComp H ϕ v :=
    fun v hv' _ _ => by rw [comp_eq_of_mem hv', hF]; exact Finset.empty_subset _
  let N : Fin m → (Fin m → Pt n) → ℝ := fun v ϕ =>
    ∑ a ∈ H.comp c, if a ∉ treeComp H ϕ v ∧ ϕ a ∈ R then 1 else 0
  -- the set of hit representatives at `ϕ`
  let V : (Fin m → Pt n) → Finset (Fin m) := fun ϕ => (H.comp c).filter (TreeHitRep H R ϕ)
  have hkV : ∀ ϕ, k ϕ = ∑ v ∈ V ϕ, gv v ϕ := fun ϕ => by
    rw [hkrep ϕ, Finset.sum_filter]
  have hsumV : ∀ (ϕ : Fin m → Pt n) (w : Fin m → ℝ),
      ∑ v ∈ H.comp c, w v * ‖hv v ϕ‖ ^ 2 = ∑ v ∈ V ϕ, w v * ‖gv v ϕ‖ ^ 2 := fun ϕ w => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [hv]
    split_ifs <;> simp
  -- (b) on `Π₁` at most one representative
  have hV1 : ∀ ϕ, P1 ϕ → (V ϕ).card ≤ 1 := by
    rintro ϕ ⟨-, v₀, hv₀⟩
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
    obtain ⟨hw₁c, h₁⟩ := Finset.mem_filter.mp hw₁
    obtain ⟨hw₂c, h₂⟩ := Finset.mem_filter.mp hw₂
    by_contra hne
    obtain ⟨-, u₁, hu₁, hR₁⟩ := h₁
    obtain ⟨-, u₂, hu₂, hR₂⟩ := h₂
    have hc₁ : u₁ ∈ H.comp c := comp_eq_of_mem hw₁c ▸ fixSet_subset_comp H ϕ w₁
      (treeComp_subset_fixSet H ϕ w₁ hu₁)
    have hc₂ : u₂ ∈ H.comp c := comp_eq_of_mem hw₂c ▸ fixSet_subset_comp H ϕ w₂
      (treeComp_subset_fixSet H ϕ w₂ hu₂)
    have e₁ := (treeComp_eq_of_mem hu₁).symm.trans (treeComp_eq_of_mem (hv₀ u₁ hc₁ hR₁))
    have e₂ := (treeComp_eq_of_mem hu₂).symm.trans (treeComp_eq_of_mem (hv₀ u₂ hc₂ hR₂))
    exact Finset.disjoint_left.mp (l410_disjoint_treeComp_of_treeHitRep
      (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2 hne)
      (mem_treeComp_self H ϕ w₁) (e₂ ▸ e₁ ▸ mem_treeComp_self H ϕ w₁)
  have hb : ∀ ϕ, P1 ϕ → ‖k ϕ‖ ^ 2 = ∑ v ∈ H.comp c, ‖hv v ϕ‖ ^ 2 := by
    intro ϕ hϕ
    have h1 := hsumV ϕ (fun _ => 1)
    simp only [one_mul] at h1
    rw [h1, hkV ϕ]
    rcases (V ϕ).eq_empty_or_nonempty with he | ⟨v, hvV⟩
    · simp [he]
    · have hs : V ϕ = {v} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hvV, fun w hw => Finset.card_le_one.mp (hV1 ϕ hϕ) w hw v hvV⟩
      simp [hs]
  -- (c) a representative outside `Π₁` sees a hit outside its tree component
  have hc' : ∀ v ∈ H.comp c, ∀ ϕ, ¬ P1 ϕ → hv v ϕ ≠ 0 →
      ∃ a ∈ H.comp c, a ∉ treeComp H ϕ v ∧ ϕ a ∈ R := by
    intro v hvc ϕ hP hne
    have ht : TreeHitRep H R ϕ v := by by_contra ht; exact hne (by simp [hv, ht])
    by_contra hno
    push Not at hno
    obtain ⟨-, u, hu, hRu⟩ := ht
    exact hP ⟨⟨u, comp_eq_of_mem hvc ▸ fixSet_subset_comp H ϕ v
      (treeComp_subset_fixSet H ϕ v hu), hRu⟩, v, fun a ha haR => by
        by_contra hna; exact hno a ha hna haR⟩
  -- (a) outside `Π₁`
  have ha : ∀ ϕ, ¬ P1 ϕ → ‖k ϕ‖ ^ 2 ≤ 2 * ∑ v ∈ H.comp c, N v ϕ * ‖hv v ϕ‖ ^ 2 := by
    intro ϕ hP
    rw [hsumV ϕ (fun v => N v ϕ), hkV ϕ]
    by_cases hcard : (V ϕ).card ≤ 1
    · have he : V ϕ = ∅ := by
        rcases (V ϕ).eq_empty_or_nonempty with he | ⟨v, hvV⟩
        · exact he
        · exfalso
          obtain ⟨hvc, ht⟩ := Finset.mem_filter.mp hvV
          obtain ⟨-, u, hu, hRu⟩ := ht
          refine hP ⟨⟨u, comp_eq_of_mem hvc ▸ fixSet_subset_comp H ϕ v
            (treeComp_subset_fixSet H ϕ v hu), hRu⟩, v, fun a hac haR => ?_⟩
          obtain ⟨w, hwc, hw, haw⟩ := l410_exists_treeHitRep hac haR
          have hwv : w = v := Finset.card_le_one.mp hcard w
            (Finset.mem_filter.mpr ⟨hwc, hw⟩) v hvV
          exact hwv ▸ haw
      simp [he]
    · push Not at hcard
      have hNv : ∀ v ∈ V ϕ, ((V ϕ).card : ℝ) - 1 ≤ N v ϕ := by
        intro v hvV
        have hsub : ((V ϕ).erase v).biUnion (fun w => (treeComp H ϕ w).filter (fun a => ϕ a ∈ R))
            ⊆ (H.comp c).filter (fun a => a ∉ treeComp H ϕ v ∧ ϕ a ∈ R) := by
          intro a ha
          obtain ⟨w, hw, haw⟩ := Finset.mem_biUnion.mp ha
          obtain ⟨hwv, hwV⟩ := Finset.mem_erase.mp hw
          obtain ⟨hwc, hwt⟩ := Finset.mem_filter.mp hwV
          obtain ⟨hat, haR⟩ := Finset.mem_filter.mp haw
          refine Finset.mem_filter.mpr ⟨comp_eq_of_mem hwc ▸ fixSet_subset_comp H ϕ w
            (treeComp_subset_fixSet H ϕ w hat), fun hav => ?_, haR⟩
          exact Finset.disjoint_left.mp (l410_disjoint_treeComp_of_treeHitRep hwt
            (Finset.mem_filter.mp hvV).2 hwv) hat hav
        have hcardle : ((V ϕ).erase v).card ≤
            ((H.comp c).filter (fun a => a ∉ treeComp H ϕ v ∧ ϕ a ∈ R)).card := by
          refine le_trans (Finset.card_le_card_biUnion ?_ ?_) (Finset.card_le_card hsub)
          · intro w₁ hw₁ w₂ hw₂ hne
            exact Finset.disjoint_filter_filter (l410_disjoint_treeComp_of_treeHitRep
              (Finset.mem_filter.mp (Finset.mem_erase.mp hw₁).2).2
              (Finset.mem_filter.mp (Finset.mem_erase.mp hw₂).2).2 hne)
          · intro w hw
            obtain ⟨-, u, hu, hRu⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
            exact ⟨u, Finset.mem_filter.mpr ⟨hu, hRu⟩⟩
        have hNeq : N v ϕ = ((H.comp c).filter (fun a => a ∉ treeComp H ϕ v ∧ ϕ a ∈ R)).card := by
          simp only [N]
          rw [Finset.sum_boole]
        rw [hNeq, ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ (V ϕ).card),
          ← Finset.card_erase_of_mem hvV]
        exact_mod_cast hcardle
      calc ‖∑ v ∈ V ϕ, gv v ϕ‖ ^ 2 ≤ (∑ v ∈ V ϕ, ‖gv v ϕ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (V ϕ).card * ∑ v ∈ V ϕ, ‖gv v ϕ‖ ^ 2 := sq_sum_le_card_mul_sum_sq
        _ = ∑ v ∈ V ϕ, (V ϕ).card * ‖gv v ϕ‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ∑ v ∈ V ϕ, 2 * (N v ϕ * ‖gv v ϕ‖ ^ 2) := by
            refine Finset.sum_le_sum fun v hvV => ?_
            have h2 : (2 : ℝ) ≤ (V ϕ).card := by exact_mod_cast hcard
            have := hNv v hvV
            nlinarith [sq_nonneg ‖gv v ϕ‖]
        _ = 2 * ∑ v ∈ V ϕ, N v ϕ * ‖gv v ϕ‖ ^ 2 := by rw [Finset.mul_sum]
  -- the sums
  set S := ∑ v ∈ H.comp c, ∑ ϕ, condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun ϕ _ =>
    mul_nonneg (hμ ϕ) (sq_nonneg _)
  have hnorm : ‖weightMap (condDist ℓ H B F) X k‖ ^ 2 = ∑ ϕ, condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 :=
    norm_sq_weightMap hμ k
  have hdiffn : ‖weightMap (condDist ℓ H B F) X k - oneHitProj H R c X
      (weightMap (condDist ℓ H B F) X k)‖ ^ 2 =
      ∑ ϕ, (if P1 ϕ then 0 else condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2) := by
    unfold oneHitProj
    rw [diagProj_weightMap (fun ϕ => (∃ u ∈ H.comp c, ϕ u ∈ R) ∧
      ∃ v, ∀ u ∈ H.comp c, ϕ u ∈ R → u ∈ treeComp H ϕ v), ← map_sub, norm_sq_weightMap hμ]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    by_cases h : P1 ϕ
    · rw [ite_eq_left h]
      simp only [Pi.sub_apply]
      rw [ite_eq_left h, sub_self, norm_zero]
      simp
    · rw [ite_eq_right h]
      simp only [Pi.sub_apply]
      rw [ite_eq_right h, sub_zero]
  -- upper bound
  have hup : ∑ ϕ, (if P1 ϕ then 0 else condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2) ≤ 2 * ε * S := by
    calc ∑ ϕ, (if P1 ϕ then 0 else condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2)
        ≤ ∑ ϕ, 2 * ∑ v ∈ H.comp c, ∑ a ∈ H.comp c, (if a ∉ treeComp H ϕ v ∧ ϕ a ∈ R then
            condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2 else 0) := by
          refine Finset.sum_le_sum fun ϕ _ => ?_
          by_cases h : P1 ϕ
          · rw [ite_eq_left h]
            refine mul_nonneg zero_le_two (Finset.sum_nonneg fun v _ => Finset.sum_nonneg
              fun a _ => ?_)
            split_ifs; exacts [mul_nonneg (hμ ϕ) (sq_nonneg _), le_rfl]
          · rw [ite_eq_right h]
            have := mul_le_mul_of_nonneg_left (ha ϕ h) (hμ ϕ)
            refine this.trans (le_of_eq ?_)
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [N, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> ring
      _ = 2 * ∑ v ∈ H.comp c, ∑ a ∈ H.comp c, ∑ ϕ, (if a ∉ treeComp H ϕ v ∧ ϕ a ∈ R then
            condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2 else 0) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ ≤ 2 * ∑ v ∈ H.comp c, ∑ _a ∈ H.comp c,
            8 * R.card / 2 ^ n * ∑ ϕ, condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hvc => Finset.sum_le_sum
            fun a hac => ?_) zero_le_two
          exact sum_hit_off_treeComp_le hn hℓ2 hℓn hB hR H hm F hvc (hvfix v) (hvF v hvc)
            (comp_eq_of_mem hvc ▸ hac)
      _ = 2 * ε * S := by
          rw [hS, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, hε]
          ring
  -- lower bound
  have hlow : (1 - ε) * S ≤ ∑ ϕ, condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 := by
    have hv1 : ∀ v ∈ H.comp c, (1 - ε) * ∑ ϕ, condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2 ≤
        ∑ ϕ, (if P1 ϕ then condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2 else 0) := by
      intro v hvc
      have hex := sum_exists_hit_off_treeComp_le hn hℓ2 hℓn hB hR H hm F hvc (hvfix v) (hvF v hvc)
      have hsplit : ∑ ϕ, condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2 =
          ∑ ϕ, (if P1 ϕ then condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2 else 0) +
            ∑ ϕ, (if P1 ϕ then 0 else condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ϕ _ => by split_ifs <;> simp
      have hbad : ∑ ϕ, (if P1 ϕ then 0 else condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2) ≤
          ∑ ϕ, (if ∃ a ∈ H.comp c, a ∉ treeComp H ϕ v ∧ ϕ a ∈ R then
            condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2 else 0) := by
        refine Finset.sum_le_sum fun ϕ _ => ?_
        by_cases h : P1 ϕ
        · rw [ite_eq_left h]
          split_ifs; exacts [mul_nonneg (hμ ϕ) (sq_nonneg _), le_rfl]
        · rw [ite_eq_right h]
          by_cases h0 : hv v ϕ = 0
          · rw [h0, norm_zero]
            split_ifs <;> simp
          · rw [ite_eq_left (hc' v hvc ϕ h h0)]
      have hcomp : H.comp c = H.comp v := (comp_eq_of_mem hvc).symm
      linarith
    calc (1 - ε) * S = ∑ v ∈ H.comp c, (1 - ε) * ∑ ϕ, condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2 := by
          rw [hS, Finset.mul_sum]
      _ ≤ ∑ v ∈ H.comp c, ∑ ϕ, (if P1 ϕ then condDist ℓ H B F ϕ * ‖hv v ϕ‖ ^ 2 else 0) :=
          Finset.sum_le_sum hv1
      _ = ∑ ϕ, (if P1 ϕ then condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ϕ _ => ?_
          by_cases h : P1 ϕ
          · simp only [h, ite_true]
            rw [hb ϕ h, Finset.mul_sum]
          · simp [h]
      _ ≤ ∑ ϕ, condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 := Finset.sum_le_sum fun ϕ _ => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (hμ ϕ) (sq_nonneg _)
  rw [hdiffn, hnorm]
  by_cases hsmall : ε ≤ 1 / 2
  · nlinarith
  · have hle : ∑ ϕ, (if P1 ϕ then 0 else condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2) ≤
        ∑ ϕ, condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 := Finset.sum_le_sum fun ϕ _ => by
      split_ifs
      · exact mul_nonneg (hμ ϕ) (sq_nonneg _)
      · exact le_rfl
    have h0 : 0 ≤ ∑ ϕ, condDist ℓ H B F ϕ * ‖k ϕ‖ ^ 2 :=
      Finset.sum_nonneg fun ϕ _ => mul_nonneg (hμ ϕ) (sq_nonneg _)
    nlinarith

/-- **`Π₀ S + Π₁ K` satisfies the enlarged constraint** [WT26, proof of Lemma 4.10,
`S' = Π₀ S ⊕ Π₁ K`, first inclusion]: on an old pattern `F` with `F ∩ U_c = ∅`.

Proof: on the support of `condDist ℓ H B F` the enlarged pattern of `U_c` is the set of `R`-hits.
Glue: on enlarged patterns `A` with `A ∩ U_c = ∅` take the function `f` of `g = √μ f`
(`compCoef H A c X = compCoef H F c X`, both patterns miss `U_c`); on `A` with `A ∩ U_c ≠ ∅`
take `1[A ∩ U_c ⊆ C^tree_a] G(W^fix_a, outside)`, `a` the least vertex of `A ∩ U_c` and
`G(W, o) = ∑_v 1[v ∈ W.1, v least in W.1, W.1 meets R] k_v(W, o)` for `h = √μ ∑_v h_v`,
`h_v = 1[TreeHitRep v] k_v(W^fix_v, o)` (on `Π₁` only the term of the tree component of the hits
survives, and `W^fix_v = W^fix_a` there). -/
theorem noHitProj_add_oneHitProj_mem {B R : Finset (Pt n)} (H : AbsForest n m)
    {F : Finset (Fin m)} {c : Fin m} (hF : F ∩ H.comp c = ∅)
    {g h : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hg : g ∈ (compCoef H F c X).map (weightMap (condDist ℓ H B F) X))
    (hh : h ∈ (hitCoef H R c X).map (weightMap (condDist ℓ H B F) X)) :
    noHitProj H R c X g + oneHitProj H R c X h ∈
      (bdGlue (B ∪ R) (fun A => compCoef H A c X)).map (weightMap (condDist ℓ H B F) X) := by
  obtain ⟨f, hf, rfl⟩ := hg
  obtain ⟨k, hk, rfl⟩ := hh
  obtain ⟨gv, hgv, hkrep⟩ := exists_hitCoef_repr hk
  choose K hK using hgv
  let Θ : Fin m → FixedData n m → Prop := fun v d =>
    v ∈ d.1 ∧ (∀ u ∈ d.1, v ≤ u) ∧ ∃ u ∈ d.1, ∃ y ∈ R, d.2 u = some y
  let Gf : FixedData n m → (Fin m → Option (Pt n)) → EuclideanSpace ℂ X := fun d o =>
    ∑ v ∈ H.comp c, if Θ v d then K v d o else 0
  let gl : Finset (Fin m) → (Fin m → Pt n) → EuclideanSpace ℂ X := fun A =>
    if hA : (A ∩ H.comp c).Nonempty then fun ϕ =>
      if A ∩ H.comp c ⊆ treeComp H ϕ ((A ∩ H.comp c).min' hA) then
        Gf (fixedData H ϕ ((A ∩ H.comp c).min' hA)) (outside H c ϕ) else 0
    else f
  have hglmem : ∀ A, gl A ∈ compCoef H A c X := by
    intro A
    by_cases hA : (A ∩ H.comp c).Nonempty
    · rw [mem_compCoef_of_nonempty hA]
      refine ⟨fun ϕ => Gf (fixedData H ϕ ((A ∩ H.comp c).min' hA)) (outside H c ϕ),
        ⟨Gf, fun _ => rfl⟩, fun ϕ => ?_⟩
      simp only [gl]
      rw [dite_eq_left hA]
    · have hA' : A ∩ H.comp c = F ∩ H.comp c := by
        rw [hF]; exact Finset.not_nonempty_iff_eq_empty.mp hA
      have hgl : gl A = f := by simp only [gl]; rw [dite_eq_right hA]
      rw [hgl, compCoef_eq_of_inter_eq H c hA']
      exact hf
  refine ⟨fun ϕ => gl (bdSet (B ∪ R) ϕ) ϕ, ⟨gl, hglmem, fun _ => rfl⟩, ?_⟩
  unfold noHitProj oneHitProj
  rw [diagProj_weightMap (fun ϕ => ∀ u ∈ H.comp c, ϕ u ∉ R),
    diagProj_weightMap (fun ϕ => (∃ u ∈ H.comp c, ϕ u ∈ R) ∧
      ∃ v, ∀ u ∈ H.comp c, ϕ u ∈ R → u ∈ treeComp H ϕ v), ← map_add]
  refine weightMap_congr (condDist_nonneg H B F) fun ϕ hϕ => ?_
  have hbd : bdSet B ϕ = F := bdSet_eq_of_condDist_pos hϕ
  have hAc := l410_mem_bdSet_union_inter_iff (R := R) hF hbd
  simp only [Pi.add_apply]
  by_cases hP0 : ∀ u ∈ H.comp c, ϕ u ∉ R
  · have hA : ¬ (bdSet (B ∪ R) ϕ ∩ H.comp c).Nonempty := fun ⟨u, hu⟩ =>
      hP0 u ((hAc u).1 hu).1 ((hAc u).1 hu).2
    have hP1 : ¬ ((∃ u ∈ H.comp c, ϕ u ∈ R) ∧
        ∃ v, ∀ u ∈ H.comp c, ϕ u ∈ R → u ∈ treeComp H ϕ v) :=
      fun ⟨⟨u, hu, hR'⟩, _⟩ => hP0 u hu hR'
    simp only [gl]
    rw [dite_eq_right hA, ite_eq_left hP0, ite_eq_right hP1, add_zero]
  · have hA : (bdSet (B ∪ R) ϕ ∩ H.comp c).Nonempty := by
      push Not at hP0
      obtain ⟨u, hu, hR'⟩ := hP0
      exact ⟨u, (hAc u).2 ⟨hu, hR'⟩⟩
    have haA := Finset.min'_mem _ hA
    simp only [gl]
    rw [dite_eq_left hA, ite_eq_right hP0, zero_add]
    by_cases hsub : bdSet (B ∪ R) ϕ ∩ H.comp c ⊆
        treeComp H ϕ ((bdSet (B ∪ R) ϕ ∩ H.comp c).min' hA)
    · have hP1 : (∃ u ∈ H.comp c, ϕ u ∈ R) ∧
          ∃ v, ∀ u ∈ H.comp c, ϕ u ∈ R → u ∈ treeComp H ϕ v :=
        ⟨⟨_, ((hAc _).1 haA).1, ((hAc _).1 haA).2⟩, _, fun u hu hR' => hsub ((hAc u).2 ⟨hu, hR'⟩)⟩
      rw [ite_eq_left hsub, ite_eq_left hP1, hkrep ϕ]
      refine Finset.sum_congr rfl fun v hv => ?_
      by_cases hva : v ∈ treeComp H ϕ ((bdSet (B ∪ R) ϕ ∩ H.comp c).min' hA)
      · have hW := fixedData_eq_of_mem hva
        have hiff := l410_treeHitRep_iff (R := R) hva
        rw [hK v ϕ, hW]
        by_cases ht : TreeHitRep H R ϕ v
        · rw [ite_eq_left (hiff.2 ht), ite_eq_left ht]
        · rw [ite_eq_right (mt hiff.1 ht), ite_eq_right ht]
      · have hΘ : ¬ Θ v (fixedData H ϕ ((bdSet (B ∪ R) ϕ ∩ H.comp c).min' hA)) :=
          fun h => hva h.1
        have hT : ¬ TreeHitRep H R ϕ v := by
          rintro ⟨-, u, hu, hR'⟩
          have hvc : H.comp v = H.comp c := comp_eq_of_mem hv
          have huc : u ∈ H.comp c := hvc ▸ fixSet_subset_comp H ϕ v
            (treeComp_subset_fixSet H ϕ v hu)
          have hua := hsub ((hAc u).2 ⟨huc, hR'⟩)
          exact hva (((treeComp_eq_of_mem hu).symm.trans (treeComp_eq_of_mem hua)) ▸
            mem_treeComp_self H ϕ v)
        rw [ite_eq_right hΘ, ite_eq_right hT]
    · have hP1 : ¬ ((∃ u ∈ H.comp c, ϕ u ∈ R) ∧
          ∃ v, ∀ u ∈ H.comp c, ϕ u ∈ R → u ∈ treeComp H ϕ v) := fun ⟨_, v, hv⟩ =>
        hsub fun u hu => by
          obtain ⟨huc, hR'⟩ := (hAc u).1 hu
          have hav := hv _ ((hAc _).1 haA).1 ((hAc _).1 haA).2
          rw [treeComp_eq_of_mem hav]
          exact hv u huc hR'
      rw [ite_eq_right hsub, ite_eq_right hP1]

/-- **The enlarged constraint is `Π₀ S + Π₁ K`** [WT26, proof of Lemma 4.10,
`S' = Π₀ S ⊕ Π₁ K`, second inclusion]: on an old pattern `F` with `F ∩ U_c = ∅`.

Proof: on the support of `condDist ℓ H B F` the enlarged pattern of `U_c` is the set of `R`-hits.
For a glued function `x = √μ G`, `G(ϕ) = G_{bdSet (B ∪ R) ϕ}(ϕ)`: on `Π₀` the pattern of `U_c`
is empty and `G = ϕ ↦ G_{bdSet (B ∪ R) ϕ ∖ U_c}(ϕ) ∈ compCoef H F c X` (the index is a function of
the outside, `compCoef_smul_outside`); on `Π₁` with hit tree component `C^tree_v` (`v` least),
`G(ϕ) = κ_A(W^fix_v, outside)` with `A` the hits recorded in `W^fix_v` together with the outside
part of the pattern, so `h = √μ ∑_v 1[TreeHitRep v] κ_{A(W^fix_v, o)}(W^fix_v, o) ∈ K`; off
`Π₀ ∪ Π₁`, `G = 0`. -/
theorem exists_eq_noHitProj_add_oneHitProj {B R : Finset (Pt n)} (H : AbsForest n m)
    {F : Finset (Fin m)} {c : Fin m} (hF : F ∩ H.comp c = ∅)
    {x : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hx : x ∈ (bdGlue (B ∪ R) (fun A => compCoef H A c X)).map
      (weightMap (condDist ℓ H B F) X)) :
    ∃ g ∈ (compCoef H F c X).map (weightMap (condDist ℓ H B F) X),
      ∃ h ∈ (hitCoef H R c X).map (weightMap (condDist ℓ H B F) X),
        x = noHitProj H R c X g + oneHitProj H R c X h := by
  obtain ⟨g', ⟨hfun, hhfun, hgh⟩, rfl⟩ := hx
  -- the part of the enlarged pattern outside the component
  let Aout : (Fin m → Pt n) → Finset (Fin m) := fun ϕ =>
    (bdSet (B ∪ R) ϕ).filter (fun u => u ∉ H.comp c)
  have hAout : ∀ ϕ ψ : Fin m → Pt n, (∀ u ∉ H.comp c, ϕ u = ψ u) → Aout ϕ = Aout ψ := by
    intro ϕ ψ h
    ext u
    simp only [Aout, Finset.mem_filter, bdSet, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h u h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h u h2).symm ▸ h1, h2⟩⟩
  have hAout_inter : ∀ ϕ, Aout ϕ ∩ H.comp c = ∅ := fun ϕ => by
    ext u
    simp only [Aout, Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun ⟨⟨_, h1⟩, h2⟩ => h1 h2
  -- the `S` part
  let f₀ : (Fin m → Pt n) → EuclideanSpace ℂ X := fun ϕ => hfun (Aout ϕ) ϕ
  have hf₀ : f₀ ∈ compCoef H F c X := by
    have hsum : f₀ = ∑ A : Finset (Fin m),
        (fun ϕ => (if Aout ϕ = A then (1 : ℂ) else 0) • hfun A ϕ) := by
      funext ϕ
      rw [Finset.sum_apply, Finset.sum_eq_single (Aout ϕ) (fun A _ hA => by simp [Ne.symm hA])
        (by simp)]
      simp [f₀]
    rw [hsum]
    refine Submodule.sum_mem _ fun A _ => ?_
    by_cases hAc : A ∩ H.comp c = ∅
    · obtain ⟨θ, hθ⟩ := exists_fun_outside (H := H) (c := c)
        (fun ϕ => if Aout ϕ = A then (1 : ℂ) else 0) (fun ϕ ψ h => by
          simp only [hAout ϕ ψ h])
      have hmem : hfun A ∈ compCoef H F c X := by
        rw [← compCoef_eq_of_inter_eq H c (hAc.trans hF.symm)]
        exact hhfun A
      convert compCoef_smul_outside θ hmem using 1
      funext ϕ
      rw [hθ ϕ]
    · have h0 : (fun ϕ => (if Aout ϕ = A then (1 : ℂ) else 0) • hfun A ϕ) = 0 := by
        funext ϕ
        have : Aout ϕ ≠ A := fun h => hAc (h ▸ hAout_inter ϕ)
        simp [this]
      rw [h0]
      exact zero_mem _
  -- the `K` part
  let Av : Fin m → (Fin m → Pt n) → Finset (Fin m) := fun v ϕ =>
    (treeComp H ϕ v).filter (fun u => ϕ u ∈ B ∪ R) ∪ Aout ϕ
  let kv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X := fun v ϕ =>
    if TreeHitRep H R ϕ v then hfun (Av v ϕ) ϕ else 0
  have hkvfix : ∀ v ∈ H.comp c, FixedFun H c v (kv v) := by
    intro v hv
    have hvc : H.comp v = H.comp c := comp_eq_of_mem hv
    have htc_sub : ∀ ϕ, treeComp H ϕ v ⊆ H.comp c := fun ϕ =>
      (treeComp_subset_fixSet H ϕ v).trans ((fixSet_subset_comp H ϕ v).trans hvc.le)
    refine fixedFun_of_det fun ϕ ϕ' hW ho => ?_
    have htc : treeComp H ϕ v = treeComp H ϕ' v := congrArg Prod.fst hW
    have hout := outside_eq_iff.mp ho
    have hT : TreeHitRep H R ϕ v ↔ TreeHitRep H R ϕ' v := by
      rw [← l410_treeHitRep_iff (R := R) (mem_treeComp_self H ϕ v),
        ← l410_treeHitRep_iff (R := R) (mem_treeComp_self H ϕ' v), hW]
    have hAv : Av v ϕ = Av v ϕ' := by
      simp only [Av, hAout ϕ ϕ' hout]
      congr 1
      ext u
      simp only [Finset.mem_filter]
      by_cases hu : u ∈ treeComp H ϕ v
      · rw [l410_eq_of_fixedData_eq hW hu]
        simp [hu, htc ▸ hu]
      · have hu' : u ∉ treeComp H ϕ' v := htc ▸ hu
        simp [hu, hu']
    simp only [kv, hAv, hT]
    by_cases ht : TreeHitRep H R ϕ' v
    · rw [ite_eq_left ht, ite_eq_left ht]
      obtain ⟨-, u₀, hu₀, hR₀⟩ := ht
      have hu₀A : u₀ ∈ Av v ϕ' ∩ H.comp c := Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu₀, Finset.mem_union_right _ hR₀⟩),
          htc_sub ϕ' hu₀⟩
      have hne : (Av v ϕ' ∩ H.comp c).Nonempty := ⟨u₀, hu₀A⟩
      obtain ⟨G, ⟨G', hG'⟩, hGA⟩ := (mem_compCoef_of_nonempty hne).mp (hhfun (Av v ϕ'))
      have hsubv : Av v ϕ' ∩ H.comp c ⊆ treeComp H ϕ' v := fun u hu => by
        obtain ⟨huA, huc⟩ := Finset.mem_inter.mp hu
        rcases Finset.mem_union.mp huA with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact absurd huc (Finset.mem_filter.mp h).2
      have ha' := hsubv (Finset.min'_mem _ hne)
      have ha : (Av v ϕ' ∩ H.comp c).min' hne ∈ treeComp H ϕ v := htc ▸ ha'
      have e1 : treeComp H ϕ ((Av v ϕ' ∩ H.comp c).min' hne) =
          treeComp H ϕ' ((Av v ϕ' ∩ H.comp c).min' hne) := by
        rw [treeComp_eq_of_mem ha, treeComp_eq_of_mem ha', htc]
      have e2 : fixedData H ϕ ((Av v ϕ' ∩ H.comp c).min' hne) =
          fixedData H ϕ' ((Av v ϕ' ∩ H.comp c).min' hne) := by
        rw [fixedData_eq_of_mem ha, fixedData_eq_of_mem ha', hW]
      rw [hGA ϕ, hGA ϕ', hG' ϕ, hG' ϕ', e1, e2, ho]
    · rw [ite_eq_right ht, ite_eq_right ht]
  let k : (Fin m → Pt n) → EuclideanSpace ℂ X := fun ϕ => ∑ v ∈ H.comp c, kv v ϕ
  have hk : k ∈ hitCoef H R c X := by
    have hk' : k = ∑ v ∈ H.comp c, kv v := by
      funext ϕ; simp [k]
    rw [hk']
    refine Submodule.sum_mem _ fun v hv => Submodule.subset_span ⟨v, hv, kv v, hkvfix v hv,
      fun ϕ => ?_⟩
    simp only [kv]
    split_ifs <;> rfl
  refine ⟨_, Submodule.mem_map_of_mem hf₀, _, Submodule.mem_map_of_mem hk, ?_⟩
  unfold noHitProj oneHitProj
  rw [diagProj_weightMap (fun ϕ => ∀ u ∈ H.comp c, ϕ u ∉ R),
    diagProj_weightMap (fun ϕ => (∃ u ∈ H.comp c, ϕ u ∈ R) ∧
      ∃ v, ∀ u ∈ H.comp c, ϕ u ∈ R → u ∈ treeComp H ϕ v), ← map_add]
  refine weightMap_congr (condDist_nonneg H B F) fun ϕ hϕ => ?_
  have hbd : bdSet B ϕ = F := bdSet_eq_of_condDist_pos hϕ
  have hAc := l410_mem_bdSet_union_inter_iff (R := R) hF hbd
  simp only [Pi.add_apply]
  rw [hgh ϕ]
  by_cases hP0 : ∀ u ∈ H.comp c, ϕ u ∉ R
  · have hP1 : ¬ ((∃ u ∈ H.comp c, ϕ u ∈ R) ∧
        ∃ v, ∀ u ∈ H.comp c, ϕ u ∈ R → u ∈ treeComp H ϕ v) :=
      fun ⟨⟨u, hu, hR'⟩, _⟩ => hP0 u hu hR'
    have hAeq : bdSet (B ∪ R) ϕ = Aout ϕ := by
      ext u
      simp only [Aout, Finset.mem_filter]
      refine ⟨fun hu => ⟨hu, fun huc => ?_⟩, fun h => h.1⟩
      exact hP0 u huc ((hAc u).1 (Finset.mem_inter.mpr ⟨hu, huc⟩)).2
    rw [ite_eq_left hP0, ite_eq_right hP1, add_zero, hAeq]
  · rw [ite_eq_right hP0, zero_add]
    have hA : (bdSet (B ∪ R) ϕ ∩ H.comp c).Nonempty := by
      push Not at hP0
      obtain ⟨u, hu, hR'⟩ := hP0
      exact ⟨u, (hAc u).2 ⟨hu, hR'⟩⟩
    by_cases hP1 : (∃ u ∈ H.comp c, ϕ u ∈ R) ∧
        ∃ v, ∀ u ∈ H.comp c, ϕ u ∈ R → u ∈ treeComp H ϕ v
    · rw [ite_eq_left hP1]
      obtain ⟨⟨a, hac, haR⟩, v₀, hv₀⟩ := hP1
      have hav₀ := hv₀ a hac haR
      have hne : (treeComp H ϕ a).Nonempty := ⟨a, mem_treeComp_self H ϕ a⟩
      set w := (treeComp H ϕ a).min' hne with hw
      have hwa : w ∈ treeComp H ϕ a := Finset.min'_mem _ hne
      have htcw : treeComp H ϕ w = treeComp H ϕ a := treeComp_eq_of_mem hwa
      have hac' : H.comp a = H.comp c := comp_eq_of_mem hac
      have hwc : w ∈ H.comp c := hac' ▸ fixSet_subset_comp H ϕ a (treeComp_subset_fixSet H ϕ a hwa)
      have hhits : ∀ u ∈ H.comp c, ϕ u ∈ R → u ∈ treeComp H ϕ a := fun u hu hR' => by
        rw [treeComp_eq_of_mem hav₀]; exact hv₀ u hu hR'
      have hTw : TreeHitRep H R ϕ w :=
        ⟨fun u hu => Finset.min'_le _ _ (htcw ▸ hu), a, htcw ▸ mem_treeComp_self H ϕ a, haR⟩
      have huniq : ∀ v ∈ H.comp c, TreeHitRep H R ϕ v → v = w := by
        rintro v hv ⟨hmin, u, hu, hR'⟩
        have hvc : H.comp v = H.comp c := comp_eq_of_mem hv
        have huc : u ∈ H.comp c := hvc ▸ fixSet_subset_comp H ϕ v (treeComp_subset_fixSet H ϕ v hu)
        have hua := hhits u huc hR'
        have htv : treeComp H ϕ v = treeComp H ϕ a :=
          (treeComp_eq_of_mem hu).symm.trans (treeComp_eq_of_mem hua)
        refine le_antisymm (hmin w (htv ▸ hwa)) (Finset.min'_le _ _ (htv ▸ mem_treeComp_self H ϕ v))
      have hAveq : Av w ϕ = bdSet (B ∪ R) ϕ := by
        ext u
        simp only [Av, Aout, Finset.mem_union, Finset.mem_filter]
        by_cases huc : u ∈ H.comp c
        · have h1 : u ∈ bdSet (B ∪ R) ϕ ↔ ϕ u ∈ R := by
            have := hAc u
            simp only [Finset.mem_inter, huc, and_true, true_and] at this
            exact this
          rw [h1, htcw]
          constructor
          · rintro (⟨-, h⟩ | ⟨-, h⟩)
            · have := hAc u
              simp only [Finset.mem_inter, huc, and_true, true_and] at this
              exact this.1 (by simpa [bdSet] using h)
            · exact absurd huc h
          · intro hR'
            exact Or.inl ⟨hhits u huc hR', Or.inr hR'⟩
        · have hnt : u ∉ treeComp H ϕ w := fun h => huc (hac' ▸ fixSet_subset_comp H ϕ a
            (treeComp_subset_fixSet H ϕ a (htcw ▸ h)))
          simp [hnt, huc]
      simp only [k]
      rw [Finset.sum_eq_single w (fun v hv hvw => by
        simp only [kv]; exact ite_eq_right fun ht => hvw (huniq v hv ht)) (fun h => absurd hwc h)]
      simp only [kv]
      rw [ite_eq_left hTw, hAveq]
    · rw [ite_eq_right hP1]
      obtain ⟨G, -, hGA⟩ := (mem_compCoef_of_nonempty hA).mp (hhfun (bdSet (B ∪ R) ϕ))
      rw [hGA ϕ]
      refine ite_eq_right fun hsub => hP1 ⟨?_, _, fun u hu hR' => hsub ((hAc u).2 ⟨hu, hR'⟩)⟩
      obtain ⟨u, hu⟩ := hA
      exact ⟨u, ((hAc u).1 hu).1, ((hAc u).1 hu).2⟩

end

/-! From worker L410. -/

section
variable {n ℓ m : ℕ} {X : Type} [Fintype X]

/-- **[WT26, proof of Lemma 4.10], a component missing the old boundary, from `B` to `B ∪ R`**:
`f = g + h` with `h` the projection onto `K`, approximated by `Π₀ g + Π₁ h`
((70), (71); squared error at most `8 ε_c ‖f‖²`). -/
theorem exists_near_union_of_empty (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n)
    (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) {F : Finset (Fin m)} {c : Fin m}
    (hF : F ∩ H.comp c = ∅) {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ compCoef H F c X) :
    ∃ g ∈ bdGlue (B ∪ R) (fun A => compCoef H A c X),
      ‖weightMap (condDist ℓ H B F) X f - weightMap (condDist ℓ H B F) X g‖ ^ 2 ≤
        8 * (8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n) *
          ‖weightMap (condDist ℓ H B F) X f‖ ^ 2 := by
  set ε : ℝ := 8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n with hε
  have hε0 : 0 ≤ ε := by positivity
  set S := (compCoef H F c X).map (weightMap (condDist ℓ H B F) X)
  set K := (hitCoef H R c X).map (weightMap (condDist ℓ H B F) X)
  have hKS : K ≤ S := Submodule.map_mono (hitCoef_le_compCoef H R hF)
  set ξ := weightMap (condDist ℓ H B F) X f
  have hξ : ξ ∈ S := Submodule.mem_map_of_mem hf
  set h₀ := K.starProjection ξ
  set g₀ := ξ - h₀
  have hh₀ : h₀ ∈ K := K.starProjection_apply_mem ξ
  have hg₀ : g₀ ∈ S := S.sub_mem hξ (hKS hh₀)
  have hg₀K : g₀ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal ξ
  obtain ⟨g, hg, hη⟩ := noHitProj_add_oneHitProj_mem (B := B) H hF hg₀ hh₀
  refine ⟨g, hg, ?_⟩
  rw [hη]
  have e1 := norm_sub_noHitProj_sq_le hn hℓ2 hℓn hB hR H hm hF hg₀ hg₀K
  have e2 := norm_sub_oneHitProj_sq_le hn hℓ2 hℓn hB hR H hm hF hh₀
  have hdecomp : ξ - (noHitProj H R c X g₀ + oneHitProj H R c X h₀) =
      (g₀ - noHitProj H R c X g₀) + (h₀ - oneHitProj H R c X h₀) := by
    simp only [g₀]; abel
  have hpyth : ‖ξ‖ ^ 2 = ‖h₀‖ ^ 2 + ‖g₀‖ ^ 2 := by
    rw [K.norm_sq_eq_add_norm_sq_starProjection ξ, K.starProjection_orthogonal_val]
  rw [hdecomp]
  calc _ ≤ 2 * ‖g₀ - noHitProj H R c X g₀‖ ^ 2 + 2 * ‖h₀ - oneHitProj H R c X h₀‖ ^ 2 :=
        norm_sq_add_le_two_mul _ _
    _ ≤ 2 * (ε * ‖g₀‖ ^ 2) + 2 * (4 * ε * ‖h₀‖ ^ 2) := by gcongr
    _ ≤ 8 * ε * ‖ξ‖ ^ 2 := by
        rw [hpyth]
        nlinarith [mul_nonneg hε0 (sq_nonneg ‖g₀‖)]

/-- **[WT26, proof of Lemma 4.10], a component missing the old boundary, from `B ∪ R` to `B`**:
`x = Π₀ g + Π₁ h` with `g ⊥ K`, approximated by `g + h` (squared error at most `32 ε_c ‖x‖²`). -/
theorem exists_near_of_union_of_empty (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n)
    (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) {F : Finset (Fin m)} {c : Fin m}
    (hF : F ∩ H.comp c = ∅) {g : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hg : g ∈ bdGlue (B ∪ R) (fun A => compCoef H A c X)) :
    ∃ f ∈ compCoef H F c X,
      ‖weightMap (condDist ℓ H B F) X g - weightMap (condDist ℓ H B F) X f‖ ^ 2 ≤
        32 * (8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n) *
          ‖weightMap (condDist ℓ H B F) X g‖ ^ 2 := by
  set ε : ℝ := 8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n with hε
  have hε0 : 0 ≤ ε := by positivity
  set S := (compCoef H F c X).map (weightMap (condDist ℓ H B F) X)
  set K := (hitCoef H R c X).map (weightMap (condDist ℓ H B F) X)
  have hKS : K ≤ S := Submodule.map_mono (hitCoef_le_compCoef H R hF)
  set x := weightMap (condDist ℓ H B F) X g
  obtain ⟨g₁, hg₁, h, hh, hx⟩ :=
    exists_eq_noHitProj_add_oneHitProj H hF (Submodule.mem_map_of_mem hg (f := weightMap _ X))
  set g₀ := g₁ - K.starProjection g₁
  have hg₀ : g₀ ∈ S := S.sub_mem hg₁ (hKS (K.starProjection_apply_mem g₁))
  have hg₀K : g₀ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal g₁
  have hP0 : noHitProj H R c X g₀ = noHitProj H R c X g₁ := by
    simp only [g₀, map_sub,
      noHitProj_eq_zero_of_mem_hitCoef H R c _ (K.starProjection_apply_mem g₁), sub_zero]
  set y := g₀ + h
  have hy : y ∈ S := S.add_mem hg₀ (hKS hh)
  obtain ⟨f, hf, hfy⟩ := hy
  have e1 := norm_sub_noHitProj_sq_le hn hℓ2 hℓn hB hR H hm hF hg₀ hg₀K
  have e2 := norm_sub_oneHitProj_sq_le hn hℓ2 hℓn hB hR H hm hF hh
  have hdiff : y - x = (g₀ - noHitProj H R c X g₀) + (h - oneHitProj H R c X h) := by
    have hx' : x = noHitProj H R c X g₁ + oneHitProj H R c X h := hx
    rw [hx', ← hP0]; simp only [y]; abel
  have hpyth : ‖y‖ ^ 2 = ‖g₀‖ ^ 2 + ‖h‖ ^ 2 := by
    have h0 : ⟪g₀, h⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal hh hg₀K
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0, sq, sq]
  have hyx : ‖y - x‖ ^ 2 ≤ 8 * ε * ‖y‖ ^ 2 := by
    rw [hdiff]
    calc _ ≤ 2 * ‖g₀ - noHitProj H R c X g₀‖ ^ 2 + 2 * ‖h - oneHitProj H R c X h‖ ^ 2 :=
          norm_sq_add_le_two_mul _ _
      _ ≤ 2 * (ε * ‖g₀‖ ^ 2) + 2 * (4 * ε * ‖h‖ ^ 2) := by gcongr
      _ ≤ 8 * ε * ‖y‖ ^ 2 := by
          rw [hpyth]
          nlinarith [mul_nonneg hε0 (sq_nonneg ‖g₀‖)]
  by_cases hbig : 1 ≤ 32 * ε
  · refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, sub_zero]
    nlinarith [sq_nonneg ‖x‖]
  · refine ⟨f, hf, ?_⟩
    rw [hfy, norm_sub_rev]
    push Not at hbig
    have h1 : ‖y - x‖ ^ 2 ≤ (‖y‖ / 2) ^ 2 := by nlinarith [sq_nonneg ‖y‖]
    have h2 : ‖y - x‖ ≤ ‖y‖ / 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1
    have h3 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
    have h4 : ‖y‖ ≤ 2 * ‖x‖ := by linarith
    calc ‖y - x‖ ^ 2 ≤ 8 * ε * ‖y‖ ^ 2 := hyx
      _ ≤ 8 * ε * (2 * ‖x‖) ^ 2 := by gcongr
      _ = 32 * ε * ‖x‖ ^ 2 := by ring

/-- From a squared bound with a smaller constant to a norm bound. -/
theorem norm_le_sqrt_mul_of_sq_le {u : ℝ} {v : ℝ} {a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u ^ 2 ≤ a * v ^ 2) (hab : a ≤ b) : u ≤ Real.sqrt b * v := by
  have hb : u ^ 2 ≤ b * v ^ 2 := h.trans (by nlinarith [sq_nonneg v])
  rw [← Real.sqrt_sq hu, ← Real.sqrt_sq hv, ← Real.sqrt_mul' _ (sq_nonneg v)]
  exact Real.sqrt_le_sqrt hb

/-- **One component, from `B` to `B ∪ R`** [WT26, proof of Lemma 4.10]: `δ_c² ≤ 64 ε_c`. -/
theorem exists_near_bdCompSpace_union (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n)
    (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (c : Fin m)
    {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)} (hξ : ξ ∈ bdCompSpace ℓ H B c X) :
    ∃ η ∈ bdCompSpace ℓ H (B ∪ R) c X,
      ‖ξ - η‖ ^ 2 ≤ 512 * (R.card : ℝ) / 2 ^ n * (H.comp c).card * ‖ξ‖ ^ 2 := by
  set κ : ℝ := 512 * (R.card : ℝ) / 2 ^ n * (H.comp c).card with hκ
  have hε0 : 0 ≤ 8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n := by positivity
  have hεκ : 8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n = κ / 64 := by rw [hκ]; ring
  obtain ⟨η, hη, hle⟩ := approx_of_sectors (fun p : (Fin m → Pt n) × X => bdSet B p.1)
    (bdCompSpace ℓ H B c X) (bdCompSpace ℓ H (B ∪ R) c X) (ContinuousLinearMap.id ℂ _)
    (fun F ψ hψ => diagProj_bdSet_mem_bdCompSpace H (subset_refl B) c F hψ)
    (fun F ψ hψ => diagProj_bdSet_mem_bdCompSpace H Finset.subset_union_left c F hψ)
    (fun _ _ h => h) (Real.sqrt_nonneg κ) (fun F ψ hψ hs => by
      obtain ⟨f, hf, rfl⟩ := exists_eq_weightMap_condDist_compCoef H B c F hψ hs
      rw [ContinuousLinearMap.id_apply]
      by_cases hne : (F ∩ H.comp c).Nonempty
      · obtain ⟨g, hg, hle⟩ := exists_near_union_of_nonempty hn hℓ2 hℓn hB hR H hm hne hf
        refine ⟨_, weightMap_condDist_mem_bdCompSpace H Finset.subset_union_left c F hg, ?_⟩
        exact norm_le_sqrt_mul_of_sq_le (norm_nonneg _) (norm_nonneg _) hle (by linarith)
      · obtain ⟨g, hg, hle⟩ := exists_near_union_of_empty hn hℓ2 hℓn hB hR H hm
          (Finset.not_nonempty_iff_eq_empty.mp hne) hf
        refine ⟨_, weightMap_condDist_mem_bdCompSpace H Finset.subset_union_left c F hg, ?_⟩
        exact norm_le_sqrt_mul_of_sq_le (norm_nonneg _) (norm_nonneg _) hle (by linarith)) ξ hξ
  refine ⟨η, hη, ?_⟩
  rw [ContinuousLinearMap.id_apply] at hle
  calc ‖ξ - η‖ ^ 2 ≤ (Real.sqrt κ * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = κ * ‖ξ‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- **One component, from `B ∪ R` to `B`** [WT26, proof of Lemma 4.10]: `δ_c² ≤ 64 ε_c`. -/
theorem exists_near_bdCompSpace_of_union (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n)
    (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (c : Fin m)
    {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)} (hξ : ξ ∈ bdCompSpace ℓ H (B ∪ R) c X) :
    ∃ η ∈ bdCompSpace ℓ H B c X,
      ‖ξ - η‖ ^ 2 ≤ 512 * (R.card : ℝ) / 2 ^ n * (H.comp c).card * ‖ξ‖ ^ 2 := by
  set κ : ℝ := 512 * (R.card : ℝ) / 2 ^ n * (H.comp c).card with hκ
  have hε0 : 0 ≤ 8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n := by positivity
  have hεκ : 8 * ((H.comp c).card : ℝ) * R.card / 2 ^ n = κ / 64 := by rw [hκ]; ring
  obtain ⟨η, hη, hle⟩ := approx_of_sectors (fun p : (Fin m → Pt n) × X => bdSet B p.1)
    (bdCompSpace ℓ H (B ∪ R) c X) (bdCompSpace ℓ H B c X) (ContinuousLinearMap.id ℂ _)
    (fun F ψ hψ => diagProj_bdSet_mem_bdCompSpace H Finset.subset_union_left c F hψ)
    (fun F ψ hψ => diagProj_bdSet_mem_bdCompSpace H (subset_refl B) c F hψ)
    (fun _ _ h => h) (Real.sqrt_nonneg κ) (fun F ψ hψ hs => by
      obtain ⟨g, hg, rfl⟩ := exists_eq_weightMap_condDist H B (B ∪ R) c F hψ hs
      rw [ContinuousLinearMap.id_apply]
      by_cases hne : (F ∩ H.comp c).Nonempty
      · obtain ⟨f, hf, hle⟩ := exists_near_of_union_of_nonempty hn hℓ2 hℓn hB hR H hm hne hg
        refine ⟨_, weightMap_condDist_mem_bdCompSpace_of_compCoef H B c F hf, ?_⟩
        exact norm_le_sqrt_mul_of_sq_le (norm_nonneg _) (norm_nonneg _) hle (by linarith)
      · obtain ⟨f, hf, hle⟩ := exists_near_of_union_of_empty hn hℓ2 hℓn hB hR H hm
          (Finset.not_nonempty_iff_eq_empty.mp hne) hg
        refine ⟨_, weightMap_condDist_mem_bdCompSpace_of_compCoef H B c F hf, ?_⟩
        exact norm_le_sqrt_mul_of_sq_le (norm_nonneg _) (norm_nonneg _) hle (by linarith)) ξ hξ
  refine ⟨η, hη, ?_⟩
  rw [ContinuousLinearMap.id_apply] at hle
  calc ‖ξ - η‖ ^ 2 ≤ (Real.sqrt κ * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = κ * ‖ξ‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- **[WT26, proof of Lemma 4.10], the coefficient spaces of one forest, from `B` to `B ∪ R`**:
`‖P − P'‖² ≤ ∑_i 16 ε_i`-type bound, here `512 m |R| / N`. -/
theorem exists_near_iSup_coefSub_union (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n)
    (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n)
    {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)} (hξ : ξ ∈ ⨆ F, coefSub ℓ H B F X) :
    ∃ η ∈ ⨆ F, coefSub ℓ H (B ∪ R) F X,
      ‖ξ - η‖ ^ 2 ≤ 512 * (R.card : ℝ) / 2 ^ n * m * ‖ξ‖ ^ 2 :=
  exists_near_iSup_coefSub H B (B ∪ R) (by positivity)
    (fun c _ hξ => exists_near_bdCompSpace_union hn hℓ2 hℓn hB hR H hm c hξ) hξ

/-- **[WT26, proof of Lemma 4.10], the coefficient spaces of one forest, from `B ∪ R` to `B`**. -/
theorem exists_near_iSup_coefSub_of_union (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n)
    (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n)
    {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)} (hξ : ξ ∈ ⨆ F, coefSub ℓ H (B ∪ R) F X) :
    ∃ η ∈ ⨆ F, coefSub ℓ H B F X,
      ‖ξ - η‖ ^ 2 ≤ 512 * (R.card : ℝ) / 2 ^ n * m * ‖ξ‖ ^ 2 :=
  exists_near_iSup_coefSub H (B ∪ R) B (by positivity)
    (fun c _ hξ => exists_near_bdCompSpace_of_union hn hℓ2 hℓn hB hR H hm c hξ) hξ

end

/-! From worker L410. -/

section
variable {n ℓ m : ℕ} {X : Type} [Fintype X]

/-! ### Lifting to databases -/

/-- An element of `⨆_F dbMap_H(coefSub ℓ H B F X)` is `∑_F dbMap_H ζ_F` with
`ζ_F ∈ coefSub ℓ H B F X`. -/
private theorem l410_exists_sum_of_mem_iSup {H : AbsForest n m} {B : Finset (Pt n)}
    {v : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hv : v ∈ ⨆ F, (coefSub ℓ H B F X).map (dbMap ℓ H X : _ →ₗ[ℂ] _)) :
    ∃ ζ : Finset (Fin m) → EuclideanSpace ℂ ((Fin m → Pt n) × X),
      (∀ F, ζ F ∈ coefSub ℓ H B F X) ∧ v = ∑ F, dbMap ℓ H X (ζ F) := by
  refine Submodule.iSup_induction _ (motive := fun v => ∃ ζ : Finset (Fin m) →
      EuclideanSpace ℂ ((Fin m → Pt n) × X), (∀ F, ζ F ∈ coefSub ℓ H B F X) ∧
        v = ∑ F, dbMap ℓ H X (ζ F)) hv (fun F₀ w hw => ?_) ?_ fun w₁ w₂ h₁ h₂ => ?_
  · obtain ⟨ξ, hξ, rfl⟩ := hw
    refine ⟨fun F => if F = F₀ then ξ else 0, fun F => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact h ▸ hξ
      · exact zero_mem _
    · rw [Finset.sum_eq_single F₀ (fun F _ hF => by simp [hF]) (by simp)]
      simp
  · exact ⟨0, fun _ => zero_mem _, by simp⟩
  · obtain ⟨ζ₁, hζ₁, rfl⟩ := h₁
    obtain ⟨ζ₂, hζ₂, rfl⟩ := h₂
    exact ⟨ζ₁ + ζ₂, fun F => add_mem (hζ₁ F) (hζ₂ F), by simp [Finset.sum_add_distrib]⟩

/-- **[WT26, proof of Lemma 4.10], one shape** (bounded lifting, Lemma 4.5, and
Observation 4.2): if every coefficient vector of `H` for `B₁` is within `δ ‖ξ‖²` (squared) of the
coefficient vectors for `B₂`, then the part of a good vector for `B₁` on the databases of `H` is
within `2 δ ‖·‖²` of the good space for `B₂`. -/
theorem exists_near_shape (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B₁ B₂ : Finset (Pt n)}
    (hB₁ : IsBdSet n ℓ B₁) {t : ℕ} (H : AbsForest n m) (hH : H.records ≤ t)
    (hm : 8 * m * B₁.card ≤ 2 ^ n) (hm' : 64 * (n + 1) * m ^ 3 ≤ 2 ^ n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ ξ ∈ ⨆ F, coefSub ℓ H B₁ F X,
      ∃ η ∈ ⨆ F, coefSub ℓ H B₂ F X, ‖ξ - η‖ ^ 2 ≤ δ * ‖ξ‖ ^ 2)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B₁ t) :
    ∃ φ ∈ goodSpaceW X ℓ B₂ t,
      ‖diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ - φ‖ ^ 2 ≤
        2 * δ * ‖diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ‖ ^ 2 := by
  obtain ⟨ζ, hζ, hψζ⟩ := l410_exists_sum_of_mem_iSup (diagProj_shapeOf_mem_iSup_coefSub H hψ)
  obtain ⟨η, hη, hsum, hnorm⟩ := exists_aut_symm_coef H B₁ hζ
  choose ξ hξmem hξinj hξnorm _ using fun F => lemma_4_5_lift hn hℓ2 hℓn hB₁ H hm hm' F (hη F)
  have hξS : ∀ F, ξ F ∈ coefSub ℓ H B₁ F X := fun F => (Submodule.mem_inf.mp (hξmem F)).1
  have hf : ∑ F, ξ F ∈ ⨆ F, coefSub ℓ H B₁ F X :=
    Submodule.sum_mem _ fun F _ => Submodule.mem_iSup_of_mem F (hξS F)
  have hfnorm : ‖∑ F, ξ F‖ ^ 2 = ∑ F, ‖ξ F‖ ^ 2 :=
    norm_sum_sq_of_supportedOn_fiber (fun p : (Fin m → Pt n) × X => bdSet B₁ p.1) ξ
      fun F p hp => (coefSub_apply_ne_zero (hξS F) hp).1
  obtain ⟨y, hy, hfy⟩ := hC _ hf
  have hle : (⨆ F, coefSub ℓ H B₂ F X) ≤
      (goodSpaceW X ℓ B₂ t).comap (dbMap ℓ H X : _ →ₗ[ℂ] _) :=
    iSup_le fun F _ hξ' => dbMap_mem_goodSpaceW B₂ H hH F hξ'
  refine ⟨dbMap ℓ H X y, hle hy, ?_⟩
  have hψf : diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ =
      dbMap ℓ H X (∑ F, ξ F) := by
    rw [hψζ, ← hsum, map_sum]
    exact Finset.sum_congr rfl fun F _ => by rw [← hξinj F, dbMap_injProj]
  have hA : (0 : ℝ) ≤ (aut H).card := Nat.cast_nonneg _
  have hdb : ‖dbMap ℓ H X (∑ F, ξ F - y)‖ ^ 2 ≤ (aut H).card * ‖∑ F, ξ F - y‖ ^ 2 :=
    norm_dbMap_sq_le H _
  rw [hψf, ← map_sub]
  calc ‖dbMap ℓ H X (∑ F, ξ F - y)‖ ^ 2 ≤ (aut H).card * ‖∑ F, ξ F - y‖ ^ 2 := hdb
    _ ≤ (aut H).card * (δ * ‖∑ F, ξ F‖ ^ 2) := mul_le_mul_of_nonneg_left hfy hA
    _ = (aut H).card * δ * ∑ F, ‖ξ F‖ ^ 2 := by rw [hfnorm]; ring
    _ ≤ (aut H).card * δ * ∑ F, 2 * ‖η F‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => hξnorm F) (mul_nonneg hA hδ)
    _ = 2 * δ * ((aut H).card * ∑ F, ‖η F‖ ^ 2) := by rw [← Finset.mul_sum]; ring
    _ = 2 * δ * ‖dbMap ℓ H X (∑ F, ξ F)‖ ^ 2 := by rw [← hnorm, hsum, ← hψζ, hψf]

/-- Vectors supported on pairwise disjoint sets of databases (shapes). -/
private theorem l410_norm_sum_sq_shapes {ι : Type} [Fintype ι] {ms : ι → ℕ}
    (Hs : ∀ i, AbsForest n (ms i))
    (hdisj : ∀ i j, i ≠ j → ∀ I, ShapeOf ℓ (Hs i) I → ¬ ShapeOf ℓ (Hs j) I)
    (w : ι → EuclideanSpace ℂ (X × DbReg (regSize n ℓ)))
    (hw : ∀ i p, w i p ≠ 0 → ShapeOf ℓ (Hs i) p.2) :
    ‖∑ i, w i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  refine Operator.norm_sum_sq_eq_sum_norm_sq_of_inner_eq_zero w fun i k hik => ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hi : w i p = 0
  · simp [hi]
  · by_cases hk : w k p = 0
    · simp [hk]
    · exact absurd (hw k p hk) (hdisj i k hik p.2 (hw i p hi))

/-- **[WT26, proof of Lemma 4.10], all shapes**: under (56) for `B₁` and the lifting condition
of Lemma 4.5 at `2t` vertices, a coefficient-level bound `κ m` for every forest gives that every
vector of `G_{B₁}(t) ⊗ ℂ^X` is within `4 κ t ‖ψ‖²` (squared) of `G_{B₂}(t) ⊗ ℂ^X`. -/
theorem exists_near_goodSpaceW (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B₁ B₂ : Finset (Pt n)} (hB₁ : IsBdSet n ℓ B₁) {t : ℕ} (h1 : 16 * t * B₁.card ≤ 2 ^ n)
    (h2 : 512 * (n + 1) * t ^ 3 ≤ 2 ^ n) {κ : ℝ} (hκ : 0 ≤ κ)
    (hC : ∀ (m : ℕ) (H : AbsForest n m), 8 * m * B₁.card ≤ 2 ^ n →
      ∀ ξ ∈ ⨆ F, coefSub ℓ H B₁ F X,
        ∃ η ∈ ⨆ F, coefSub ℓ H B₂ F X, ‖ξ - η‖ ^ 2 ≤ κ * m * ‖ξ‖ ^ 2)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B₁ t) :
    ∃ φ ∈ goodSpaceW X ℓ B₂ t, ‖ψ - φ‖ ^ 2 ≤ 4 * κ * t * ‖ψ‖ ^ 2 := by
  obtain ⟨ι, _, ms, Hs, hrec, hdisj, hsum⟩ := exists_shape_decomp B₁ hψ
  set P : ι → EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) :=
    fun i => diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ (Hs i) p.2) with hP
  have hmle : ∀ i, ms i ≤ 2 * t := fun i => (Hs i).card_le_two_mul_records.trans (by
    have := hrec i; omega)
  have hmB : ∀ i, 8 * ms i * B₁.card ≤ 2 ^ n := fun i => by
    have : 8 * ms i * B₁.card ≤ 16 * t * B₁.card := by
      have := hmle i; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hm' : ∀ i, 64 * (n + 1) * ms i ^ 3 ≤ 2 ^ n := fun i => by
    have h3 : ms i ^ 3 ≤ (2 * t) ^ 3 := Nat.pow_le_pow_left (hmle i) 3
    have : 64 * (n + 1) * ms i ^ 3 ≤ 64 * (n + 1) * (2 * t) ^ 3 := Nat.mul_le_mul_left _ h3
    have e : 64 * (n + 1) * (2 * t) ^ 3 = 512 * (n + 1) * t ^ 3 := by ring
    omega
  choose φ hφ hφle using fun i => exists_near_shape hn hℓ2 hℓn hB₁ (Hs i) (hrec i) (hmB i)
    (hm' i) (δ := κ * ms i) (by positivity) (hC (ms i) (Hs i) (hmB i)) hψ
  have hsupp : ∀ i (v : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) p, P i v p ≠ 0 →
      ShapeOf ℓ (Hs i) p.2 := fun i v p h => by
    by_contra hs
    exact h (by rw [hP]; simp only [diagProj_apply, hs, ite_false])
  refine ⟨∑ i, P i (φ i), Submodule.sum_mem _ fun i _ =>
    diagProj_shape_mem_goodSpaceW B₂ t (Hs i) (hφ i), ?_⟩
  have hdiff : ψ - ∑ i, P i (φ i) = ∑ i, P i (ψ - φ i) := by
    conv_lhs => rw [hsum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (map_sub _ _ _).symm
  have hPP : ∀ i, P i (ψ - φ i) = P i (P i ψ - φ i) := fun i => by
    rw [map_sub, map_sub]
    congr 1
    ext p
    rw [hP]
    simp only [diagProj_apply]
    split_ifs <;> rfl
  rw [hdiff, l410_norm_sum_sq_shapes Hs hdisj _ fun i p h => hsupp i _ p h]
  have hψn : ‖ψ‖ ^ 2 = ∑ i, ‖P i ψ‖ ^ 2 := by
    conv_lhs => rw [hsum]
    exact l410_norm_sum_sq_shapes Hs hdisj _ fun i p h => hsupp i _ p h
  rw [hψn, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ‖P i (ψ - φ i)‖ ^ 2 = ‖P i (P i ψ - φ i)‖ ^ 2 := by rw [hPP]
    _ ≤ ‖P i ψ - φ i‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_diagProj_le _ _) 2
    _ ≤ 2 * (κ * ms i) * ‖P i ψ‖ ^ 2 := hφle i
    _ ≤ 4 * κ * t * ‖P i ψ‖ ^ 2 := by
        have : (ms i : ℝ) ≤ 2 * t := by exact_mod_cast hmle i
        have hn0 := sq_nonneg ‖P i ψ‖
        nlinarith [mul_nonneg hκ hn0]

/-- **[WT26, Lemma 4.10]** (boundary adjustment), the form used in `Good/ExactQuery`. -/
theorem norm_goodProjW_sub_union_le (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n) {t : ℕ}
    (h56 : 16 * t * (B ∪ R).card ≤ 2 ^ n) (hlift : 512 * (n + 1) * t ^ 3 ≤ 2 ^ n) :
    ‖goodProjW X ℓ B t - goodProjW X ℓ (B ∪ R) t‖ ≤
      128 * Real.sqrt ((t : ℝ) * R.card / 2 ^ n) := by
  have hBR : IsBdSet n ℓ (B ∪ R) :=
    ⟨hB.1.trans Finset.subset_union_left, Finset.union_subset hB.2 hR⟩
  have hcard : B.card ≤ (B ∪ R).card := Finset.card_le_card Finset.subset_union_left
  have h56B : 16 * t * B.card ≤ 2 ^ n := le_trans (Nat.mul_le_mul_left _ hcard) h56
  set κ : ℝ := 512 * (R.card : ℝ) / 2 ^ n with hκdef
  have hκ : 0 ≤ κ := by positivity
  have hdir1 : ∀ z ∈ goodSpaceW X ℓ B t, ∃ w ∈ goodSpaceW X ℓ (B ∪ R) t,
      ‖z - w‖ ≤ Real.sqrt (4 * κ * t) * ‖z‖ := fun z hz => by
    obtain ⟨w, hw, hle⟩ := exists_near_goodSpaceW hn hℓ2 hℓn hB h56B hlift hκ
      (fun _ H hm _ hξ => exists_near_iSup_coefSub_union hn hℓ2 hℓn hB hR H hm hξ) hz
    exact ⟨w, hw, norm_le_sqrt_mul_of_sq_le (norm_nonneg _) (norm_nonneg _) hle le_rfl⟩
  have hdir2 : ∀ z ∈ goodSpaceW X ℓ (B ∪ R) t, ∃ w ∈ goodSpaceW X ℓ B t,
      ‖z - w‖ ≤ Real.sqrt (4 * κ * t) * ‖z‖ := fun z hz => by
    obtain ⟨w, hw, hle⟩ := exists_near_goodSpaceW hn hℓ2 hℓn hBR h56 hlift hκ
      (fun m H hm _ hξ => exists_near_iSup_coefSub_of_union hn hℓ2 hℓn hB hR H
        (le_trans (Nat.mul_le_mul_left _ hcard) hm) hξ) hz
    exact ⟨w, hw, norm_le_sqrt_mul_of_sq_le (norm_nonneg _) (norm_nonneg _) hle le_rfl⟩
  refine (norm_starProjection_sub_le_of_near (goodSpaceW X ℓ B t) (goodSpaceW X ℓ (B ∪ R) t)
    (Real.sqrt_nonneg _) hdir1 hdir2).trans ?_
  have hx : 0 ≤ (t : ℝ) * R.card / 2 ^ n := by positivity
  rw [show (128 : ℝ) * Real.sqrt ((t : ℝ) * R.card / 2 ^ n) =
      Real.sqrt (128 ^ 2 * ((t : ℝ) * R.card / 2 ^ n)) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ?_
  have e : 4 * κ * t = 2048 * ((t : ℝ) * R.card / 2 ^ n) := by rw [hκdef]; ring
  rw [e]
  nlinarith

end

end QuantumQueryProblems.WeldedTrees.Good
