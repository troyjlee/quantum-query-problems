import QuantumQueryProblems.WeldedTrees.Good.Forest

/-!
# The good space (WT4)

[WT26, Section 4.1], second part: descriptions, canonical good vectors, the good space and its
projector, Observation 4.2, and the description of the good space by coefficient functions.

**Descriptions and good vectors** [WT26, (52)]. A description `D = (B, H, (u_i, w_i)_i)` (`Desc`)
consists of an abstract forest `H`, one representative `u_i` in each connected component
(`reps`), and fixed data `w_i`, given as the fixed data of a reference assignment `ϕ₀`
(`w_i = W^fix_{u_i}(ϕ₀)`; fixed data that no assignment has give no good assignment, so this
loses nothing). The boundary set `B` is a separate argument. An assignment `ϕ` is good for `D`
(`GoodAsg`) if `μ^{ref}(ϕ) > 0`, `W^fix_{u_i}(ϕ) = w_i` for every `i`,
`ϕ(U_i ∖ C^tree_{u_i}) ∩ B = ∅` for every `i`, and `ϕ` is injective. The canonical good vector is
`|g_D⟩ = ∑_{ϕ good} √(μ^{ref}(ϕ)) |I_ϕ⟩` (`goodVec`). A forest that cannot be placed has no good
assignment, so its good vectors are `0` (`goodVec_eq_zero`); the conditional distributions are
`0` on impossible events, so they give no nonzero vector either (`coefSub_eq_bot`).

**The good space** `G_B(t)` (`goodSpace ℓ B t`) is the span of the `|g_D⟩` with
`|E(H)| + |Dom(λ_H)| ≤ t`, and `Π^{good}_t(B)` (`goodProj`) its orthogonal projector;
`Π^{good}_t = Π^{good}_t(V_bd)`. With an algorithm register `X`, `Π^{good}_t(B) ⊗ 1` is the
projector `goodProjW` onto `goodSpaceW X ℓ B t`, the vectors whose slices `ψ(x, ·)` all lie in
`G_B(t)` (`goodProjW_slice`).

**Coefficient functions** [WT26, (54)–(55)]. For a forest `H` and a boundary pattern
`F = ⋃_i F^bd_i`, a coefficient function is a vector-valued function `f` of the assignments (the
algorithm register `X` is the vector space of values). The coefficient space of the component of
`c` (`compCoef`) is `S_{i,∅}`, the sums `∑_{u ∈ U_i} h_u(W^fix_u)`, if `F ∩ U_i = ∅`, and
`S_{i,F}`, the functions `1[F ∩ U_i ⊆ C^tree_{c'}] h(W^fix_{c'})` with `c'` the least element of
`F ∩ U_i`, otherwise. The functions `h` may also depend on the assignment outside `U_i` (this is
how the coefficients of the other components are kept, [WT26, proof of Lemma 4.4]); `coefS` is
the intersection over all components, which is `⊗_i S_{i,F_i} ⊗ ℂ^X`. A coefficient function is
represented by the vector `(ϕ, x) ↦ √(μ(ϕ)) f(ϕ)(x)` of `ℓ²(assignments × X)` with
`μ = condDist ℓ H B F` (`weightMap`), so the norm is `‖f‖_μ` of [WT26, (54)];
`coefSub ℓ H B F X` is the image of `coefS`. `injProj` is the injectivity projector `Π^{inj}`.

**Databases of assignments** [WT26, Observation 4.2]. `dbMap ℓ H X` sends `|ϕ, x⟩` to `|x, I_ϕ⟩`
for valid `ϕ` (positive reference weight and injective, `Valid`) and to `0` otherwise. Two valid
assignments give the same database exactly when they differ by an isomorphism of forests
(`isDbOf_iff_isIso`), so on vectors invariant under `Aut(H)` (`aut`), `dbMap` multiplies norms by
`√|Aut(H)|` (`observation_4_2`). Renaming by an automorphism maps the coefficient spaces to
each other (`rename_mem_coefSub`), and the good space is the span of the images
`dbMap(coefSub ℓ H B F X)` over the forests with at most `t` records and all boundary patterns
(`goodSpaceW_eq_iSup`, the description of `G_B(t)` by coefficient functions in
[WT26, Section 4.1]). The databases represented by non-isomorphic forests are disjoint, and the
good space splits along them (`diagProj_shape_mem_goodSpaceW`).

## Main statements

* `empty_mem_goodSpace`: the empty database is good; `goodSpace_mono`: monotone in `t`;
  `goodVec_supportedOn`, `goodProjW_comm_size`, `diagProj_size_comp_goodProjW`: compatibility with
  the size projectors; `algStep_mem_goodSpaceW`: algorithm steps preserve the good space.
* `crossProj_comp_goodProjW` [WT26, (53)]: `Π_Cross Π^{good}_t(B) = 0` for `V_bd ⊆ B`.
* `existsUnique_isDbOf`, `totalSize_of_isDbOf`, `isDbOf_iff_isIso`, `observation_4_2`,
  `diagProj_shape_mem_goodSpaceW` [WT26, Observation 4.2].
* `rename_mem_coefSub`, `goodSpaceW_eq_iSup`: the coefficient-space description.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! ### Descriptions and canonical good vectors -/

/-- **A description** `(H, (u_i, w_i)_i)` [WT26, Section 4.1]: a forest, one representative in
each connected component, and the fixed data `w_i = W^fix_{u_i}(ϕ₀)` of a reference assignment. -/
structure Desc (n : ℕ) where
  /-- The number of abstract vertices. -/
  m : ℕ
  /-- The abstract forest. -/
  H : AbsForest n m
  /-- The representatives `u_i`. -/
  reps : Finset (Fin m)
  reps_spec : ∀ u, ∃! r, r ∈ reps ∧ H.graph.Reachable u r
  /-- The reference assignment giving the fixed data `w_i`. -/
  ϕ₀ : Fin m → Pt n

/-- **A good assignment for `D`** [WT26, (52)]: positive reference weight, the prescribed fixed
data, only the chosen tree components meet `B`, and injective. -/
def GoodAsg (ℓ : ℕ) (B : Finset (Pt n)) (D : Desc n) (ϕ : Fin D.m → Pt n) : Prop :=
  0 < refWeight ℓ D.H ϕ ∧ (∀ r ∈ D.reps, fixedData D.H ϕ r = fixedData D.H D.ϕ₀ r) ∧
    (∀ r ∈ D.reps, ∀ v, D.H.graph.Reachable r v → v ∉ treeComp D.H ϕ r → ϕ v ∉ B) ∧
    Function.Injective ϕ

/-- **The canonical good vector** `|g_D⟩ = ∑_{ϕ good} √(μ^{ref}(ϕ)) |I_ϕ⟩` [WT26, Section 4.1]. -/
def goodVec (ℓ : ℕ) (B : Finset (Pt n)) (D : Desc n) : EuclideanSpace ℂ (DbReg (regSize n ℓ)) :=
  ∑ ϕ, if GoodAsg ℓ B D ϕ then ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) • dbVec ℓ D.H ϕ else 0

/-- **The good space** `G_B(t)` [WT26, Section 4.1]: the span of the canonical good vectors with at
most `t` records. -/
def goodSpace (ℓ : ℕ) (B : Finset (Pt n)) (t : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (DbReg (regSize n ℓ))) :=
  Submodule.span ℂ {z | ∃ D : Desc n, D.H.records ≤ t ∧ z = goodVec ℓ B D}

/-- **`Π^{good}_t(B)`** [WT26, Section 4.1]: the orthogonal projector onto `G_B(t)`. -/
def goodProj (ℓ : ℕ) (B : Finset (Pt n)) (t : ℕ) :
    EuclideanSpace ℂ (DbReg (regSize n ℓ)) →L[ℂ] EuclideanSpace ℂ (DbReg (regSize n ℓ)) :=
  (goodSpace ℓ B t).starProjection

/-- The slice `ψ(x, ·)` of a vector on `X × Y`, as a linear map. -/
def slice {X Y : Type*} [Fintype X] [Fintype Y] (x : X) :
    EuclideanSpace ℂ (X × Y) →ₗ[ℂ] EuclideanSpace ℂ Y where
  toFun ψ := WithLp.toLp 2 fun y => ψ (x, y)
  map_add' ψ φ := by ext y; simp
  map_smul' c ψ := by ext y; simp

/-- **`Ran(Π^{good}_t(B) ⊗ 1)`** with an algorithm register `X`: every slice lies in `G_B(t)`. -/
def goodSpaceW (X : Type) [Fintype X] (ℓ : ℕ) (B : Finset (Pt n)) (t : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) :=
  ⨅ x, (goodSpace ℓ B t).comap (slice x)

/-- **`Π^{good}_t(B) ⊗ 1`** with an algorithm register `X`. -/
def goodProjW (X : Type) [Fintype X] (ℓ : ℕ) (B : Finset (Pt n)) (t : ℕ) :
    EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ] EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) :=
  (goodSpaceW X ℓ B t).starProjection

/-! ### Databases of assignments, isomorphisms -/

variable {m m' : ℕ}

/-- A valid assignment: positive reference weight and injective. -/
def Valid (ℓ : ℕ) (H : AbsForest n m) (ϕ : Fin m → Pt n) : Prop :=
  0 < refWeight ℓ H ϕ ∧ Function.Injective ϕ

/-- **An isomorphism of abstract forests**: it preserves the colored edges and the labels. -/
def IsIso (H : AbsForest n m) (H' : AbsForest n m') (γ : Fin m ≃ Fin m') : Prop :=
  (∀ u α, H'.nb (γ u) α = (H.nb u α).map γ) ∧ ∀ u, H'.lab (γ u) = H.lab u

/-- **`Aut(H)`**: the color- and label-preserving automorphisms. -/
def aut (H : AbsForest n m) : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter (IsIso H H)

/-- The databases represented by `H`: `I = I_ϕ` for a valid assignment `ϕ`. -/
def ShapeOf (ℓ : ℕ) (H : AbsForest n m) (I : DbReg (regSize n ℓ)) : Prop :=
  ∃ ϕ, Valid ℓ H ϕ ∧ IsDbOf H ϕ I

/-- **From assignments to databases** [WT26, Observation 4.2]: `|ϕ, x⟩ ↦ |x, I_ϕ⟩` for valid `ϕ`,
`0` otherwise. -/
def dbMap (ℓ : ℕ) (H : AbsForest n m) (X : Type) [Fintype X] :
    EuclideanSpace ℂ ((Fin m → Pt n) × X) →L[ℂ] EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) :=
  LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin fun q p =>
    if Valid ℓ H p.1 ∧ p.2 = q.1 ∧ IsDbOf H p.1 q.2 then (1 : ℂ) else 0

/-! ### Coefficient functions -/

/-- The assignment outside the component of `c`. -/
def outside (H : AbsForest n m) (c : Fin m) (ϕ : Fin m → Pt n) : Fin m → Option (Pt n) :=
  fun v => if v ∈ H.comp c then none else some (ϕ v)

/-- `f` depends only on the fixed data `W^fix_u` and on the assignment outside the component of
`c`. -/
def FixedFun {X : Type} [Fintype X] (H : AbsForest n m) (c u : Fin m)
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) : Prop :=
  ∃ h : FixedData n m → (Fin m → Option (Pt n)) → EuclideanSpace ℂ X,
    ∀ ϕ, f ϕ = h (fixedData H ϕ u) (outside H c ϕ)

/-- **The coefficient space of the component of `c`** [WT26, (55)]: `S_{i,∅}` (sums over the
component of functions of the fixed data) if no vertex of the component is in `F`, and `S_{i,F}`
(a function of the fixed data of the least `c' ∈ F ∩ U_i`, vanishing unless `F ∩ U_i` lies in
the tree component of `c'`) otherwise; the coefficients of the other components are kept as an
arbitrary dependence on the assignment outside the component. -/
def compCoef (H : AbsForest n m) (F : Finset (Fin m)) (c : Fin m) (X : Type) [Fintype X] :
    Submodule ℂ ((Fin m → Pt n) → EuclideanSpace ℂ X) :=
  if h : (F ∩ H.comp c).Nonempty then
    Submodule.span ℂ {f | ∃ g, FixedFun H c ((F ∩ H.comp c).min' h) g ∧
      ∀ ϕ, f ϕ = if F ∩ H.comp c ⊆ treeComp H ϕ ((F ∩ H.comp c).min' h) then g ϕ else 0}
  else
    Submodule.span ℂ {f | ∃ g : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X,
      (∀ u, FixedFun H c u (g u)) ∧ ∀ ϕ, f ϕ = ∑ u ∈ H.comp c, g u ϕ}

/-- **The coefficient space** `S = ⊗_i S_{i,F^bd_i}` [WT26, Section 4.1], with values in `ℂ^X`. -/
def coefS (H : AbsForest n m) (F : Finset (Fin m)) (X : Type) [Fintype X] :
    Submodule ℂ ((Fin m → Pt n) → EuclideanSpace ℂ X) :=
  ⨅ c, compCoef H F c X

/-- **The weighted vector of a coefficient function**: `(ϕ, x) ↦ √(μ(ϕ)) f(ϕ)(x)`, so that its norm
is `‖f‖_μ` [WT26, (54)]. -/
def weightMap (μ : (Fin m → Pt n) → ℝ) (X : Type) [Fintype X] :
    ((Fin m → Pt n) → EuclideanSpace ℂ X) →ₗ[ℂ] EuclideanSpace ℂ ((Fin m → Pt n) × X) where
  toFun f := WithLp.toLp 2 fun p => ((Real.sqrt (μ p.1) : ℝ) : ℂ) * f p.1 p.2
  map_add' f g := by ext p; simp [mul_add]
  map_smul' c f := by ext p; simp [mul_left_comm]

/-- **The coefficient vectors** `{√μ f : f ∈ S}` for `μ = condDist ℓ H B F`. -/
def coefSub (ℓ : ℕ) (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m)) (X : Type)
    [Fintype X] : Submodule ℂ (EuclideanSpace ℂ ((Fin m → Pt n) × X)) :=
  (coefS H F X).map (weightMap (condDist ℓ H B F) X)

/-- **The injectivity projector** `Π^{inj}` [WT26, Section 4.1]. -/
def injProj (n m : ℕ) (X : Type) [Fintype X] :
    EuclideanSpace ℂ ((Fin m → Pt n) × X) →L[ℂ] EuclideanSpace ℂ ((Fin m → Pt n) × X) :=
  diagProj fun p => Function.Injective p.1

/-! ### Basic properties -/

variable {X : Type} [Fintype X]

/-- A good assignment has positive reference probability. -/
theorem refDist_pos_of_goodAsg {B : Finset (Pt n)} {D : Desc n} {ϕ : Fin D.m → Pt n}
    (h : GoodAsg ℓ B D ϕ) : 0 < refDist ℓ D.H ϕ := by
  sorry

/-- **An impossible description gives the zero vector**: if the forest cannot be placed, its good
vectors vanish. -/
theorem goodVec_eq_zero {B : Finset (Pt n)} {D : Desc n} (h : ∀ ϕ, refWeight ℓ D.H ϕ = 0) :
    goodVec ℓ B D = 0 := by
  sorry

/-- **No nonzero coefficient vector on an impossible boundary pattern**: if the conditional
distribution vanishes, so does the coefficient space. -/
theorem coefSub_eq_bot {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    (h : ∀ ϕ, condDist ℓ H B F ϕ = 0) : coefSub ℓ H B F X = ⊥ := by
  sorry

/-- **The empty database is good** [WT26, Section 4.1]. -/
theorem empty_mem_goodSpace (B : Finset (Pt n)) :
    EuclideanSpace.single (emptyD (regSize n ℓ)) (1 : ℂ) ∈ goodSpace ℓ B 0 := by
  sorry

/-- **Monotonicity in the record bound.** -/
theorem goodSpace_mono (B : Finset (Pt n)) {t t' : ℕ} (h : t ≤ t') :
    goodSpace ℓ B t ≤ goodSpace ℓ B t' := by
  sorry

/-- A canonical good vector is supported on the databases with exactly `|E(H)| + |Dom(λ_H)|`
records. -/
theorem goodVec_supportedOn (B : Finset (Pt n)) (D : Desc n) :
    SupportedOn (fun I : DbReg (regSize n ℓ) => totalSize I = D.H.records) (goodVec ℓ B D) := by
  sorry

/-- `Π^{good}_t(B) ⊗ 1` acts slicewise as `Π^{good}_t(B)`. -/
theorem goodProjW_slice (B : Finset (Pt n)) (t : ℕ) (ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)))
    (x : X) : slice x (goodProjW X ℓ B t ψ) = goodProj ℓ B t (slice x ψ) := by
  sorry

/-- **Compatibility with the size projectors**: `Π^{good}_t(B)` commutes with the projector onto
the databases with `r` records. -/
theorem goodProjW_comm_size (B : Finset (Pt n)) (t r : ℕ) :
    goodProjW X ℓ B t ∘L diagProj (fun p : X × DbReg (regSize n ℓ) => totalSize p.2 = r) =
      diagProj (fun p : X × DbReg (regSize n ℓ) => totalSize p.2 = r) ∘L goodProjW X ℓ B t := by
  sorry

/-- **The good space has at most `t` records.** -/
theorem diagProj_size_comp_goodProjW (B : Finset (Pt n)) (t : ℕ) :
    diagProj (fun p : X × DbReg (regSize n ℓ) => totalSize p.2 ≤ t) ∘L goodProjW X ℓ B t =
      goodProjW X ℓ B t := by
  sorry

/-- **Algorithm steps preserve the good space**: `U ⊗ 1` maps `Ran(Π^{good}_t(B) ⊗ 1)` into
itself. -/
theorem algStep_mem_goodSpaceW (B : Finset (Pt n)) (t : ℕ) (U : Matrix X X ℂ)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    algStep U ψ ∈ goodSpaceW X ℓ B t := by
  sorry

/-- **Good assignments do not cross** [WT26, (53)]: `Π_Cross Π^{good}_t(B) = 0` whenever
`V_bd ⊆ B`. -/
theorem crossProj_comp_goodProjW {W : Type} [Fintype W] [DecidableEq W] {B : Finset (Pt n)}
    (hB : bdPts n ℓ ⊆ B) (t : ℕ) : crossProj n ℓ W ∘L goodProjW (QB n W) ℓ B t = 0 := by
  sorry

/-! ### Observation 4.2 -/

/-- A valid assignment has a database `I_ϕ`. -/
theorem existsUnique_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ) :
    ∃! I : DbReg (regSize n ℓ), IsDbOf H ϕ I := by
  sorry

/-- The database of a valid assignment has `|E(H)| + |Dom(λ_H)|` records. -/
theorem totalSize_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) : totalSize I = H.records := by
  sorry

/-- **Valid assignments give the same database exactly when they differ by an isomorphism**
[WT26, proof of Observation 4.2]. -/
theorem isDbOf_iff_isIso {H : AbsForest n m} {H' : AbsForest n m'} {ϕ : Fin m → Pt n}
    {ϕ' : Fin m' → Pt n} (hϕ : Valid ℓ H ϕ) (hϕ' : Valid ℓ H' ϕ') {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf H ϕ I) :
    IsDbOf H' ϕ' I ↔ ∃ γ : Fin m ≃ Fin m', IsIso H H' γ ∧ ∀ u, ϕ' (γ u) = ϕ u := by
  sorry

/-- **[WT26, Observation 4.2]**: on vectors supported on valid assignments and invariant under
`Aut(H)`, the map to databases multiplies the squared norm by `|Aut(H)|`. So on that subspace
`dbMap / √|Aut(H)|` is an isometry, sending the normalized orbit sum
`(1/√|Aut(H)|) ∑_{γ ∈ Aut(H)} |ϕ ∘ γ⟩` to `|I_ϕ⟩`. -/
theorem observation_4_2 (H : AbsForest n m) (ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X))
    (hsupp : ∀ p, ξ p ≠ 0 → Valid ℓ H p.1)
    (hinv : ∀ γ ∈ aut H, ∀ ϕ x, ξ (ϕ ∘ γ, x) = ξ (ϕ, x)) :
    ‖dbMap ℓ H X ξ‖ ^ 2 = (aut H).card * ‖ξ‖ ^ 2 := by
  sorry

/-- **The good space splits along the forests** [WT26, Observation 4.2]: the projection onto the
databases represented by `H` preserves the good space (databases of non-isomorphic forests are
disjoint). -/
theorem diagProj_shape_mem_goodSpaceW (B : Finset (Pt n)) (t : ℕ) (H : AbsForest n m)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ ∈ goodSpaceW X ℓ B t := by
  sorry

/-- **Renaming preserves the coefficient spaces** [WT26, proof of Observation 4.2]: an
automorphism `γ` maps the coefficient vectors for the boundary pattern `F` to those for
`γ(F)`. -/
theorem rename_mem_coefSub (H : AbsForest n m) {γ : Equiv.Perm (Fin m)} (hγ : γ ∈ aut H)
    (B : Finset (Pt n)) (F : Finset (Fin m)) {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hξ : ξ ∈ coefSub ℓ H B F X) :
    (WithLp.toLp 2 fun p : (Fin m → Pt n) × X => ξ (p.1 ∘ γ, p.2)) ∈
      coefSub ℓ H B (F.map γ.toEmbedding) X := by
  sorry

/-- **The good space by coefficient functions** [WT26, Section 4.1]:
`G_B(t) ⊗ ℂ^X = Span{∑_{ϕ injective} √(μ(ϕ)) f(ϕ) ⊗ |I_ϕ⟩ : |E(H)| + |Dom(λ_H)| ≤ t, f ∈ S}`,
over all forests and boundary patterns. -/
theorem goodSpaceW_eq_iSup (B : Finset (Pt n)) (t : ℕ) :
    goodSpaceW X ℓ B t = ⨆ (m : ℕ) (H : AbsForest n m) (_ : H.records ≤ t) (F : Finset (Fin m)),
      (coefSub ℓ H B F X).map (dbMap ℓ H X : _ →ₗ[ℂ] _) := by
  sorry

end QuantumQueryProblems.WeldedTrees.Good
