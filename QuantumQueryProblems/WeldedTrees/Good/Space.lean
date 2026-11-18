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

Proof-side facts: the coefficient spaces are described without spans
(`mem_compCoef_of_not_nonempty`, `mem_compCoef_of_nonempty`), are modules over the functions of the
outside of the component (`compCoef_smul_outside`) and are stable under maps acting only outside it
(`compCoef_comp`); reference weights are invariant under isomorphisms (`refWeight_iso`).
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

/-- The inverse of an isomorphism of abstract forests is an isomorphism. -/
theorem IsIso.symm {H : AbsForest n m} {H' : AbsForest n m'} {γ : Fin m ≃ Fin m'}
    (hγ : IsIso H H' γ) : IsIso H' H γ.symm := by
  refine ⟨fun u α => ?_, fun u => ?_⟩
  · have h := hγ.1 (γ.symm u) α
    rw [Equiv.apply_symm_apply] at h
    rw [h, Option.map_map, Equiv.symm_comp_self, Option.map_id, id]
  · have h := hγ.2 (γ.symm u)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- An isomorphism maps an edge `u —α— v` to the edge `γ u —α— γ v`. -/
theorem IsIso.nb_apply {H : AbsForest n m} {H' : AbsForest n m'} {γ : Fin m ≃ Fin m'}
    (hγ : IsIso H H' γ) {u v : Fin m} {α : Color} (h : H.nb u α = some v) :
    H'.nb (γ u) α = some (γ v) := by
  rw [hγ.1, h, Option.map_some]

/-- The triple `(u, α, v)` with the smaller vertex first (the form used by `AbsForest.edges`). -/
private def db_orient {k : ℕ} (u : Fin k) (α : Color) (v : Fin k) : Fin k × Color × Fin k :=
  if u < v then (u, α, v) else (v, α, u)

private theorem db_orient_mem_edges {H : AbsForest n m} {H' : AbsForest n m'}
    {γ : Fin m ≃ Fin m'} (hγ : IsIso H H' γ) {p : Fin m × Color × Fin m} (hp : p ∈ H.edges) :
    db_orient (γ p.1) p.2.1 (γ p.2.2) ∈ H'.edges := by
  simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have h1 := IsIso.nb_apply hγ hp.1
  have hne : γ p.1 ≠ γ p.2.2 := fun h => (ne_of_lt hp.2) (γ.injective h)
  unfold db_orient
  split_ifs with hlt
  · exact ⟨h1, hlt⟩
  · exact ⟨H'.nb_symm _ _ _ h1, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩

private theorem db_orient_symm_orient {H : AbsForest n m} {γ : Fin m ≃ Fin m'}
    {p : Fin m × Color × Fin m} (hp : p ∈ H.edges) :
    (fun q : Fin m' × Color × Fin m' => db_orient (γ.symm q.1) q.2.1 (γ.symm q.2.2))
      (db_orient (γ p.1) p.2.1 (γ p.2.2)) = p := by
  simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨u, α, v⟩ := p
  have huv : u < v := hp.2
  unfold db_orient
  split_ifs <;> simp_all [not_lt.mpr huv.le]

/-- **Reference weights are invariant under isomorphisms.** -/
theorem refWeight_iso {H : AbsForest n m} {H' : AbsForest n m'} {γ : Fin m ≃ Fin m'}
    (hγ : IsIso H H' γ) (ϕ' : Fin m' → Pt n) : refWeight ℓ H' ϕ' = refWeight ℓ H (ϕ' ∘ γ) := by
  symm
  refine Finset.prod_nbij' (fun p => db_orient (γ p.1) p.2.1 (γ p.2.2))
    (fun q => db_orient (γ.symm q.1) q.2.1 (γ.symm q.2.2))
    (fun p hp => db_orient_mem_edges hγ hp) (fun q hq => db_orient_mem_edges (IsIso.symm hγ) hq)
    (fun p hp => db_orient_symm_orient hp) (fun q hq => ?_) (fun p _ => ?_)
  · have h := db_orient_symm_orient (γ := γ.symm) hq
    simpa only [Equiv.symm_symm] using h
  · obtain ⟨u, α, v⟩ := p
    simp only [Function.comp_apply, db_orient]
    split_ifs
    · rfl
    · exact kappa_symm _ _ _

theorem FixedFun.zero (H : AbsForest n m) (c u : Fin m) :
    FixedFun H c u (fun _ => (0 : EuclideanSpace ℂ X)) :=
  ⟨fun _ _ => 0, fun _ => rfl⟩

theorem FixedFun.add {H : AbsForest n m} {c u : Fin m}
    {f g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : FixedFun H c u f) (hg : FixedFun H c u g) :
    FixedFun H c u (f + g) := by
  obtain ⟨hf, hhf⟩ := hf
  obtain ⟨hg, hhg⟩ := hg
  exact ⟨fun d o => hf d o + hg d o, fun ϕ => by simp only [Pi.add_apply, hhf, hhg]⟩

theorem FixedFun.sum {H : AbsForest n m} {c u : Fin m} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : ∀ i ∈ s, FixedFun H c u (f i)) :
    FixedFun H c u (fun ϕ => ∑ i ∈ s, f i ϕ) := by
  choose! h hh using hf
  exact ⟨fun d o => ∑ i ∈ s, h i d o, fun ϕ => Finset.sum_congr rfl fun i hi => hh i hi ϕ⟩

/-- Multiplication by a function of the fixed data and the outside. -/
theorem FixedFun.smul_fixed {H : AbsForest n m} {c u : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : FixedFun H c u f)
    (θ : FixedData n m → (Fin m → Option (Pt n)) → ℂ) :
    FixedFun H c u (fun ϕ => θ (fixedData H ϕ u) (outside H c ϕ) • f ϕ) := by
  obtain ⟨h, hh⟩ := hf
  exact ⟨fun d o => θ d o • h d o, fun ϕ => by simp only [hh]⟩

/-- Composition with a map that fixes the component and acts on the outside through the outside. -/
theorem FixedFun.comp {H : AbsForest n m} {c u : Fin m} (hu : u ∈ H.comp c)
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : FixedFun H c u f)
    (ρ : (Fin m → Pt n) → Fin m → Pt n) (hρ1 : ∀ ϕ, ∀ v ∈ H.comp c, ρ ϕ v = ϕ v)
    (hρ2 : ∀ ϕ ψ, outside H c ϕ = outside H c ψ → outside H c (ρ ϕ) = outside H c (ρ ψ)) :
    FixedFun H c u (f ∘ ρ) := by
  obtain ⟨h, hh⟩ := hf
  -- the outside of `ρ ϕ` as a function of the outside of `ϕ`
  let g : (Fin m → Option (Pt n)) → Fin m → Option (Pt n) := fun o =>
    if ho : ∃ ψ, outside H c ψ = o then outside H c (ρ ho.choose) else o
  have hg : ∀ ϕ, g (outside H c ϕ) = outside H c (ρ ϕ) := by
    intro ϕ
    have ho : ∃ ψ, outside H c ψ = outside H c ϕ := ⟨ϕ, rfl⟩
    simp only [g, dite_eq_left ho]
    exact hρ2 _ _ ho.choose_spec
  have hW : ∀ ϕ, fixedData H (ρ ϕ) u = fixedData H ϕ u := by
    intro ϕ
    refine fixedData_congr fun v hv => hρ1 ϕ v ?_
    rwa [comp_eq_of_mem hu] at hv
  exact ⟨fun d o => h d (g o), fun ϕ => by simp only [Function.comp_apply, hh, hW, hg]⟩

/-- `S_{i,∅}` without the span: the generating set is a subspace. -/
theorem mem_compCoef_of_not_nonempty {H : AbsForest n m} {F : Finset (Fin m)} {c : Fin m}
    (hc : ¬ (F ∩ H.comp c).Nonempty) {f : (Fin m → Pt n) → EuclideanSpace ℂ X} :
    f ∈ compCoef H F c X ↔ ∃ g : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X,
      (∀ u, FixedFun H c u (g u)) ∧ ∀ ϕ, f ϕ = ∑ u ∈ H.comp c, g u ϕ := by
  rw [compCoef, dite_eq_right hc]
  refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨fun _ _ => 0, fun u => FixedFun.zero H c u, fun ϕ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨gf, hgf, hf⟩ := hf
    obtain ⟨gg, hgg, hg⟩ := hg
    refine ⟨fun u => gf u + gg u, fun u => FixedFun.add (hgf u) (hgg u), fun ϕ => ?_⟩
    simp only [Pi.add_apply, hf, hg, Finset.sum_add_distrib]
  | smul a f _ hf =>
    obtain ⟨gf, hgf, hf⟩ := hf
    refine ⟨fun u ϕ => a • gf u ϕ, fun u => FixedFun.smul_fixed (hgf u) (fun _ _ => a),
      fun ϕ => ?_⟩
    simp only [Pi.smul_apply, hf, Finset.smul_sum]

/-- `S_{i,F}` without the span: the generating set is a subspace. -/
theorem mem_compCoef_of_nonempty {H : AbsForest n m} {F : Finset (Fin m)} {c : Fin m}
    (hc : (F ∩ H.comp c).Nonempty) {f : (Fin m → Pt n) → EuclideanSpace ℂ X} :
    f ∈ compCoef H F c X ↔ ∃ g, FixedFun H c ((F ∩ H.comp c).min' hc) g ∧
      ∀ ϕ, f ϕ = if F ∩ H.comp c ⊆ treeComp H ϕ ((F ∩ H.comp c).min' hc) then g ϕ else 0 := by
  rw [compCoef, dite_eq_left hc]
  refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨fun _ => 0, FixedFun.zero H c _, fun ϕ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨gf, hgf, hf⟩ := hf
    obtain ⟨gg, hgg, hg⟩ := hg
    refine ⟨gf + gg, FixedFun.add hgf hgg, fun ϕ => ?_⟩
    simp only [Pi.add_apply, hf, hg]
    split_ifs <;> simp
  | smul a f _ hf =>
    obtain ⟨gf, hgf, hf⟩ := hf
    refine ⟨fun ϕ => a • gf ϕ, FixedFun.smul_fixed hgf (fun _ _ => a), fun ϕ => ?_⟩
    simp only [Pi.smul_apply, hf]
    split_ifs <;> simp

/-- **Coefficient spaces are modules over the functions of the outside.** -/
theorem compCoef_smul_outside {H : AbsForest n m} {F : Finset (Fin m)} {c : Fin m}
    (θ : (Fin m → Option (Pt n)) → ℂ) {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ compCoef H F c X) : (fun ϕ => θ (outside H c ϕ) • f ϕ) ∈ compCoef H F c X := by
  by_cases hc : (F ∩ H.comp c).Nonempty
  · rw [mem_compCoef_of_nonempty hc] at hf ⊢
    obtain ⟨g, hg, hfg⟩ := hf
    refine ⟨fun ϕ => θ (outside H c ϕ) • g ϕ, FixedFun.smul_fixed hg (fun _ o => θ o),
      fun ϕ => ?_⟩
    rw [hfg]
    split_ifs <;> simp
  · rw [mem_compCoef_of_not_nonempty hc] at hf ⊢
    obtain ⟨g, hg, hfg⟩ := hf
    refine ⟨fun u ϕ => θ (outside H c ϕ) • g u ϕ,
      fun u => FixedFun.smul_fixed (hg u) (fun _ o => θ o), fun ϕ => ?_⟩
    rw [hfg, Finset.smul_sum]

/-- **Coefficient spaces are stable under maps acting on the outside only** (for example pinning
coordinates outside the component). -/
theorem compCoef_comp {H : AbsForest n m} {F : Finset (Fin m)} {c : Fin m}
    (ρ : (Fin m → Pt n) → Fin m → Pt n) (hρ1 : ∀ ϕ, ∀ v ∈ H.comp c, ρ ϕ v = ϕ v)
    (hρ2 : ∀ ϕ ψ, outside H c ϕ = outside H c ψ → outside H c (ρ ϕ) = outside H c (ρ ψ))
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ compCoef H F c X) :
    f ∘ ρ ∈ compCoef H F c X := by
  by_cases hc : (F ∩ H.comp c).Nonempty
  · rw [mem_compCoef_of_nonempty hc] at hf ⊢
    obtain ⟨g, hg, hfg⟩ := hf
    have hmem : (F ∩ H.comp c).min' hc ∈ H.comp c :=
      (Finset.mem_inter.mp (Finset.min'_mem _ hc)).2
    refine ⟨g ∘ ρ, FixedFun.comp hmem hg ρ hρ1 hρ2, fun ϕ => ?_⟩
    have hT : treeComp H (ρ ϕ) ((F ∩ H.comp c).min' hc) =
        treeComp H ϕ ((F ∩ H.comp c).min' hc) := by
      refine congrArg Prod.fst (fixedData_congr fun v hv => hρ1 ϕ v ?_)
      rwa [comp_eq_of_mem hmem] at hv
    simp only [Function.comp_apply, hfg, hT]
  · rw [mem_compCoef_of_not_nonempty hc] at hf ⊢
    obtain ⟨g, hg, hfg⟩ := hf
    refine ⟨fun u => if u ∈ H.comp c then g u ∘ ρ else fun _ => 0, fun u => ?_, fun ϕ => ?_⟩
    · by_cases hu : u ∈ H.comp c
      · simp only [hu, ite_true]
        exact FixedFun.comp hu (hg u) ρ hρ1 hρ2
      · simp only [hu]
        exact FixedFun.zero H c u
    · simp only [Function.comp_apply, hfg]
      exact Finset.sum_congr rfl fun u hu => by simp [hu]

private theorem basic_refWeight_nonneg (H : AbsForest n m) (ϕ : Fin m → Pt n) :
    0 ≤ refWeight ℓ H ϕ :=
  Finset.prod_nonneg fun _ _ => kappa_nonneg _ _ _

/-- A good assignment has positive reference probability. -/
theorem refDist_pos_of_goodAsg {B : Finset (Pt n)} {D : Desc n} {ϕ : Fin D.m → Pt n}
    (h : GoodAsg ℓ B D ϕ) : 0 < refDist ℓ D.H ϕ :=
  div_pos h.1 (lt_of_lt_of_le h.1
    (Finset.single_le_sum (fun ψ _ => basic_refWeight_nonneg D.H ψ) (Finset.mem_univ ϕ)))

/-- **An impossible description gives the zero vector**: if the forest cannot be placed, its good
vectors vanish. -/
theorem goodVec_eq_zero {B : Finset (Pt n)} {D : Desc n} (h : ∀ ϕ, refWeight ℓ D.H ϕ = 0) :
    goodVec ℓ B D = 0 :=
  Finset.sum_eq_zero fun ϕ _ => by simp [GoodAsg, h ϕ]

/-- **No nonzero coefficient vector on an impossible boundary pattern**: if the conditional
distribution vanishes, so does the coefficient space. -/
theorem coefSub_eq_bot {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    (h : ∀ ϕ, condDist ℓ H B F ϕ = 0) : coefSub ℓ H B F X = ⊥ := by
  refine eq_bot_iff.mpr fun ξ hξ => ?_
  obtain ⟨f, _, rfl⟩ := Submodule.mem_map.mp hξ
  refine (Submodule.mem_bot ℂ).mpr ?_
  ext p
  simp [weightMap, h]

/-- The forest with no vertices. -/
private abbrev basic_emptyForest (n : ℕ) : AbsForest n 0 where
  nb := Fin.elim0
  nb_symm u := u.elim0
  nb_irrefl u := u.elim0
  nb_simple u := u.elim0
  acyclic := SimpleGraph.IsAcyclic.of_subsingleton
  lab := Fin.elim0
  lab_inj u := u.elim0
  recorded u := u.elim0

/-- The description with no vertices. -/
private abbrev basic_emptyDesc (n : ℕ) : Desc n where
  m := 0
  H := basic_emptyForest n
  reps := ∅
  reps_spec u := u.elim0
  ϕ₀ := Fin.elim0

/-- **The empty database is good** [WT26, Section 4.1]. -/
theorem empty_mem_goodSpace (B : Finset (Pt n)) :
    EuclideanSpace.single (emptyD (regSize n ℓ)) (1 : ℂ) ∈ goodSpace ℓ B 0 := by
  have hrec : (basic_emptyDesc n).H.records = 0 := by
    simp [AbsForest.records, AbsForest.numEdges, AbsForest.numLabels, AbsForest.edges]
  have hw : ∀ ϕ, refWeight ℓ (basic_emptyDesc n).H ϕ = 1 := fun ϕ => by
    simp [refWeight, AbsForest.edges]
  have hdb : ∀ ϕ (I : DbReg (regSize n ℓ)), IsDbOf (basic_emptyDesc n).H ϕ I ↔
      I = emptyD (regSize n ℓ) := by
    intro ϕ I
    have hl : labRecs (basic_emptyDesc n).H ϕ = ∅ := by simp [labRecs]
    have he : ∀ b : EdgeClass ℓ, edgeRecs (basic_emptyDesc n).H ϕ b = ∅ := by
      simp [edgeRecs]
    simp only [IsDbOf, hl, he]
    constructor
    · rintro ⟨h0, hb⟩
      funext j
      cases j with
      | none => exact Database.ext h0
      | some b => exact Database.ext (hb b)
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩
  have hgood : ∀ ϕ, GoodAsg ℓ B (basic_emptyDesc n) ϕ := fun ϕ =>
    ⟨by rw [hw]; exact one_pos, fun r hr => absurd hr (Finset.notMem_empty r),
      fun r hr => absurd hr (Finset.notMem_empty r), fun a => a.elim0⟩
  have hvec : goodVec ℓ B (basic_emptyDesc n) =
      EuclideanSpace.single (emptyD (regSize n ℓ)) 1 := by
    simp [goodVec, hgood, refDist, hw, dbVec, hdb]
  exact Submodule.subset_span ⟨basic_emptyDesc n, hrec.le, hvec.symm⟩

/-- **Monotonicity in the record bound.** -/
theorem goodSpace_mono (B : Finset (Pt n)) {t t' : ℕ} (h : t ≤ t') :
    goodSpace ℓ B t ≤ goodSpace ℓ B t' := by
  refine Submodule.span_mono ?_
  rintro z ⟨D, hD, rfl⟩
  exact ⟨D, hD.trans h, rfl⟩

private theorem db_orient_mem_edges_of_nb {H : AbsForest n m} {u v : Fin m} {α : Color}
    (h : H.nb u α = some v) : db_orient u α v ∈ H.edges := by
  have hne : u ≠ v := fun huv => H.nb_irrefl u α (huv ▸ h)
  simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold db_orient
  split_ifs with hlt
  · exact ⟨h, hlt⟩
  · exact ⟨H.nb_symm _ _ _ h, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩

private theorem db_orient_eq {k : ℕ} {u v u' v' : Fin k} {α α' : Color}
    (h : db_orient u α v = db_orient u' α' v') :
    (u = u' ∧ α = α' ∧ v = v') ∨ (u = v' ∧ α = α' ∧ v = u') := by
  unfold db_orient at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto

/-- **Every edge of a valid assignment has a nonzero kernel factor.** -/
theorem kappa_ne_zero_of_valid {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {u v : Fin m} {α : Color} (h : H.nb u α = some v) : kappa ℓ α (ϕ u) (ϕ v) ≠ 0 := by
  have hprod : refWeight ℓ H ϕ ≠ 0 := hϕ.1.ne'
  unfold refWeight at hprod
  rw [Finset.prod_ne_zero_iff] at hprod
  have hmem := db_orient_mem_edges_of_nb h
  have hk := hprod _ hmem
  unfold db_orient at hk
  split_ifs at hk
  · exact hk
  · rw [kappa_symm]
    exact hk

/-- **The endpoints of an edge of a valid assignment are slots of one class on opposite
sides.** -/
theorem exists_slot_of_valid {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {u v : Fin m} {α : Color} (h : H.nb u α = some v) :
    ∃ (b : EdgeClass ℓ) (s : Bool) (e e' : Fin (regSize n ℓ (some b))),
      slot (ℓ := ℓ) (ϕ u) α = some ⟨b, s, e⟩ ∧ slot (ℓ := ℓ) (ϕ v) α = some ⟨b, !s, e'⟩ :=
  kappa_ne_zero_iff.mp (kappa_ne_zero_of_valid hϕ h)

/-- Membership in the edge records of class `b`. -/
theorem mem_edgeRecs_iff {H : AbsForest n m} {ϕ : Fin m → Pt n} {b : EdgeClass ℓ}
    {e f : Fin (regSize n ℓ (some b))} :
    (e, f) ∈ edgeRecs H ϕ b ↔ ∃ u v α, H.nb u α = some v ∧
      slot (ℓ := ℓ) (ϕ u) α = some ⟨b, false, e⟩ ∧ slot (ℓ := ℓ) (ϕ v) α = some ⟨b, true, f⟩ := by
  simp only [edgeRecs, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in the label records. -/
theorem mem_labRecs_iff {H : AbsForest n m} {ϕ : Fin m → Pt n} {x y : Pt n} :
    (x, y) ∈ labRecs H ϕ ↔ ∃ u, ϕ u = x ∧ H.lab u = some y := by
  simp only [labRecs, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem db_slot_class_eq {b b' : EdgeClass ℓ} {s s' : Bool}
    {e : Fin (regSize n ℓ (some b))} {e' : Fin (regSize n ℓ (some b'))}
    (h : (some ⟨b, s, e⟩ : Option (Σ c : EdgeClass ℓ, Bool × Fin (regSize n ℓ (some c)))) =
      some ⟨b', s', e'⟩) : b = b' := by
  injection h with h
  exact (Sigma.mk.inj_iff.mp h).1

private theorem db_slot_val_eq {b : EdgeClass ℓ} {s s' : Bool}
    {e e' : Fin (regSize n ℓ (some b))}
    (h : (some ⟨b, s, e⟩ : Option (Σ c : EdgeClass ℓ, Bool × Fin (regSize n ℓ (some c)))) =
      some ⟨b, s', e'⟩) : s = s' ∧ e = e' := by
  simpa using h

private theorem db_labRecs_functional {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Function.Injective ϕ) ⦃p q : Pt n × Pt n⦄ (hp : p ∈ labRecs H ϕ)
    (hq : q ∈ labRecs H ϕ) (h : p.1 = q.1) : p.2 = q.2 := by
  obtain ⟨u, hu1, hu2⟩ := mem_labRecs_iff.mp hp
  obtain ⟨u', hu1', hu2'⟩ := mem_labRecs_iff.mp hq
  obtain rfl : u = u' := hϕ (hu1.trans (h.trans hu1'.symm))
  rw [hu2] at hu2'
  exact Option.some.inj hu2'

private theorem db_labRecs_injective {H : AbsForest n m} {ϕ : Fin m → Pt n}
    ⦃p q : Pt n × Pt n⦄ (hp : p ∈ labRecs H ϕ) (hq : q ∈ labRecs H ϕ) (h : p.2 = q.2) :
    p.1 = q.1 := by
  obtain ⟨u, hu1, hu2⟩ := mem_labRecs_iff.mp hp
  obtain ⟨u', hu1', hu2'⟩ := mem_labRecs_iff.mp hq
  obtain rfl : u = u' := H.lab_inj u u' _ hu2 (h ▸ hu2')
  exact hu1.symm.trans hu1'

private theorem db_edgeRecs_functional {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Function.Injective ϕ) {b : EdgeClass ℓ}
    ⦃p q : Fin (regSize n ℓ (some b)) × Fin (regSize n ℓ (some b))⦄ (hp : p ∈ edgeRecs H ϕ b)
    (hq : q ∈ edgeRecs H ϕ b) (h : p.1 = q.1) : p.2 = q.2 := by
  obtain ⟨u, v, α, huv, hu, hv⟩ := mem_edgeRecs_iff.mp hp
  obtain ⟨u', v', α', huv', hu', hv'⟩ := mem_edgeRecs_iff.mp hq
  rw [h] at hu
  obtain ⟨hx, rfl⟩ := slot_inj hu hu'
  obtain rfl : u = u' := hϕ hx
  rw [huv] at huv'
  obtain rfl := Option.some.inj huv'
  rw [hv] at hv'
  exact (db_slot_val_eq hv').2

private theorem db_edgeRecs_injective {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Function.Injective ϕ) {b : EdgeClass ℓ}
    ⦃p q : Fin (regSize n ℓ (some b)) × Fin (regSize n ℓ (some b))⦄ (hp : p ∈ edgeRecs H ϕ b)
    (hq : q ∈ edgeRecs H ϕ b) (h : p.2 = q.2) : p.1 = q.1 := by
  obtain ⟨u, v, α, huv, hu, hv⟩ := mem_edgeRecs_iff.mp hp
  obtain ⟨u', v', α', huv', hu', hv'⟩ := mem_edgeRecs_iff.mp hq
  rw [h] at hv
  obtain ⟨hx, rfl⟩ := slot_inj hv hv'
  obtain rfl : v = v' := hϕ hx
  have h1 := H.nb_symm _ _ _ huv
  rw [H.nb_symm _ _ _ huv'] at h1
  obtain rfl : u = u' := (Option.some.inj h1).symm
  rw [hu] at hu'
  exact (db_slot_val_eq hu').2

/-- **The records of an injective assignment form a database** `I_ϕ`. -/
theorem exists_isDbOf_of_injective {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Function.Injective ϕ) : ∃ I : DbReg (regSize n ℓ), IsDbOf H ϕ I :=
  ⟨fun j => match j with
    | none => ⟨labRecs H ϕ, db_labRecs_functional hϕ, db_labRecs_injective⟩
    | some b => ⟨edgeRecs H ϕ b, db_edgeRecs_functional hϕ, db_edgeRecs_injective hϕ⟩,
    rfl, fun _ => rfl⟩

/-- `I_ϕ` is unique. -/
theorem isDbOf_unique {H : AbsForest n m} {ϕ : Fin m → Pt n} {I J : DbReg (regSize n ℓ)}
    (hI : IsDbOf H ϕ I) (hJ : IsDbOf H ϕ J) : I = J := by
  funext j
  apply Database.ext
  cases j with
  | none => rw [hI.1, hJ.1]
  | some b => rw [hI.2 b, hJ.2 b]

/-- `|Dom(L_ϕ)| = |Dom(λ_H)|` for an injective assignment. -/
theorem card_labRecs {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Function.Injective ϕ) :
    (labRecs H ϕ).card = H.numLabels := by
  unfold AbsForest.numLabels
  symm
  refine Finset.card_bij (fun u hu => (ϕ u, (H.lab u).get
    (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp hu).2))) ?_ ?_ ?_
  · intro u _
    exact mem_labRecs_iff.mpr ⟨u, rfl, by simp⟩
  · intro u _ u' _ h
    exact hϕ (Prod.mk.inj h).1
  · rintro ⟨x, y⟩ hp
    obtain ⟨u, rfl, hu⟩ := mem_labRecs_iff.mp hp
    refine ⟨u, by simp [hu], ?_⟩
    simp [hu]

/-- `∑_b |C_b| = |E(H)|` for a valid assignment: every edge gives exactly one record. -/
theorem sum_card_edgeRecs {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ) :
    ∑ b : EdgeClass ℓ, (edgeRecs H ϕ b).card = H.numEdges := by
  rw [← Finset.card_sigma]
  unfold AbsForest.numEdges
  have key : ∀ a ∈ (Finset.univ.sigma fun b : EdgeClass ℓ => edgeRecs H ϕ b),
      ∃ q : Fin m × Color × Fin m, H.nb q.1 q.2.1 = some q.2.2 ∧
        slot (ℓ := ℓ) (ϕ q.1) q.2.1 = some ⟨a.1, false, a.2.1⟩ ∧
        slot (ℓ := ℓ) (ϕ q.2.2) q.2.1 = some ⟨a.1, true, a.2.2⟩ := by
    rintro ⟨b, e, f⟩ ha
    obtain ⟨u, v, α, h1, h2, h3⟩ := mem_edgeRecs_iff.mp (Finset.mem_sigma.mp ha).2
    exact ⟨(u, α, v), h1, h2, h3⟩
  refine Finset.card_bij (fun a ha => db_orient (Classical.choose (key a ha)).1
    (Classical.choose (key a ha)).2.1 (Classical.choose (key a ha)).2.2) ?_ ?_ ?_
  · intro a ha
    exact db_orient_mem_edges_of_nb (Classical.choose_spec (key a ha)).1
  · intro a ha a' ha' h
    obtain ⟨-, h2, h3⟩ := Classical.choose_spec (key a ha)
    obtain ⟨-, h2', h3'⟩ := Classical.choose_spec (key a' ha')
    generalize Classical.choose (key a ha) = q at h h2 h3
    generalize Classical.choose (key a' ha') = q' at h h2' h3'
    obtain ⟨b, e, f⟩ := a
    obtain ⟨b', e', f'⟩ := a'
    dsimp only at h2 h3 h2' h3'
    rcases db_orient_eq h with ⟨hu, hα, hv⟩ | ⟨hu, hα, hv⟩
    · rw [hu, hα, h2'] at h2
      obtain rfl := db_slot_class_eq h2
      obtain ⟨-, rfl⟩ := db_slot_val_eq h2
      rw [hv, hα, h3'] at h3
      obtain ⟨-, rfl⟩ := db_slot_val_eq h3
      rfl
    · rw [hu, hα, h3'] at h2
      obtain rfl := db_slot_class_eq h2
      exact absurd (db_slot_val_eq h2).1 (by decide)
  · rintro ⟨u, α, v⟩ hp
    simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨huv, hlt⟩ := hp
    obtain ⟨b, s, e, e', hu, hv⟩ := exists_slot_of_valid hϕ huv
    cases s with
    | false =>
      have ha : (⟨b, e, e'⟩ : Σ c : EdgeClass ℓ, _) ∈
          (Finset.univ.sigma fun b : EdgeClass ℓ => edgeRecs H ϕ b) :=
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, mem_edgeRecs_iff.mpr ⟨u, v, α, huv, hu, hv⟩⟩
      refine ⟨_, ha, ?_⟩
      obtain ⟨h1, h2, -⟩ := Classical.choose_spec (key _ ha)
      generalize Classical.choose (key _ ha) = q at h1 h2
      obtain ⟨hx, hα⟩ := slot_inj h2 hu
      obtain ⟨q1, q2, q3⟩ := q
      obtain rfl : q1 = u := hϕ.2 hx
      obtain rfl : q2 = α := hα
      rw [huv] at h1
      obtain rfl := Option.some.inj h1
      simp [db_orient, hlt]
    | true =>
      have hvu := H.nb_symm _ _ _ huv
      have ha : (⟨b, e', e⟩ : Σ c : EdgeClass ℓ, _) ∈
          (Finset.univ.sigma fun b : EdgeClass ℓ => edgeRecs H ϕ b) :=
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, mem_edgeRecs_iff.mpr ⟨v, u, α, hvu, hv, hu⟩⟩
      refine ⟨_, ha, ?_⟩
      obtain ⟨h1, h2, -⟩ := Classical.choose_spec (key _ ha)
      generalize Classical.choose (key _ ha) = q at h1 h2
      obtain ⟨hx, hα⟩ := slot_inj h2 hv
      obtain ⟨q1, q2, q3⟩ := q
      obtain rfl : q1 = v := hϕ.2 hx
      obtain rfl : q2 = α := hα
      rw [hvu] at h1
      obtain rfl := Option.some.inj h1
      simp [db_orient, not_lt.mpr hlt.le]

/-- **The database of a valid assignment has `|E(H)| + |Dom(λ_H)|` records.** -/
theorem totalSize_eq_records_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Valid ℓ H ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) :
    totalSize I = H.records := by
  unfold totalSize AbsForest.records
  rw [Fintype.sum_option, Database.size_eq_card_edges, hI.1, card_labRecs hϕ.2]
  simp_rw [Database.size_eq_card_edges, hI.2]
  rw [sum_card_edgeRecs hϕ, add_comm]

/-- The coefficients of `|I_ϕ⟩`. -/
theorem dbVec_apply_eq_ite (H : AbsForest n m) (ϕ : Fin m → Pt n) (J : DbReg (regSize n ℓ)) :
    dbVec ℓ H ϕ J = if IsDbOf H ϕ J then 1 else 0 := by
  unfold dbVec
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [apply_ite (fun v : EuclideanSpace ℂ (DbReg (regSize n ℓ)) => v J),
    PiLp.single_apply, PiLp.zero_apply]
  rw [Finset.sum_eq_single J]
  · simp
  · intro I _ hI
    simp [Ne.symm hI]
  · simp

/-- The coefficients of `|g_D⟩`. -/
theorem goodVec_apply_eq_sum (B : Finset (Pt n)) (D : Desc n) (J : DbReg (regSize n ℓ)) :
    goodVec ℓ B D J = ∑ ϕ, if GoodAsg ℓ B D ϕ ∧ IsDbOf D.H ϕ J then
      ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) else 0 := by
  unfold goodVec
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  by_cases hg : GoodAsg ℓ B D ϕ
  · simp only [hg, ↓reduceIte, true_and, PiLp.smul_apply, dbVec_apply_eq_ite, smul_eq_mul]
    split_ifs <;> simp
  · simp [hg]

/-- A good assignment is valid. -/
theorem valid_of_goodAsg {B : Finset (Pt n)} {D : Desc n} {ϕ : Fin D.m → Pt n}
    (h : GoodAsg ℓ B D ϕ) : Valid ℓ D.H ϕ :=
  ⟨h.1, h.2.2.2⟩

/-- A canonical good vector is supported on the databases with exactly `|E(H)| + |Dom(λ_H)|`
records. -/
theorem goodVec_supportedOn (B : Finset (Pt n)) (D : Desc n) :
    SupportedOn (fun I : DbReg (regSize n ℓ) => totalSize I = D.H.records) (goodVec ℓ B D) := by
  intro I hI
  rw [goodVec_apply_eq_sum]
  refine Finset.sum_eq_zero fun ϕ _ => ?_
  split_ifs with h
  · exact absurd (totalSize_eq_records_of_isDbOf (valid_of_goodAsg h.1) h.2) hI
  · rfl

/-- The inner product on `X × Y` is the sum over `x` of the inner products of the slices. -/
theorem inner_eq_sum_inner_slice {Y Z : Type*} [Fintype Y] [Fintype Z]
    (ψ φ : EuclideanSpace ℂ (Y × Z)) : ⟪ψ, φ⟫_ℂ = ∑ y, ⟪slice y ψ, slice y φ⟫_ℂ := by
  simp only [PiLp.inner_apply, slice, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_prod_type]

/-- A vector lies in `Ran(Π^{good}_t(B) ⊗ 1)` iff all its slices lie in `G_B(t)`. -/
theorem mem_goodSpaceW_iff {B : Finset (Pt n)} {t : ℕ}
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} :
    ψ ∈ goodSpaceW X ℓ B t ↔ ∀ x, slice x ψ ∈ goodSpace ℓ B t := by
  simp only [goodSpaceW, Submodule.mem_iInf, Submodule.mem_comap]

/-- `Π^{good}_t(B) ⊗ 1` acts slicewise as `Π^{good}_t(B)`. -/
theorem goodProjW_slice (B : Finset (Pt n)) (t : ℕ) (ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)))
    (x : X) : slice x (goodProjW X ℓ B t ψ) = goodProj ℓ B t (slice x ψ) := by
  set φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) :=
    WithLp.toLp 2 fun p => goodProj ℓ B t (slice p.1 ψ) p.2 with hφ
  have hslice : ∀ x, slice x φ = goodProj ℓ B t (slice x ψ) := fun x => by
    ext y
    simp [hφ, slice]
  have hmem : φ ∈ goodSpaceW X ℓ B t := mem_goodSpaceW_iff.mpr fun x => by
    rw [hslice]
    exact Submodule.starProjection_apply_mem _ _
  have hP : goodProjW X ℓ B t ψ = φ := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw => ?_
    rw [inner_eq_sum_inner_slice]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [map_sub, hslice]
    exact Submodule.starProjection_inner_eq_zero _ _ (mem_goodSpaceW_iff.mp hw x)
  rw [hP, hslice]

/-- A diagonal projector acts as the identity on a vector supported inside its range. -/
theorem diagProj_eq_self_of_supportedOn {Y : Type*} [Fintype Y] {P Q : Y → Prop}
    {v : EuclideanSpace ℂ Y} (hv : SupportedOn Q v) (hQP : ∀ y, Q y → P y) :
    diagProj P v = v := by
  ext y
  rw [diagProj_apply]
  split_ifs with hy
  · rfl
  · exact (hv y fun hq => hy (hQP y hq)).symm

/-- A diagonal projector kills a vector supported outside its range. -/
theorem diagProj_eq_zero_of_supportedOn {Y : Type*} [Fintype Y] {P Q : Y → Prop}
    {v : EuclideanSpace ℂ Y} (hv : SupportedOn Q v) (hQP : ∀ y, Q y → ¬ P y) :
    diagProj P v = 0 := by
  ext y
  rw [diagProj_apply, PiLp.zero_apply]
  split_ifs with hy
  · exact hv y fun hq => hQP y hq hy
  · rfl

/-- **A self-adjoint diagonal projector leaving a subspace invariant commutes with the orthogonal
projection onto it.** -/
theorem starProjection_comp_diagProj_comm {Y : Type*} [Fintype Y]
    (K : Submodule ℂ (EuclideanSpace ℂ Y)) (P : Y → Prop) (hK : ∀ v ∈ K, diagProj P v ∈ K) :
    K.starProjection ∘L diagProj P = diagProj P ∘L K.starProjection := by
  ext1 ψ
  simp only [ContinuousLinearMap.comp_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hK _ (K.starProjection_apply_mem ψ)) fun w hw => ?_
  rw [← map_sub, inner_diagProj_left]
  exact K.starProjection_inner_eq_zero ψ _ (hK w hw)

/-- Slices commute with diagonal projectors on the database register. -/
theorem slice_diagProj {Y : Type*} [Fintype Y] (P : Y → Prop) (x : X)
    (ψ : EuclideanSpace ℂ (X × Y)) :
    slice x (diagProj (fun p : X × Y => P p.2) ψ) = diagProj P (slice x ψ) := by
  ext y
  rfl

/-- **A diagonal projector on the databases preserves the good space** if it maps each canonical
good vector into it. -/
theorem diagProj_mem_goodSpace {B : Finset (Pt n)} {t : ℕ} {P : DbReg (regSize n ℓ) → Prop}
    (hP : ∀ D : Desc n, D.H.records ≤ t → diagProj P (goodVec ℓ B D) ∈ goodSpace ℓ B t)
    {v : EuclideanSpace ℂ (DbReg (regSize n ℓ))} (hv : v ∈ goodSpace ℓ B t) :
    diagProj P v ∈ goodSpace ℓ B t := by
  have hle : goodSpace ℓ B t ≤ (goodSpace ℓ B t).comap (diagProj P).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    exact hP D hD
  exact hle hv

/-- The slicewise version: `P ⊗ 1` preserves `Ran(Π^{good}_t(B) ⊗ 1)`. -/
theorem diagProj_mem_goodSpaceW {B : Finset (Pt n)} {t : ℕ} {P : DbReg (regSize n ℓ) → Prop}
    (hP : ∀ D : Desc n, D.H.records ≤ t → diagProj P (goodVec ℓ B D) ∈ goodSpace ℓ B t)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    diagProj (fun p : X × DbReg (regSize n ℓ) => P p.2) ψ ∈ goodSpaceW X ℓ B t := by
  simp only [goodSpaceW, Submodule.mem_iInf, Submodule.mem_comap] at hψ ⊢
  intro x
  rw [slice_diagProj]
  exact diagProj_mem_goodSpace hP (hψ x)

/-- **Compatibility with the size projectors**: `Π^{good}_t(B)` commutes with the projector onto
the databases with `r` records. -/
theorem goodProjW_comm_size (B : Finset (Pt n)) (t r : ℕ) :
    goodProjW X ℓ B t ∘L diagProj (fun p : X × DbReg (regSize n ℓ) => totalSize p.2 = r) =
      diagProj (fun p : X × DbReg (regSize n ℓ) => totalSize p.2 = r) ∘L goodProjW X ℓ B t := by
  refine starProjection_comp_diagProj_comm _ _ fun ψ hψ =>
    diagProj_mem_goodSpaceW (P := fun I => totalSize I = r) ?_ hψ
  intro D hD
  by_cases hr : D.H.records = r
  · rw [diagProj_eq_self_of_supportedOn (goodVec_supportedOn B D) fun I hI => hI.trans hr]
    exact Submodule.subset_span ⟨D, hD, rfl⟩
  · rw [diagProj_eq_zero_of_supportedOn (goodVec_supportedOn B D)
      fun I hI h => hr (hI.symm.trans h)]
    exact Submodule.zero_mem _

/-- **The good space has at most `t` records.** -/
theorem diagProj_size_comp_goodProjW (B : Finset (Pt n)) (t : ℕ) :
    diagProj (fun p : X × DbReg (regSize n ℓ) => totalSize p.2 ≤ t) ∘L goodProjW X ℓ B t =
      goodProjW X ℓ B t := by
  have hfix : goodSpace ℓ B t ≤ LinearMap.eqLocus
      (diagProj (fun I : DbReg (regSize n ℓ) => totalSize I ≤ t)).toLinearMap LinearMap.id := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    exact diagProj_eq_self_of_supportedOn (goodVec_supportedOn B D) fun I hI => hI.trans_le hD
  ext1 ψ
  rw [ContinuousLinearMap.comp_apply]
  have hmem : goodProjW X ℓ B t ψ ∈ goodSpaceW X ℓ B t :=
    (goodSpaceW X ℓ B t).starProjection_apply_mem ψ
  ext ⟨x, I⟩
  have hx : slice x (goodProjW X ℓ B t ψ) ∈ goodSpace ℓ B t := (Submodule.mem_iInf _).mp hmem x
  have h := congrArg (fun v : EuclideanSpace ℂ (DbReg (regSize n ℓ)) => v I)
    (LinearMap.mem_eqLocus.mp (hfix hx))
  simpa only [slice, diagProj_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
    ContinuousLinearMap.coe_coe] using h

/-- The slices of `(U ⊗ 1) ψ` are the combinations `∑_{x'} U x x' ψ(x', ·)`. -/
theorem slice_algStep {Y Z : Type*} [Fintype Y] [Fintype Z] (U : Matrix Y Y ℂ)
    (ψ : EuclideanSpace ℂ (Y × Z)) (y : Y) : slice y (algStep U ψ) = ∑ y', U y y' • slice y' ψ := by
  ext z
  simp [slice, algStep]

/-- **Algorithm steps preserve the good space**: `U ⊗ 1` maps `Ran(Π^{good}_t(B) ⊗ 1)` into
itself. -/
theorem algStep_mem_goodSpaceW (B : Finset (Pt n)) (t : ℕ) (U : Matrix X X ℂ)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    algStep U ψ ∈ goodSpaceW X ℓ B t := by
  refine mem_goodSpaceW_iff.mpr fun x => ?_
  rw [slice_algStep]
  exact Submodule.sum_mem _ fun x' _ => Submodule.smul_mem _ _ (mem_goodSpaceW_iff.mp hψ x')

/-- The data behind a slot: the structural vertex, the template edge and its class. -/
private theorem cross_slot_spec {x : Pt n} {α : Color} {b : EdgeClass ℓ} {h : Bool}
    {e : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) x α = some ⟨b, h, e⟩) :
    ∃ s t, ptVert x = some s ∧ edgeAt s α = some (t, h) ∧ edgeClassAt (ℓ := ℓ) t α = some b ∧
      (edgeEquiv n ℓ b e).1 = t := by
  unfold slot at hs
  split at hs
  · simp at hs
  · rename_i s hps
    split at hs
    · simp at hs
    · rename_i t isHead hea
      split at hs
      · simp at hs
      · rename_i b' hb
        split_ifs at hs with ht
        simp only [Option.some.injEq, Sigma.mk.injEq] at hs
        obtain ⟨hbb, hrest⟩ := hs
        subst hbb
        simp only [heq_eq_eq, Prod.mk.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        exact ⟨s, t, hps, hea, hb, by simp⟩

/-- The tail side of a slot is the structural vertex of its point. -/
private theorem cross_ptVert_of_slot_tail {x : Pt n} {α : Color} {b : EdgeClass ℓ}
    {e : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) x α = some ⟨b, false, e⟩) :
    ptVert x = some (edgeEquiv n ℓ b e).1 := by
  obtain ⟨s, t, hps, hea, -, het⟩ := cross_slot_spec hs
  rcases edgeAt_spec hea with ⟨-, rfl⟩ | ⟨h, -⟩
  · rw [het, hps]
  · exact absurd h (by decide)

/-- The head side of a slot is the template head of the edge with tail its point. -/
private theorem cross_ptVert_of_slot_head {x : Pt n} {α : Color} {b : EdgeClass ℓ}
    {e : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) x α = some ⟨b, true, e⟩) :
    ptVert x = some (edgeHead (edgeEquiv n ℓ b e).1 (classColor b)) := by
  obtain ⟨s, t, hps, hea, hb, het⟩ := cross_slot_spec hs
  rw [classColor_of_edgeClassAt hb, het, hps]
  rcases edgeAt_spec hea with ⟨h, -⟩ | ⟨-, hh⟩
  · exact absurd h (by decide)
  · rw [hh]

/-- A point with a slot has a structural vertex. -/
private theorem cross_exists_ptVert_of_slot {x : Pt n} {α : Color}
    {s : Σ b : EdgeClass ℓ, Bool × Fin (regSize n ℓ (some b))}
    (hs : slot (ℓ := ℓ) x α = some s) : ∃ v, ptVert x = some v := by
  unfold slot at hs
  split at hs
  · simp at hs
  · rename_i v hv
    exact ⟨v, hv⟩

private theorem cross_loc_lt (v : SVert n) : v.loc < treeSize n := by
  have := v.isLt
  unfold SVert.loc
  split_ifs with h
  · exact h
  · unfold SVert.InT1 at h
    omega

private theorem cross_depth_le (v : SVert n) : v.depth ≤ n := by
  have h := cross_loc_lt v
  have h2 : v.loc + 1 < 2 ^ (n + 1) := by
    have := Nat.one_le_two_pow (n := n + 1)
    unfold treeSize at h
    omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) h2)

/-- A structural vertex lies in `T₁` exactly when its column is at most `n`. -/
private theorem cross_inT1_iff_col_le (v : SVert n) : v.InT1 ↔ v.col ≤ n := by
  have := cross_depth_le v
  unfold SVert.col
  split_ifs with h
  · exact iff_of_true h this
  · exact iff_of_false h (by omega)

/-- An abstract edge of an assignment of positive weight has a nonzero kernel factor. -/
private theorem cross_kappa_ne_zero {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hpos : 0 < refWeight ℓ H ϕ) {u v : Fin m} {α : Color} (huv : H.nb u α = some v) :
    kappa ℓ α (ϕ u) (ϕ v) ≠ 0 := by
  have key : ∀ {u v : Fin m}, H.nb u α = some v → u < v → kappa ℓ α (ϕ u) (ϕ v) ≠ 0 := by
    intro u v h hlt hk
    have hmem : (u, α, v) ∈ H.edges := by
      simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h, hlt⟩
    have h0 : refWeight ℓ H ϕ = 0 := by
      unfold refWeight
      exact Finset.prod_eq_zero hmem hk
    linarith
  rcases lt_trichotomy u v with hlt | rfl | hlt
  · exact key huv hlt
  · exact absurd huv (H.nb_irrefl u α)
  · rw [kappa_symm]
    exact key (H.nb_symm u v α huv) hlt

/-- A non-weld edge of an assignment of positive weight stays in one tree. -/
private theorem cross_inT1_step {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hpos : 0 < refWeight ℓ H ϕ) {u v : Fin m} {α : Color} (huv : H.nb u α = some v)
    (hw : ¬ (ϕ u ∈ weldPts n ∧ ϕ v ∈ weldPts n)) {s : SVert n} (hs : ptVert (ϕ u) = some s) :
    ∃ w, ptVert (ϕ v) = some w ∧ (s.InT1 ↔ w.InT1) := by
  have hk := cross_kappa_ne_zero hpos huv
  obtain ⟨b, h, e, e', -, hy⟩ := kappa_ne_zero_iff.1 hk
  obtain ⟨w, hw'⟩ := cross_exists_ptVert_of_slot hy
  exact ⟨w, hw', inT1_iff_of_kappa_ne_zero hk hw hs hw'⟩

/-- Along the tree graph of an assignment of positive weight, the vertices stay in `T₁`. -/
private theorem cross_inT1_of_reachable {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hpos : 0 < refWeight ℓ H ϕ) {a c : Fin m} (hac : (treeGraph H ϕ).Reachable a c)
    {s : SVert n} (hs : ptVert (ϕ a) = some s) (h1 : s.InT1) :
    ∃ s', ptVert (ϕ c) = some s' ∧ s'.InT1 := by
  obtain ⟨p⟩ := hac
  induction p generalizing s with
  | nil => exact ⟨s, hs, h1⟩
  | cons hadj _ ih =>
    rw [treeGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨-, ⟨α, huv, hw⟩ | ⟨α, hvu, hw⟩⟩ := hadj
    · obtain ⟨w, hw', hiff⟩ := cross_inT1_step hpos huv hw hs
      exact ih hw' (hiff.1 h1)
    · obtain ⟨w, hw', hiff⟩ := cross_inT1_step hpos (H.nb_symm _ _ _ hvu) (fun h => hw h.symm) hs
      exact ih hw' (hiff.1 h1)

/-- **A recorded edge of `I_ϕ` comes from an abstract edge**: a record `C_b(e) = f` joins the
tail of `e` and the head of the edge with tail `f`, the structural vertices of `ϕ(u)` and `ϕ(v)`
for an abstract edge `uv`. -/
private theorem cross_recEdge_lift {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {s s' : SVert n} (h : RecEdge I s s') :
    ∃ u v, H.graph.Adj u v ∧ ptVert (ϕ u) = some s ∧ ptVert (ϕ v) = some s' := by
  obtain ⟨b, e, f, hl, rfl, rfl⟩ := h
  rw [Database.lookup_eq_some, hI.2 b] at hl
  simp only [edgeRecs, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  obtain ⟨u, v, α, huv, hu, hv⟩ := hl
  refine ⟨u, v, ?_, cross_ptVert_of_slot_tail hu, cross_ptVert_of_slot_head hv⟩
  rw [AbsForest.graph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl ⟨α, huv⟩⟩
  subst h
  exact H.nb_irrefl u α huv

/-- **Paths of the recorded graph of `I_ϕ` lift to the forest** (`ϕ` injective). -/
private theorem cross_reachable_lift {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hinj : Function.Injective ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {x y : SVert n}
    (hxy : (recGraph I).Reachable x y) :
    x = y ∨ ∃ a c, H.graph.Reachable a c ∧ ptVert (ϕ a) = some x ∧ ptVert (ϕ c) = some y := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact Or.inl rfl
  | @cons x z y hadj _ ih =>
    refine Or.inr ?_
    rw [recGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨u, v, huv, hu, hv⟩ : ∃ u v, H.graph.Reachable u v ∧ ptVert (ϕ u) = some x ∧
        ptVert (ϕ v) = some z := by
      obtain ⟨-, hr | hr⟩ := hadj
      · obtain ⟨u, v, huv, hu, hv⟩ := cross_recEdge_lift hI hr
        exact ⟨u, v, huv.reachable, hu, hv⟩
      · obtain ⟨u, v, huv, hu, hv⟩ := cross_recEdge_lift hI hr
        exact ⟨v, u, huv.symm.reachable, hv, hu⟩
    rcases ih with rfl | ⟨a, c, hac, ha, hc⟩
    · exact ⟨u, v, huv, hu, hv⟩
    · obtain rfl : v = a := hinj (ptVert_inj hv ha)
      exact ⟨u, c, huv.trans hac, hu, hc⟩

/-- **The database of a good assignment has no crossing** when `V_bd ⊆ B` [WT26, (53)]. -/
private theorem cross_not_hasCrossing {B : Finset (Pt n)} (hB : bdPts n ℓ ⊆ B) {D : Desc n}
    {ϕ : Fin D.m → Pt n} (hg : GoodAsg ℓ B D ϕ) {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf D.H ϕ I) : ¬ HasCrossing I := by
  rintro ⟨s₁, s₂, hs₁, hs₂, hreach⟩
  obtain ⟨hpos, -, hbd, hinj⟩ := hg
  rcases cross_reachable_lift hinj hI hreach with heq | ⟨a, c, hac, ha, hc⟩
  · subst heq
    omega
  have hbdPts : ∀ {x : Pt n} {s : SVert n}, ptVert x = some s →
      s.col ∈ ({n - ℓ - 1, n - ℓ, n + ℓ, n + ℓ + 1} : Finset ℕ) → x ∈ B := by
    intro x s hx hcol
    apply hB
    simp only [bdPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s, hx, hcol⟩
  have haB : ϕ a ∈ B := hbdPts ha (by simp [hs₁])
  have hcB : ϕ c ∈ B := hbdPts hc (by simp [hs₂])
  obtain ⟨r, ⟨hr, har⟩, -⟩ := D.reps_spec a
  have hra : a ∈ treeComp D.H ϕ r := by
    by_contra h
    exact hbd r hr a har.symm h haB
  have hrc : c ∈ treeComp D.H ϕ r := by
    by_contra h
    exact hbd r hr c (har.symm.trans hac) h hcB
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hra hrc
  obtain ⟨s', hs', hs'1⟩ := cross_inT1_of_reachable hpos (hra.symm.trans hrc) ha
    ((cross_inT1_iff_col_le s₁).2 (by omega))
  rw [hc, Option.some.injEq] at hs'
  subst hs'
  have := (cross_inT1_iff_col_le s₂).1 hs'1
  omega

/-- A canonical good vector vanishes at the databases with a crossing. -/
private theorem cross_goodVec_apply_eq_zero {B : Finset (Pt n)} (hB : bdPts n ℓ ⊆ B)
    (D : Desc n) {I : DbReg (regSize n ℓ)} (hI : HasCrossing I) : goodVec ℓ B D I = 0 := by
  unfold goodVec
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun ϕ _ => ?_
  split_ifs with hg
  · rw [PiLp.smul_apply, dbVec, WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_zero fun I' _ => ?_, smul_zero]
    split_ifs with hI'
    · rw [PiLp.single_apply]
      split_ifs with hII'
      · subst hII'
        exact absurd hI (cross_not_hasCrossing hB hg hI')
      · rfl
    · rfl
  · rfl

/-- The good space vanishes at the databases with a crossing. -/
private theorem cross_apply_eq_zero_of_mem_goodSpace {B : Finset (Pt n)} (hB : bdPts n ℓ ⊆ B)
    {t : ℕ} {ψ : EuclideanSpace ℂ (DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpace ℓ B t)
    {I : DbReg (regSize n ℓ)} (hI : HasCrossing I) : ψ I = 0 := by
  induction hψ using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, -, rfl⟩ := hz
    exact cross_goodVec_apply_eq_zero hB D hI
  | zero => rfl
  | add x y _ _ hx hy => rw [PiLp.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [PiLp.smul_apply, hx, smul_zero]

/-- **Good assignments do not cross** [WT26, (53)]: `Π_Cross Π^{good}_t(B) = 0` whenever
`V_bd ⊆ B`. -/
theorem crossProj_comp_goodProjW {W : Type} [Fintype W] [DecidableEq W] {B : Finset (Pt n)}
    (hB : bdPts n ℓ ⊆ B) (t : ℕ) : crossProj n ℓ W ∘L goodProjW (QB n W) ℓ B t = 0 := by
  ext1 ψ
  have hmem : goodProjW (QB n W) ℓ B t ψ ∈ goodSpaceW (QB n W) ℓ B t :=
    Submodule.starProjection_apply_mem _ ψ
  ext ⟨x, I⟩
  rw [ContinuousLinearMap.comp_apply, zero_apply, PiLp.zero_apply, crossProj,
    diagProj_apply]
  split_ifs with hI
  · have hx : slice x (goodProjW (QB n W) ℓ B t ψ) ∈ goodSpace ℓ B t :=
      Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hmem x)
    exact cross_apply_eq_zero_of_mem_goodSpace hB hx hI
  · rfl

/-! ### Observation 4.2 -/

/-- A valid assignment has a database `I_ϕ`. -/
theorem existsUnique_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ) :
    ∃! I : DbReg (regSize n ℓ), IsDbOf H ϕ I := by
  obtain ⟨I, hI⟩ := exists_isDbOf_of_injective (ℓ := ℓ) (H := H) hϕ.2
  exact ⟨I, hI, fun J hJ => isDbOf_unique hJ hI⟩

/-- The database of a valid assignment has `|E(H)| + |Dom(λ_H)|` records. -/
theorem totalSize_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) : totalSize I = H.records :=
  totalSize_eq_records_of_isDbOf hϕ hI

/-- **Relabeling along an isomorphism keeps the database.** -/
theorem isDbOf_of_isIso {H : AbsForest n m} {H' : AbsForest n m'} {γ : Fin m ≃ Fin m'}
    (hγ : IsIso H H' γ) {ϕ : Fin m → Pt n} {ϕ' : Fin m' → Pt n} (hϕ : ∀ u, ϕ' (γ u) = ϕ u)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) : IsDbOf H' ϕ' I := by
  have hϕ' : ∀ u', ϕ (γ.symm u') = ϕ' u' := fun u' => by
    rw [← hϕ, Equiv.apply_symm_apply]
  refine ⟨?_, fun b => ?_⟩
  · rw [hI.1]
    ext ⟨x, y⟩
    constructor
    · intro h
      obtain ⟨u, rfl, hu⟩ := mem_labRecs_iff.mp h
      exact mem_labRecs_iff.mpr ⟨γ u, hϕ u, (hγ.2 u).trans hu⟩
    · intro h
      obtain ⟨u', rfl, hu'⟩ := mem_labRecs_iff.mp h
      exact mem_labRecs_iff.mpr ⟨γ.symm u', hϕ' u', ((IsIso.symm hγ).2 u').trans hu'⟩
  · rw [hI.2 b]
    ext ⟨e, f⟩
    constructor
    · intro h
      obtain ⟨u, v, α, huv, hu, hv⟩ := mem_edgeRecs_iff.mp h
      exact mem_edgeRecs_iff.mpr ⟨γ u, γ v, α, IsIso.nb_apply hγ huv, by rw [hϕ]; exact hu,
        by rw [hϕ]; exact hv⟩
    · intro h
      obtain ⟨u', v', α, huv, hu, hv⟩ := mem_edgeRecs_iff.mp h
      exact mem_edgeRecs_iff.mpr ⟨γ.symm u', γ.symm v', α, IsIso.nb_apply (IsIso.symm hγ) huv,
        by rw [hϕ']; exact hu, by rw [hϕ']; exact hv⟩

private theorem db_transfer_lab {H : AbsForest n m} {H' : AbsForest n m'} {ϕ : Fin m → Pt n}
    {ϕ' : Fin m' → Pt n} {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) (hI' : IsDbOf H' ϕ' I)
    {u : Fin m} {y : Pt n} (hu : H.lab u = some y) : ∃ u', ϕ' u' = ϕ u ∧ H'.lab u' = some y := by
  have h : (ϕ u, y) ∈ labRecs H ϕ := mem_labRecs_iff.mpr ⟨u, rfl, hu⟩
  rw [← hI.1, hI'.1] at h
  exact mem_labRecs_iff.mp h

private theorem db_transfer_nb {H : AbsForest n m} {H' : AbsForest n m'} {ϕ : Fin m → Pt n}
    {ϕ' : Fin m' → Pt n} {I : DbReg (regSize n ℓ)} (hϕ : Valid ℓ H ϕ) (hI : IsDbOf H ϕ I)
    (hI' : IsDbOf H' ϕ' I) {u v : Fin m} {α : Color} (h : H.nb u α = some v) :
    ∃ u' v', ϕ' u' = ϕ u ∧ ϕ' v' = ϕ v ∧ H'.nb u' α = some v' := by
  obtain ⟨b, s, e, e', hu, hv⟩ := exists_slot_of_valid hϕ h
  cases s with
  | false =>
    have hmem : (e, e') ∈ edgeRecs H ϕ b := mem_edgeRecs_iff.mpr ⟨u, v, α, h, hu, hv⟩
    rw [← hI.2 b, hI'.2 b] at hmem
    obtain ⟨u', v', α', h', hu', hv'⟩ := mem_edgeRecs_iff.mp hmem
    obtain ⟨hx, rfl⟩ := slot_inj hu' hu
    exact ⟨u', v', hx, (slot_inj hv' hv).1, h'⟩
  | true =>
    have hmem : (e', e) ∈ edgeRecs H ϕ b :=
      mem_edgeRecs_iff.mpr ⟨v, u, α, H.nb_symm _ _ _ h, hv, hu⟩
    rw [← hI.2 b, hI'.2 b] at hmem
    obtain ⟨u', v', α', h', hu', hv'⟩ := mem_edgeRecs_iff.mp hmem
    obtain ⟨hx, rfl⟩ := slot_inj hu' hv
    exact ⟨v', u', (slot_inj hv' hu).1, hx, H'.nb_symm _ _ _ h'⟩

private theorem db_transfer_vertex {H : AbsForest n m} {H' : AbsForest n m'}
    {ϕ : Fin m → Pt n} {ϕ' : Fin m' → Pt n} {I : DbReg (regSize n ℓ)} (hϕ : Valid ℓ H ϕ)
    (hI : IsDbOf H ϕ I) (hI' : IsDbOf H' ϕ' I) (u : Fin m) : ∃ u', ϕ' u' = ϕ u := by
  rcases H.recorded u with hl | ⟨α, hα⟩
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hl
    obtain ⟨u', hu', -⟩ := db_transfer_lab hI hI' hy
    exact ⟨u', hu'⟩
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hα
    obtain ⟨u', -, hu', -, -⟩ := db_transfer_nb hϕ hI hI' hv
    exact ⟨u', hu'⟩

/-- **Valid assignments give the same database exactly when they differ by an isomorphism**
[WT26, proof of Observation 4.2]. -/
theorem isDbOf_iff_isIso {H : AbsForest n m} {H' : AbsForest n m'} {ϕ : Fin m → Pt n}
    {ϕ' : Fin m' → Pt n} (hϕ : Valid ℓ H ϕ) (hϕ' : Valid ℓ H' ϕ') {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf H ϕ I) :
    IsDbOf H' ϕ' I ↔ ∃ γ : Fin m ≃ Fin m', IsIso H H' γ ∧ ∀ u, ϕ' (γ u) = ϕ u := by
  constructor
  · intro hI'
    choose f hf using db_transfer_vertex hϕ hI hI'
    have hinj : Function.Injective f := fun u v h =>
      hϕ.2 ((hf u).symm.trans ((congrArg ϕ' h).trans (hf v)))
    have hsurj : Function.Surjective f := by
      intro u'
      obtain ⟨u, hu⟩ := db_transfer_vertex hϕ' hI' hI u'
      exact ⟨u, hϕ'.2 ((hf u).trans hu)⟩
    obtain ⟨γ, hγ⟩ : ∃ γ : Fin m ≃ Fin m', ∀ u, ϕ' (γ u) = ϕ u :=
      ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩
    refine ⟨γ, ⟨fun u α => ?_, fun u => ?_⟩, hγ⟩
    · cases hnb : H.nb u α with
      | some v =>
        obtain ⟨u', v', hu', hv', h'⟩ := db_transfer_nb hϕ hI hI' hnb
        rw [hϕ'.2 (hu'.trans (hγ u).symm), hϕ'.2 (hv'.trans (hγ v).symm)] at h'
        rw [h', Option.map_some]
      | none =>
        cases hnb' : H'.nb (γ u) α with
        | none => rfl
        | some w' =>
          obtain ⟨u₀, v₀, hu₀, -, h₀⟩ := db_transfer_nb hϕ' hI' hI hnb'
          rw [hγ u] at hu₀
          rw [hϕ.2 hu₀, hnb] at h₀
          cases h₀
    · cases hl : H.lab u with
      | some y =>
        obtain ⟨u', hu', h'⟩ := db_transfer_lab hI hI' hl
        rw [← hϕ'.2 (hu'.trans (hγ u).symm)]
        exact h'
      | none =>
        cases hl' : H'.lab (γ u) with
        | none => rfl
        | some y =>
          obtain ⟨u₀, hu₀, h₀⟩ := db_transfer_lab hI' hI hl'
          rw [hγ u] at hu₀
          rw [hϕ.2 hu₀, hl] at h₀
          cases h₀
  · rintro ⟨γ, hγ, hϕγ⟩
    exact isDbOf_of_isIso hγ hϕγ hI

/-- The coefficients of `dbMap`: `(dbMap ξ)(x, I) = ∑_{ϕ valid, I_ϕ = I} ξ(ϕ, x)`. -/
theorem dbMap_apply_eq_sum (H : AbsForest n m) (ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) (x : X)
    (I : DbReg (regSize n ℓ)) :
    dbMap ℓ H X ξ (x, I) = ∑ ϕ, if Valid ℓ H ϕ ∧ IsDbOf H ϕ I then ξ (ϕ, x) else 0 := by
  change ∑ p : (Fin m → Pt n) × X,
    (if Valid ℓ H p.1 ∧ p.2 = x ∧ IsDbOf H p.1 I then (1 : ℂ) else 0) * ξ p = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [Finset.sum_eq_single x]
  · by_cases h : Valid ℓ H ϕ ∧ IsDbOf H ϕ I
    · simp [h]
    · simp only [true_and, h, ↓reduceIte, zero_mul]
  · intro x' _ hx'
    simp [hx']
  · simp

/-- An automorphism maps valid assignments with database `I` to valid assignments with database
`I`. -/
theorem valid_isDbOf_comp_aut {H : AbsForest n m} {γ : Equiv.Perm (Fin m)} (hγ : γ ∈ aut H)
    {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) :
    Valid ℓ H (ϕ ∘ γ) ∧ IsDbOf H (ϕ ∘ γ) I := by
  have hγ' : IsIso H H γ := (Finset.mem_filter.mp hγ).2
  refine ⟨⟨?_, hϕ.2.comp γ.injective⟩, isDbOf_of_isIso (IsIso.symm hγ') (fun u => ?_) hI⟩
  · rw [← refWeight_iso hγ']
    exact hϕ.1
  · simp

omit [Fintype X] in
/-- **The orbit sums**: the valid assignments with database `I` are an `Aut(H)`-orbit, on which an
invariant `ξ` is constant. -/
private theorem db_orbit_sum {H : AbsForest n m} {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hinv : ∀ γ ∈ aut H, ∀ ϕ x, ξ (ϕ ∘ γ, x) = ξ (ϕ, x)) (x : X) (I : DbReg (regSize n ℓ)) :
    ‖∑ ϕ, if Valid ℓ H ϕ ∧ IsDbOf H ϕ I then ξ (ϕ, x) else 0‖ ^ 2 =
      (aut H).card * ∑ ϕ, if Valid ℓ H ϕ ∧ IsDbOf H ϕ I then ‖ξ (ϕ, x)‖ ^ 2 else 0 := by
  by_cases hne : ∃ ϕ₀, Valid ℓ H ϕ₀ ∧ IsDbOf H ϕ₀ I
  · obtain ⟨ϕ₀, hv₀, hI₀⟩ := hne
    have hre : ∀ {M : Type} [AddCommMonoid M] (g : (Fin m → Pt n) → M),
        (∑ ϕ, if Valid ℓ H ϕ ∧ IsDbOf H ϕ I then g ϕ else 0) = ∑ γ ∈ aut H, g (ϕ₀ ∘ γ) := by
      intro M _ g
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_nbij (fun γ => ϕ₀ ∘ γ) (fun γ hγ => ?_) (fun γ _ γ' _ h => ?_)
        (fun ϕ hϕ => ?_) (fun _ _ => rfl)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid_isDbOf_comp_aut hγ hv₀ hI₀⟩
      · exact Equiv.ext fun u => hv₀.2 (congrFun h u)
      · obtain ⟨-, hvϕ, hIϕ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hϕ)
        obtain ⟨γ, hγ, hγϕ⟩ := (isDbOf_iff_isIso hv₀ hvϕ hI₀).mp hIϕ
        refine ⟨γ.symm, Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsIso.symm hγ⟩), ?_⟩
        funext u
        simp only [Function.comp_apply]
        rw [← hγϕ, Equiv.apply_symm_apply]
    rw [hre (fun ϕ => ξ (ϕ, x)), hre (fun ϕ => ‖ξ (ϕ, x)‖ ^ 2)]
    have hc : ∀ γ ∈ aut H, ξ (ϕ₀ ∘ γ, x) = ξ (ϕ₀, x) := fun γ hγ => hinv γ hγ ϕ₀ x
    have hc2 : ∑ γ ∈ aut H, ‖ξ (ϕ₀ ∘ γ, x)‖ ^ 2 = ∑ γ ∈ aut H, ‖ξ (ϕ₀, x)‖ ^ 2 :=
      Finset.sum_congr rfl fun γ hγ => by rw [hc γ hγ]
    rw [Finset.sum_congr rfl hc, hc2]
    simp only [Finset.sum_const, nsmul_eq_mul, norm_mul, mul_pow, Complex.norm_natCast]
    ring
  · have h1 : ∀ ϕ, ¬ (Valid ℓ H ϕ ∧ IsDbOf H ϕ I) := fun ϕ h => hne ⟨ϕ, h⟩
    simp [h1]

/-- A valid assignment has exactly one database. -/
private theorem db_sum_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ) (a : ℝ) :
    (∑ I : DbReg (regSize n ℓ), if Valid ℓ H ϕ ∧ IsDbOf H ϕ I then a else 0) = a := by
  obtain ⟨I₀, hI₀, huniq⟩ := existsUnique_isDbOf (ℓ := ℓ) hϕ
  rw [Finset.sum_eq_single I₀]
  · simp [hϕ, hI₀]
  · intro I _ hI
    simp only [hϕ, true_and, ite_eq_right_iff]
    exact fun h => absurd (huniq I h) hI
  · simp

/-- **[WT26, Observation 4.2]**: on vectors supported on valid assignments and invariant under
`Aut(H)`, the map to databases multiplies the squared norm by `|Aut(H)|`. So on that subspace
`dbMap / √|Aut(H)|` is an isometry, sending the normalized orbit sum
`(1/√|Aut(H)|) ∑_{γ ∈ Aut(H)} |ϕ ∘ γ⟩` to `|I_ϕ⟩`. -/
theorem observation_4_2 (H : AbsForest n m) (ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X))
    (hsupp : ∀ p, ξ p ≠ 0 → Valid ℓ H p.1)
    (hinv : ∀ γ ∈ aut H, ∀ ϕ x, ξ (ϕ ∘ γ, x) = ξ (ϕ, x)) :
    ‖dbMap ℓ H X ξ‖ ^ 2 = (aut H).card * ‖ξ‖ ^ 2 := by
  calc ‖dbMap ℓ H X ξ‖ ^ 2 = ∑ x, ∑ I, ‖dbMap ℓ H X ξ (x, I)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    _ = ∑ x, ∑ I : DbReg (regSize n ℓ), (aut H).card *
          ∑ ϕ, if Valid ℓ H ϕ ∧ IsDbOf H ϕ I then ‖ξ (ϕ, x)‖ ^ 2 else 0 := by
        simp only [dbMap_apply_eq_sum, db_orbit_sum hinv]
    _ = ∑ x, (aut H).card * ∑ ϕ, ‖ξ (ϕ, x)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ϕ _ => ?_
        by_cases h : ξ (ϕ, x) = 0
        · simp [h]
        · exact db_sum_isDbOf (hsupp _ h) _
    _ = (aut H).card * ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ),
          Finset.mul_sum]

/-- **The good space splits along the forests** [WT26, Observation 4.2]: the projection onto the
databases represented by `H` preserves the good space (databases of non-isomorphic forests are
disjoint). -/
theorem diagProj_shape_mem_goodSpaceW (B : Finset (Pt n)) (t : ℕ) (H : AbsForest n m)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ ∈ goodSpaceW X ℓ B t := by
  refine diagProj_mem_goodSpaceW (P := ShapeOf ℓ H) (fun D hD => ?_) hψ
  have hsupp : SupportedOn (fun I => ∃ ϕ, GoodAsg ℓ B D ϕ ∧ IsDbOf D.H ϕ I)
      (goodVec ℓ B D) := by
    intro I hI
    rw [goodVec_apply_eq_sum]
    refine Finset.sum_eq_zero fun ϕ _ => ?_
    split_ifs with h
    · exact absurd ⟨ϕ, h⟩ hI
    · rfl
  by_cases hiso : ∃ γ : Fin D.m ≃ Fin m, IsIso D.H H γ
  · obtain ⟨γ, hγ⟩ := hiso
    rw [diagProj_eq_self_of_supportedOn hsupp ?_]
    · exact Submodule.subset_span ⟨D, hD, rfl⟩
    rintro I ⟨ϕ, hg, hI⟩
    refine ⟨ϕ ∘ γ.symm, ⟨?_, hg.2.2.2.comp γ.symm.injective⟩,
      isDbOf_of_isIso hγ (fun u => by simp) hI⟩
    rw [refWeight_iso hγ, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact hg.1
  · rw [diagProj_eq_zero_of_supportedOn hsupp ?_]
    · exact Submodule.zero_mem _
    rintro I ⟨ϕ, hg, hI⟩ ⟨ϕ', hv', hI'⟩
    obtain ⟨γ, hγ, -⟩ := (isDbOf_iff_isIso (valid_of_goodAsg hg) hv' hI).mp hI'
    exact hiso ⟨γ, hγ⟩

/-- An automorphism maps the neighbor of `u` along `α` to the neighbor of `γ u`. -/
private theorem rename_nb_iff {H : AbsForest n m} {γ : Equiv.Perm (Fin m)} (hγ : IsIso H H γ)
    (u v : Fin m) (α : Color) : H.nb (γ u) α = some (γ v) ↔ H.nb u α = some v := by
  rw [hγ.1 u α, Option.map_eq_some_iff]
  constructor
  · rintro ⟨w, hw, hwv⟩
    rwa [γ.injective hwv] at hw
  · intro h
    exact ⟨v, h, rfl⟩

/-- Reachability is transported along a permutation that transports adjacency. -/
private theorem rename_reachable_iff {G G' : SimpleGraph (Fin m)} (γ : Equiv.Perm (Fin m))
    (h : ∀ u v, G'.Adj (γ u) (γ v) ↔ G.Adj u v) (u v : Fin m) :
    G'.Reachable (γ u) (γ v) ↔ G.Reachable u v := by
  let e : G ≃g G' := ⟨γ, fun {a b} => h a b⟩
  exact e.reachable_iff (u := u) (v := v)

/-- An automorphism is an automorphism of the underlying graph. -/
private theorem rename_graph_adj_iff {H : AbsForest n m} {γ : Equiv.Perm (Fin m)} (hγ : IsIso H H γ)
    (u v : Fin m) : H.graph.Adj (γ u) (γ v) ↔ H.graph.Adj u v := by
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj, ne_eq, γ.injective.eq_iff,
    rename_nb_iff hγ]

/-- An automorphism maps components to components. -/
private theorem rename_mem_comp_iff {H : AbsForest n m} {γ : Equiv.Perm (Fin m)} (hγ : IsIso H H γ)
    (u v : Fin m) : γ v ∈ H.comp (γ u) ↔ v ∈ H.comp u := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact rename_reachable_iff γ (rename_graph_adj_iff hγ) u v

/-- Renaming the assignment by an automorphism transports the tree graph. -/
private theorem rename_treeGraph_adj {H : AbsForest n m} {γ : Equiv.Perm (Fin m)}
    (hγ : IsIso H H γ) (ϕ : Fin m → Pt n) (u v : Fin m) :
    (treeGraph H ϕ).Adj (γ u) (γ v) ↔ (treeGraph H (ϕ ∘ γ)).Adj u v := by
  simp only [treeGraph, SimpleGraph.fromRel_adj, ne_eq, γ.injective.eq_iff, rename_nb_iff hγ,
    Function.comp_apply]

/-- **Tree components under renaming**: `C_u(ϕ ∘ γ) = γ⁻¹ C_{γ u}(ϕ)`. -/
theorem mem_treeComp_comp_of_isIso {H : AbsForest n m} {γ : Equiv.Perm (Fin m)}
    (hγ : IsIso H H γ) (ϕ : Fin m → Pt n) (u v : Fin m) :
    v ∈ treeComp H (ϕ ∘ γ) u ↔ γ v ∈ treeComp H ϕ (γ u) := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (rename_reachable_iff γ (rename_treeGraph_adj hγ ϕ) u v).symm

/-- **Fixed sets under renaming**: `S_u(ϕ ∘ γ) = γ⁻¹ S_{γ u}(ϕ)`. -/
theorem mem_fixSet_comp_of_isIso {H : AbsForest n m} {γ : Equiv.Perm (Fin m)}
    (hγ : IsIso H H γ) (ϕ : Fin m → Pt n) (u v : Fin m) :
    v ∈ fixSet H (ϕ ∘ γ) u ↔ γ v ∈ fixSet H ϕ (γ u) := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_treeComp_comp_of_isIso hγ]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨w, hw, hwv⟩
    exact ⟨γ w, hw, (rename_graph_adj_iff hγ w v).mpr hwv⟩
  · rintro ⟨w, hw, hwv⟩
    refine ⟨γ.symm w, ?_, ?_⟩
    · rwa [Equiv.apply_symm_apply]
    · rw [← rename_graph_adj_iff hγ, Equiv.apply_symm_apply]
      exact hwv

/-- **Fixed data under renaming**: `W_u(ϕ ∘ γ)` is a fixed function of `W_{γ u}(ϕ)`. -/
theorem fixedData_comp_of_isIso {H : AbsForest n m} {γ : Equiv.Perm (Fin m)}
    (hγ : IsIso H H γ) (ϕ : Fin m → Pt n) (u : Fin m) :
    fixedData H (ϕ ∘ γ) u = ((fixedData H ϕ (γ u)).1.map γ.symm.toEmbedding,
      fun v => (fixedData H ϕ (γ u)).2 (γ v)) := by
  simp only [fixedData, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · ext v
    rw [Finset.mem_map_equiv, Equiv.symm_symm, mem_treeComp_comp_of_isIso hγ]
  · funext v
    simp only [mem_fixSet_comp_of_isIso hγ, Function.comp_apply]

/-- **The outside under renaming**: `out_c(ϕ ∘ γ) = out_{γ c}(ϕ) ∘ γ`. -/
theorem outside_comp_of_isIso {H : AbsForest n m} {γ : Equiv.Perm (Fin m)}
    (hγ : IsIso H H γ) (ϕ : Fin m → Pt n) (c : Fin m) :
    outside H c (ϕ ∘ γ) = fun v => outside H (γ c) ϕ (γ v) := by
  funext v
  simp only [outside, rename_mem_comp_iff hγ, Function.comp_apply]

/-- Renaming transports `FixedFun`: if `g` is a function of `W_u` and `out_c`, then
`ϕ ↦ g (ϕ ∘ γ)` is a function of `W_{γ u}` and `out_{γ c}`. -/
theorem FixedFun.comp_of_isIso {H : AbsForest n m} {γ : Equiv.Perm (Fin m)} (hγ : IsIso H H γ)
    {c u : Fin m} {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : FixedFun H c u g) :
    FixedFun H (γ c) (γ u) (fun ϕ => g (ϕ ∘ γ)) := by
  obtain ⟨h, hh⟩ := hg
  refine ⟨fun w o => h (w.1.map γ.symm.toEmbedding, fun v => w.2 (γ v)) (fun v => o (γ v)),
    fun ϕ => ?_⟩
  dsimp only
  rw [hh, fixedData_comp_of_isIso hγ, outside_comp_of_isIso hγ]

/-- The renamed boundary pattern on a component: `γ F ∩ U_{γ c} = γ (F ∩ U_c)`. -/
private theorem rename_mem_inter_iff {H : AbsForest n m} {γ : Equiv.Perm (Fin m)}
    (hγ : IsIso H H γ) (F : Finset (Fin m)) (c w : Fin m) :
    w ∈ F.map γ.toEmbedding ∩ H.comp (γ c) ↔ γ.symm w ∈ F ∩ H.comp c := by
  rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_map_equiv,
    ← rename_mem_comp_iff hγ c (γ.symm w), Equiv.apply_symm_apply]

/-- On a set of vertices lying in one tree component, the anchor does not matter. -/
private theorem rename_subset_treeComp_iff {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {A : Finset (Fin m)} {a b : Fin m} (ha : a ∈ A) (hb : b ∈ A) :
    A ⊆ treeComp H ϕ a ↔ A ⊆ treeComp H ϕ b := by
  have key : ∀ a b, a ∈ A → b ∈ A → A ⊆ treeComp H ϕ a → A ⊆ treeComp H ϕ b := by
    intro a b _ hb hA
    rw [treeComp_eq_of_mem (hA hb)]
    exact hA
  exact ⟨key a b ha hb, key b a hb ha⟩

/-- **Renaming preserves the coefficient space of a component**: for an automorphism `γ`,
`ϕ ↦ f (ϕ ∘ γ)` lies in the coefficient space of `γ c` for the pattern `γ F`. -/
theorem compCoef_comp_of_isIso {H : AbsForest n m} {γ : Equiv.Perm (Fin m)} (hγ : IsIso H H γ)
    {F : Finset (Fin m)} {c : Fin m} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ compCoef H F c X) :
    (fun ϕ => f (ϕ ∘ γ)) ∈ compCoef H (F.map γ.toEmbedding) (γ c) X := by
  have hiff : (F.map γ.toEmbedding ∩ H.comp (γ c)).Nonempty ↔ (F ∩ H.comp c).Nonempty := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨γ.symm w, (rename_mem_inter_iff hγ F c w).mp hw⟩
    · rintro ⟨v, hv⟩
      refine ⟨γ v, (rename_mem_inter_iff hγ F c (γ v)).mpr ?_⟩
      rwa [Equiv.symm_apply_apply]
  by_cases hne : (F ∩ H.comp c).Nonempty
  · have hne' := hiff.mpr hne
    obtain ⟨g, ⟨h, hh⟩, hfg⟩ := (mem_compCoef_of_nonempty hne).mp hf
    set d := (F ∩ H.comp c).min' hne with hd_def
    set d' := (F.map γ.toEmbedding ∩ H.comp (γ c)).min' hne' with hd'_def
    have hd : γ d ∈ F.map γ.toEmbedding ∩ H.comp (γ c) := by
      rw [rename_mem_inter_iff hγ, Equiv.symm_apply_apply]
      exact Finset.min'_mem _ hne
    have hd' : d' ∈ F.map γ.toEmbedding ∩ H.comp (γ c) := Finset.min'_mem _ hne'
    refine (mem_compCoef_of_nonempty hne').mpr
      ⟨fun ϕ => h ((fixedData H ϕ d').1.map γ.symm.toEmbedding, fun v => (fixedData H ϕ d').2 (γ v))
        (fun v => outside H (γ c) ϕ (γ v)),
       ⟨fun w o => h (w.1.map γ.symm.toEmbedding, fun v => w.2 (γ v)) (fun v => o (γ v)),
        fun _ => rfl⟩, fun ϕ => ?_⟩
    have hev : F ∩ H.comp c ⊆ treeComp H (ϕ ∘ γ) d ↔
        F.map γ.toEmbedding ∩ H.comp (γ c) ⊆ treeComp H ϕ d' := by
      rw [← rename_subset_treeComp_iff hd hd']
      constructor
      · intro hA w hw
        have := hA ((rename_mem_inter_iff hγ F c w).mp hw)
        rwa [mem_treeComp_comp_of_isIso hγ, Equiv.apply_symm_apply] at this
      · intro hA v hv
        rw [mem_treeComp_comp_of_isIso hγ]
        refine hA ((rename_mem_inter_iff hγ F c (γ v)).mpr ?_)
        rwa [Equiv.symm_apply_apply]
    simp only [hfg (ϕ ∘ γ)]
    by_cases hE : F.map γ.toEmbedding ∩ H.comp (γ c) ⊆ treeComp H ϕ d'
    · rw [ite_eq_left (hev.mpr hE), ite_eq_left hE, hh, fixedData_comp_of_isIso hγ,
        outside_comp_of_isIso hγ, fixedData_eq_of_mem (hE hd)]
    · rw [ite_eq_right (mt hev.mp hE), ite_eq_right hE]
  · have hne' : ¬ (F.map γ.toEmbedding ∩ H.comp (γ c)).Nonempty := mt hiff.mp hne
    obtain ⟨g, hg, hfg⟩ := (mem_compCoef_of_not_nonempty hne).mp hf
    refine (mem_compCoef_of_not_nonempty hne').mpr
      ⟨fun u ϕ => g (γ.symm u) (ϕ ∘ γ), fun u => ?_, fun ϕ => ?_⟩
    · have := FixedFun.comp_of_isIso hγ (hg (γ.symm u))
      rwa [Equiv.apply_symm_apply] at this
    · rw [hfg (ϕ ∘ γ)]
      refine Finset.sum_equiv γ (fun v => (rename_mem_comp_iff hγ c v).symm) fun v _ => ?_
      dsimp only
      rw [Equiv.symm_apply_apply]

/-- The boundary set under renaming: `bdSet B (ϕ ∘ γ) = F ↔ bdSet B ϕ = γ F`. -/
private theorem rename_bdSet_iff (B : Finset (Pt n)) (F : Finset (Fin m))
    (γ : Equiv.Perm (Fin m)) (ϕ : Fin m → Pt n) :
    bdSet B (ϕ ∘ γ) = F ↔ bdSet B ϕ = F.map γ.toEmbedding := by
  constructor
  · intro h
    ext v
    have hv := Finset.ext_iff.mp h (γ.symm v)
    simpa [bdSet, Function.comp_def] using hv
  · intro h
    ext u
    have hu := Finset.ext_iff.mp h (γ u)
    simpa [bdSet, Function.comp_def] using hu

/-- **The conditional distribution under renaming**: `μ_F(ϕ ∘ γ) = μ_{γ F}(ϕ)` for an
automorphism `γ`. -/
theorem condDist_comp_of_isIso {H : AbsForest n m} {γ : Equiv.Perm (Fin m)} (hγ : IsIso H H γ)
    (B : Finset (Pt n)) (F : Finset (Fin m)) (ϕ : Fin m → Pt n) :
    condDist ℓ H B F (ϕ ∘ γ) = condDist ℓ H B (F.map γ.toEmbedding) ϕ := by
  have hw : ∀ ψ : Fin m → Pt n, refWeight ℓ H (ψ ∘ γ) = refWeight ℓ H ψ :=
    fun ψ => (refWeight_iso hγ ψ).symm
  have hterm : ∀ ψ : Fin m → Pt n,
      (if bdSet B (ψ ∘ γ) = F then refWeight ℓ H (ψ ∘ γ) else 0) =
        if bdSet B ψ = F.map γ.toEmbedding then refWeight ℓ H ψ else 0 := by
    intro ψ
    exact if_congr (rename_bdSet_iff B F γ ψ) (hw ψ) rfl
  unfold condDist
  rw [hterm]
  congr 1
  exact (Fintype.sum_equiv (Equiv.arrowCongr γ.symm (Equiv.refl (Pt n))) _ _
    fun ψ => (hterm ψ).symm).symm

/-- **Renaming preserves the coefficient spaces** [WT26, proof of Observation 4.2]: an
automorphism `γ` maps the coefficient vectors for the boundary pattern `F` to those for
`γ(F)`. -/
theorem rename_mem_coefSub (H : AbsForest n m) {γ : Equiv.Perm (Fin m)} (hγ : γ ∈ aut H)
    (B : Finset (Pt n)) (F : Finset (Fin m)) {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hξ : ξ ∈ coefSub ℓ H B F X) :
    (WithLp.toLp 2 fun p : (Fin m → Pt n) × X => ξ (p.1 ∘ γ, p.2)) ∈
      coefSub ℓ H B (F.map γ.toEmbedding) X := by
  have hiso : IsIso H H γ := (Finset.mem_filter.mp hγ).2
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hξ
  refine Submodule.mem_map.mpr ⟨fun ϕ => f (ϕ ∘ γ), ?_, ?_⟩
  · refine Submodule.mem_iInf _ |>.mpr fun c => ?_
    have := compCoef_comp_of_isIso hiso (Submodule.mem_iInf _ |>.mp hf (γ.symm c))
    rwa [Equiv.apply_symm_apply] at this
  · ext p
    simp only [weightMap, LinearMap.coe_mk, AddHom.coe_mk, condDist_comp_of_isIso hiso]

/-! #### Normalizers and the coordinates of `dbMap`, `dbVec`, `goodVec` -/

/-- The normalizer `Z = ∑_ψ refWeight ψ` of `refDist`. -/
private def tensor_Z (ℓ : ℕ) (H : AbsForest n m) : ℝ := ∑ ψ, refWeight ℓ H ψ

/-- The normalizer `Z_F = ∑_ψ [bdSet ψ = F] refWeight ψ` of `condDist`. -/
private def tensor_ZF (ℓ : ℕ) (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m)) : ℝ :=
  ∑ ψ, if bdSet B ψ = F then refWeight ℓ H ψ else 0

private theorem tensor_refWeight_nonneg (H : AbsForest n m) (ϕ : Fin m → Pt n) :
    0 ≤ refWeight ℓ H ϕ :=
  Finset.prod_nonneg fun _ _ => kappa_nonneg _ _ _

private theorem tensor_refWeight_le_ZF {H : AbsForest n m} {B : Finset (Pt n)}
    {F : Finset (Fin m)} {ϕ : Fin m → Pt n} (hF : bdSet B ϕ = F) :
    refWeight ℓ H ϕ ≤ tensor_ZF ℓ H B F := by
  have h := Finset.single_le_sum (f := fun ψ => if bdSet B ψ = F then refWeight ℓ H ψ else 0)
    (fun ψ _ => by
      by_cases h : bdSet B ψ = F
      · simp only [h, ite_true]; exact tensor_refWeight_nonneg H ψ
      · simp [h]) (Finset.mem_univ ϕ)
  simp only [hF, ite_true] at h
  exact h

private theorem tensor_ZF_nonneg (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m)) :
    0 ≤ tensor_ZF ℓ H B F :=
  Finset.sum_nonneg fun ψ _ => by
    by_cases h : bdSet B ψ = F
    · simp only [h, ite_true]; exact tensor_refWeight_nonneg H ψ
    · simp [h]

private theorem tensor_ZF_le_Z (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m)) :
    tensor_ZF ℓ H B F ≤ tensor_Z ℓ H :=
  Finset.sum_le_sum fun ψ _ => by
    by_cases h : bdSet B ψ = F
    · simp [h]
    · simp only [h, ite_false]; exact tensor_refWeight_nonneg H ψ

private theorem tensor_condDist_of_ne {H : AbsForest n m} {B : Finset (Pt n)}
    {F : Finset (Fin m)} {ϕ : Fin m → Pt n} (hF : bdSet B ϕ ≠ F) : condDist ℓ H B F ϕ = 0 := by
  simp [condDist, hF]

private theorem tensor_condDist_of_eq {H : AbsForest n m} {B : Finset (Pt n)}
    {F : Finset (Fin m)} {ϕ : Fin m → Pt n} (hF : bdSet B ϕ = F) :
    condDist ℓ H B F ϕ = refWeight ℓ H ϕ / tensor_ZF ℓ H B F := by
  simp [condDist, hF, tensor_ZF]

/-- `√μ(ϕ) · √(Z_F / Z) = √(μ^{ref}(ϕ))` on the event `bdSet ϕ = F`. -/
private theorem tensor_sqrt_condDist_mul {H : AbsForest n m} {B : Finset (Pt n)}
    {F : Finset (Fin m)} {ϕ : Fin m → Pt n} (hF : bdSet B ϕ = F) :
    Real.sqrt (condDist ℓ H B F ϕ) * Real.sqrt (tensor_ZF ℓ H B F / tensor_Z ℓ H) =
      Real.sqrt (refDist ℓ H ϕ) := by
  have hw := tensor_refWeight_nonneg (ℓ := ℓ) H ϕ
  have hwF := tensor_refWeight_le_ZF (ℓ := ℓ) (H := H) hF
  have hZF := tensor_ZF_nonneg (ℓ := ℓ) H B F
  rw [tensor_condDist_of_eq hF, ← Real.sqrt_mul (div_nonneg hw hZF)]
  rcases eq_or_ne (tensor_ZF ℓ H B F) 0 with h0 | h0
  · have hw0 : refWeight ℓ H ϕ = 0 := le_antisymm (h0 ▸ hwF) hw
    simp [refDist, h0, hw0]
  · congr 1
    rw [refDist, div_mul_div_comm, mul_comm (tensor_ZF ℓ H B F) (tensor_Z ℓ H),
      mul_div_mul_right _ _ h0]
    rfl

/-- `√μ(ϕ) = √(Z / Z_F) · √(μ^{ref}(ϕ))` on the event `bdSet ϕ = F`. -/
private theorem tensor_sqrt_condDist {H : AbsForest n m} {B : Finset (Pt n)}
    {F : Finset (Fin m)} {ϕ : Fin m → Pt n} (hF : bdSet B ϕ = F) :
    Real.sqrt (condDist ℓ H B F ϕ) =
      Real.sqrt (tensor_Z ℓ H / tensor_ZF ℓ H B F) * Real.sqrt (refDist ℓ H ϕ) := by
  have hw := tensor_refWeight_nonneg (ℓ := ℓ) H ϕ
  have hZF := tensor_ZF_nonneg (ℓ := ℓ) H B F
  have hZ : 0 ≤ tensor_Z ℓ H := hZF.trans (tensor_ZF_le_Z H B F)
  rw [tensor_condDist_of_eq hF, ← Real.sqrt_mul (div_nonneg hZ hZF)]
  rcases eq_or_ne (tensor_Z ℓ H) 0 with h0 | h0
  · have hZF0 : tensor_ZF ℓ H B F = 0 := le_antisymm (h0 ▸ tensor_ZF_le_Z H B F) hZF
    simp [hZF0, h0]
  · congr 1
    rw [refDist, div_mul_div_comm, mul_comm (tensor_Z ℓ H) (refWeight ℓ H ϕ)]
    exact (mul_div_mul_right _ _ h0).symm

private theorem tensor_dbMap_apply (H : AbsForest n m)
    (ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) (q : X × DbReg (regSize n ℓ)) :
    dbMap ℓ H X ξ q = ∑ ϕ, if Valid ℓ H ϕ ∧ IsDbOf H ϕ q.2 then ξ (ϕ, q.1) else 0 := by
  have h : dbMap ℓ H X ξ q = ∑ p : (Fin m → Pt n) × X,
      (if Valid ℓ H p.1 ∧ p.2 = q.1 ∧ IsDbOf H p.1 q.2 then (1 : ℂ) else 0) * ξ p := rfl
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  by_cases hv : Valid ℓ H ϕ ∧ IsDbOf H ϕ q.2
  · rw [ite_eq_left hv, Finset.sum_eq_single q.1]
    · simp [hv]
    · intro x _ hx
      simp [hx]
    · simp
  · rw [ite_eq_right hv]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right (fun h' => hv ⟨h'.1, h'.2.2⟩), zero_mul]

private theorem tensor_dbMap_weightMap_apply (H : AbsForest n m) (μ : (Fin m → Pt n) → ℝ)
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) (q : X × DbReg (regSize n ℓ)) :
    dbMap ℓ H X (weightMap μ X f) q =
      ∑ ϕ, if Valid ℓ H ϕ ∧ IsDbOf H ϕ q.2 then ((Real.sqrt (μ ϕ) : ℝ) : ℂ) * f ϕ q.1 else 0 :=
  tensor_dbMap_apply H _ q

private theorem tensor_dbVec_apply (H : AbsForest n m) (ϕ : Fin m → Pt n)
    (I : DbReg (regSize n ℓ)) : dbVec ℓ H ϕ I = if IsDbOf H ϕ I then 1 else 0 := by
  simp only [dbVec, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single I]
  · by_cases h : IsDbOf H ϕ I <;> simp [h]
  · intro c _ hc
    by_cases h : IsDbOf H ϕ c <;> simp [h, Ne.symm hc]
  · simp

private theorem tensor_goodVec_apply (B : Finset (Pt n)) (D : Desc n) (I : DbReg (regSize n ℓ)) :
    goodVec ℓ B D I = ∑ ϕ, if GoodAsg ℓ B D ϕ ∧ IsDbOf D.H ϕ I then
      ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) else 0 := by
  simp only [goodVec, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  by_cases h : GoodAsg ℓ B D ϕ
  · by_cases h' : IsDbOf D.H ϕ I <;> simp [h, h', tensor_dbVec_apply]
  · simp [h]

/-! #### The inclusion `G_B(t) ⊗ ℂ^X ⊆ ⋃ dbMap(coefSub)` -/

/-- The embedding of a vector as the slice at `x`. -/
private def tensor_emb {Y : Type} [Fintype Y] (x : X) :
    EuclideanSpace ℂ Y →ₗ[ℂ] EuclideanSpace ℂ (X × Y) where
  toFun v := WithLp.toLp 2 fun q => if q.1 = x then v q.2 else 0
  map_add' v w := by ext q; by_cases h : q.1 = x <;> simp [h]
  map_smul' c v := by ext q; by_cases h : q.1 = x <;> simp [h]

private theorem tensor_sum_emb_slice {Y : Type} [Fintype Y] (ψ : EuclideanSpace ℂ (X × Y)) :
    ψ = ∑ x, tensor_emb x (slice x ψ) := by
  ext q
  simp [tensor_emb, slice, WithLp.ofLp_sum, Finset.sum_apply]

/-- On the event `bdSet ϕ = F`, the boundary condition of `GoodAsg` says that `F` meets each
component only in the tree component of the representative. -/
private theorem tensor_goodAsg_iff_of_bdSet {B : Finset (Pt n)} {D : Desc n} {F : Finset (Fin D.m)}
    {ϕ : Fin D.m → Pt n} (hF : bdSet B ϕ = F) :
    GoodAsg ℓ B D ϕ ↔ Valid ℓ D.H ϕ ∧ ∀ r ∈ D.reps,
      fixedData D.H ϕ r = fixedData D.H D.ϕ₀ r ∧ F ∩ D.H.comp r ⊆ treeComp D.H ϕ r := by
  have hmem : ∀ v, v ∈ F ↔ ϕ v ∈ B := fun v => by
    rw [← hF]; simp [bdSet]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, h4⟩, fun r hr => ⟨h2 r hr, fun v hv => ?_⟩⟩
    rw [Finset.mem_inter] at hv
    by_contra hc
    exact h3 r hr v (by simpa [AbsForest.comp] using hv.2) hc ((hmem v).1 hv.1)
  · rintro ⟨⟨h1, h4⟩, h⟩
    refine ⟨h1, fun r hr => (h r hr).1, fun r hr v hv hc hB => hc ((h r hr).2 ?_), h4⟩
    rw [Finset.mem_inter]
    exact ⟨(hmem v).2 hB, by simpa [AbsForest.comp] using hv⟩

private theorem tensor_eq_of_outside_eq {H : AbsForest n m} {c : Fin m} {ϕ ψ : Fin m → Pt n}
    (h : outside H c ϕ = outside H c ψ) {v : Fin m} (hv : v ∉ H.comp c) : ϕ v = ψ v := by
  have := congrFun h v
  simp only [outside, hv, ite_false, Option.some.injEq] at this
  exact this

/-- A scalar function that does not see the component of `c` is a function of the outside. -/
private theorem tensor_exists_outside_fun {H : AbsForest n m} {c : Fin m}
    (P : (Fin m → Pt n) → ℂ) (hP : ∀ ϕ ψ, (∀ v ∉ H.comp c, ϕ v = ψ v) → P ϕ = P ψ) :
    ∃ θ : (Fin m → Option (Pt n)) → ℂ, ∀ ϕ, P ϕ = θ (outside H c ϕ) := by
  refine ⟨fun o => if h : ∃ ϕ, outside H c ϕ = o then P h.choose else 0, fun ϕ => ?_⟩
  have h : ∃ ϕ', outside H c ϕ' = outside H c ϕ := ⟨ϕ, rfl⟩
  change P ϕ = dite _ _ _
  rw [dite_eq_left h]
  exact hP _ _ fun v hv => (tensor_eq_of_outside_eq h.choose_spec hv).symm

private theorem tensor_treeComp_eq_fst (H : AbsForest n m) (ϕ : Fin m → Pt n) (u : Fin m) :
    treeComp H ϕ u = (fixedData H ϕ u).1 := rfl

/-- The indicator of the fixed data of one representative (with the boundary condition) lies in
the coefficient space of its component. -/
private theorem tensor_single_mem_compCoef {H : AbsForest n m} {F : Finset (Fin m)} {c r : Fin m}
    (hr : r ∈ H.comp c) (w : FixedData n m) (v : EuclideanSpace ℂ X) :
    (fun ϕ => (if fixedData H ϕ r = w ∧ F ∩ H.comp r ⊆ treeComp H ϕ r then (1 : ℂ) else 0) • v)
      ∈ compCoef H F c X := by
  have hcr : H.comp r = H.comp c := comp_eq_of_mem hr
  by_cases hc : (F ∩ H.comp c).Nonempty
  · rw [mem_compCoef_of_nonempty hc]
    set c' := (F ∩ H.comp c).min' hc with hc'
    have hc'mem : c' ∈ F ∩ H.comp c := Finset.min'_mem _ hc
    refine ⟨fun ϕ => (if r ∈ treeComp H ϕ c' ∧ fixedData H ϕ c' = w then (1 : ℂ) else 0) • v,
      ⟨fun W _ => (if r ∈ W.1 ∧ W = w then (1 : ℂ) else 0) • v, fun ϕ => rfl⟩, fun ϕ => ?_⟩
    rw [hcr]
    by_cases h1 : F ∩ H.comp c ⊆ treeComp H ϕ c'
    · rw [ite_eq_left h1]
      by_cases h2 : r ∈ treeComp H ϕ c'
      · rw [fixedData_eq_of_mem h2, treeComp_eq_of_mem h2]
        simp [h1, h2]
      · have : ¬ (fixedData H ϕ r = w ∧ F ∩ H.comp c ⊆ treeComp H ϕ r) := fun h => by
          have hm : c' ∈ treeComp H ϕ r := h.2 hc'mem
          exact h2 (treeComp_eq_of_mem hm ▸ mem_treeComp_self H ϕ r)
        simp [this, h2]
    · rw [ite_eq_right h1]
      have : ¬ (fixedData H ϕ r = w ∧ F ∩ H.comp c ⊆ treeComp H ϕ r) := fun h => by
        have hm : c' ∈ treeComp H ϕ r := h.2 hc'mem
        exact h1 (treeComp_eq_of_mem hm ▸ h.2)
      simp [this]
  · rw [mem_compCoef_of_not_nonempty hc]
    refine ⟨fun u ϕ => if u = r then
      (if fixedData H ϕ r = w ∧ F ∩ H.comp r ⊆ treeComp H ϕ r then (1 : ℂ) else 0) • v else 0,
      fun u => ?_, fun ϕ => ?_⟩
    · by_cases hu : u = r
      · subst hu
        exact ⟨fun W _ => (if W = w ∧ F ∩ H.comp u ⊆ W.1 then (1 : ℂ) else 0) • v,
          fun ϕ => by simp only [ite_true, tensor_treeComp_eq_fst]; congr⟩
      · exact ⟨fun _ _ => 0, fun ϕ => by simp [hu]⟩
    · rw [Finset.sum_ite_eq' (H.comp c) r, ite_eq_left hr]

/-- The indicator that every representative has the prescribed fixed data and that `F` lies in
the tree components of the representatives is a coefficient function. -/
private theorem tensor_ind_mem_compCoef {H : AbsForest n m} {F : Finset (Fin m)}
    {reps : Finset (Fin m)} (hreps : ∀ u, ∃! r, r ∈ reps ∧ H.graph.Reachable u r)
    (w : Fin m → FixedData n m) (v : EuclideanSpace ℂ X) (c : Fin m) :
    (fun ϕ => (if ∀ r ∈ reps, fixedData H ϕ r = w r ∧ F ∩ H.comp r ⊆ treeComp H ϕ r
      then (1 : ℂ) else 0) • v) ∈ compCoef H F c X := by
  obtain ⟨r, ⟨hr, hcr⟩, hu⟩ := hreps c
  have hrc : r ∈ H.comp c := by simpa [AbsForest.comp] using hcr
  -- the other representatives do not see the component of `c`
  have hdisj : ∀ r' ∈ reps, r' ≠ r → ∀ v ∈ H.comp r', v ∉ H.comp c := by
    intro r' hr' hne v hv hvc
    refine hne (hu r' ⟨hr', ?_⟩)
    have h1 : H.graph.Reachable c v := by simpa [AbsForest.comp] using hvc
    have h2 : H.graph.Reachable r' v := by simpa [AbsForest.comp] using hv
    exact h1.trans h2.symm
  obtain ⟨θ, hθ⟩ := tensor_exists_outside_fun (H := H) (c := c)
    (fun ϕ => if ∀ r' ∈ reps, r' ≠ r →
      fixedData H ϕ r' = w r' ∧ F ∩ H.comp r' ⊆ treeComp H ϕ r' then (1 : ℂ) else 0)
    (fun ϕ ψ h => by
      have hfd : ∀ r' ∈ reps, r' ≠ r → fixedData H ϕ r' = fixedData H ψ r' :=
        fun r' hr' hne => fixedData_congr fun v hv => h v (hdisj r' hr' hne v hv)
      have hiff : (∀ r' ∈ reps, r' ≠ r →
          fixedData H ϕ r' = w r' ∧ F ∩ H.comp r' ⊆ treeComp H ϕ r') ↔
          (∀ r' ∈ reps, r' ≠ r →
          fixedData H ψ r' = w r' ∧ F ∩ H.comp r' ⊆ treeComp H ψ r') := by
        simp only [tensor_treeComp_eq_fst]
        exact forall₂_congr fun r' hr' => imp_congr_right fun hne => by rw [hfd r' hr' hne]
      simp only [hiff])
  have hmem := compCoef_smul_outside θ (tensor_single_mem_compCoef (F := F) hrc (w r) v)
  convert hmem using 2 with ϕ
  rw [← hθ, smul_smul]
  congr 1
  by_cases h1 : fixedData H ϕ r = w r ∧ F ∩ H.comp r ⊆ treeComp H ϕ r
  · by_cases h2 : ∀ r' ∈ reps, r' ≠ r →
        fixedData H ϕ r' = w r' ∧ F ∩ H.comp r' ⊆ treeComp H ϕ r'
    · have : ∀ r' ∈ reps, fixedData H ϕ r' = w r' ∧ F ∩ H.comp r' ⊆ treeComp H ϕ r' :=
        fun r' hr' => if hne : r' = r then hne ▸ h1 else h2 r' hr' hne
      rw [ite_eq_left this, ite_eq_left h2, ite_eq_left h1, mul_one]
    · have : ¬ ∀ r' ∈ reps, fixedData H ϕ r' = w r' ∧ F ∩ H.comp r' ⊆ treeComp H ϕ r' :=
        fun h => h2 fun r' hr' _ => h r' hr'
      rw [ite_eq_right this, ite_eq_right h2, zero_mul]
  · have : ¬ ∀ r' ∈ reps, fixedData H ϕ r' = w r' ∧ F ∩ H.comp r' ⊆ treeComp H ϕ r' :=
      fun h => h1 (h r hr)
    rw [ite_eq_right this, ite_eq_right h1, mul_zero]

/-- The coefficient function of the part of a canonical good vector with boundary pattern `F`
(slice `x`): `√(Z_F / Z) · 1[W_{r_i} = W_{r_i}(ϕ₀), F ∩ U_i ⊆ C_{r_i} ∀ i] e_x`. -/
private def tensor_coefOf (ℓ : ℕ) (B : Finset (Pt n)) (D : Desc n) (F : Finset (Fin D.m))
    (x : X) : (Fin D.m → Pt n) → EuclideanSpace ℂ X :=
  fun ϕ => (if ∀ r ∈ D.reps, fixedData D.H ϕ r = fixedData D.H D.ϕ₀ r ∧
      F ∩ D.H.comp r ⊆ treeComp D.H ϕ r then (1 : ℂ) else 0) •
    (((Real.sqrt (tensor_ZF ℓ D.H B F / tensor_Z ℓ D.H) : ℝ) : ℂ) • EuclideanSpace.single x 1)

omit [Fintype X] in
private theorem tensor_coefOf_apply (B : Finset (Pt n)) (D : Desc n) (F : Finset (Fin D.m))
    (x : X) (ϕ : Fin D.m → Pt n) (y : X) :
    tensor_coefOf ℓ B D F x ϕ y = (if ∀ r ∈ D.reps, fixedData D.H ϕ r = fixedData D.H D.ϕ₀ r ∧
      F ∩ D.H.comp r ⊆ treeComp D.H ϕ r then (1 : ℂ) else 0) *
      (((Real.sqrt (tensor_ZF ℓ D.H B F / tensor_Z ℓ D.H) : ℝ) : ℂ) * if y = x then 1 else 0) := by
  simp only [tensor_coefOf, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]

private theorem tensor_coefOf_mem (B : Finset (Pt n)) (D : Desc n) (F : Finset (Fin D.m))
    (x : X) : tensor_coefOf ℓ B D F x ∈ coefS D.H F X :=
  Submodule.mem_iInf _ |>.mpr fun c =>
    tensor_ind_mem_compCoef D.reps_spec (fun r => fixedData D.H D.ϕ₀ r) _ c

private theorem tensor_emb_goodVec (B : Finset (Pt n)) (D : Desc n) (x : X) :
    tensor_emb x (goodVec ℓ B D) =
      ∑ F, dbMap ℓ D.H X (weightMap (condDist ℓ D.H B F) X (tensor_coefOf ℓ B D F x)) := by
  ext q
  simp only [WithLp.ofLp_sum, Finset.sum_apply, tensor_dbMap_weightMap_apply,
    tensor_coefOf_apply]
  rw [Finset.sum_comm]
  change (if q.1 = x then goodVec ℓ B D q.2 else 0) = _
  by_cases hq : q.1 = x
  · rw [ite_eq_left hq, tensor_goodVec_apply]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    rw [Finset.sum_eq_single (bdSet B ϕ)]
    · rw [tensor_goodAsg_iff_of_bdSet (D := D) rfl]
      have hS := tensor_sqrt_condDist_mul (ℓ := ℓ) (H := D.H) (B := B) (ϕ := ϕ) rfl
      by_cases hV : Valid ℓ D.H ϕ
      · by_cases hI : IsDbOf D.H ϕ q.2
        · by_cases hA : ∀ r ∈ D.reps, fixedData D.H ϕ r = fixedData D.H D.ϕ₀ r ∧
              bdSet B ϕ ∩ D.H.comp r ⊆ treeComp D.H ϕ r
          · rw [ite_eq_left ⟨⟨hV, hA⟩, hI⟩, ite_eq_left ⟨hV, hI⟩, ite_eq_left hA, ite_eq_left hq,
              ← hS]
            push_cast
            ring
          · rw [ite_eq_right fun h => hA h.1.2, ite_eq_left ⟨hV, hI⟩, ite_eq_right hA]
            ring
        · rw [ite_eq_right fun h => hI h.2, ite_eq_right fun h => hI h.2]
      · rw [ite_eq_right fun h => hV h.1.1, ite_eq_right fun h => hV h.1]
    · intro F _ hF
      simp [tensor_condDist_of_ne (Ne.symm hF)]
    · simp
  · rw [ite_eq_right hq]
    refine (Finset.sum_eq_zero fun ϕ _ => Finset.sum_eq_zero fun F _ => ?_).symm
    simp [hq]

/-- **The inclusion `G_B(t) ⊗ ℂ^X ⊆ ⨆ dbMap(coefSub)`.** -/
private theorem tensor_goodSpaceW_le (B : Finset (Pt n)) (t : ℕ) :
    goodSpaceW X ℓ B t ≤ ⨆ (m : ℕ) (H : AbsForest n m) (_ : H.records ≤ t) (F : Finset (Fin m)),
      (coefSub ℓ H B F X).map (dbMap ℓ H X : _ →ₗ[ℂ] _) := by
  intro ψ hψ
  rw [tensor_sum_emb_slice ψ]
  refine Submodule.sum_mem _ fun x _ => ?_
  have hle : goodSpace ℓ B t ≤ (⨆ (m : ℕ) (H : AbsForest n m) (_ : H.records ≤ t)
      (F : Finset (Fin m)), (coefSub ℓ H B F X).map (dbMap ℓ H X : _ →ₗ[ℂ] _)).comap
      (tensor_emb x) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, tensor_emb_goodVec]
    refine Submodule.sum_mem _ fun F _ => ?_
    exact Submodule.mem_iSup_of_mem D.m <| Submodule.mem_iSup_of_mem D.H <|
      Submodule.mem_iSup_of_mem hD <| Submodule.mem_iSup_of_mem F <|
      Submodule.mem_map_of_mem <| Submodule.mem_map_of_mem <| tensor_coefOf_mem B D F x
  exact hle ((Submodule.mem_iInf _).mp hψ x)

/-! #### Coefficient functions are sums of products of basic generators -/

/-- A basic generator of the coefficient space of a component, with anchor `a` and fixed data `κ`:
`1[F ∩ U ⊆ C_a(ϕ), W_a(ϕ) = κ]`. -/
private def tensor_gen (H : AbsForest n m) (F : Finset (Fin m)) (a : Fin m) (κ : FixedData n m)
    (ϕ : Fin m → Pt n) : ℂ :=
  if F ∩ H.comp a ⊆ treeComp H ϕ a ∧ fixedData H ϕ a = κ then 1 else 0

/-- The span of the basic generators of the component of `r`. -/
private def tensor_genSpan (H : AbsForest n m) (F : Finset (Fin m)) (r : Fin m) :
    Submodule ℂ ((Fin m → Pt n) → ℂ) :=
  Submodule.span ℂ {s | ∃ a ∈ H.comp r, ∃ κ, s = tensor_gen H F a κ}

/-- `ϕ` with the values on `V` replaced by those of `ψ`. -/
private def tensor_merge (ϕ ψ : Fin m → Pt n) (V : Finset (Fin m)) : Fin m → Pt n :=
  fun v => if v ∈ V then ψ v else ϕ v

private theorem tensor_merge_self (ϕ : Fin m → Pt n) (V : Finset (Fin m)) :
    tensor_merge ϕ ϕ V = ϕ := by
  funext v; simp [tensor_merge]

private theorem tensor_merge_empty (ϕ ψ : Fin m → Pt n) : tensor_merge ϕ ψ ∅ = ϕ := by
  funext v; simp [tensor_merge]

private theorem tensor_merge_univ (ϕ ψ : Fin m → Pt n) : tensor_merge ϕ ψ Finset.univ = ψ := by
  funext v; simp [tensor_merge]

private theorem tensor_merge_merge (ϕ ψ ψ' : Fin m → Pt n) (C V : Finset (Fin m)) :
    tensor_merge (tensor_merge ϕ ψ' C) ψ V = tensor_merge ϕ (tensor_merge ψ' ψ V) (C ∪ V) := by
  funext v
  simp only [tensor_merge, Finset.mem_union]
  by_cases hV : v ∈ V <;> by_cases hC : v ∈ C <;> simp [hV, hC]

/-- For a coefficient function `g` of the component of `r` and a fixed outside, the restriction
to the component is a combination of basic generators (each coordinate). -/
private theorem tensor_slice_mem_genSpan {H : AbsForest n m} {F : Finset (Fin m)} {r : Fin m}
    {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : g ∈ compCoef H F r X)
    (ϕ : Fin m → Pt n) (x : X) :
    (fun χ => g (tensor_merge ϕ χ (H.comp r)) x) ∈ tensor_genSpan H F r := by
  have hfd : ∀ χ, ∀ u ∈ H.comp r,
      fixedData H (tensor_merge ϕ χ (H.comp r)) u = fixedData H χ u := fun χ u hu =>
    fixedData_congr fun v hv => by
      rw [comp_eq_of_mem hu] at hv
      simp [tensor_merge, hv]
  have hout : ∀ χ, outside H r (tensor_merge ϕ χ (H.comp r)) = outside H r ϕ := fun χ => by
    funext v
    by_cases hv : v ∈ H.comp r <;> simp [outside, tensor_merge, hv]
  by_cases hc : (F ∩ H.comp r).Nonempty
  · obtain ⟨g', ⟨k, hk⟩, hg'⟩ := (mem_compCoef_of_nonempty hc).mp hg
    have hc'mem : (F ∩ H.comp r).min' hc ∈ H.comp r :=
      (Finset.mem_inter.mp (Finset.min'_mem _ hc)).2
    have heq : (fun χ => g (tensor_merge ϕ χ (H.comp r)) x) =
        ∑ κ, k κ (outside H r ϕ) x • tensor_gen H F ((F ∩ H.comp r).min' hc) κ := by
      funext χ
      rw [hg', hk, hout, tensor_treeComp_eq_fst, hfd χ _ hc'mem]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor_gen,
        comp_eq_of_mem hc'mem, tensor_treeComp_eq_fst]
      by_cases h : F ∩ H.comp r ⊆ (fixedData H χ ((F ∩ H.comp r).min' hc)).1
      · simp only [h, true_and, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ]
      · simp [h]
    rw [heq]
    exact Submodule.sum_mem _ fun κ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hc'mem, κ, rfl⟩)
  · obtain ⟨g', hg'1, hg'⟩ := (mem_compCoef_of_not_nonempty hc).mp hg
    choose k hk using hg'1
    have heq : (fun χ => g (tensor_merge ϕ χ (H.comp r)) x) =
        ∑ u ∈ H.comp r, ∑ κ, k u κ (outside H r ϕ) x • tensor_gen H F u κ := by
      funext χ
      rw [hg']
      simp only [WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hFu : F ∩ H.comp u ⊆ treeComp H χ u := by
        rw [comp_eq_of_mem hu, Finset.not_nonempty_iff_eq_empty.mp hc]
        exact Finset.empty_subset _
      simp only [tensor_gen, hFu, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rw [hk, hout, hfd χ u hu]
    rw [heq]
    exact Submodule.sum_mem _ fun u hu => Submodule.sum_mem _ fun κ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, κ, rfl⟩)

/-- A linear projection onto a subspace. -/
private theorem tensor_exists_proj {E : Type*} [AddCommGroup E] [Module ℂ E] (S : Submodule ℂ E) :
    ∃ P : E →ₗ[ℂ] E, (∀ s, P s ∈ S) ∧ ∀ s ∈ S, P s = s := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective S.subtype S.ker_subtype
  refine ⟨S.subtype ∘ₗ g, fun s => (g s).2, fun s hs => ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hg ⟨s, hs⟩)
  simpa using this

/-- **The projection identity** for one component: with a projection `P` onto the span of the
basic generators of the component of `r`,
`g ϕ = ∑_ψ (P δ_ψ)(ϕ) • g(ϕ with the component replaced by ψ)`. -/
private theorem tensor_proj_identity {H : AbsForest n m} {F : Finset (Fin m)} {r : Fin m}
    (P : ((Fin m → Pt n) → ℂ) →ₗ[ℂ] ((Fin m → Pt n) → ℂ))
    (hP : ∀ s ∈ tensor_genSpan H F r, P s = s) {g : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hg : g ∈ compCoef H F r X) (ϕ : Fin m → Pt n) :
    g ϕ = ∑ ψ, P (fun χ => if χ = ψ then 1 else 0) ϕ • g (tensor_merge ϕ ψ (H.comp r)) := by
  ext x
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  set s : (Fin m → Pt n) → ℂ := fun χ => g (tensor_merge ϕ χ (H.comp r)) x with hs
  have hsmem : s ∈ tensor_genSpan H F r := tensor_slice_mem_genSpan hg ϕ x
  have hdec : s = ∑ ψ, s ψ • (fun χ => if χ = ψ then (1 : ℂ) else 0) := by
    funext χ
    simp [Finset.sum_apply]
  have h1 : s ϕ = g ϕ x := by simp only [hs, tensor_merge_self]
  have h2 : s ϕ = ∑ ψ, s ψ * P (fun χ => if χ = ψ then 1 else 0) ϕ :=
    calc s ϕ = P s ϕ := (congrFun (hP s hsmem) ϕ).symm
      _ = P (∑ ψ, s ψ • (fun χ => if χ = ψ then (1 : ℂ) else 0)) ϕ := by rw [← hdec]
      _ = ∑ ψ, s ψ * P (fun χ => if χ = ψ then 1 else 0) ϕ := by
        simp [map_sum, Finset.sum_apply]
  rw [← h1, h2]
  exact Finset.sum_congr rfl fun ψ _ => mul_comm _ _

/-- The least vertex of each component. -/
private def tensor_reps (H : AbsForest n m) : Finset (Fin m) :=
  Finset.univ.filter fun u => ∀ v ∈ H.comp u, u ≤ v

private theorem tensor_reps_cover (H : AbsForest n m) (v : Fin m) :
    ∃ r ∈ tensor_reps H, v ∈ H.comp r := by
  have hne : (H.comp v).Nonempty := ⟨v, mem_comp_self H v⟩
  have hr : (H.comp v).min' hne ∈ H.comp v := Finset.min'_mem _ hne
  have hrv : H.comp ((H.comp v).min' hne) = H.comp v := comp_eq_of_mem hr
  refine ⟨(H.comp v).min' hne, ?_, by rw [hrv]; exact mem_comp_self H v⟩
  simp only [tensor_reps, Finset.mem_filter, Finset.mem_univ, true_and]
  intro w hw
  rw [hrv] at hw
  exact Finset.min'_le _ _ hw

private theorem tensor_reps_unique {H : AbsForest n m} {r₁ r₂ v : Fin m}
    (h₁ : r₁ ∈ tensor_reps H) (h₂ : r₂ ∈ tensor_reps H) (hv₁ : v ∈ H.comp r₁)
    (hv₂ : v ∈ H.comp r₂) : r₁ = r₂ := by
  have e₁ := comp_eq_of_mem hv₁
  have e₂ := comp_eq_of_mem hv₂
  simp only [tensor_reps, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  refine le_antisymm (h₁ r₂ ?_) (h₂ r₁ ?_)
  · rw [← e₁, e₂]; exact mem_comp_self H r₂
  · rw [← e₂, e₁]; exact mem_comp_self H r₁

private theorem tensor_biUnion_reps (H : AbsForest n m) :
    (tensor_reps H).biUnion H.comp = Finset.univ := by
  refine Finset.eq_univ_of_forall fun v => ?_
  obtain ⟨r, hr, hv⟩ := tensor_reps_cover H v
  exact Finset.mem_biUnion.mpr ⟨r, hr, hv⟩

/-- The functions obtained after processing the components of the representatives in `R`:
products of basic generators of these components times `f` with these components pinned. -/
private def tensor_T (H : AbsForest n m) (F : Finset (Fin m))
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) (R : Finset (Fin m)) :
    Submodule ℂ ((Fin m → Pt n) → EuclideanSpace ℂ X) :=
  Submodule.span ℂ {g | ∃ (a : Fin m → Fin m) (κ : Fin m → FixedData n m) (ψ : Fin m → Pt n),
    (∀ r ∈ R, a r ∈ H.comp r) ∧
    g = fun ϕ => (∏ r ∈ R, tensor_gen H F (a r) (κ r) ϕ) • f (tensor_merge ϕ ψ (R.biUnion H.comp))}

/-- Multiplication by `c · s`, linear in `s`. -/
private def tensor_mulMap (c : (Fin m → Pt n) → ℂ) (w : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ((Fin m → Pt n) → ℂ) →ₗ[ℂ] ((Fin m → Pt n) → EuclideanSpace ℂ X) where
  toFun s ϕ := (c ϕ * s ϕ) • w ϕ
  map_add' s s' := by funext ϕ; simp [mul_add, add_smul]
  map_smul' z s := by funext ϕ; simp [smul_smul, mul_left_comm]

/-- Processing one more component. -/
private theorem tensor_T_step {H : AbsForest n m} {F : Finset (Fin m)}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X) {r₀ : Fin m}
    {R : Finset (Fin m)} (hr₀ : r₀ ∈ tensor_reps H) (hR : R ⊆ tensor_reps H) (hr₀R : r₀ ∉ R) :
    tensor_T H F f R ≤ tensor_T H F f (insert r₀ R) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, κ, ψ, ha, rfl⟩
  have hdisj : ∀ v ∈ H.comp r₀, v ∉ R.biUnion H.comp := by
    intro v hv hvV
    obtain ⟨r, hr, hvr⟩ := Finset.mem_biUnion.mp hvV
    exact hr₀R (tensor_reps_unique hr₀ (hR hr) hv hvr ▸ hr)
  have hg : (fun ϕ => f (tensor_merge ϕ ψ (R.biUnion H.comp))) ∈ compCoef H F r₀ X :=
    compCoef_comp (fun ϕ => tensor_merge ϕ ψ (R.biUnion H.comp))
      (fun ϕ v hv => by simp [tensor_merge, hdisj v hv])
      (fun ϕ ϕ' h => by
        funext v
        by_cases hv : v ∈ H.comp r₀
        · simp [outside, hv]
        · simp [outside, hv, tensor_merge, tensor_eq_of_outside_eq h hv])
      ((Submodule.mem_iInf _).mp hf r₀)
  obtain ⟨P, hP1, hP2⟩ := tensor_exists_proj (tensor_genSpan H F r₀)
  have heq : (fun ϕ => (∏ r ∈ R, tensor_gen H F (a r) (κ r) ϕ) •
      f (tensor_merge ϕ ψ (R.biUnion H.comp))) =
      ∑ ψ', tensor_mulMap (fun ϕ => ∏ r ∈ R, tensor_gen H F (a r) (κ r) ϕ)
        (fun ϕ => f (tensor_merge ϕ (tensor_merge ψ' ψ (R.biUnion H.comp))
          ((insert r₀ R).biUnion H.comp)))
        (P (fun χ => if χ = ψ' then 1 else 0)) := by
    funext ϕ
    have hid := tensor_proj_identity P hP2 hg ϕ
    rw [hid, Finset.smul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ψ' _ => ?_
    simp only [tensor_mulMap, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, tensor_merge_merge,
      Finset.biUnion_insert]
  rw [SetLike.mem_coe, heq]
  refine Submodule.sum_mem _ fun ψ' _ => ?_
  have hmap : (tensor_genSpan H F r₀).map (tensor_mulMap
      (fun ϕ => ∏ r ∈ R, tensor_gen H F (a r) (κ r) ϕ)
      (fun ϕ => f (tensor_merge ϕ (tensor_merge ψ' ψ (R.biUnion H.comp))
        ((insert r₀ R).biUnion H.comp)))) ≤ tensor_T H F f (insert r₀ R) := by
    rw [tensor_genSpan, Submodule.map_span_le]
    rintro _ ⟨a', ha', κ', rfl⟩
    refine Submodule.subset_span ⟨Function.update a r₀ a', Function.update κ r₀ κ',
      tensor_merge ψ' ψ (R.biUnion H.comp), fun r hr => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hr with rfl | hr
      · simpa using ha'
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hr hr₀R)]
        exact ha r hr
    · funext ϕ
      simp only [tensor_mulMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.prod_insert hr₀R, Function.update_self, Function.update_self, mul_comm]
      congr 2
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hr hr₀R),
        Function.update_of_ne (ne_of_mem_of_not_mem hr hr₀R)]
  exact hmap (Submodule.mem_map_of_mem (hP1 _))

private def tensor_pt0 : Pt n := ⟨0, Nat.two_pow_pos _⟩

/-- **Every coefficient function is a combination of products of basic generators**, one per
component, times constant vectors. -/
private theorem tensor_mem_T {H : AbsForest n m} {F : Finset (Fin m)}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X) :
    f ∈ tensor_T H F f (tensor_reps H) := by
  have key : ∀ R ⊆ tensor_reps H, f ∈ tensor_T H F f R := by
    intro R hR
    induction R using Finset.induction_on with
    | empty =>
      refine Submodule.subset_span ⟨id, fun _ => (∅, fun _ => none), fun _ => tensor_pt0,
        fun r hr => absurd hr (Finset.notMem_empty r), ?_⟩
      funext ϕ
      rw [Finset.biUnion_empty, tensor_merge_empty, Finset.prod_empty, one_smul]
    | insert r₀ R hr₀R ih =>
      have hR' : R ⊆ tensor_reps H := (Finset.subset_insert _ _).trans hR
      exact tensor_T_step hf (hR (Finset.mem_insert_self _ _)) hR' hr₀R (ih hR')
  exact key _ subset_rfl

/-! #### Products of basic generators give multiples of canonical good vectors -/

private theorem tensor_eq_of_fixedData_eq {H : AbsForest n m} {ϕ ψ : Fin m → Pt n} {u v : Fin m}
    (h : fixedData H ϕ u = fixedData H ψ u) (hv : v ∈ treeComp H ϕ u) : ϕ v = ψ v := by
  have htc : treeComp H ϕ u = treeComp H ψ u := congrArg Prod.fst h
  have h2 := congrFun (congrArg Prod.snd h) v
  have hv1 : v ∈ fixSet H ϕ u := treeComp_subset_fixSet H ϕ u hv
  have hv2 : v ∈ fixSet H ψ u := treeComp_subset_fixSet H ψ u (htc ▸ hv)
  simp only [fixedData] at h2
  rw [ite_eq_left hv1, ite_eq_left hv2] at h2
  exact Option.some.inj h2

private theorem tensor_mem_comp_iff {H : AbsForest n m} {u v : Fin m} :
    v ∈ H.comp u ↔ H.graph.Reachable u v := by
  simp [AbsForest.comp]

/-- The anchors of a product of basic generators form a set of representatives. -/
private theorem tensor_image_spec {H : AbsForest n m} {a : Fin m → Fin m}
    (ha : ∀ r ∈ tensor_reps H, a r ∈ H.comp r) :
    ∀ u, ∃! r', r' ∈ (tensor_reps H).image a ∧ H.graph.Reachable u r' := by
  intro u
  obtain ⟨r, hr, hur⟩ := tensor_reps_cover H u
  refine ⟨a r, ⟨Finset.mem_image_of_mem a hr, ?_⟩, ?_⟩
  · exact (tensor_mem_comp_iff.mp hur).symm.trans (tensor_mem_comp_iff.mp (ha r hr))
  · rintro r' ⟨hr', hur'⟩
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hr'
    have hu : u ∈ H.comp r₁ :=
      tensor_mem_comp_iff.mpr ((tensor_mem_comp_iff.mp (ha r₁ hr₁)).trans hur'.symm)
    rw [tensor_reps_unique hr₁ hr hu hur]

/-- **The good assignments of the description with anchors `a`** are the valid assignments with
boundary pattern `F` in the event of the product of basic generators (if some assignment with
pattern `F` is in that event). -/
private theorem tensor_goodAsg_iff {B : Finset (Pt n)} {H : AbsForest n m} {F : Finset (Fin m)}
    {a : Fin m → Fin m} (ha : ∀ r ∈ tensor_reps H, a r ∈ H.comp r) {κ : Fin m → FixedData n m}
    {ϕ₀ : Fin m → Pt n} (h0 : bdSet B ϕ₀ = F)
    (hE0 : ∀ r ∈ tensor_reps H,
      F ∩ H.comp (a r) ⊆ treeComp H ϕ₀ (a r) ∧ fixedData H ϕ₀ (a r) = κ r)
    (ϕ : Fin m → Pt n) :
    GoodAsg ℓ B ⟨m, H, (tensor_reps H).image a, tensor_image_spec ha, ϕ₀⟩ ϕ ↔
      Valid ℓ H ϕ ∧ bdSet B ϕ = F ∧ ∀ r ∈ tensor_reps H,
        F ∩ H.comp (a r) ⊆ treeComp H ϕ (a r) ∧ fixedData H ϕ (a r) = κ r := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hfd : ∀ r ∈ tensor_reps H, fixedData H ϕ (a r) = fixedData H ϕ₀ (a r) :=
      fun r hr => h2 (a r) (Finset.mem_image_of_mem a hr)
    have htc : ∀ r ∈ tensor_reps H, treeComp H ϕ (a r) = treeComp H ϕ₀ (a r) :=
      fun r hr => congrArg Prod.fst (hfd r hr)
    refine ⟨⟨h1, h4⟩, ?_, fun r hr => ⟨(htc r hr) ▸ (hE0 r hr).1,
      (hfd r hr).trans (hE0 r hr).2⟩⟩
    ext v
    obtain ⟨r, hr, hv⟩ := tensor_reps_cover H v
    have hva : v ∈ H.comp (a r) := by rw [comp_eq_of_mem (ha r hr)]; exact hv
    by_cases hvt : v ∈ treeComp H ϕ (a r)
    · have hϕv : ϕ v = ϕ₀ v := tensor_eq_of_fixedData_eq (hfd r hr) hvt
      rw [← h0]
      simp [bdSet, hϕv]
    · have hnB : ϕ v ∉ B := h3 (a r) (Finset.mem_image_of_mem a hr) v
        (tensor_mem_comp_iff.mp hva) hvt
      have hnF : v ∉ F := fun hvF => hvt ((htc r hr) ▸
        (hE0 r hr).1 (Finset.mem_inter.mpr ⟨hvF, hva⟩))
      simp [bdSet, hnB, hnF]
  · rintro ⟨⟨h1, h4⟩, hF, hE⟩
    refine ⟨h1, ?_, ?_, h4⟩
    · intro r' hr'
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
      exact (hE r hr).2.trans (hE0 r hr).2.symm
    · intro r' hr' v hv hvt hvB
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
      have hvF : v ∈ F := by rw [← hF]; simp [bdSet, hvB]
      exact hvt ((hE r hr).1 (Finset.mem_inter.mpr ⟨hvF, tensor_mem_comp_iff.mpr hv⟩))

/-- **A product of basic generators (one per component) times a constant vector** is mapped into
the good space: it is a multiple of the canonical good vector of the description with these
anchors, or zero. -/
private theorem tensor_prod_mem_goodSpace {B : Finset (Pt n)} {t : ℕ} {H : AbsForest n m}
    (hH : H.records ≤ t) (F : Finset (Fin m)) {a : Fin m → Fin m}
    (ha : ∀ r ∈ tensor_reps H, a r ∈ H.comp r) (κ : Fin m → FixedData n m)
    (v : EuclideanSpace ℂ X) (x : X) :
    slice x (dbMap ℓ H X (weightMap (condDist ℓ H B F) X
      (fun ϕ => (∏ r ∈ tensor_reps H, tensor_gen H F (a r) (κ r) ϕ) • v))) ∈ goodSpace ℓ B t := by
  have hprod : ∀ ϕ, ∏ r ∈ tensor_reps H, tensor_gen H F (a r) (κ r) ϕ =
      if ∀ r ∈ tensor_reps H, F ∩ H.comp (a r) ⊆ treeComp H ϕ (a r) ∧
        fixedData H ϕ (a r) = κ r then 1 else 0 := fun ϕ => by
    simp only [tensor_gen, Finset.prod_boole]
    congr
  have hslice : ∀ I, slice x (dbMap ℓ H X (weightMap (condDist ℓ H B F) X
      (fun ϕ => (∏ r ∈ tensor_reps H, tensor_gen H F (a r) (κ r) ϕ) • v))) I =
      ∑ ϕ, if Valid ℓ H ϕ ∧ IsDbOf H ϕ I then
        ((Real.sqrt (condDist ℓ H B F ϕ) : ℝ) : ℂ) *
          ((if ∀ r ∈ tensor_reps H, F ∩ H.comp (a r) ⊆ treeComp H ϕ (a r) ∧
            fixedData H ϕ (a r) = κ r then 1 else 0) * v x) else 0 := fun I => by
    change dbMap ℓ H X _ (x, I) = _
    rw [tensor_dbMap_weightMap_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, hprod]
  by_cases h0 : ∃ ϕ₀, bdSet B ϕ₀ = F ∧ ∀ r ∈ tensor_reps H,
      F ∩ H.comp (a r) ⊆ treeComp H ϕ₀ (a r) ∧ fixedData H ϕ₀ (a r) = κ r
  · obtain ⟨ϕ₀, h0F, h0E⟩ := h0
    have heq : slice x (dbMap ℓ H X (weightMap (condDist ℓ H B F) X
        (fun ϕ => (∏ r ∈ tensor_reps H, tensor_gen H F (a r) (κ r) ϕ) • v))) =
        (((Real.sqrt (tensor_Z ℓ H / tensor_ZF ℓ H B F) : ℝ) : ℂ) * v x) •
          goodVec ℓ B ⟨m, H, (tensor_reps H).image a, tensor_image_spec ha, ϕ₀⟩ := by
      ext I
      rw [hslice, PiLp.smul_apply, tensor_goodVec_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      rw [tensor_goodAsg_iff ha h0F h0E ϕ]
      by_cases hF : bdSet B ϕ = F
      · rw [tensor_sqrt_condDist hF]
        by_cases hV : Valid ℓ H ϕ
        · by_cases hI : IsDbOf H ϕ I
          · by_cases hE : ∀ r ∈ tensor_reps H, F ∩ H.comp (a r) ⊆ treeComp H ϕ (a r) ∧
                fixedData H ϕ (a r) = κ r
            · rw [ite_eq_left ⟨hV, hI⟩, ite_eq_left hE, ite_eq_left ⟨⟨hV, hF, hE⟩, hI⟩]
              push_cast
              ring
            · rw [ite_eq_left ⟨hV, hI⟩, ite_eq_right hE, ite_eq_right fun h => hE h.1.2.2]
              ring
          · rw [ite_eq_right fun h => hI h.2, ite_eq_right fun h => hI h.2, mul_zero]
        · rw [ite_eq_right fun h => hV h.1, ite_eq_right fun h => hV h.1.1, mul_zero]
      · rw [tensor_condDist_of_ne hF]
        simp [hF]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hH, rfl⟩)
  · have heq : slice x (dbMap ℓ H X (weightMap (condDist ℓ H B F) X
        (fun ϕ => (∏ r ∈ tensor_reps H, tensor_gen H F (a r) (κ r) ϕ) • v))) = 0 := by
      ext I
      rw [hslice, PiLp.zero_apply]
      refine Finset.sum_eq_zero fun ϕ _ => ?_
      by_cases hF : bdSet B ϕ = F
      · have hE : ¬ ∀ r ∈ tensor_reps H, F ∩ H.comp (a r) ⊆ treeComp H ϕ (a r) ∧
            fixedData H ϕ (a r) = κ r := fun h => h0 ⟨ϕ, hF, h⟩
        rw [ite_eq_right hE]
        simp
      · simp [tensor_condDist_of_ne hF]
    rw [heq]
    exact Submodule.zero_mem _

/-- **The inclusion `⨆ dbMap(coefSub) ⊆ G_B(t) ⊗ ℂ^X`**, slicewise. -/
private theorem tensor_dbMap_mem {B : Finset (Pt n)} {t : ℕ} {H : AbsForest n m}
    (hH : H.records ≤ t) (F : Finset (Fin m)) {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ coefS H F X) (x : X) :
    slice x (dbMap ℓ H X (weightMap (condDist ℓ H B F) X f)) ∈ goodSpace ℓ B t := by
  have hle : tensor_T H F f (tensor_reps H) ≤ (goodSpace ℓ B t).comap
      (slice x ∘ₗ (dbMap ℓ H X : _ →ₗ[ℂ] _) ∘ₗ weightMap (condDist ℓ H B F) X) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, κ, ψ, ha, rfl⟩
    rw [tensor_biUnion_reps]
    simp only [tensor_merge_univ]
    exact tensor_prod_mem_goodSpace hH F ha κ (f ψ) x
  exact hle (tensor_mem_T hf)

/-- **The good space by coefficient functions** [WT26, Section 4.1]:
`G_B(t) ⊗ ℂ^X = Span{∑_{ϕ injective} √(μ(ϕ)) f(ϕ) ⊗ |I_ϕ⟩ : |E(H)| + |Dom(λ_H)| ≤ t, f ∈ S}`,
over all forests and boundary patterns. -/
theorem goodSpaceW_eq_iSup (B : Finset (Pt n)) (t : ℕ) :
    goodSpaceW X ℓ B t = ⨆ (m : ℕ) (H : AbsForest n m) (_ : H.records ≤ t) (F : Finset (Fin m)),
      (coefSub ℓ H B F X).map (dbMap ℓ H X : _ →ₗ[ℂ] _) := by
  refine le_antisymm (tensor_goodSpaceW_le B t) ?_
  refine iSup_le fun m => iSup_le fun H => iSup_le fun hH => iSup_le fun F => ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  exact (Submodule.mem_iInf _).mpr fun x => tensor_dbMap_mem hH F hf x

end QuantumQueryProblems.WeldedTrees.Good
