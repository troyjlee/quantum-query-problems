import QuantumQueryProblems.WeldedTrees.PermOracle.Single

/-!
# Several permutation registers and coherently controlled queries (P3, P4)

The welded trees oracle uses several independent permutations of different sizes: the label
permutation and the edge-class permutations ([WT26, (41)]). Here the registers are indexed by a
finite type `κ`, register `j` holding a permutation of `Fin (s j)` (`PermReg s`) or a database on
`Fin (s j)` (`DbReg s`).

* `prodIso s W`: the product isometry `I_P = ⨂_j I_{s_j}` of [WT26, (41)], given by its kernel
  `⟨D | I_P | π⟩ = ∏_j ⟨D_j | I_{s_j} | π_j⟩`, with an arbitrary workspace `W`.
  `norm_prodMap` (it is an isometry), `prodIso_productState_uniform` (the uniform state goes to
  the empty databases), `supportedOn_prodIso` (level `≤ t` in register `j` becomes size `≤ t` in
  register `j`).
* Splitting `I_P` at register `j` (section `Split`): `restIso` is `⨂_{i ≠ j} I_{s_i}` with
  register `j` carried along, and `prodIso_split` is `I_P = I_{s_j} ∘ restIso` up to moving the
  registers (`splitPW`, `splitW`); `supportedAt_iff_supported_split`, `supported_restIso` and
  `restIso_diagProj` transfer levels and register-`j` projectors through the split.
* `SupportedAt s j K ψ`: every slice of `ψ` in register `j` (all other registers and the
  workspace fixed) lies in `K`. Level bookkeeping: `supportedAt_extendsProjPAt_self`,
  `supportedAt_extendsProjPAt_ne` ([WT26, Observation 2.7] for `Π_{⪰I,P_j}`),
  `supportedAt_onWorkspace`, `supportedAt_permQueryC`.
* Joint levels, for record counts summed over a set `B` of registers (such as all edge classes):
  `jointLevelLE s B t` is spanned by the product completion states `⨂_j |T_{D_j}⟩` with
  `∑_{j ∈ B} |D_j| ≤ t`. `supported_productState_uniform` (the initial state has joint level `0`),
  `supportedOn_prodIso_joint` (joint level `≤ t` becomes `≤ t` records in `B` together),
  `supportedAt_of_joint`, `supported_extendsProjC` (simultaneous, workspace-controlled extension
  projectors raise the joint level by the number of constraints in `B`), and
  `supported_permQueryC_joint`. Sharp counts such as `|L| ≤ 2q`, `|C| ≤ q` of [WT26,
  Observation 3.7] come from writing the whole five-call oracle as a sum of workspace operators
  times extension projectors with at most two label constraints and one edge constraint (WT2);
  counting the five calls one by one would give `3q` and `2q`.
* Coherent control: a query instruction `Instr s` is `none` (no query) or a register `j`, a
  direction and a point. For `q : Aux → Instr s` (the instruction is read from the workspace
  register `Aux`), `permQueryC` is the standard query, and `cpQueryC`, `exactQueryC` are the
  ordinary and exact compressed queries, acting in the sector `a` of `Aux` as the query selected by
  `q a` (`cpQueryC_sector`, `exactQueryC_sector`). The per-register operators `cpQueryAt`,
  `exactQueryAt`, `compressAt` act on register `j` alone, as the one-register operators of
  `PermOracle.Single` with the other database registers added to the workspace; in particular
  `exactQueryAt` uses `I_{s_j}` and `Π_{K_{s_j}}` of register `j` only.
* **[WT26, Lemma 2.8] with coherent control and several registers**: `exactQueryC_prodIso`
  (`cpÔ I_P = I_P O`), `isSelfAdjoint_exactQueryC`, `norm_exactQueryC_le`,
  `supportedOn_exactQueryC` (only the selected register's database changes, by at most one
  record), and (15) as `norm_exactQueryC_sub_le` (constant `8/√s₀` when `4(t + 2) ≤ s₀` and every
  queried register has size at least `s₀`). Also `norm_cpQueryC`, `cpQueryC_cpQueryC` (the
  ordinary query is a unitary involution) and `supportedOn_cpQueryC`.
* `norm_compressAt_sub_le`: [WT26, Proposition 2.6] on register `j`.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.PermOracle

open QuantumOracle BasisLookup

attribute [local instance] Classical.propDecidable

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ → ℕ)

/-- Permutation registers: a permutation of `Fin (s j)` for each `j : κ`. -/
abbrev PermReg := ∀ j, Equiv.Perm (Fin (s j))

/-- Database registers: an injective database on `Fin (s j)` for each `j : κ`. -/
abbrev DbReg := ∀ j, Database (s j)

/-- The permutation registers other than `j`. -/
abbrev RestP (j : κ) := ∀ i : {i // i ≠ j}, Equiv.Perm (Fin (s i))

/-- The database registers other than `j`. -/
abbrev RestD (j : κ) := ∀ i : {i // i ≠ j}, Database (s i)

section Iso

variable (W : Type*) [Fintype W]

/-- The matrix entry `⟨D | I_{s_j} | π⟩` of the isometry of register `j`. -/
def kernel (j : κ) (D : Database (s j)) (π : Equiv.Perm (Fin (s j))) : ℂ :=
  PolarEmbedding.candidate (s j) (EuclideanSpace.single π 1) D

/-- The product map `⨂_j I_{s_j}` with a workspace, by its kernel
`⟨a, D | I_P | a, π⟩ = ∏_j ⟨D_j | I_{s_j} | π_j⟩`. -/
def prodMap : EuclideanSpace ℂ (W × PermReg s) →ₗ[ℂ] EuclideanSpace ℂ (W × DbReg s) where
  toFun ψ := WithLp.toLp 2 fun p =>
    ∑ π : PermReg s, (∏ j, kernel s j (p.2 j) (π j)) * ψ (p.1, π)
  map_add' ψ φ := by
    ext p
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext p
    simp [Finset.mul_sum, mul_left_comm]

omit [Fintype κ] [DecidableEq κ] in
/-- The kernel of register `j` sums to `I_{s_j}`: `∑_π ⟨D | I_{s_j} | π⟩ v(π) = (I_{s_j} v)(D)`. -/
theorem sum_kernel_mul (j : κ) (D : Database (s j))
    (v : EuclideanSpace ℂ (Equiv.Perm (Fin (s j)))) :
    ∑ π, kernel s j D π * v π = PolarEmbedding.candidate (s j) v D := by
  have hv := (EuclideanSpace.basisFun (Equiv.Perm (Fin (s j))) ℂ).sum_repr v
  have hc := congrArg (fun z => PolarEmbedding.candidate (s j) z D) hv
  simpa [map_sum, map_smul, EuclideanSpace.basisFun_apply, kernel,
    EuclideanSpace.basisFun_repr, mul_comm] using hc

omit [Fintype κ] [DecidableEq κ] in
/-- The columns of the kernel of register `j` are orthonormal (`I_{s_j}` is an isometry). -/
theorem sum_star_kernel_mul_kernel (j : κ) (σ σ' : Equiv.Perm (Fin (s j))) :
    ∑ D, star (kernel s j D σ) * kernel s j D σ' = if σ = σ' then 1 else 0 := by
  have h := PolarEmbedding.candidate_inner (s j) (EuclideanSpace.single σ 1)
    (EuclideanSpace.single σ' 1)
  rw [EuclideanSpace.inner_single_left, PiLp.inner_apply] at h
  simp only [RCLike.inner_apply, map_one, one_mul, PiLp.single_apply] at h
  simp only [kernel, ← h, mul_comm, starRingEnd_apply]

/-- The kernel matrix `⟨D | I_P | π⟩ = ∏_j ⟨D_j | I_{s_j} | π_j⟩` of `⨂_j I_{s_j}`. -/
def prodMatrix : Matrix (DbReg s) (PermReg s) ℂ :=
  fun D π => ∏ j, kernel s j (D j) (π j)

/-- The columns of the kernel matrix of `⨂_j I_{s_j}` are orthonormal. -/
theorem prodMatrix_conjTranspose_mul : (prodMatrix s).conjTranspose * prodMatrix s = 1 := by
  ext π π'
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, prodMatrix, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j D => star (kernel s j D (π j)) * kernel s j D (π' j))]
  simp only [sum_star_kernel_mul_kernel, Finset.prod_boole, Finset.mem_univ, forall_const,
    Matrix.one_apply, ← funext_iff]

/-- The kernel matrix of `⨂_j I_{s_j}` preserves inner products. -/
theorem inner_prodMatrix_toEuclideanLin (v z : EuclideanSpace ℂ (PermReg s)) :
    inner ℂ ((prodMatrix s).toEuclideanLin v) ((prodMatrix s).toEuclideanLin z) = inner ℂ v z := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, ← FiniteIncidence.toEuclideanLin_mul, prodMatrix_conjTranspose_mul]
  congr 1
  ext i
  change ((1 : Matrix (PermReg s) (PermReg s) ℂ).mulVec (WithLp.ofLp z)) i = z i
  simp

/-- `⨂_j I_{s_j}` on the permutation registers alone (no workspace), as a linear isometry. -/
def prodRowIso : EuclideanSpace ℂ (PermReg s) →ₗᵢ[ℂ] EuclideanSpace ℂ (DbReg s) :=
  (prodMatrix s).toEuclideanLin.isometryOfInner (inner_prodMatrix_toEuclideanLin s)

/-- The kernel of `⨂_j I_{s_j}`. -/
theorem prodRowIso_apply (v : EuclideanSpace ℂ (PermReg s)) (D : DbReg s) :
    prodRowIso s v D = ∑ π : PermReg s, (∏ j, kernel s j (D j) (π j)) * v π :=
  rfl

/-- `⨂_j I_{s_j}` with a workspace is `⨂_j I_{s_j}` applied at each workspace basis state. -/
theorem prodMap_eq_onOracle (ψ : EuclideanSpace ℂ (W × PermReg s)) :
    prodMap s W ψ = HiddenIsometry.onOracle W (prodRowIso s) ψ :=
  rfl

/-- `⨂_j I_{s_j}` is an isometry. -/
theorem norm_prodMap (ψ : EuclideanSpace ℂ (W × PermReg s)) : ‖prodMap s W ψ‖ = ‖ψ‖ := by
  rw [prodMap_eq_onOracle]
  exact HiddenIsometry.norm_onOracle _ ψ

/-- The product isometry `I_P` of [WT26, (41)], with a workspace `W`. -/
def prodIso : EuclideanSpace ℂ (W × PermReg s) →ₗᵢ[ℂ] EuclideanSpace ℂ (W × DbReg s) :=
  { prodMap s W with norm_map' := norm_prodMap s W }

/-- The uniform state of all permutation registers, `⨂_j |T_⊥⟩`. -/
def uniformP : EuclideanSpace ℂ (PermReg s) :=
  WithLp.toLp 2 fun π => ∏ j, ConsistentState.vector Database.empty (π j)

/-- All database registers empty. -/
def emptyD : DbReg s := fun _ => Database.empty

/-- `⨂_j I_{s_j}` maps a product state `⨂_j v_j` to the product state `⨂_j I_{s_j} v_j`. -/
theorem prodRowIso_prod (v : ∀ j, EuclideanSpace ℂ (Equiv.Perm (Fin (s j)))) :
    prodRowIso s (WithLp.toLp 2 fun π => ∏ j, v j (π j)) =
      WithLp.toLp 2 fun D => ∏ j, PolarEmbedding.candidate (s j) (v j) (D j) := by
  ext D
  change (∑ π : PermReg s, (∏ j, kernel s j (D j) (π j)) * ∏ j, v j (π j)) = _
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j π => kernel s j (D j) π * v j π)]
  exact Finset.prod_congr rfl fun j _ => sum_kernel_mul s j (D j) (v j)

/-- `I_P` maps the uniform permutation state to the empty databases ([WT26, after (41)]). -/
theorem prodIso_productState_uniform (φ : EuclideanSpace ℂ W) :
    prodIso s W (WorkspaceKnowledge.productState φ (uniformP s)) =
      WorkspaceKnowledge.productState φ (EuclideanSpace.single (emptyD s) 1) := by
  change HiddenIsometry.onOracle W (prodRowIso s) _ = _
  rw [HiddenIsometry.onOracle_productState, uniformP, prodRowIso_prod]
  congr 1
  ext D
  simp only [PolarEmbedding.candidate_uniform, PiLp.single_apply, Finset.prod_boole,
    Finset.mem_univ, forall_const]
  simp [emptyD, funext_iff]

/-- The slice of `ψ` in register `j`, at a workspace basis state `a` and the values `ρ` of the
other registers. -/
def sliceAt (j : κ) (ψ : EuclideanSpace ℂ (W × PermReg s)) (a : W) (ρ : RestP s j) :
    EuclideanSpace ℂ (Equiv.Perm (Fin (s j))) :=
  WithLp.toLp 2 fun π => ψ (a, (Equiv.piSplitAt j (fun i => Equiv.Perm (Fin (s i)))).symm (π, ρ))

/-- Register `j` of `ψ` lies in `K`: `(Π_K)_{P_j} ψ = ψ`. -/
def SupportedAt (j : κ) (K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s j)))))
    (ψ : EuclideanSpace ℂ (W × PermReg s)) : Prop :=
  ∀ a ρ, sliceAt s W j ψ a ρ ∈ K

variable {s W}

variable (s) in
/-- The vector of register `j` of a permutation-register vector, the other registers fixed to
`ρ` (linear; `sliceAt` is its value on a workspace slice). -/
def restrictAt (j : κ) (ρ : RestP s j) :
    EuclideanSpace ℂ (PermReg s) →ₗ[ℂ] EuclideanSpace ℂ (Equiv.Perm (Fin (s j))) where
  toFun v := WithLp.toLp 2 fun π =>
    v ((Equiv.piSplitAt j fun i => Equiv.Perm (Fin (s i))).symm (π, ρ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype κ] in
/-- The coordinates of `restrictAt`. -/
theorem restrictAt_apply (j : κ) (ρ : RestP s j) (v : EuclideanSpace ℂ (PermReg s))
    (π : Equiv.Perm (Fin (s j))) :
    restrictAt s j ρ v π = v ((Equiv.piSplitAt j fun i => Equiv.Perm (Fin (s i))).symm (π, ρ)) :=
  rfl

omit [Fintype κ] in
/-- The coordinates of `(piSplitAt j).symm (σ, ρ)` other than `j` are those of `ρ`. -/
private theorem piSplitAt_symm_apply_val (j : κ) (σ : Equiv.Perm (Fin (s j))) (ρ : RestP s j)
    (i : {i // i ≠ j}) :
    (Equiv.piSplitAt j fun i => Equiv.Perm (Fin (s i))).symm (σ, ρ) i = ρ i := by
  simp [Equiv.piSplitAt_symm_apply, i.2]

omit [Fintype κ] [Fintype W] in
/-- The slice of `ψ` in register `j` is `restrictAt` of its workspace slice. -/
theorem sliceAt_eq_restrictAt (j : κ) (ψ : EuclideanSpace ℂ (W × PermReg s)) (a : W)
    (ρ : RestP s j) : sliceAt s W j ψ a ρ = restrictAt s j ρ (WorkspaceKnowledge.slice ψ a) :=
  rfl

/-- The kernel of `⨂_j I_{s_j}` split at register `j`:
`(⨂_i I_{s_i} v)(D) = ∑_ρ (∏_{i ≠ j} ⟨D_i | I_{s_i} | ρ_i⟩) (I_{s_j} v_ρ)(D_j)`, where `v_ρ` is
register `j` of `v` with the other registers fixed to `ρ`. -/
theorem prodRowIso_apply_split (j : κ) (v : EuclideanSpace ℂ (PermReg s)) (D : DbReg s) :
    prodRowIso s v D = ∑ ρ : RestP s j, (∏ i : {i // i ≠ j}, kernel s i (D i) (ρ i)) *
      PolarEmbedding.candidate (s j) (restrictAt s j ρ v) (D j) := by
  let e := Equiv.piSplitAt j fun i => Equiv.Perm (Fin (s i))
  rw [prodRowIso_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← sum_kernel_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, restrictAt_apply]
  simp only [e, piSplitAt_symm_apply_val]
  simp [Equiv.piSplitAt_symm_apply]
  ring

/-- [WT26, (13)] for register `j` under `I_P`: level at most `t` in register `j` becomes database
size at most `t` in register `j`. -/
theorem supportedOn_prodIso (j : κ) {t : ℕ} {ψ : EuclideanSpace ℂ (W × PermReg s)}
    (hψ : SupportedAt s W j (levelLE (s j) t) ψ) :
    SupportedOn (fun p => (p.2 j).size ≤ t) (prodIso s W ψ) := by
  rintro ⟨a, D⟩ hD
  change prodRowIso s (WorkspaceKnowledge.slice ψ a) D = 0
  rw [prodRowIso_apply_split j]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  rw [← sliceAt_eq_restrictAt, PolarDegree.candidate_apply_eq_zero_of_mem_K (hψ a ρ) (D j)
    ((min_le_left _ _).trans_lt (not_le.mp hD)), mul_zero]

variable (s W) in
/-- `Π_{⪰I,P_j}`: the projector onto the permutation-register states whose register `j` extends
`I`. -/
def extendsProjPAt (j : κ) (I : Database (s j)) :
    EuclideanSpace ℂ (W × PermReg s) →L[ℂ] EuclideanSpace ℂ (W × PermReg s) :=
  diagProj fun p => PermutationExtensions.Extends I (p.2 j)

/-- [WT26, Observation 2.7] in register `j`: `Π_{⪰I,P_j}` raises the level of register `j` by at
most `|I|`. -/
theorem supportedAt_extendsProjPAt_self (j : κ) (I : Database (s j)) {t : ℕ}
    {ψ : EuclideanSpace ℂ (W × PermReg s)} (hψ : SupportedAt s W j (levelLE (s j) t) ψ) :
    SupportedAt s W j (levelLE (s j) (t + I.size)) (extendsProjPAt s W j I ψ) := by
  intro a ρ
  let χ : EuclideanSpace ℂ (Unit × Equiv.Perm (Fin (s j))) :=
    WithLp.toLp 2 fun p => sliceAt s W j ψ a ρ p.2
  have h := supported_extendsProjP Unit I (ψ := χ) (fun _ => hψ a ρ) ()
  convert h using 1
  ext π
  simp [χ, sliceAt, extendsProjPAt, extendsProjP, diagProj_apply, Equiv.piSplitAt_symm_apply]

/-- `Π_{⪰I,P_j}` keeps the level of every other register. -/
theorem supportedAt_extendsProjPAt_ne {i j : κ} (hij : i ≠ j) (I : Database (s j))
    {K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s i))))}
    {ψ : EuclideanSpace ℂ (W × PermReg s)} (hψ : SupportedAt s W i K ψ) :
    SupportedAt s W i K (extendsProjPAt s W j I ψ) := by
  intro a ρ
  have hρ (π : Equiv.Perm (Fin (s i))) :
      (Equiv.piSplitAt i fun i => Equiv.Perm (Fin (s i))).symm (π, ρ) j = ρ ⟨j, hij.symm⟩ :=
    piSplitAt_symm_apply_val i π ρ ⟨j, hij.symm⟩
  by_cases h : PermutationExtensions.Extends I (ρ ⟨j, hij.symm⟩)
  · convert hψ a ρ using 1
    ext π
    simp only [sliceAt, extendsProjPAt, diagProj_apply, hρ, h, ↓reduceIte]
  · convert K.zero_mem using 1
    ext π
    simp only [sliceAt, extendsProjPAt, diagProj_apply, hρ, h, ↓reduceIte, PiLp.zero_apply]

omit [Fintype W] in
/-- Operators on the workspace keep the level of every register. -/
theorem supportedAt_onWorkspace (U : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) (j : κ)
    {K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s j))))}
    {ψ : EuclideanSpace ℂ (W × PermReg s)} (hψ : SupportedAt s W j K ψ) :
    SupportedAt s W j K (WorkspaceKnowledge.onWorkspace (PermReg s) U ψ) := by
  intro a ρ
  let b := Module.finBasis ℂ K
  let c (k : Fin (Module.finrank ℂ K)) : EuclideanSpace ℂ W :=
    WithLp.toLp 2 fun w => b.repr ⟨sliceAt s W j ψ w ρ, hψ w ρ⟩ k
  have hcol (π : Equiv.Perm (Fin (s j))) :
      (WithLp.toLp 2 fun w =>
          ψ (w, (Equiv.piSplitAt j fun i => Equiv.Perm (Fin (s i))).symm (π, ρ)) :
        EuclideanSpace ℂ W) = ∑ k, (b k : EuclideanSpace ℂ (Equiv.Perm (Fin (s j)))) π • c k := by
    ext w
    have hw := congrArg (fun v : K => (v : EuclideanSpace ℂ (Equiv.Perm (Fin (s j)))) π)
      (b.sum_repr ⟨sliceAt s W j ψ w ρ, hψ w ρ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul] at hw
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, c]
    exact hw.symm.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have heq : sliceAt s W j (WorkspaceKnowledge.onWorkspace (PermReg s) U ψ) a ρ =
      ∑ k, U (c k) a • (b k : EuclideanSpace ℂ (Equiv.Perm (Fin (s j)))) := by
    ext π
    change U _ a = _
    rw [hcol π, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [heq]
  exact K.sum_mem fun k _ => K.smul_mem _ (b k).2

variable (s) in
/-- The product completion state `⨂_j |T_{D_j}⟩`. -/
def tensorT (D : DbReg s) : EuclideanSpace ℂ (PermReg s) :=
  WithLp.toLp 2 fun π => ∏ j, ConsistentState.vector (D j) (π j)

variable (s) in
/-- The joint level space of a set `B` of registers: the span of the product completion states
`⨂_j |T_{D_j}⟩` with at most `t` records in the registers of `B` together,
`∑_{j ∈ B} |D_j| ≤ t` (the registers outside `B` are unconstrained). Total record counts over
several registers, such as `|C| = ∑_b |C_b|` in [WT26, Observation 3.7], are bounded through it. -/
def jointLevelLE (B : Finset κ) (t : ℕ) : Submodule ℂ (EuclideanSpace ℂ (PermReg s)) :=
  Submodule.span ℂ {v | ∃ D : DbReg s, ∑ j ∈ B, (D j).size ≤ t ∧ v = tensorT s D}

omit [Fintype W] [DecidableEq κ] in
/-- The initial state `φ ⊗ ⨂_j |T_⊥⟩` has joint level `0` for every set of registers. -/
theorem supported_productState_uniform (B : Finset κ) (φ : EuclideanSpace ℂ W) :
    WorkspaceKnowledge.Supported (jointLevelLE s B 0)
      (WorkspaceKnowledge.productState φ (uniformP s)) := by
  apply WorkspaceKnowledge.supported_productState
  apply Submodule.subset_span
  refine ⟨emptyD s, ?_, rfl⟩
  simp [emptyD]

variable (s) in
/-- `⨂_j I_{s_j}` maps the product completion state `⨂_j |T_{D_j}⟩` to `⨂_j I_{s_j} |T_{D_j}⟩`. -/
theorem prodRowIso_tensorT (D R : DbReg s) :
    prodRowIso s (tensorT s D) R =
      ∏ j, PolarEmbedding.candidate (s j) (ConsistentState.vector (D j)) (R j) := by
  rw [tensorT, prodRowIso_prod]

/-- The row `R` of `⨂_j I_{s_j}` vanishes on the joint level `≤ t` of `B` if `R` has more than `t`
records in the registers of `B`. -/
theorem prodRowIso_apply_eq_zero_of_joint (B : Finset κ) {t : ℕ} (R : DbReg s)
    (hR : ¬ ∑ j ∈ B, (R j).size ≤ t) {v : EuclideanSpace ℂ (PermReg s)}
    (hv : v ∈ jointLevelLE s B t) : prodRowIso s v R = 0 := by
  let f : EuclideanSpace ℂ (PermReg s) →ₗ[ℂ] ℂ :=
    (EuclideanSpace.proj R).toLinearMap ∘ₗ (prodRowIso s).toLinearMap
  change v ∈ LinearMap.ker f
  refine (Submodule.span_le.mpr ?_) hv
  rintro z ⟨D, hD, rfl⟩
  change prodRowIso s (tensorT s D) R = 0
  rw [prodRowIso_tensorT]
  obtain ⟨j, hj, hsize⟩ : ∃ j ∈ B, (D j).size < (R j).size := by
    by_contra h
    push Not at h
    exact hR ((Finset.sum_le_sum fun j hj => h j hj).trans hD)
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (PolarDegree.candidate_apply_eq_zero_of_mem_K (KnowledgeSpace.vector_mem (D j) rfl) (R j)
      hsize)

/-- [WT26, (13)] for a set `B` of registers under `I_P`: joint level at most `t` becomes at most
`t` records in the registers of `B` together. -/
theorem supportedOn_prodIso_joint (B : Finset κ) {t : ℕ} {ψ : EuclideanSpace ℂ (W × PermReg s)}
    (hψ : WorkspaceKnowledge.Supported (jointLevelLE s B t) ψ) :
    SupportedOn (fun p => ∑ j ∈ B, (p.2 j).size ≤ t) (prodIso s W ψ) := by
  rintro ⟨a, R⟩ hR
  exact prodRowIso_apply_eq_zero_of_joint B R hR (hψ a)

/-- Register `j` of a product completion state, the other registers fixed to `ρ`: a multiple of
`|T_{D_j}⟩`. -/
theorem restrictAt_tensorT (j : κ) (ρ : RestP s j) (D : DbReg s) :
    restrictAt s j ρ (tensorT s D) =
      (∏ i : {i // i ≠ j}, ConsistentState.vector (D i) (ρ i)) •
        ConsistentState.vector (D j) := by
  ext π
  rw [restrictAt_apply, PiLp.smul_apply, smul_eq_mul]
  change (∏ i, ConsistentState.vector (D i)
    ((Equiv.piSplitAt j fun i => Equiv.Perm (Fin (s i))).symm (π, ρ) i)) = _
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
  simp only [piSplitAt_symm_apply_val]
  simp [Equiv.piSplitAt_symm_apply, mul_comm]

omit [Fintype W] in
/-- A joint level bound for `B` bounds the level of each register of `B`. -/
theorem supportedAt_of_joint {B : Finset κ} {j : κ} (hj : j ∈ B) {t : ℕ}
    {ψ : EuclideanSpace ℂ (W × PermReg s)}
    (hψ : WorkspaceKnowledge.Supported (jointLevelLE s B t) ψ) :
    SupportedAt s W j (levelLE (s j) t) ψ := by
  intro a ρ
  have hle : jointLevelLE s B t ≤ (levelLE (s j) t).comap (restrictAt s j ρ) := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨D, hD, rfl⟩
    change restrictAt s j ρ (tensorT s D) ∈ levelLE (s j) t
    rw [restrictAt_tensorT]
    refine Submodule.smul_mem _ _ ?_
    have hsize : (D j).size ≤ t :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj).trans hD
    exact KnowledgeSpace.mono (le_min hsize (D j).size_le) (min_le_right _ _)
      (KnowledgeSpace.vector_mem (D j) rfl)
  exact hle (hψ a)

variable (s W) in
/-- `Π_{⪰D(a)}` controlled by the workspace: in the workspace sector `a`, the projector onto the
permutation registers extending the databases `D a` simultaneously (`π_j ⪰ (D a)_j` for all
`j`). -/
def extendsProjC (D : W → DbReg s) :
    EuclideanSpace ℂ (W × PermReg s) →L[ℂ] EuclideanSpace ℂ (W × PermReg s) :=
  diagProj fun p => ∀ j, PermutationExtensions.Extends (D p.1 j) (p.2 j)

/-- If `π` extends both `E` and `D`, its restriction to `Dom(E) ∪ Dom(D)` is `E ∪ D`. -/
theorem edges_restrict_union {n : ℕ} (E D : Database n) (π : Equiv.Perm (Fin n))
    (hE : PermutationExtensions.Extends E π) (hD : PermutationExtensions.Extends D π) :
    (CommonDatabases.restrict π (E.domain ∪ D.domain)).edges = E.edges ∪ D.edges := by
  have h : (CommonDatabases.restrict π (E.domain ∪ D.domain)).edges =
      (CommonDatabases.restrict π E.domain).edges ∪
      (CommonDatabases.restrict π D.domain).edges := by
    ext ⟨x, y⟩
    simp only [CommonDatabases.mem_restrict, Finset.mem_union, or_and_right]
  rwa [CommonDatabases.restrict_domain E π hE, CommonDatabases.restrict_domain D π hD] at h

variable (s) in
/-- The common amplitude `∏_j (s_j − |D_j|)!^{-1/2}` of the product completion state
`⨂_j |T_{D_j}⟩` on the permutations extending `D`. -/
def tensorAmplitude (D : DbReg s) : ℂ :=
  ∏ j, (ConsistentState.amplitude (D j) : ℂ)

omit [DecidableEq κ] in
/-- The amplitude of a product completion state is nonzero. -/
theorem tensorAmplitude_ne_zero (D : DbReg s) : tensorAmplitude s D ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ =>
    Complex.ofReal_ne_zero.mpr (ConsistentState.amplitude_pos (D j)).ne'

omit [DecidableEq κ] in
/-- `⨂_j |T_{E_j}⟩` is `tensorAmplitude E` on the permutations extending `E`, and `0` elsewhere. -/
theorem tensorT_apply (E : DbReg s) (π : PermReg s) :
    tensorT s E π =
      if ∀ j, PermutationExtensions.Extends (E j) (π j) then tensorAmplitude s E else 0 := by
  by_cases h : ∀ j, PermutationExtensions.Extends (E j) (π j)
  · simp [tensorT, tensorAmplitude, ConsistentState.vector_apply, h]
  · simp only [h, ite_false]
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (ConsistentState.vector_apply_of_not_extends (E j) (π j) hj)

/-- [WT26, Observation 2.7] for one product completion state: projecting `⨂_j |T_{E_j}⟩` onto
the permutations extending `D` gives `0` or a multiple of `⨂_j |T_{F_j}⟩` with
`F_j = E_j ∪ D_j`. -/
theorem diagProj_extends_tensorT_mem (B : Finset κ) {t r : ℕ} (D E : DbReg s)
    (hE : ∑ j ∈ B, (E j).size ≤ t) (hD : ∑ j ∈ B, (D j).size ≤ r) :
    diagProj (fun π : PermReg s => ∀ j, PermutationExtensions.Extends (D j) (π j))
        (tensorT s E) ∈ jointLevelLE s B (t + r) := by
  by_cases hcommon : ∃ π : PermReg s, (∀ j, PermutationExtensions.Extends (E j) (π j)) ∧
      (∀ j, PermutationExtensions.Extends (D j) (π j))
  · obtain ⟨π, hπE, hπD⟩ := hcommon
    let F : DbReg s := fun j => CommonDatabases.restrict (π j) ((E j).domain ∪ (D j).domain)
    have hF (ρ : PermReg s) :
        (∀ j, PermutationExtensions.Extends (F j) (ρ j)) ↔
          (∀ j, PermutationExtensions.Extends (E j) (ρ j)) ∧
            (∀ j, PermutationExtensions.Extends (D j) (ρ j)) := by
      have hj (j : κ) : PermutationExtensions.Extends (F j) (ρ j) ↔
          PermutationExtensions.Extends (E j) (ρ j) ∧
            PermutationExtensions.Extends (D j) (ρ j) := by
        unfold PermutationExtensions.Extends
        change (∀ x y, (x, y) ∈
          (CommonDatabases.restrict (π j) ((E j).domain ∪ (D j).domain)).edges → ρ j x = y) ↔ _
        rw [edges_restrict_union (E j) (D j) (π j) (hπE j) (hπD j)]
        simp only [Finset.mem_union, or_imp, forall_and]
      simp_rw [hj]
      exact forall_and
    have hcost : ∑ j ∈ B, (F j).size ≤ t + r := by
      calc
        _ ≤ ∑ j ∈ B, ((E j).size + (D j).size) := by
          apply Finset.sum_le_sum
          intro j _
          change (CommonDatabases.restrict (π j) ((E j).domain ∪ (D j).domain)).size ≤ _
          rw [CommonDatabases.size_restrict]
          exact Finset.card_union_le (E j).domain (D j).domain
        _ = (∑ j ∈ B, (E j).size) + ∑ j ∈ B, (D j).size := Finset.sum_add_distrib
        _ ≤ t + r := Nat.add_le_add hE hD
    have heq : diagProj (fun ρ : PermReg s => ∀ j, PermutationExtensions.Extends (D j) (ρ j))
        (tensorT s E) = (tensorAmplitude s E / tensorAmplitude s F) • tensorT s F := by
      ext ρ
      rw [diagProj_apply, PiLp.smul_apply, tensorT_apply, tensorT_apply]
      simp only [hF, smul_eq_mul]
      by_cases he : ∀ j, PermutationExtensions.Extends (E j) (ρ j) <;>
        by_cases hd : ∀ j, PermutationExtensions.Extends (D j) (ρ j) <;>
        simp [he, hd, tensorAmplitude_ne_zero]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, hcost, rfl⟩)
  · have hz : diagProj (fun ρ : PermReg s => ∀ j, PermutationExtensions.Extends (D j) (ρ j))
        (tensorT s E) = 0 := by
      ext ρ
      rw [diagProj_apply, tensorT_apply]
      by_cases hd : ∀ j, PermutationExtensions.Extends (D j) (ρ j)
      · have he : ¬ ∀ j, PermutationExtensions.Extends (E j) (ρ j) :=
          fun he => hcommon ⟨ρ, he, hd⟩
        simp [hd, he]
      · simp [hd]
    rw [hz]
    exact Submodule.zero_mem _

/-- [WT26, Observation 2.7] for several registers jointly: if the constraints `D a` put at most
`r` records into the registers of `B` (in every workspace sector), `Π_{⪰D}` raises the joint
level of `B` by at most `r`. Together with workspace operators
(`WorkspaceKnowledge.supported_onWorkspace`) and sums, this gives sharp record counts for an
oracle that is a sum of assignment-projector terms, such as the five-call welded trees oracle of
[WT26, Observation 3.7]. -/
theorem supported_extendsProjC (B : Finset κ) {t r : ℕ} (D : W → DbReg s)
    (hD : ∀ a, ∑ j ∈ B, (D a j).size ≤ r) {ψ : EuclideanSpace ℂ (W × PermReg s)}
    (hψ : WorkspaceKnowledge.Supported (jointLevelLE s B t) ψ) :
    WorkspaceKnowledge.Supported (jointLevelLE s B (t + r)) (extendsProjC s W D ψ) := by
  intro a
  let P := (diagProj fun π : PermReg s =>
    ∀ j, PermutationExtensions.Extends (D a j) (π j)).toLinearMap
  have hgrowth : jointLevelLE s B t ≤ (jointLevelLE s B (t + r)).comap P := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨E, hE, rfl⟩
    exact diagProj_extends_tensorT_mem B (D a) E hE (hD a)
  exact hgrowth (hψ a)

end Iso

section Split

/-! Splitting `I_P` at one register `j`: `I_P = I_{s_j} ∘ ⨂_{i ≠ j} I_{s_i}`, with the other
registers moved into the workspace (used for the exact queries and for Lemma 3.11). -/

variable (W : Type*) [Fintype W]

/-- Moves database register `j` to the oracle position and the other registers into the
workspace `W`. -/
def splitW (j : κ) : W × DbReg s ≃ (W × RestD s j) × Database (s j) :=
  (Equiv.prodCongr (Equiv.refl W) (Equiv.piSplitAt j fun i => Database (s i))).trans
    { toFun := fun p => ((p.1, p.2.2), p.2.1)
      invFun := fun p => (p.1.1, (p.2, p.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Moves permutation register `j` to the oracle position and the other registers into the
workspace `W` (the permutation analogue of `splitW`). -/
def splitPW (j : κ) : W × PermReg s ≃ (W × RestP s j) × Equiv.Perm (Fin (s j)) :=
  (Equiv.prodCongr (Equiv.refl W) (Equiv.piSplitAt j fun i => Equiv.Perm (Fin (s i)))).trans
    { toFun := fun p => ((p.1, p.2.2), p.2.1)
      invFun := fun p => (p.1.1, (p.2, p.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Reorders `(W × RestP) × Perm_j` as `(W × Perm_j) × RestP`. -/
def restInP (j : κ) :
    (W × RestP s j) × Equiv.Perm (Fin (s j)) ≃
      (W × Equiv.Perm (Fin (s j))) × PermReg (fun i : {i // i ≠ j} => s i) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reorders `(W × Perm_j) × RestD` as `(W × RestD) × Perm_j`. -/
def restOutD (j : κ) :
    (W × Equiv.Perm (Fin (s j))) × DbReg (fun i : {i // i ≠ j} => s i) ≃
      (W × RestD s j) × Equiv.Perm (Fin (s j)) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `⨂_{i ≠ j} I_{s_i}`: the product isometry of the registers other than `j`, with register `j`
(still a permutation) carried along at the oracle position. -/
def restIso (j : κ) :
    EuclideanSpace ℂ ((W × RestP s j) × Equiv.Perm (Fin (s j))) →ₗᵢ[ℂ]
      EuclideanSpace ℂ ((W × RestD s j) × Equiv.Perm (Fin (s j))) :=
  (Query.linearLift (restOutD s W j)).toLinearIsometry.comp
    ((prodIso (fun i : {i // i ≠ j} => s i) (W × Equiv.Perm (Fin (s j)))).comp
      (Query.linearLift (restInP s W j)).toLinearIsometry)

/-- `(linearLift e)⁻¹ ψ` at `a` is `ψ` at `e a`. -/
private theorem linearLift_symm_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (ψ : EuclideanSpace ℂ β) (a : α) : (Query.linearLift e).symm ψ a = ψ (e a) :=
  calc (Query.linearLift e).symm ψ a =
        Query.linearLift e ((Query.linearLift e).symm ψ) (e a) :=
          (Query.linearLift_apply e _ a).symm
    _ = ψ (e a) := by rw [LinearIsometryEquiv.apply_symm_apply]

/-- The kernel of `⨂_{i ≠ j} I_{s_i}`. -/
theorem restIso_apply (j : κ) (ψ : EuclideanSpace ℂ ((W × RestP s j) × Equiv.Perm (Fin (s j))))
    (a : W) (R : RestD s j) (σ : Equiv.Perm (Fin (s j))) :
    restIso s W j ψ ((a, R), σ) =
      ∑ ρ : RestP s j, (∏ i : {i // i ≠ j}, kernel s i (R i) (ρ i)) * ψ ((a, ρ), σ) :=
  rfl

/-- The slices of `⨂_{i ≠ j} I_{s_i} ψ` are combinations of the slices of `ψ`. -/
theorem slice_restIso (j : κ) (ψ : EuclideanSpace ℂ ((W × RestP s j) × Equiv.Perm (Fin (s j))))
    (a : W) (R : RestD s j) :
    WorkspaceKnowledge.slice (restIso s W j ψ) (a, R) =
      ∑ ρ : RestP s j, (∏ i : {i // i ≠ j}, kernel s i (R i) (ρ i)) •
        WorkspaceKnowledge.slice ψ (a, ρ) := by
  ext σ
  rw [WorkspaceKnowledge.slice_apply, restIso_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    WorkspaceKnowledge.slice_apply]

/-- **Split of `I_P` at register `j`**: `I_P = I_{s_j} ∘ (⨂_{i ≠ j} I_{s_i})`, up to moving the
registers. -/
theorem prodIso_split (j : κ) (ψ : EuclideanSpace ℂ (W × PermReg s)) :
    prodIso s W ψ = (Query.linearLift (splitW s W j)).symm
      (iso (W × RestD s j) (s j) (restIso s W j (Query.linearLift (splitPW s W j) ψ))) := by
  ext ⟨a, D⟩
  rw [linearLift_symm_apply]
  change prodRowIso s (WorkspaceKnowledge.slice ψ a) D =
    PolarEmbedding.candidate (s j) (WorkspaceKnowledge.slice
      (restIso s W j (Query.linearLift (splitPW s W j) ψ)) (a, fun i => D i)) (D j)
  rw [prodRowIso_apply_split j, slice_restIso, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rfl

/-- Register `j` of `ψ` lies in `K` iff, after moving register `j` to the oracle position, every
workspace slice lies in `K`. -/
theorem supportedAt_iff_supported_split (j : κ)
    (K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s j)))))
    (ψ : EuclideanSpace ℂ (W × PermReg s)) :
    SupportedAt s W j K ψ ↔
      WorkspaceKnowledge.Supported K (Query.linearLift (splitPW s W j) ψ) :=
  ⟨fun h x => h x.1 x.2, fun h a ρ => h (a, ρ)⟩

variable {s W}

/-- `⨂_{i ≠ j} I_{s_i}` acts on the workspace only, so it keeps the support of register `j`. -/
theorem supported_restIso (j : κ) {K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s j))))}
    {ψ : EuclideanSpace ℂ ((W × RestP s j) × Equiv.Perm (Fin (s j)))}
    (hψ : WorkspaceKnowledge.Supported K ψ) :
    WorkspaceKnowledge.Supported K (restIso s W j ψ) := by
  rintro ⟨a, R⟩
  rw [slice_restIso]
  exact K.sum_mem fun ρ _ => K.smul_mem _ (hψ (a, ρ))

/-- `⨂_{i ≠ j} I_{s_i}` commutes with diagonal projectors that read only the workspace `W` and
register `j`. -/
theorem restIso_diagProj (j : κ) (p : W → Equiv.Perm (Fin (s j)) → Prop)
    (ψ : EuclideanSpace ℂ ((W × RestP s j) × Equiv.Perm (Fin (s j)))) :
    restIso s W j (diagProj (fun q => p q.1.1 q.2) ψ) =
      diagProj (fun q => p q.1.1 q.2) (restIso s W j ψ) := by
  ext ⟨⟨a, R⟩, σ⟩
  rw [restIso_apply, diagProj_apply, restIso_apply]
  by_cases h : p a σ
  · simp only [diagProj_apply, h, ↓reduceIte]
  · simp only [diagProj_apply, h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

end Split

section Queries

variable {w : ℕ} (Aux : Type*) [Fintype Aux]

/-- A coherent query instruction: `none` (no query), or `⟨j, inv, x⟩`: query register `j` at the
point `x` in direction `inv` (`true`: the inverse permutation). -/
abbrev Instr := Option (Σ j : κ, Bool × Fin (s j))

variable {s} in
/-- The answer of a standard query instruction (the zero string for `none`). -/
def instrAnswer (encode : ∀ j, Encoding (s j) w) : Instr s → PermReg s → Bits w
  | none, _ => fun _ => false
  | some ⟨j, inv, x⟩, π => encode j (Query.permutationAnswer inv (π j) x)

/-- The coherently controlled standard query on several permutation registers: in the workspace
sector `a`, XOR the answer of the instruction `q a` into the answer register. -/
def permQueryC (encode : ∀ j, Encoding (s j) w) (q : Aux → Instr s) :
    EuclideanSpace ℂ ((Aux × Bits w) × PermReg s) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × PermReg s) :=
  Query.linearLift (Query.registerBasis fun π =>
    Equiv.prodShear (Equiv.refl Aux) fun a => xorPerm (instrAnswer encode (q a) π))

/-- Moves database register `j` to the oracle position and the other registers into the
workspace. -/
def splitD (j : κ) :
    (Aux × Bits w) × DbReg s ≃ ((Aux × RestD s j) × Bits w) × Database (s j) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j fun i => Database (s i))).trans
    { toFun := fun p => (((p.1.1, p.2.2), p.1.2), p.2.1)
      invFun := fun p => ((p.1.1.1, p.1.2), (p.2, p.1.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The ordinary compressed query on database register `j` (the other registers untouched). -/
def cpQueryAt (j : κ) (enc : Encoding (s j) w) (inv : Bool) (x : Fin (s j)) :
    EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) :=
  (Query.linearLift (splitD s Aux j (w := w))).trans
    ((cpQuery (Aux × RestD s j) enc inv x).trans (Query.linearLift (splitD s Aux j (w := w))).symm)

/-- The exact compressed query on database register `j`: `cpÔ_x` of [WT26, (14)] built from the
isometry `I_{s_j}` and the projector `Π_{K_{s_j}}` of register `j` alone. -/
def exactQueryAt (j : κ) (enc : Encoding (s j) w) (inv : Bool) (x : Fin (s j)) :
    EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) →L[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) :=
  ((Query.linearLift (splitD s Aux j (w := w))).symm.toContinuousLinearEquiv :
      EuclideanSpace ℂ (((Aux × RestD s j) × Bits w) × Database (s j)) →L[ℂ] _) ∘L
    exactCpQuery (Aux × RestD s j) enc inv x ∘L
    ((Query.linearLift (splitD s Aux j (w := w))).toContinuousLinearEquiv :
      EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) →L[ℂ] _)

variable {s Aux}

/-- Applies, in each workspace sector `a`, the operator `op a`: the coordinate of the result at
`((a, z), D)` is that of `op a ψ`. (For operators that keep the sector `a`, as all operators used
here do, this is `∑_a |a⟩⟨a| ⊗ op a`; see `cpQueryC_sector` and `exactQueryC_sector`.) -/
def controlled {Y R : Type*} [Fintype Y] [Fintype R]
    (op : Aux → (EuclideanSpace ℂ ((Aux × Y) × R) →L[ℂ] EuclideanSpace ℂ ((Aux × Y) × R))) :
    EuclideanSpace ℂ ((Aux × Y) × R) →L[ℂ] EuclideanSpace ℂ ((Aux × Y) × R) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun p => op p.1.1 ψ p
      map_add' := fun ψ φ => by
        ext p
        simp
      map_smul' := fun c ψ => by
        ext p
        simp }

variable (s Aux) in
/-- The operator selected by an instruction, for the ordinary compressed query. -/
def cpOpFor (encode : ∀ j, Encoding (s j) w) : Instr s →
    (EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) →L[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × DbReg s))
  | none => ContinuousLinearMap.id ℂ _
  | some ⟨j, inv, x⟩ => ((cpQueryAt s Aux j (encode j) inv x).toContinuousLinearEquiv :
      EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) →L[ℂ] _)

variable (s Aux) in
/-- The operator selected by an instruction, for the exact compressed query. -/
def exactOpFor (encode : ∀ j, Encoding (s j) w) : Instr s →
    (EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) →L[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × DbReg s))
  | none => ContinuousLinearMap.id ℂ _
  | some ⟨j, inv, x⟩ => exactQueryAt s Aux j (encode j) inv x

/-- The coherently controlled ordinary compressed query: in the workspace sector `a`, the query
selected by `q a`. -/
def cpQueryC (encode : ∀ j, Encoding (s j) w) (q : Aux → Instr s) :
    EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) →L[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) :=
  controlled fun a => cpOpFor s Aux encode (q a)

/-- The coherently controlled exact compressed query: in the workspace sector `a`, the exact
query `cpÔ` selected by `q a` ([WT26, (14)] on the selected register). -/
def exactQueryC (encode : ∀ j, Encoding (s j) w) (q : Aux → Instr s) :
    EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) →L[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) :=
  controlled fun a => exactOpFor s Aux encode (q a)

variable (s) in
/-- How an instruction may change the databases: `none` changes nothing; a query of register `j`
keeps the other registers and changes the size of register `j` by at most one. -/
def Near : Instr s → DbReg s → DbReg s → Prop
  | none, D, D' => D' = D
  | some ⟨j, _, _⟩, D, D' =>
      (∀ i, i ≠ j → D' i = D i) ∧ (D' j).size ≤ (D j).size + 1 ∧ (D j).size ≤ (D' j).size + 1

variable (encode : ∀ j, Encoding (s j) w) (q : Aux → Instr s)

section Generic

/-- Coordinates of a basis reindexing. -/
theorem linearLift_apply_symm {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (ψ : EuclideanSpace ℂ α) (b : β) : Query.linearLift e ψ b = ψ (e.symm b) := rfl

/-- The inverse of a basis reindexing is the reindexing by the inverse. -/
theorem linearLift_symm_eq {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    (Query.linearLift e).symm = Query.linearLift e.symm :=
  LinearIsometryEquiv.piLpCongrLeft_symm e

/-- Reindexing by a composite is the composite of the reindexings. -/
theorem linearLift_trans_apply {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (e : α ≃ β)
    (f : β ≃ γ) (ψ : EuclideanSpace ℂ α) :
    Query.linearLift (e.trans f) ψ = Query.linearLift f (Query.linearLift e ψ) := rfl

variable {X : Type*} [Fintype X]

/-- `ψ` is supported on `p` iff the diagonal projector onto `p` fixes it. -/
theorem supportedOn_iff_diagProj (p : X → Prop) (ψ : EuclideanSpace ℂ X) :
    SupportedOn p ψ ↔ diagProj p ψ = ψ := by
  constructor
  · intro h
    ext x
    rw [diagProj_apply]
    split_ifs with hx
    · rfl
    · exact (h x hx).symm
  · intro h x hx
    rw [← h, diagProj_apply, ite_eq_right hx]

/-- Diagonal projectors are self-adjoint. -/
theorem isSelfAdjoint_diagProj (p : X → Prop) : IsSelfAdjoint (diagProj p) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, diagProj_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- A basis reindexing carries a diagonal projector to the reindexed one. -/
theorem linearLift_diagProj {Y : Type*} [Fintype Y] (e : X ≃ Y) (p : X → Prop)
    (ψ : EuclideanSpace ℂ X) :
    Query.linearLift e (diagProj p ψ) = diagProj (fun y => p (e.symm y)) (Query.linearLift e ψ) :=
  rfl

/-- The inverse reindexing carries a diagonal projector to the pulled-back one. -/
theorem linearLift_symm_diagProj {Y : Type*} [Fintype Y] (e : X ≃ Y) (p : Y → Prop)
    (ψ : EuclideanSpace ℂ Y) :
    (Query.linearLift e).symm (diagProj p ψ) =
      diagProj (fun x => p (e x)) ((Query.linearLift e).symm ψ) := by
  ext x
  simp only [linearLift_symm_apply, diagProj_apply]

/-- Conjugating an operator that commutes with a diagonal projector by a basis reindexing. -/
theorem linearLift_conj_diagProj {Y : Type*} [Fintype Y] (e : X ≃ Y)
    (T : EuclideanSpace ℂ Y → EuclideanSpace ℂ Y) (p : Y → Prop)
    (hT : ∀ ψ, T (diagProj p ψ) = diagProj p (T ψ)) (ψ : EuclideanSpace ℂ X) :
    (Query.linearLift e).symm (T (Query.linearLift e (diagProj (fun x => p (e x)) ψ))) =
      diagProj (fun x => p (e x)) ((Query.linearLift e).symm (T (Query.linearLift e ψ))) := by
  have h : Query.linearLift e (diagProj (fun x => p (e x)) ψ) =
      diagProj p (Query.linearLift e ψ) := by
    rw [linearLift_diagProj]
    simp only [Equiv.apply_symm_apply]
  rw [h, hT, linearLift_symm_diagProj]

/-- The workspace slice of a vector projected by a predicate of the workspace. -/
theorem slice_diagProj_fst {A O : Type*} [Fintype A] [Fintype O] (P : A → Prop)
    (φ : EuclideanSpace ℂ (A × O)) (a : A) :
    WorkspaceKnowledge.slice (diagProj (fun p => P p.1) φ) a =
      if P a then WorkspaceKnowledge.slice φ a else 0 := by
  ext o
  by_cases h : P a <;> simp [diagProj_apply, h]

/-- Reassembling a family from `piSplitAt j` gives back its component at `j`. -/
theorem piSplitAt_symm_apply_self {ι : Type*} [DecidableEq ι] {β : ι → Type*} (j : ι)
    (f : β j) (g : ∀ i : {i // i ≠ j}, β i) : (Equiv.piSplitAt j β).symm (f, g) j = f := by
  simp [Equiv.piSplitAt_symm_apply]

/-- Reassembling a family from `piSplitAt j` gives back its components off `j`. -/
theorem piSplitAt_symm_apply_ne {ι : Type*} [DecidableEq ι] {β : ι → Type*} {i j : ι}
    (h : i ≠ j) (f : β j) (g : ∀ i : {i // i ≠ j}, β i) :
    (Equiv.piSplitAt j β).symm (f, g) i = g ⟨i, h⟩ := by
  simp [Equiv.piSplitAt_symm_apply, h]

end Generic

section Sectors

variable {Aux Y R : Type*} [Fintype Aux] [Fintype Y] [Fintype R]

/-- Coordinates of a controlled operator. -/
theorem controlled_apply
    (op : Aux → (EuclideanSpace ℂ ((Aux × Y) × R) →L[ℂ] EuclideanSpace ℂ ((Aux × Y) × R)))
    (ψ : EuclideanSpace ℂ ((Aux × Y) × R)) (p : (Aux × Y) × R) :
    controlled op ψ p = op p.1.1 ψ p := rfl

/-- In the sector `a`, `controlled op` agrees with `op a`. -/
theorem diagProj_controlled
    (op : Aux → (EuclideanSpace ℂ ((Aux × Y) × R) →L[ℂ] EuclideanSpace ℂ ((Aux × Y) × R)))
    (a : Aux) (ψ : EuclideanSpace ℂ ((Aux × Y) × R)) :
    diagProj (fun p : (Aux × Y) × R => p.1.1 = a) (controlled op ψ) =
      diagProj (fun p : (Aux × Y) × R => p.1.1 = a) (op a ψ) := by
  ext p
  simp only [diagProj_apply, controlled_apply]
  split_ifs with h
  · rw [h]
  · rfl

/-- The sector projectors of the `Aux` coordinate sum to the identity. -/
theorem sum_diagProj_sector (ψ : EuclideanSpace ℂ ((Aux × Y) × R)) :
    ∑ a, diagProj (fun p : (Aux × Y) × R => p.1.1 = a) ψ = ψ := by
  ext p
  simp [WithLp.ofLp_sum, diagProj_apply]

/-- Two vectors agreeing in every sector are equal. -/
theorem eq_of_diagProj_sector {φ ψ : EuclideanSpace ℂ ((Aux × Y) × R)}
    (h : ∀ a, diagProj (fun p : (Aux × Y) × R => p.1.1 = a) φ =
      diagProj (fun p : (Aux × Y) × R => p.1.1 = a) ψ) : φ = ψ := by
  rw [← sum_diagProj_sector φ, ← sum_diagProj_sector ψ]
  exact Finset.sum_congr rfl fun a _ => h a

/-- Different sectors are orthogonal. -/
theorem diagProj_sector_sector_of_ne {a b : Aux} (hab : a ≠ b)
    (ψ : EuclideanSpace ℂ ((Aux × Y) × R)) :
    diagProj (fun p : (Aux × Y) × R => p.1.1 = a)
      (diagProj (fun p : (Aux × Y) × R => p.1.1 = b) ψ) = 0 := by
  ext p
  simp only [diagProj_apply, PiLp.zero_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hab
  · rfl
  · rfl

/-- Pythagoras over the sectors. -/
theorem norm_sq_eq_sum_diagProj_sector (ψ : EuclideanSpace ℂ ((Aux × Y) × R)) :
    ‖ψ‖ ^ 2 = ∑ a, ‖diagProj (fun p : (Aux × Y) × R => p.1.1 = a) ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, diagProj_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [apply_ite]

variable {op : Aux → (EuclideanSpace ℂ ((Aux × Y) × R) →L[ℂ] EuclideanSpace ℂ ((Aux × Y) × R))}

/-- If every `op a` keeps the sector `a`, `controlled op` acts on the sector `a` as `op a`. -/
theorem controlled_of_supportedOn
    (hop : ∀ a φ, op a (diagProj (fun p : (Aux × Y) × R => p.1.1 = a) φ) =
      diagProj (fun p : (Aux × Y) × R => p.1.1 = a) (op a φ))
    (a : Aux) {ψ : EuclideanSpace ℂ ((Aux × Y) × R)}
    (hψ : SupportedOn (fun p => p.1.1 = a) ψ) : controlled op ψ = op a ψ := by
  rw [supportedOn_iff_diagProj] at hψ
  apply eq_of_diagProj_sector
  intro b
  rw [diagProj_controlled]
  by_cases hb : b = a
  · rw [hb]
  · rw [← hψ, ← hop, hop a, diagProj_sector_sector_of_ne hb, diagProj_sector_sector_of_ne hb,
      map_zero]

/-- Sector norms add up. -/
theorem norm_sq_controlled
    (hop : ∀ a φ, op a (diagProj (fun p : (Aux × Y) × R => p.1.1 = a) φ) =
      diagProj (fun p : (Aux × Y) × R => p.1.1 = a) (op a φ))
    (ψ : EuclideanSpace ℂ ((Aux × Y) × R)) :
    ‖controlled op ψ‖ ^ 2 =
      ∑ a, ‖op a (diagProj (fun p : (Aux × Y) × R => p.1.1 = a) ψ)‖ ^ 2 := by
  rw [norm_sq_eq_sum_diagProj_sector]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diagProj_controlled, hop]

/-- `controlled op = ∑_a Π_a ∘ op a`, with `Π_a` the projector onto the sector `a`. -/
theorem controlled_eq_sum
    (op : Aux → (EuclideanSpace ℂ ((Aux × Y) × R) →L[ℂ] EuclideanSpace ℂ ((Aux × Y) × R))) :
    controlled op = ∑ a, diagProj (fun p : (Aux × Y) × R => p.1.1 = a) ∘L op a := by
  ext ψ p
  simp [controlled_apply, WithLp.ofLp_sum, diagProj_apply]

end Sectors

section OneRegister

variable {N w : ℕ}

/-- The compression acts slice by slice on the workspace. -/
theorem compression_diagProj {Y : Type*} [Fintype Y] (x : Fin N) (P : Y → Prop)
    (φ : EuclideanSpace ℂ (Y × Database N)) :
    CompressedQuery.compression Y x (diagProj (fun p => P p.1) φ) =
      diagProj (fun p => P p.1) (CompressedQuery.compression Y x φ) := by
  ext ⟨y, I⟩
  rw [CompressedQuery.compression_apply, diagProj_apply, CompressedQuery.compression_apply]
  change Compression.pC x (WorkspaceKnowledge.slice (diagProj (fun p => P p.1) φ) y) I = _
  rw [slice_diagProj_fst]
  split_ifs
  · rfl
  · simp

/-- The flip `F` keeps every predicate of the workspace. -/
theorem flip_diagProj {Y : Type*} [Fintype Y] (P : Y → Prop)
    (φ : EuclideanSpace ℂ (Y × Database N)) :
    CompressedQuery.flip Y (diagProj (fun p => P p.1) φ) =
      diagProj (fun p => P p.1) (CompressedQuery.flip Y φ) := rfl

/-- The extended lookup `P` keeps every predicate of the workspace `Aux`. -/
theorem lookupBasis_diagProj {Aux : Type*} [Fintype Aux] (encode : Encoding N w) (x : Fin N)
    (P : Aux → Prop) (φ : EuclideanSpace ℂ ((Aux × Bits w) × Database N)) :
    Query.linearLift (lookupBasis Aux encode x) (diagProj (fun p => P p.1.1) φ) =
      diagProj (fun p => P p.1.1) (Query.linearLift (lookupBasis Aux encode x) φ) := rfl

/-- The standard query keeps every predicate of the workspace `Aux`. -/
theorem permQuery_diagProj {Aux : Type*} [Fintype Aux] (encode : Encoding N w) (inv : Bool)
    (x : Fin N) (P : Aux → Prop) (φ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin N))) :
    permQuery Aux encode inv x (diagProj (fun p => P p.1.1) φ) =
      diagProj (fun p => P p.1.1) (permQuery Aux encode inv x φ) := rfl

/-- `cpO` keeps every predicate of the workspace `Aux`. -/
theorem cpQuery_diagProj {Aux : Type*} [Fintype Aux] (encode : Encoding N w) (inv : Bool)
    (x : Fin N) (P : Aux → Prop) (φ : EuclideanSpace ℂ ((Aux × Bits w) × Database N)) :
    cpQuery Aux encode inv x (diagProj (fun p => P p.1.1) φ) =
      diagProj (fun p => P p.1.1) (cpQuery Aux encode inv x φ) := by
  have hC : ∀ ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database N),
      CompressedQuery.compression (Aux × Bits w) x (diagProj (fun p => P p.1.1) ψ) =
        diagProj (fun p => P p.1.1) (CompressedQuery.compression (Aux × Bits w) x ψ) :=
    compression_diagProj x (fun a : Aux × Bits w => P a.1)
  have hF : ∀ ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database N),
      CompressedQuery.flip (Aux × Bits w) (diagProj (fun p => P p.1.1) ψ) =
        diagProj (fun p => P p.1.1) (CompressedQuery.flip (Aux × Bits w) ψ) :=
    flip_diagProj (fun a : Aux × Bits w => P a.1)
  cases inv <;>
    simp only [cpQuery, Bool.false_eq_true, ↓reduceIte, LinearIsometryEquiv.trans_apply, hC, hF,
      lookupBasis_diagProj]

/-- `I_s` keeps every predicate of the workspace. -/
theorem iso_diagProj {W : Type*} [Fintype W] (P : W → Prop)
    (φ : EuclideanSpace ℂ (W × Equiv.Perm (Fin N))) :
    iso W N (diagProj (fun p => P p.1) φ) = diagProj (fun p => P p.1) (iso W N φ) := by
  ext ⟨a, D⟩
  change PolarEmbedding.candidate N (WorkspaceKnowledge.slice (diagProj (fun p => P p.1) φ) a) D =
    diagProj (fun p => P p.1) (iso W N φ) (a, D)
  rw [slice_diagProj_fst, diagProj_apply]
  split_ifs
  · rfl
  · simp

/-- `I_s†` keeps every predicate of the workspace. -/
theorem adjoint_iso_diagProj {W : Type*} [Fintype W] (P : W → Prop)
    (φ : EuclideanSpace ℂ (W × Database N)) :
    ContinuousLinearMap.adjoint (iso W N).toContinuousLinearMap (diagProj (fun p => P p.1) φ) =
      diagProj (fun p => P p.1)
        (ContinuousLinearMap.adjoint (iso W N).toContinuousLinearMap φ) := by
  have h : (iso W N).toContinuousLinearMap ∘L diagProj (fun p => P p.1) =
      diagProj (fun p => P p.1) ∘L (iso W N).toContinuousLinearMap := by
    ext1 ψ
    exact iso_diagProj P ψ
  have h' := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    (isSelfAdjoint_diagProj _).adjoint_eq, (isSelfAdjoint_diagProj _).adjoint_eq] at h'
  exact (congrArg (fun T => T φ) h').symm

/-- `cpÔ` keeps every predicate of the workspace `Aux`. -/
theorem exactCpQuery_diagProj {Aux : Type*} [Fintype Aux] (encode : Encoding N w) (inv : Bool)
    (x : Fin N) (P : Aux → Prop) (φ : EuclideanSpace ℂ ((Aux × Bits w) × Database N)) :
    exactCpQuery Aux encode inv x (diagProj (fun p => P p.1.1) φ) =
      diagProj (fun p => P p.1.1) (exactCpQuery Aux encode inv x φ) := by
  have hI : ∀ ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin N)),
      iso (Aux × Bits w) N (diagProj (fun p => P p.1.1) ψ) =
        diagProj (fun p => P p.1.1) (iso (Aux × Bits w) N ψ) :=
    iso_diagProj (fun a : Aux × Bits w => P a.1)
  have hJ : ∀ ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database N),
      ContinuousLinearMap.adjoint (iso (Aux × Bits w) N).toContinuousLinearMap
        (diagProj (fun p => P p.1.1) ψ) = diagProj (fun p => P p.1.1)
          (ContinuousLinearMap.adjoint (iso (Aux × Bits w) N).toContinuousLinearMap ψ) :=
    adjoint_iso_diagProj (fun a : Aux × Bits w => P a.1)
  simp only [exactCpQuery, add_apply, ContinuousLinearMap.comp_apply, sub_apply,
    one_apply_eq_self, LinearIsometry.coe_toContinuousLinearMap, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, hI, hJ, permQuery_diagProj]
  rw [← map_sub, cpQuery_diagProj, hJ, hI, ← map_sub, ← map_add]

/-- The extended lookup `P` is an involution. -/
theorem lookupBasis_involutive {Aux : Type*} [Fintype Aux] (encode : Encoding N w) (x : Fin N)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database N)) :
    Query.linearLift (lookupBasis Aux encode x) (Query.linearLift (lookupBasis Aux encode x) ψ) =
      ψ :=
  CompressedQuery.linearLift_involutive _ (fun ⟨⟨_, _⟩, _⟩ => by
    simp [lookupBasis, Query.registerBasis, xorPerm]) ψ

/-- `cpO` is an involution. -/
theorem cpQuery_cpQuery {Aux : Type*} [Fintype Aux] (encode : Encoding N w) (inv : Bool)
    (x : Fin N) (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database N)) :
    cpQuery Aux encode inv x (cpQuery Aux encode inv x ψ) = ψ := by
  cases inv <;>
    simp only [cpQuery, Bool.false_eq_true, ↓reduceIte, LinearIsometryEquiv.trans_apply,
      CompressedQuery.compression_involutive, CompressedQuery.flip_involutive,
      lookupBasis_involutive]

/-- `I_s` is natural in the workspace. -/
theorem iso_linearLift_prodCongr {W W' : Type*} [Fintype W] [Fintype W'] (e : W ≃ W')
    (φ : EuclideanSpace ℂ (W × Equiv.Perm (Fin N))) :
    iso W' N (Query.linearLift (e.prodCongr (Equiv.refl _)) φ) =
      Query.linearLift (e.prodCongr (Equiv.refl _)) (iso W N φ) := rfl

/-- `I_s` is natural in the workspace (inverse reindexing). -/
theorem iso_linearLift_prodCongr_symm {W W' : Type*} [Fintype W] [Fintype W'] (e : W ≃ W')
    (φ : EuclideanSpace ℂ (W' × Equiv.Perm (Fin N))) :
    (Query.linearLift (e.prodCongr (Equiv.refl (Database N)))).symm (iso W' N φ) =
      iso W N ((Query.linearLift (e.prodCongr (Equiv.refl _))).symm φ) := by
  rw [LinearIsometryEquiv.symm_apply_eq, ← iso_linearLift_prodCongr,
    LinearIsometryEquiv.apply_symm_apply]

end OneRegister

/-- `cpQueryAt` is `cpO` on register `j`, conjugated by `splitD`. -/
theorem cpQueryAt_apply (j : κ) (enc : Encoding (s j) w) (inv : Bool) (x : Fin (s j))
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    cpQueryAt s Aux j enc inv x ψ = (Query.linearLift (splitD s Aux j)).symm
      (cpQuery (Aux × RestD s j) enc inv x (Query.linearLift (splitD s Aux j) ψ)) := rfl

/-- `exactQueryAt` is `cpÔ` on register `j`, conjugated by `splitD`. -/
theorem exactQueryAt_apply (j : κ) (enc : Encoding (s j) w) (inv : Bool) (x : Fin (s j))
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    exactQueryAt s Aux j enc inv x ψ = (Query.linearLift (splitD s Aux j)).symm
      (exactCpQuery (Aux × RestD s j) enc inv x (Query.linearLift (splitD s Aux j) ψ)) := rfl

/-- The ordinary query of register `j` keeps every predicate of the workspace `Aux` and the
other registers. -/
theorem cpQueryAt_diagProj (j : κ) (enc : Encoding (s j) w) (inv : Bool) (x : Fin (s j))
    (P : Aux × RestD s j → Prop) (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    cpQueryAt s Aux j enc inv x (diagProj (fun p => P (splitD s Aux j p).1.1) ψ) =
      diagProj (fun p => P (splitD s Aux j p).1.1) (cpQueryAt s Aux j enc inv x ψ) :=
  linearLift_conj_diagProj (splitD s Aux j) _ (fun y => P y.1.1) (cpQuery_diagProj enc inv x P) ψ

/-- The exact query of register `j` keeps every predicate of the workspace `Aux` and the other
registers. -/
theorem exactQueryAt_diagProj (j : κ) (enc : Encoding (s j) w) (inv : Bool) (x : Fin (s j))
    (P : Aux × RestD s j → Prop) (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    exactQueryAt s Aux j enc inv x (diagProj (fun p => P (splitD s Aux j p).1.1) ψ) =
      diagProj (fun p => P (splitD s Aux j p).1.1) (exactQueryAt s Aux j enc inv x ψ) :=
  linearLift_conj_diagProj (splitD s Aux j) _ (fun y => P y.1.1)
    (exactCpQuery_diagProj enc inv x P) ψ

/-- The ordinary query selected by an instruction keeps every sector of `Aux`. -/
theorem cpOpFor_diagProj (encode : ∀ j, Encoding (s j) w) (i : Instr s) (a : Aux)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    cpOpFor s Aux encode i (diagProj (fun p => p.1.1 = a) ψ) =
      diagProj (fun p => p.1.1 = a) (cpOpFor s Aux encode i ψ) := by
  rcases i with _ | ⟨j, inv, x⟩
  · rfl
  · exact cpQueryAt_diagProj j (encode j) inv x (fun r => r.1 = a) ψ

/-- The exact query selected by an instruction keeps every sector of `Aux`. -/
theorem exactOpFor_diagProj (encode : ∀ j, Encoding (s j) w) (i : Instr s) (a : Aux)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    exactOpFor s Aux encode i (diagProj (fun p => p.1.1 = a) ψ) =
      diagProj (fun p => p.1.1 = a) (exactOpFor s Aux encode i ψ) := by
  rcases i with _ | ⟨j, inv, x⟩
  · rfl
  · exact exactQueryAt_diagProj j (encode j) inv x (fun r => r.1 = a) ψ

/-- The ordinary query selected by an instruction is an involution. -/
theorem cpOpFor_cpOpFor (encode : ∀ j, Encoding (s j) w) (i : Instr s)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    cpOpFor s Aux encode i (cpOpFor s Aux encode i ψ) = ψ := by
  rcases i with _ | ⟨j, inv, x⟩
  · rfl
  · change cpQueryAt s Aux j (encode j) inv x (cpQueryAt s Aux j (encode j) inv x ψ) = ψ
    simp only [cpQueryAt_apply, LinearIsometryEquiv.apply_symm_apply, cpQuery_cpQuery,
      LinearIsometryEquiv.symm_apply_apply]

/-- The ordinary query selected by an instruction preserves norms. -/
theorem norm_cpOpFor (encode : ∀ j, Encoding (s j) w) (i : Instr s)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    ‖cpOpFor s Aux encode i ψ‖ = ‖ψ‖ := by
  rcases i with _ | ⟨j, inv, x⟩
  · rfl
  · exact (cpQueryAt s Aux j (encode j) inv x).norm_map ψ

/-- Support bookkeeping for an operator on register `j` conjugated by `splitD`: if it keeps every
predicate of `Aux × RestD` and is banded, it keeps the sector and the other registers and changes
the size of register `j` by at most one. -/
theorem supportedOn_splitD_conj (j : κ)
    (T : EuclideanSpace ℂ (((Aux × RestD s j) × Bits w) × Database (s j)) →
      EuclideanSpace ℂ (((Aux × RestD s j) × Bits w) × Database (s j)))
    (hT : ∀ (P : Aux × RestD s j → Prop) φ,
      T (diagProj (fun p => P p.1.1) φ) = diagProj (fun p => P p.1.1) (T φ))
    (hband : IsBanded T) (a : Aux) (D : DbReg s)
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => p.1.1 = a ∧ p.2 = D) ψ) :
    SupportedOn (fun p => p.1.1 = a ∧ ((∀ i, i ≠ j → p.2 i = D i) ∧
        (p.2 j).size ≤ (D j).size + 1 ∧ (D j).size ≤ (p.2 j).size + 1))
      ((Query.linearLift (splitD s Aux j)).symm (T (Query.linearLift (splitD s Aux j) ψ))) := by
  set rD : RestD s j := fun i => D i
  have hsplit : ∀ y : ((Aux × RestD s j) × Bits w) × Database (s j),
      (splitD s Aux j).symm y = ((y.1.1.1, y.1.2), (Equiv.piSplitAt j _).symm (y.2, y.1.1.2)) :=
    fun _ => rfl
  have h1 : SupportedOn (fun y => y.1.1 = (a, rD) ∧ y.2.size = (D j).size)
      (Query.linearLift (splitD s Aux j) ψ) := by
    intro y hy
    rw [linearLift_apply_symm]
    apply hψ
    rintro ⟨ha, hD⟩
    rw [hsplit] at hD
    have hD' := (Equiv.symm_apply_eq _).mp hD
    simp only [Equiv.piSplitAt_apply, Prod.mk.injEq] at hD'
    exact hy ⟨Prod.ext ha hD'.2, by rw [hD'.1]⟩
  have h2 : SupportedOn (fun y => y.1.1 = (a, rD)) (T (Query.linearLift (splitD s Aux j) ψ)) := by
    have h := hT (fun r => r = (a, rD)) (Query.linearLift (splitD s Aux j) ψ)
    rw [(supportedOn_iff_diagProj _ _).mp (supportedOn_mono (fun _ h => h.1) h1)] at h
    exact (supportedOn_iff_diagProj _ _).mpr h.symm
  have h3 := hband _ _ (supportedOn_mono (fun _ h => h.2) h1)
  intro p hp
  rw [linearLift_symm_apply]
  by_contra hne
  apply hp
  have e2 : (splitD s Aux j p).1.1 = (a, rD) := by_contra fun h => hne (h2 _ h)
  have e3 := by_contra fun h => hne (h3 (splitD s Aux j p) h)
  rw [Prod.ext_iff] at e2
  refine ⟨e2.1, fun i hi => congrFun e2.2 ⟨i, hi⟩, e3.2, e3.1⟩

/-- Coordinates of the controlled standard query. -/
theorem permQueryC_apply (encode : ∀ j, Encoding (s j) w) (q : Aux → Instr s)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × PermReg s)) (a : Aux) (z : Bits w) (π : PermReg s) :
    permQueryC s Aux encode q ψ ((a, z), π) = ψ ((a, xor z (instrAnswer encode (q a) π)), π) :=
  rfl

omit [DecidableEq κ] in
/-- The joint level spaces increase with the level. -/
theorem jointLevelLE_mono (B : Finset κ) {t t' : ℕ} (h : t ≤ t') :
    jointLevelLE s B t ≤ jointLevelLE s B t' :=
  Submodule.span_mono fun _ ⟨D, hD, hv⟩ => ⟨D, hD.trans h, hv⟩

/-- A permutation extends the one-record database of a query answer iff the query gives that
answer. -/
theorem extends_answerRecord {N : ℕ} (inv : Bool) (x y : Fin N) (π : Equiv.Perm (Fin N)) :
    PermutationExtensions.Extends
        (if inv then Database.empty.set y x else Database.empty.set x y) π ↔
      Query.permutationAnswer inv π x = y := by
  cases inv
  · simp [PermutationExtensions.Extends, Query.permutationAnswer]
  · simp only [PermutationExtensions.Extends, ↓reduceIte, Database.mem_set, Database.empty_edges,
      Finset.notMem_empty, false_and, or_false, and_imp, Query.permutationAnswer,
      Equiv.symm_apply_eq]
    exact ⟨fun h => (h y x rfl rfl).symm, fun h a b ha hb => by rw [ha, hb, h]⟩

/-- The database of a query answer has one record. -/
theorem size_answerRecord {N : ℕ} (inv : Bool) (x y : Fin N) :
    (if inv then Database.empty.set y x else Database.empty.set x y).size ≤ 1 := by
  split_ifs
  · exact (Database.set_size_le _ _ _).trans (by simp)
  · exact (Database.set_size_le _ _ _).trans (by simp)

omit [Fintype κ] in
/-- The constraint "register `j` extends `R`" (no constraint on the other registers). -/
theorem forall_extends_update (j : κ) (R : Database (s j)) (π : PermReg s) :
    (∀ i, PermutationExtensions.Extends (Function.update (emptyD s) j R i) (π i)) ↔
      PermutationExtensions.Extends R (π j) := by
  constructor
  · intro h
    simpa using h j
  · intro h i
    by_cases hi : i = j
    · subst hi
      simpa using h
    · rw [Function.update_of_ne hi]
      intro a b hab
      simp [emptyD] at hab

omit [Fintype κ] in
/-- A constraint on register `j` alone puts at most `|R|` records into any set of
registers. -/
theorem sum_size_update_le (B : Finset κ) (j : κ) (R : Database (s j)) :
    ∑ i ∈ B, (Function.update (emptyD s) j R i).size ≤ R.size := by
  calc ∑ i ∈ B, (Function.update (emptyD s) j R i).size
      ≤ ∑ i ∈ insert j B, (Function.update (emptyD s) j R i).size :=
        Finset.sum_le_sum_of_subset (Finset.subset_insert j B)
    _ = (Function.update (emptyD s) j R j).size :=
        Finset.sum_eq_single_of_mem j (Finset.mem_insert_self j B) fun i _ hi => by
          simp [Function.update_of_ne hi, emptyD]
    _ = R.size := by simp

/-- The extension projector onto one query answer, applied to a vector placed in a trivial
workspace. -/
theorem extendsProjC_answer_apply (j : κ) (inv : Bool) (x y : Fin (s j))
    (v : EuclideanSpace ℂ (PermReg s)) (π : PermReg s) :
    extendsProjC s Unit (fun _ => Function.update (emptyD s) j
        (if inv then Database.empty.set y x else Database.empty.set x y))
      (WorkspaceKnowledge.productState (EuclideanSpace.single () 1) v) ((), π) =
      if Query.permutationAnswer inv (π j) x = y then v π else 0 := by
  simp only [extendsProjC, diagProj_apply, forall_extends_update, extends_answerRecord,
    WorkspaceKnowledge.productState_apply, PiLp.single_apply, ↓reduceIte, one_mul]
  split_ifs <;> rfl

/-- `I_P` keeps every predicate of the workspace. -/
theorem prodIso_diagProj {W : Type*} [Fintype W] (P : W → Prop)
    (φ : EuclideanSpace ℂ (W × PermReg s)) :
    prodIso s W (diagProj (fun p => P p.1) φ) = diagProj (fun p => P p.1) (prodIso s W φ) := by
  ext p
  change ∑ π : PermReg s, (∏ j, kernel s j (p.2 j) (π j)) * diagProj (fun p => P p.1) φ (p.1, π) =
    diagProj (fun p => P p.1) (prodIso s W φ) p
  rw [diagProj_apply]
  split_ifs with h
  · simp only [diagProj_apply, h, ↓reduceIte]
    rfl
  · simp [diagProj_apply, h]

/-- Swaps the last two factors of `(A × B) × C`. -/
private def swapRight (A B C : Type*) : (A × B) × C ≃ (A × C) × B where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype κ] [Fintype Aux] in
/-- `splitD` is `splitW` followed by moving the answer register behind the other
registers. -/
private theorem splitD_eq_splitW_trans (j : κ) :
    splitD s Aux j (w := w) = (splitW s (Aux × Bits w) j).trans
      ((swapRight Aux (Bits w) (RestD s j)).prodCongr (Equiv.refl _)) := rfl

/-- The standard query of register `j` with the other permutation registers in the workspace,
written through `restInP`. -/
private theorem linearLift_splitPW_permQueryC (encode : ∀ j, Encoding (s j) w) (j : κ)
    (inv : Bool) (x : Fin (s j)) (ψ : EuclideanSpace ℂ ((Aux × Bits w) × PermReg s)) :
    Query.linearLift (splitPW s (Aux × Bits w) j)
        (permQueryC s Aux encode (fun _ => some ⟨j, inv, x⟩) ψ) =
      Query.linearLift ((restInP s (Aux × Bits w) j).trans
        (((permQueryBasis Aux (encode j) inv x).prodCongr (Equiv.refl _)).trans
          (restInP s (Aux × Bits w) j).symm))
        (Query.linearLift (splitPW s (Aux × Bits w) j) ψ) := by
  ext ⟨⟨⟨a, z⟩, ρ⟩, π⟩
  change ψ ((a, xor z (encode j (Query.permutationAnswer inv
      ((Equiv.piSplitAt j fun i => Equiv.Perm (Fin (s i))).symm (π, ρ) j) x))),
      (Equiv.piSplitAt j fun i => Equiv.Perm (Fin (s i))).symm (π, ρ)) =
    ψ ((a, xor z (encode j (Query.permutationAnswer inv π x))),
      (Equiv.piSplitAt j fun i => Equiv.Perm (Fin (s i))).symm (π, ρ))
  rw [piSplitAt_symm_apply_self]

/-- `⨂_{i ≠ j} I_{s_i}` commutes with the standard query of register `j`. -/
private theorem restIso_permQuery (encode : ∀ j, Encoding (s j) w) (j : κ) (inv : Bool)
    (x : Fin (s j)) (Ξ : EuclideanSpace ℂ (((Aux × Bits w) × RestP s j) × Equiv.Perm (Fin (s j)))) :
    restIso s (Aux × Bits w) j (Query.linearLift ((restInP s (Aux × Bits w) j).trans
        (((permQueryBasis Aux (encode j) inv x).prodCongr (Equiv.refl _)).trans
          (restInP s (Aux × Bits w) j).symm)) Ξ) =
      Query.linearLift ((restOutD s (Aux × Bits w) j).symm.trans
        (((permQueryBasis Aux (encode j) inv x).prodCongr (Equiv.refl _)).trans
          (restOutD s (Aux × Bits w) j))) (restIso s (Aux × Bits w) j Ξ) := rfl

/-- The standard query of register `j` after moving the answer register next to `Aux`. -/
private theorem swapRight_permQuery (encode : ∀ j, Encoding (s j) w) (j : κ) (inv : Bool)
    (x : Fin (s j)) (Y : EuclideanSpace ℂ (((Aux × Bits w) × RestD s j) × Equiv.Perm (Fin (s j)))) :
    (Query.linearLift ((swapRight Aux (Bits w) (RestD s j)).prodCongr (Equiv.refl _))).symm
        (permQuery (Aux × RestD s j) (encode j) inv x
          (Query.linearLift ((swapRight Aux (Bits w) (RestD s j)).prodCongr (Equiv.refl _)) Y)) =
      Query.linearLift ((restOutD s (Aux × Bits w) j).symm.trans
        (((permQueryBasis Aux (encode j) inv x).prodCongr (Equiv.refl _)).trans
          (restOutD s (Aux × Bits w) j))) Y := by
  ext ⟨⟨⟨a, z⟩, r⟩, π⟩
  rw [linearLift_symm_apply]
  rfl

/-- **[WT26, Lemma 2.8]** for one instruction: `cpÔ I_P = I_P O`. -/
theorem exactOpFor_prodIso (encode : ∀ j, Encoding (s j) w) (i : Instr s)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × PermReg s)) :
    exactOpFor s Aux encode i (prodIso s (Aux × Bits w) ψ) =
      prodIso s (Aux × Bits w) (permQueryC s Aux encode (fun _ => i) ψ) := by
  rcases i with _ | ⟨j, inv, x⟩
  · change prodIso s (Aux × Bits w) ψ = _
    congr 1
    ext ⟨⟨a, z⟩, π⟩
    simp [permQueryC_apply, instrAnswer]
  · change exactQueryAt s Aux j (encode j) inv x (prodIso s (Aux × Bits w) ψ) = _
    have hL : ∀ X, Query.linearLift (splitD s Aux j)
        ((Query.linearLift (splitW s (Aux × Bits w) j)).symm X) =
          Query.linearLift ((swapRight Aux (Bits w) (RestD s j)).prodCongr (Equiv.refl _)) X := by
      intro X
      rw [splitD_eq_splitW_trans, linearLift_trans_apply, LinearIsometryEquiv.apply_symm_apply]
    have hLs : ∀ X, (Query.linearLift (splitD s Aux j)).symm X =
        (Query.linearLift (splitW s (Aux × Bits w) j)).symm
          ((Query.linearLift ((swapRight Aux (Bits w) (RestD s j)).prodCongr
            (Equiv.refl _))).symm X) := by
      intro X
      rw [LinearIsometryEquiv.symm_apply_eq, hL, LinearIsometryEquiv.apply_symm_apply]
    rw [exactQueryAt_apply, prodIso_split s (Aux × Bits w) j ψ,
      prodIso_split s (Aux × Bits w) j, hL, ← iso_linearLift_prodCongr, exactCpQuery_iso, hLs,
      iso_linearLift_prodCongr_symm, swapRight_permQuery, linearLift_splitPW_permQueryC,
      restIso_permQuery]

/-- The exact query selected by an instruction is self-adjoint. -/
theorem isSelfAdjoint_exactOpFor (encode : ∀ j, Encoding (s j) w) (i : Instr s) :
    IsSelfAdjoint (exactOpFor s Aux encode i) := by
  rcases i with _ | ⟨j, inv, x⟩
  · exact IsSelfAdjoint.one _
  · change IsSelfAdjoint (exactQueryAt s Aux j (encode j) inv x)
    rw [exactQueryAt, IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.adjoint_eq_symm,
      (isSelfAdjoint_exactCpQuery (Aux × RestD s j) (encode j) inv x).adjoint_eq,
      LinearIsometryEquiv.symm_symm,
      ContinuousLinearMap.comp_assoc]

/-- The exact query selected by an instruction is a contraction. -/
theorem norm_exactOpFor_le (encode : ∀ j, Encoding (s j) w) (i : Instr s)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    ‖exactOpFor s Aux encode i ψ‖ ≤ ‖ψ‖ := by
  rcases i with _ | ⟨j, inv, x⟩
  · exact le_rfl
  · change ‖exactQueryAt s Aux j (encode j) inv x ψ‖ ≤ ‖ψ‖
    rw [exactQueryAt_apply, LinearIsometryEquiv.norm_map,
      ← (Query.linearLift (splitD s Aux j (w := w))).norm_map ψ]
    exact norm_exactCpQuery_le _ (encode j) inv x _

/-- [WT26, (15)] for one instruction, with the size bound on register `j` read through
`splitD`. -/
theorem norm_exactOpFor_sub_le (encode : ∀ j, Encoding (s j) w) (s₀ t : ℕ)
    (ht : 4 * (t + 2) ≤ s₀) (i : Instr s) (hi : ∀ j inv x, i = some ⟨j, inv, x⟩ → s₀ ≤ s j)
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : ∀ j, SupportedOn (fun p => (p.2 j).size ≤ t) ψ) :
    ‖exactOpFor s Aux encode i ψ - cpOpFor s Aux encode i ψ‖ ≤ 8 / Real.sqrt s₀ * ‖ψ‖ := by
  rcases i with _ | ⟨j, inv, x⟩
  · change ‖ψ - ψ‖ ≤ _
    rw [sub_self, norm_zero]
    positivity
  · have hs := hi j inv x rfl
    change ‖exactQueryAt s Aux j (encode j) inv x ψ - cpQueryAt s Aux j (encode j) inv x ψ‖ ≤ _
    rw [exactQueryAt_apply, cpQueryAt_apply, ← map_sub, LinearIsometryEquiv.norm_map]
    have hL : SupportedOn (fun p => p.2.size ≤ t) (Query.linearLift (splitD s Aux j) ψ) := by
      intro y hy
      rw [linearLift_apply_symm]
      apply hψ j
      change ¬ ((Equiv.piSplitAt j fun i => Database (s i)).symm (y.2, y.1.1.2) j).size ≤ t
      rwa [piSplitAt_symm_apply_self]
    have hs₀ : (0 : ℝ) < Real.sqrt s₀ := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < s₀))
    calc _ ≤ 8 / Real.sqrt (s j) * ‖Query.linearLift (splitD s Aux j) ψ‖ :=
          norm_exactCpQuery_sub_le _ (encode j) inv x (ht.trans hs) hL
      _ ≤ 8 / Real.sqrt s₀ * ‖ψ‖ := by
          rw [LinearIsometryEquiv.norm_map]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact div_le_div_of_nonneg_left (by norm_num) hs₀
            (Real.sqrt_le_sqrt (by exact_mod_cast hs))

/-- In the workspace sector `a`, `cpQueryC` is the query selected by `q a`. -/
theorem cpQueryC_sector (a : Aux) {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => p.1.1 = a) ψ) :
    cpQueryC encode q ψ = cpOpFor s Aux encode (q a) ψ :=
  controlled_of_supportedOn (fun b φ => cpOpFor_diagProj encode (q b) b φ) a hψ

/-- In the workspace sector `a`, `exactQueryC` is the exact query selected by `q a`. -/
theorem exactQueryC_sector (a : Aux) {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => p.1.1 = a) ψ) :
    exactQueryC encode q ψ = exactOpFor s Aux encode (q a) ψ :=
  controlled_of_supportedOn (fun b φ => exactOpFor_diagProj encode (q b) b φ) a hψ

/-- The controlled ordinary compressed query is unitary: it preserves norms ... -/
theorem norm_cpQueryC (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    ‖cpQueryC encode q ψ‖ = ‖ψ‖ := by
  have h : ‖cpQueryC encode q ψ‖ ^ 2 = _ :=
    norm_sq_controlled (fun b φ => cpOpFor_diagProj encode (q b) b φ) ψ
  simp only [norm_cpOpFor] at h
  rw [← norm_sq_eq_sum_diagProj_sector] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- ... and is an involution. -/
theorem cpQueryC_cpQueryC (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    cpQueryC encode q (cpQueryC encode q ψ) = ψ := by
  apply eq_of_diagProj_sector
  intro a
  have h : ∀ φ, diagProj (fun p : (Aux × Bits w) × DbReg s => p.1.1 = a) (cpQueryC encode q φ) =
      diagProj (fun p => p.1.1 = a) (cpOpFor s Aux encode (q a) φ) :=
    fun φ => diagProj_controlled _ a φ
  rw [h, ← cpOpFor_diagProj, h, ← cpOpFor_diagProj, cpOpFor_cpOpFor]

/-- [WT26, Observation 2.7] for the controlled ordinary query: it keeps the workspace sector and
changes only the selected register's database, by at most one record. -/
theorem supportedOn_cpQueryC (a : Aux) (D : DbReg s)
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => p.1.1 = a ∧ p.2 = D) ψ) :
    SupportedOn (fun p => p.1.1 = a ∧ Near s (q a) D p.2) (cpQueryC encode q ψ) := by
  rw [cpQueryC_sector encode q a (supportedOn_mono (fun _ h => h.1) hψ)]
  rcases q a with _ | ⟨j, inv, x⟩
  · exact hψ
  · exact supportedOn_splitD_conj j _ (cpQuery_diagProj (encode j) inv x)
      (isBanded_cpQuery _ (encode j) inv x) a D hψ

/-- A controlled standard query raises the level of every register by at most one (only the
queried register can change). -/
theorem supportedAt_permQueryC (t : κ → ℕ) {ψ : EuclideanSpace ℂ ((Aux × Bits w) × PermReg s)}
    (hψ : ∀ j, SupportedAt s (Aux × Bits w) j (levelLE (s j) (t j)) ψ) (j : κ) :
    SupportedAt s (Aux × Bits w) j (levelLE (s j) (t j + 1)) (permQueryC s Aux encode q ψ) := by
  rintro ⟨a, z⟩ ρ
  have hslice : sliceAt s (Aux × Bits w) j (permQueryC s Aux encode q ψ) (a, z) ρ =
      WithLp.toLp 2 fun π => ψ ((a, xor z (instrAnswer encode (q a)
        ((Equiv.piSplitAt j fun i => Equiv.Perm (Fin (s i))).symm (π, ρ)))),
        (Equiv.piSplitAt j fun i => Equiv.Perm (Fin (s i))).symm (π, ρ)) := rfl
  rw [hslice]
  rcases q a with _ | ⟨j', inv, x⟩
  · simp only [instrAnswer, xor_zero]
    exact levelLE_mono (Nat.le_succ _) (hψ j (a, z) ρ)
  · by_cases hj : j' = j
    · subst hj
      let φ : EuclideanSpace ℂ ((Unit × Bits w) × Equiv.Perm (Fin (s j'))) :=
        WithLp.toLp 2 fun p =>
          ψ ((a, p.1.2), (Equiv.piSplitAt j' fun i => Equiv.Perm (Fin (s i))).symm (p.2, ρ))
      have hφ : WorkspaceKnowledge.Supported (levelLE (s j') (t j')) φ :=
        fun u => hψ j' (a, u.2) ρ
      have h := supported_permQuery_succ (encode j') inv x hφ ((), z)
      convert h using 1
      ext π
      simp only [instrAnswer, piSplitAt_symm_apply_self]
      rfl
    · simp only [instrAnswer, piSplitAt_symm_apply_ne hj]
      exact levelLE_mono (Nat.le_succ _) (hψ j (a, _) ρ)

/-- A controlled standard query raises the joint level of every set `B` of registers by at most
one (in each workspace sector it queries one register at one point). -/
theorem supported_permQueryC_joint (B : Finset κ) {t : ℕ}
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × PermReg s)}
    (hψ : WorkspaceKnowledge.Supported (jointLevelLE s B t) ψ) :
    WorkspaceKnowledge.Supported (jointLevelLE s B (t + 1)) (permQueryC s Aux encode q ψ) := by
  rintro ⟨a, z⟩
  have hslice : WorkspaceKnowledge.slice (permQueryC s Aux encode q ψ) (a, z) =
      WithLp.toLp 2 fun π => ψ ((a, xor z (instrAnswer encode (q a) π)), π) := rfl
  rw [hslice]
  rcases q a with _ | ⟨j, inv, x⟩
  · simp only [instrAnswer, xor_zero]
    exact jointLevelLE_mono B (Nat.le_succ t) (hψ (a, z))
  · have hdecomp : (WithLp.toLp 2 fun π =>
        ψ ((a, xor z (instrAnswer encode (some ⟨j, inv, x⟩) π)), π) :
          EuclideanSpace ℂ (PermReg s)) =
        ∑ y : Fin (s j), WorkspaceKnowledge.slice (extendsProjC s Unit
          (fun _ => Function.update (emptyD s) j
            (if inv then Database.empty.set y x else Database.empty.set x y))
          (WorkspaceKnowledge.productState (EuclideanSpace.single () 1)
            (WorkspaceKnowledge.slice ψ (a, xor z (encode j y))))) () := by
      ext π
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WorkspaceKnowledge.slice_apply,
        extendsProjC_answer_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, instrAnswer]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun y _ => ?_
    refine supported_extendsProjC (s := s) (W := Unit) B _ ?_
      (WorkspaceKnowledge.supported_productState _ _ (hψ _)) ()
    exact fun _ => (sum_size_update_le B j _).trans (size_answerRecord inv x y)

/-- **[WT26, Lemma 2.8]**, exact intertwining with several registers and coherent control:
`cpÔ I_P = I_P O`. -/
theorem exactQueryC_prodIso (ψ : EuclideanSpace ℂ ((Aux × Bits w) × PermReg s)) :
    exactQueryC encode q (prodIso s (Aux × Bits w) ψ) =
      prodIso s (Aux × Bits w) (permQueryC s Aux encode q ψ) := by
  apply eq_of_diagProj_sector
  intro a
  have hP : ∀ φ : EuclideanSpace ℂ ((Aux × Bits w) × PermReg s),
      diagProj (fun p : (Aux × Bits w) × DbReg s => p.1.1 = a) (prodIso s (Aux × Bits w) φ) =
        prodIso s (Aux × Bits w) (diagProj (fun p => p.1.1 = a) φ) :=
    fun φ => (prodIso_diagProj (fun b : Aux × Bits w => b.1 = a) φ).symm
  have hQ : diagProj (fun p : (Aux × Bits w) × PermReg s => p.1.1 = a)
      (permQueryC s Aux encode (fun _ => q a) ψ) =
        diagProj (fun p => p.1.1 = a) (permQueryC s Aux encode q ψ) := by
    ext ⟨⟨b, z⟩, π⟩
    simp only [diagProj_apply, permQueryC_apply]
    split_ifs with h
    · rw [h]
    · rfl
  rw [exactQueryC, diagProj_controlled, exactOpFor_prodIso, hP, hQ, hP]

/-- **[WT26, Lemma 2.8]**: the controlled exact query is self-adjoint. -/
theorem isSelfAdjoint_exactQueryC : IsSelfAdjoint (exactQueryC encode q) := by
  rw [exactQueryC, controlled_eq_sum]
  refine isSelfAdjoint_sum _ fun a _ => ?_
  have hc : Commute (diagProj (fun p : (Aux × Bits w) × DbReg s => p.1.1 = a))
      (exactOpFor s Aux encode (q a)) := by
    unfold Commute SemiconjBy
    ext1 φ
    exact (exactOpFor_diagProj encode (q a) a φ).symm
  exact ((isSelfAdjoint_diagProj _).commute_iff (isSelfAdjoint_exactOpFor encode (q a))).mp hc

/-- **[WT26, Lemma 2.8]**: the controlled exact query is a contraction. -/
theorem norm_exactQueryC_le (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    ‖exactQueryC encode q ψ‖ ≤ ‖ψ‖ := by
  have h : ‖exactQueryC encode q ψ‖ ^ 2 = _ :=
    norm_sq_controlled (fun b φ => exactOpFor_diagProj encode (q b) b φ) ψ
  have h2 : ‖exactQueryC encode q ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [h, norm_sq_eq_sum_diagProj_sector ψ]
    exact Finset.sum_le_sum fun a _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_exactOpFor_le encode (q a) _) 2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- **[WT26, Lemma 2.8]**: the controlled exact query keeps the workspace sector and changes only
the selected register's database, by at most one record. -/
theorem supportedOn_exactQueryC (a : Aux) (D : DbReg s)
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => p.1.1 = a ∧ p.2 = D) ψ) :
    SupportedOn (fun p => p.1.1 = a ∧ Near s (q a) D p.2) (exactQueryC encode q ψ) := by
  rw [exactQueryC_sector encode q a (supportedOn_mono (fun _ h => h.1) hψ)]
  rcases q a with _ | ⟨j, inv, x⟩
  · exact hψ
  · exact supportedOn_splitD_conj j _ (exactCpQuery_diagProj (encode j) inv x)
      (isBanded_exactCpQuery _ (encode j) inv x) a D hψ

/-- **[WT26, Lemma 2.8, (15)]** with several registers and coherent control: if every queried
register has size at least `s₀`, `4(t + 2) ≤ s₀`, and every database register holds at most `t`
records, then `‖(cpÔ − cpO) ψ‖ ≤ (8/√s₀) ‖ψ‖`. -/
theorem norm_exactQueryC_sub_le (s₀ t : ℕ) (ht : 4 * (t + 2) ≤ s₀)
    (hq : ∀ a j inv x, q a = some ⟨j, inv, x⟩ → s₀ ≤ s j)
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : ∀ j, SupportedOn (fun p => (p.2 j).size ≤ t) ψ) :
    ‖exactQueryC encode q ψ - cpQueryC encode q ψ‖ ≤ 8 / Real.sqrt s₀ * ‖ψ‖ := by
  have hdiff : exactQueryC encode q ψ - cpQueryC encode q ψ =
      controlled (fun a => exactOpFor s Aux encode (q a) - cpOpFor s Aux encode (q a)) ψ := rfl
  have hop : ∀ a (φ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)),
      (exactOpFor s Aux encode (q a) - cpOpFor s Aux encode (q a))
        (diagProj (fun p => p.1.1 = a) φ) = diagProj (fun p => p.1.1 = a)
          ((exactOpFor s Aux encode (q a) - cpOpFor s Aux encode (q a)) φ) := by
    intro a φ
    simp only [sub_apply, exactOpFor_diagProj, cpOpFor_diagProj, map_sub]
  have hsec : ∀ a, ‖(exactOpFor s Aux encode (q a) - cpOpFor s Aux encode (q a))
      (diagProj (fun p => p.1.1 = a) ψ)‖ ≤
        8 / Real.sqrt s₀ * ‖diagProj (fun p : (Aux × Bits w) × DbReg s => p.1.1 = a) ψ‖ := by
    intro a
    refine norm_exactOpFor_sub_le encode s₀ t ht (q a) (hq a) fun j p hp => ?_
    rw [diagProj_apply]
    split_ifs
    · exact hψ j p hp
    · rfl
  rw [hdiff]
  have h2 : ‖controlled (fun a => exactOpFor s Aux encode (q a) - cpOpFor s Aux encode (q a)) ψ‖ ^ 2
      ≤ (8 / Real.sqrt s₀ * ‖ψ‖) ^ 2 := by
    rw [norm_sq_controlled hop, mul_pow, norm_sq_eq_sum_diagProj_sector ψ, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hsec a) 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2

end Queries

section Compression

variable (W : Type*) [Fintype W]

/-- The compression `pC_x` of [WT26, (6)] on database register `j`. -/
def compressAt (j : κ) (x : Fin (s j)) :
    EuclideanSpace ℂ (W × DbReg s) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (W × DbReg s) :=
  (Query.linearLift (splitW s W j)).trans
    ((CompressedQuery.compression (W × RestD s j) x).trans (Query.linearLift (splitW s W j)).symm)

variable {s W}

/-- **[WT26, Proposition 2.6]**, second part, on register `j`: if `ζ` is supported on databases
whose register `j` is defined at `x` with at most `r` records, and its value there is recorded in
the workspace (`(D j)(x) = val a` on the support), then
`‖(pC_x − 1) ζ‖ ≤ (2 / (s_j − r + 1))^{1/2} ‖ζ‖`. -/
theorem norm_compressAt_sub_le (j : κ) (x : Fin (s j)) (r : ℕ) (val : W → Fin (s j))
    (ζ : EuclideanSpace ℂ (W × DbReg s))
    (hζ : ∀ a D, ζ (a, D) ≠ 0 → (D j).lookup x = some (val a) ∧ (D j).size ≤ r) :
    ‖compressAt s W j x ζ - ζ‖ ≤ Real.sqrt (2 / ((s j - r + 1 : ℕ) : ℝ)) * ‖ζ‖ := by
  have h : compressAt s W j x ζ - ζ = (Query.linearLift (splitW s W j)).symm
      (CompressedQuery.compression (W × RestD s j) x (Query.linearLift (splitW s W j) ζ) -
        Query.linearLift (splitW s W j) ζ) := by
    rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [h, LinearIsometryEquiv.norm_map, ← (Query.linearLift (splitW s W j)).norm_map ζ]
  refine norm_compression_sub_le x r (fun p => val p.1) _ ?_
  rintro ⟨a, ρ⟩ I hI
  have h' := hζ a _ hI
  change ((Equiv.piSplitAt j fun i => Database (s i)).symm (I, ρ) j).lookup x = some (val a) ∧
    ((Equiv.piSplitAt j fun i => Database (s i)).symm (I, ρ) j).size ≤ r at h'
  rwa [piSplitAt_symm_apply_self] at h'

end Compression

end QuantumQueryProblems.WeldedTrees.PermOracle
