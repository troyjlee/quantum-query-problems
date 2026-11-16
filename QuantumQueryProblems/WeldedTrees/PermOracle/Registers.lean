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

/-- `⨂_j I_{s_j}` is an isometry. -/
theorem norm_prodMap (ψ : EuclideanSpace ℂ (W × PermReg s)) : ‖prodMap s W ψ‖ = ‖ψ‖ := by
  sorry

/-- The product isometry `I_P` of [WT26, (41)], with a workspace `W`. -/
def prodIso : EuclideanSpace ℂ (W × PermReg s) →ₗᵢ[ℂ] EuclideanSpace ℂ (W × DbReg s) :=
  { prodMap s W with norm_map' := norm_prodMap s W }

/-- The uniform state of all permutation registers, `⨂_j |T_⊥⟩`. -/
def uniformP : EuclideanSpace ℂ (PermReg s) :=
  WithLp.toLp 2 fun π => ∏ j, ConsistentState.vector Database.empty (π j)

/-- All database registers empty. -/
def emptyD : DbReg s := fun _ => Database.empty

/-- `I_P` maps the uniform permutation state to the empty databases ([WT26, after (41)]). -/
theorem prodIso_productState_uniform (φ : EuclideanSpace ℂ W) :
    prodIso s W (WorkspaceKnowledge.productState φ (uniformP s)) =
      WorkspaceKnowledge.productState φ (EuclideanSpace.single (emptyD s) 1) := by
  sorry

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

/-- [WT26, (13)] for register `j` under `I_P`: level at most `t` in register `j` becomes database
size at most `t` in register `j`. -/
theorem supportedOn_prodIso (j : κ) {t : ℕ} {ψ : EuclideanSpace ℂ (W × PermReg s)}
    (hψ : SupportedAt s W j (levelLE (s j) t) ψ) :
    SupportedOn (fun p => (p.2 j).size ≤ t) (prodIso s W ψ) := by
  sorry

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
  sorry

/-- `Π_{⪰I,P_j}` keeps the level of every other register. -/
theorem supportedAt_extendsProjPAt_ne {i j : κ} (hij : i ≠ j) (I : Database (s j))
    {K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s i))))}
    {ψ : EuclideanSpace ℂ (W × PermReg s)} (hψ : SupportedAt s W i K ψ) :
    SupportedAt s W i K (extendsProjPAt s W j I ψ) := by
  sorry

omit [Fintype W] in
/-- Operators on the workspace keep the level of every register. -/
theorem supportedAt_onWorkspace (U : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) (j : κ)
    {K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s j))))}
    {ψ : EuclideanSpace ℂ (W × PermReg s)} (hψ : SupportedAt s W j K ψ) :
    SupportedAt s W j K (WorkspaceKnowledge.onWorkspace (PermReg s) U ψ) := by
  sorry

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
  sorry

/-- [WT26, (13)] for a set `B` of registers under `I_P`: joint level at most `t` becomes at most
`t` records in the registers of `B` together. -/
theorem supportedOn_prodIso_joint (B : Finset κ) {t : ℕ} {ψ : EuclideanSpace ℂ (W × PermReg s)}
    (hψ : WorkspaceKnowledge.Supported (jointLevelLE s B t) ψ) :
    SupportedOn (fun p => ∑ j ∈ B, (p.2 j).size ≤ t) (prodIso s W ψ) := by
  sorry

omit [Fintype W] in
/-- A joint level bound for `B` bounds the level of each register of `B`. -/
theorem supportedAt_of_joint {B : Finset κ} {j : κ} (hj : j ∈ B) {t : ℕ}
    {ψ : EuclideanSpace ℂ (W × PermReg s)}
    (hψ : WorkspaceKnowledge.Supported (jointLevelLE s B t) ψ) :
    SupportedAt s W j (levelLE (s j) t) ψ := by
  sorry

variable (s W) in
/-- `Π_{⪰D(a)}` controlled by the workspace: in the workspace sector `a`, the projector onto the
permutation registers extending the databases `D a` simultaneously (`π_j ⪰ (D a)_j` for all
`j`). -/
def extendsProjC (D : W → DbReg s) :
    EuclideanSpace ℂ (W × PermReg s) →L[ℂ] EuclideanSpace ℂ (W × PermReg s) :=
  diagProj fun p => ∀ j, PermutationExtensions.Extends (D p.1 j) (p.2 j)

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
  sorry

end Iso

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

/-- In the workspace sector `a`, `cpQueryC` is the query selected by `q a`. -/
theorem cpQueryC_sector (a : Aux) {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => p.1.1 = a) ψ) :
    cpQueryC encode q ψ = cpOpFor s Aux encode (q a) ψ := by
  sorry

/-- In the workspace sector `a`, `exactQueryC` is the exact query selected by `q a`. -/
theorem exactQueryC_sector (a : Aux) {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => p.1.1 = a) ψ) :
    exactQueryC encode q ψ = exactOpFor s Aux encode (q a) ψ := by
  sorry

/-- The controlled ordinary compressed query is unitary: it preserves norms ... -/
theorem norm_cpQueryC (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    ‖cpQueryC encode q ψ‖ = ‖ψ‖ := by
  sorry

/-- ... and is an involution. -/
theorem cpQueryC_cpQueryC (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    cpQueryC encode q (cpQueryC encode q ψ) = ψ := by
  sorry

/-- [WT26, Observation 2.7] for the controlled ordinary query: it keeps the workspace sector and
changes only the selected register's database, by at most one record. -/
theorem supportedOn_cpQueryC (a : Aux) (D : DbReg s)
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => p.1.1 = a ∧ p.2 = D) ψ) :
    SupportedOn (fun p => p.1.1 = a ∧ Near s (q a) D p.2) (cpQueryC encode q ψ) := by
  sorry

/-- A controlled standard query raises the level of every register by at most one (only the
queried register can change). -/
theorem supportedAt_permQueryC (t : κ → ℕ) {ψ : EuclideanSpace ℂ ((Aux × Bits w) × PermReg s)}
    (hψ : ∀ j, SupportedAt s (Aux × Bits w) j (levelLE (s j) (t j)) ψ) (j : κ) :
    SupportedAt s (Aux × Bits w) j (levelLE (s j) (t j + 1)) (permQueryC s Aux encode q ψ) := by
  sorry

/-- A controlled standard query raises the joint level of every set `B` of registers by at most
one (in each workspace sector it queries one register at one point). -/
theorem supported_permQueryC_joint (B : Finset κ) {t : ℕ}
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × PermReg s)}
    (hψ : WorkspaceKnowledge.Supported (jointLevelLE s B t) ψ) :
    WorkspaceKnowledge.Supported (jointLevelLE s B (t + 1)) (permQueryC s Aux encode q ψ) := by
  sorry

/-- **[WT26, Lemma 2.8]**, exact intertwining with several registers and coherent control:
`cpÔ I_P = I_P O`. -/
theorem exactQueryC_prodIso (ψ : EuclideanSpace ℂ ((Aux × Bits w) × PermReg s)) :
    exactQueryC encode q (prodIso s (Aux × Bits w) ψ) =
      prodIso s (Aux × Bits w) (permQueryC s Aux encode q ψ) := by
  sorry

/-- **[WT26, Lemma 2.8]**: the controlled exact query is self-adjoint. -/
theorem isSelfAdjoint_exactQueryC : IsSelfAdjoint (exactQueryC encode q) := by
  sorry

/-- **[WT26, Lemma 2.8]**: the controlled exact query is a contraction. -/
theorem norm_exactQueryC_le (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    ‖exactQueryC encode q ψ‖ ≤ ‖ψ‖ := by
  sorry

/-- **[WT26, Lemma 2.8]**: the controlled exact query keeps the workspace sector and changes only
the selected register's database, by at most one record. -/
theorem supportedOn_exactQueryC (a : Aux) (D : DbReg s)
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => p.1.1 = a ∧ p.2 = D) ψ) :
    SupportedOn (fun p => p.1.1 = a ∧ Near s (q a) D p.2) (exactQueryC encode q ψ) := by
  sorry

/-- **[WT26, Lemma 2.8, (15)]** with several registers and coherent control: if every queried
register has size at least `s₀`, `4(t + 2) ≤ s₀`, and every database register holds at most `t`
records, then `‖(cpÔ − cpO) ψ‖ ≤ (8/√s₀) ‖ψ‖`. -/
theorem norm_exactQueryC_sub_le (s₀ t : ℕ) (ht : 4 * (t + 2) ≤ s₀)
    (hq : ∀ a j inv x, q a = some ⟨j, inv, x⟩ → s₀ ≤ s j)
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : ∀ j, SupportedOn (fun p => (p.2 j).size ≤ t) ψ) :
    ‖exactQueryC encode q ψ - cpQueryC encode q ψ‖ ≤ 8 / Real.sqrt s₀ * ‖ψ‖ := by
  sorry

end Queries

section Compression

variable (W : Type*) [Fintype W]

/-- Moves database register `j` to the oracle position and the other registers into the
workspace `W`. -/
def splitW (j : κ) : W × DbReg s ≃ (W × RestD s j) × Database (s j) :=
  (Equiv.prodCongr (Equiv.refl W) (Equiv.piSplitAt j fun i => Database (s i))).trans
    { toFun := fun p => ((p.1, p.2.2), p.2.1)
      invFun := fun p => (p.1.1, (p.2, p.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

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
  sorry

end Compression

end QuantumQueryProblems.WeldedTrees.PermOracle
