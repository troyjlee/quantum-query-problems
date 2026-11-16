import QuantumOracle.Model.CompressedQuery
import QuantumOracle.Model.HiddenIsometry
import QuantumOracle.Model.PolarEmbedding
import QuantumOracle.Proof.ConditioningLocalBound
import QuantumOracle.Proof.ConditioningSoundness
import QuantumOracle.Proof.FiniteSoundness
import QuantumOracle.Proof.PolarDegree
import QuantumOracle.Proof.PolarInversion
import QuantumOracle.Proof.PolarOrthogonal
import QuantumQueryProblems.WeldedTrees.PermOracle.Database

/-!
# One permutation register: ordinary and exact compressed queries (P2, P3, P4)

[WT26, §2.1] for one permutation register of size `s`, on top of Kim's formalization. Registers:
an arbitrary finite workspace `Aux`, an answer register `Bits w` (`w`-bit strings, XOR), and the
oracle register: permutations `Equiv.Perm (Fin s)` (the register `P`) or injective databases
`Database s` (the register `I`). Answers are written through an injective `encode : Fin s ↪ Bits w`.
The direction bit `inv` selects `π` (`false`) or `π⁻¹` (`true`).

* `permQuery`: the standard XOR query `O_x` (direction `inv`): `|a, z, π⟩ ↦ |a, z ⊕ π^{±1}(x), π⟩`.
* `cpQuery`: the ordinary compressed query `cpO` of [WT26, (8)]: `pC · P · pC` (forward) and
  `F · pC · P · pC · F` (inverse), with Kim's compression `pC` (a self-inverse unitary, so
  `pC† = pC`), the extended lookup `P` (XOR the database value if `x` is defined, identity
  otherwise), and the flip `F : |I⟩ ↦ |I⁻¹⟩`.
* `iso W s`: the isometry `I_s` of [WT26, (12)] (Kim's `PolarEmbedding.candidate`), applied to the
  oracle register with an arbitrary workspace `W`.
* `exactCpQuery`: the exact compressed query `cpÔ_x := I_s O_x I_s† + (1 − Π_K) cpO_x (1 − Π_K)`,
  `Π_K = I_s I_s†` ([WT26, (14)]).

Statements:
* `plusState`, `pC_single_of_not_mem`, `pC_single_set`: `|+_{x,I}⟩`, `pC_x |I⟩ = |+_{x,I}⟩`, and
  [WT26, Observation 2.5].
* `norm_pC_single_sub_sq`, `norm_compression_sub_le`: [WT26, Proposition 2.6], both parts; the
  "orthogonal record of `I(x)`" is a function `val` of the workspace basis state.
* [WT26, Observation 2.7], first two parts: `supported_permQuery_succ` and
  `orthogonal_permQuery` (a standard query changes the level by at most one), `isBanded_cpQuery`
  (`cpO` changes the database size by at most one).
* [WT26, (13)]: `iso_productState_uniform` (`I_s |T_⊥⟩ = |⊥⟩`), `supportedOn_iso_of_level` and
  `supportedOn_iso_of_orthogonal` (`Π_{≤r,I} I_s = I_s Π_{s,≤r}`, in support form).
* [WT26, (18)]: `norm_cpQuery_iso_sub_le`, with the explicit constant `4/√s` for `4(t + 1) ≤ s`
  (from Kim's `conditioning_bound` and `lifted_query_error_le`).
* **[WT26, Lemma 2.8]**: `isSelfAdjoint_exactCpQuery`, `norm_exactCpQuery_le`,
  `exactCpQuery_iso`, `isBanded_exactCpQuery`, and (15) as `norm_exactCpQuery_sub_le`: the
  explicit constant `8/√s` for `4(t + 2) ≤ s` (the paper assumes `4(t + 4) ≤ s`). Inverse queries
  are the case `inv = true`; coherent control is in `PermOracle.Registers`.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.PermOracle

open QuantumOracle BasisLookup

attribute [local instance] Classical.propDecidable

variable {s w : ℕ}

section Defs

variable (Aux : Type*) [Fintype Aux]

/-- Basis action of the standard XOR query `O_x` in direction `inv`. -/
def permQueryBasis (encode : Encoding s w) (inv : Bool) (x : Fin s) :
    Equiv.Perm ((Aux × Bits w) × Equiv.Perm (Fin s)) :=
  Query.registerBasis fun π =>
    Equiv.prodCongr (Equiv.refl Aux) (xorPerm (encode (Query.permutationAnswer inv π x)))

/-- The standard XOR query `O_x` (direction `inv`) on a permutation register, with workspace:
`|a, z, π⟩ ↦ |a, z ⊕ encode (π^{±1} x), π⟩`. -/
def permQuery (encode : Encoding s w) (inv : Bool) (x : Fin s) :
    EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s)) :=
  Query.linearLift (permQueryBasis Aux encode inv x)

/-- Basis action of the extended lookup `P` of [WT26, §2.1]: XOR `encode (I x)` if `x` is defined,
identity otherwise (Kim's `ordinaryAnswer` is the zero string for undefined `x`). -/
def lookupBasis (encode : Encoding s w) (x : Fin s) :
    Equiv.Perm ((Aux × Bits w) × Database s) :=
  Query.registerBasis fun I =>
    Equiv.prodCongr (Equiv.refl Aux) (xorPerm (ordinaryAnswer encode I x))

/-- The ordinary compressed permutation query `cpO` of [WT26, (8)], with workspace:
`pC · P · pC` for `inv = false` and `F · pC · P · pC · F` for `inv = true`. -/
def cpQuery (encode : Encoding s w) (inv : Bool) (x : Fin s) :
    EuclideanSpace ℂ ((Aux × Bits w) × Database s) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × Database s) :=
  let C := CompressedQuery.compression (Aux × Bits w) x
  let core := C.trans ((Query.linearLift (lookupBasis Aux encode x)).trans C)
  if inv then
    (CompressedQuery.flip (Aux × Bits w)).trans (core.trans (CompressedQuery.flip (Aux × Bits w)))
  else core

/-- The isometry `I_s` of [WT26, (12)] (Kim's `PolarEmbedding.candidate`) on the oracle register,
with an arbitrary workspace `W`. -/
def iso (W : Type*) [Fintype W] (s : ℕ) :
    EuclideanSpace ℂ (W × Equiv.Perm (Fin s)) →ₗᵢ[ℂ] EuclideanSpace ℂ (W × Database s) :=
  HiddenIsometry.onOracle W (PolarEmbedding.candidate s)

/-- The exact compressed query of [WT26, (14)]:
`cpÔ_x = I_s O_x I_s† + (1 − Π_K) cpO_x (1 − Π_K)` with `Π_K = I_s I_s†`. -/
def exactCpQuery (encode : Encoding s w) (inv : Bool) (x : Fin s) :
    EuclideanSpace ℂ ((Aux × Bits w) × Database s) →L[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × Database s) :=
  let I : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s)) →L[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × Database s) := (iso (Aux × Bits w) s).toContinuousLinearMap
  let PK := I ∘L ContinuousLinearMap.adjoint I
  I ∘L ((permQuery Aux encode inv x).toContinuousLinearEquiv :
      EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s)) →L[ℂ] _) ∘L
      ContinuousLinearMap.adjoint I +
    (1 - PK) ∘L ((cpQuery Aux encode inv x).toContinuousLinearEquiv :
      EuclideanSpace ℂ ((Aux × Bits w) × Database s) →L[ℂ] _) ∘L (1 - PK)

/-- An operator on a database register changes the database size by at most one: it maps a
vector supported on databases of size `r` to one supported on sizes in `[r − 1, r + 1]`. -/
def IsBanded {W : Type*} [Fintype W]
    (T : EuclideanSpace ℂ (W × Database s) → EuclideanSpace ℂ (W × Database s)) : Prop :=
  ∀ (r : ℕ) (ψ : EuclideanSpace ℂ (W × Database s)), SupportedOn (fun p => p.2.size = r) ψ →
    SupportedOn (fun p => r ≤ p.2.size + 1 ∧ p.2.size ≤ r + 1) (T ψ)

end Defs

section Ordinary

/-- `|+_{x,I}⟩` of [WT26, §2.1]: for `x ∉ Dom(I)`, the uniform superposition of the
noncolliding extensions `I[x → y]`, `y ∉ Im(I)`. The definition is total, but this meaning holds
only for `x ∉ Dom(I)`: for `x ∈ Dom(I)` the terms overwrite the value at `x`, and for a full
database the vector is `0`. Every theorem using it assumes `x ∉ Dom(I)`. -/
def plusState (x : Fin s) (I : Database s) : EuclideanSpace ℂ (Database s) :=
  ((Real.sqrt ((s - I.size : ℕ) : ℝ))⁻¹ : ℂ) •
    ∑ y ∈ Finset.univ.filter (fun y => y ∉ I.image), EuclideanSpace.single (I.set x y) 1

/-- For `x ∉ Dom(I)`, the compression swaps `|I⟩` with `|+_{x,I}⟩` ([WT26, (4)]). -/
theorem pC_single_of_not_mem (x : Fin s) (I : Database s) (hx : x ∉ I.domain) :
    Compression.pC x (EuclideanSpace.single I 1) = plusState x I := by
  sorry

/-- **[WT26, Observation 2.5].** For `x ∉ Dom(I)`, `y ∉ Im(I)` and `m = s − |I|`,
`pC_x |I[x → y]⟩ = |I[x → y]⟩ − m^{-1/2} |+_{x,I}⟩ + m^{-1/2} |I⟩`. -/
theorem pC_single_set (x y : Fin s) (I : Database s) (hx : x ∉ I.domain) (hy : y ∉ I.image) :
    Compression.pC x (EuclideanSpace.single (I.set x y) 1) =
      EuclideanSpace.single (I.set x y) 1 -
        ((Real.sqrt ((s - I.size : ℕ) : ℝ))⁻¹ : ℂ) • plusState x I +
        ((Real.sqrt ((s - I.size : ℕ) : ℝ))⁻¹ : ℂ) • EuclideanSpace.single I 1 := by
  sorry

/-- **[WT26, Proposition 2.6]**, first part: if `x ∈ Dom(I)`, then
`‖(pC_x − 1)|I⟩‖² = 2 / (s − |I| + 1)`. -/
theorem norm_pC_single_sub_sq (x : Fin s) (I : Database s) (hx : x ∈ I.domain) :
    ‖Compression.pC x (EuclideanSpace.single I 1) - EuclideanSpace.single I 1‖ ^ 2 =
      2 / ((s - I.size + 1 : ℕ) : ℝ) := by
  sorry

/-- **[WT26, Proposition 2.6]**, second part: let `ζ` be supported on databases `I` with
`x ∈ Dom(I)` and `|I| ≤ r`, whose value `I(x)` is recorded in the workspace (`I(x) = val a` on the
support). Then `‖(pC_x − 1) ζ‖ ≤ (2 / (s − r + 1))^{1/2} ‖ζ‖`. -/
theorem norm_compression_sub_le {W : Type*} [Fintype W] (x : Fin s) (r : ℕ) (val : W → Fin s)
    (ζ : EuclideanSpace ℂ (W × Database s))
    (hζ : ∀ a I, ζ (a, I) ≠ 0 → I.lookup x = some (val a) ∧ I.size ≤ r) :
    ‖CompressedQuery.compression W x ζ - ζ‖ ≤
      Real.sqrt (2 / ((s - r + 1 : ℕ) : ℝ)) * ‖ζ‖ := by
  sorry

/-- **[WT26, Observation 2.7]**, second part: `cpO` changes the database size by at most one. -/
theorem isBanded_cpQuery (Aux : Type*) [Fintype Aux] (encode : Encoding s w) (inv : Bool)
    (x : Fin s) : IsBanded (cpQuery Aux encode inv x) := by
  sorry

end Ordinary

section Levels

variable {Aux : Type*} [Fintype Aux]

/-- **[WT26, Observation 2.7]**, first part (upward): a standard query maps `H_{s,≤t}` into
`H_{s,≤t+1}`, with an arbitrary workspace. -/
theorem supported_permQuery_succ (encode : Encoding s w) (inv : Bool) (x : Fin s) {t : ℕ}
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s))}
    (hψ : WorkspaceKnowledge.Supported (levelLE s t) ψ) :
    WorkspaceKnowledge.Supported (levelLE s (t + 1)) (permQuery Aux encode inv x ψ) := by
  sorry

/-- **[WT26, Observation 2.7]**, first part (downward): a standard query maps
`H_{s,≤t+1}^⊥` into `H_{s,≤t}^⊥`, with an arbitrary workspace. -/
theorem orthogonal_permQuery (encode : Encoding s w) (inv : Bool) (x : Fin s) {t : ℕ}
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s))}
    (hψ : WorkspaceKnowledge.Supported (levelLE s (t + 1))ᗮ ψ) :
    WorkspaceKnowledge.Supported (levelLE s t)ᗮ (permQuery Aux encode inv x ψ) := by
  sorry

variable {W : Type*} [Fintype W]

/-- **[WT26, (13)]**: `I_s |T_⊥⟩ = |⊥⟩`, with an arbitrary workspace state. -/
theorem iso_productState_uniform (φ : EuclideanSpace ℂ W) :
    iso W s (WorkspaceKnowledge.productState φ (ConsistentState.vector Database.empty)) =
      WorkspaceKnowledge.productState φ (EuclideanSpace.single Database.empty 1) := by
  sorry

/-- **[WT26, (13)]**, `Π_{≤t,I} I_s = I_s Π_{s,≤t}`: `I_s` maps `H_{s,≤t}` (with workspace) to
databases of size at most `t`. -/
theorem supportedOn_iso_of_level {t : ℕ} {ψ : EuclideanSpace ℂ (W × Equiv.Perm (Fin s))}
    (hψ : WorkspaceKnowledge.Supported (levelLE s t) ψ) :
    SupportedOn (fun p => p.2.size ≤ t) (iso W s ψ) := by
  sorry

/-- **[WT26, (13)]**, complementary part: `I_s` maps `H_{s,≤t}^⊥` (with workspace) to databases
of size greater than `t`. -/
theorem supportedOn_iso_of_orthogonal {t : ℕ} {ψ : EuclideanSpace ℂ (W × Equiv.Perm (Fin s))}
    (hψ : WorkspaceKnowledge.Supported (levelLE s t)ᗮ ψ) :
    SupportedOn (fun p => t < p.2.size) (iso W s ψ) := by
  sorry

/-- **[WT26, (18)]** (Kim's `conditioning_bound` and `lifted_query_error_le`): on `H_{s,≤t}` with
`4(t + 1) ≤ s`, `‖(cpO_x I_s − I_s O_x) ψ‖ ≤ (4/√s) ‖ψ‖`, for every direction and workspace. -/
theorem norm_cpQuery_iso_sub_le (encode : Encoding s w) (inv : Bool) (x : Fin s) {t : ℕ}
    (ht : 4 * (t + 1) ≤ s) {ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s))}
    (hψ : WorkspaceKnowledge.Supported (levelLE s t) ψ) :
    ‖cpQuery Aux encode inv x (iso (Aux × Bits w) s ψ) -
        iso (Aux × Bits w) s (permQuery Aux encode inv x ψ)‖ ≤
      4 / Real.sqrt s * ‖ψ‖ := by
  sorry

end Levels

section Exact

variable (Aux : Type*) [Fintype Aux] (encode : Encoding s w) (inv : Bool) (x : Fin s)

/-- **[WT26, Lemma 2.8]**: `cpÔ_x` is self-adjoint. -/
theorem isSelfAdjoint_exactCpQuery : IsSelfAdjoint (exactCpQuery Aux encode inv x) := by
  sorry

/-- **[WT26, Lemma 2.8]**: `cpÔ_x` is a contraction. -/
theorem norm_exactCpQuery_le (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database s)) :
    ‖exactCpQuery Aux encode inv x ψ‖ ≤ ‖ψ‖ := by
  sorry

/-- **[WT26, Lemma 2.8]**: exact intertwining, `cpÔ_x I_s = I_s O_x`. -/
theorem exactCpQuery_iso (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s))) :
    exactCpQuery Aux encode inv x (iso (Aux × Bits w) s ψ) =
      iso (Aux × Bits w) s (permQuery Aux encode inv x ψ) := by
  sorry

/-- **[WT26, Lemma 2.8]**: `cpÔ_x` changes the database size by at most one. -/
theorem isBanded_exactCpQuery : IsBanded (exactCpQuery Aux encode inv x) := by
  sorry

/-- **[WT26, Lemma 2.8, (15)]**: on databases of size at most `t` with `4(t + 2) ≤ s`,
`‖(cpÔ_x − cpO_x) ψ‖ ≤ (8/√s) ‖ψ‖`, for every direction and workspace. -/
theorem norm_exactCpQuery_sub_le {t : ℕ} (ht : 4 * (t + 2) ≤ s)
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database s)}
    (hψ : SupportedOn (fun p => p.2.size ≤ t) ψ) :
    ‖exactCpQuery Aux encode inv x ψ - cpQuery Aux encode inv x ψ‖ ≤ 8 / Real.sqrt s * ‖ψ‖ := by
  sorry

end Exact

end QuantumQueryProblems.WeldedTrees.PermOracle
