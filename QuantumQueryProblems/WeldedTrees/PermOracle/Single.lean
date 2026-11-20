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
  (from Kim's `FiniteSoundness.conditioning_bound` and `ConditioningLocalBound.ordinary_error_le`,
  applied slice by slice over the workspace).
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

/-- Kim's `|+_{x,J}⟩` (for a base `J` with `x ∉ Dom(J)`) is `plusState x J`. -/
theorem compression_plusState_eq (x : Fin s) (I : Database s) (hx : x ∉ I.domain) :
    Compression.plusState x ⟨I, hx⟩ = plusState x I := by
  rw [Compression.plusState_eq_manuscript, plusState]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.filter (fun y => y ∉ I.image)) (p := fun y => y ∉ I.image)
    (fun y => by simp)]
  rfl

/-- For `x ∉ Dom(I)`, the compression swaps `|I⟩` with `|+_{x,I}⟩` ([WT26, (4)]). -/
theorem pC_single_of_not_mem (x : Fin s) (I : Database s) (hx : x ∉ I.domain) :
    Compression.pC x (EuclideanSpace.single I 1) = plusState x I := by
  rw [← compression_plusState_eq x I hx, ← Compression.pC_ket_base x ⟨I, hx⟩]
  rfl

open CompressionIndex in
private theorem embedBlock_add (x : Fin s) (J : Base x)
    (u v : EuclideanSpace ℂ (Option (Fresh J.val))) :
    Compression.embedBlock x J (u + v) =
      Compression.embedBlock x J u + Compression.embedBlock x J v := by
  simp only [Compression.embedBlock, Pi.single_add, WithLp.toLp_add, map_add]

open CompressionIndex in
private theorem embedBlock_smul (x : Fin s) (J : Base x) (c : ℂ)
    (v : EuclideanSpace ℂ (Option (Fresh J.val))) :
    Compression.embedBlock x J (c • v) = c • Compression.embedBlock x J v := by
  simp only [Compression.embedBlock, Pi.single_smul, WithLp.toLp_smul, map_smul]

open CompressionIndex in
private theorem embedBlock_sub (x : Fin s) (J : Base x)
    (u v : EuclideanSpace ℂ (Option (Fresh J.val))) :
    Compression.embedBlock x J (u - v) =
      Compression.embedBlock x J u - Compression.embedBlock x J v := by
  simp only [Compression.embedBlock, Pi.single_sub, WithLp.toLp_sub, map_sub]

open CompressionIndex in
/-- The amplitude of Kim's uniform extension state of a base `J` is `(s − |J|)^{-1/2}`. -/
theorem amplitude_fresh_eq (x : Fin s) (J : Base x) :
    (UniformState.amplitude (Fresh J.val) : ℂ) =
      ((Real.sqrt ((s - J.val.size : ℕ) : ℝ))⁻¹ : ℂ) := by
  rw [UniformState.amplitude, card_fresh, Complex.ofReal_inv]

/-- **[WT26, Observation 2.5].** For `x ∉ Dom(I)`, `y ∉ Im(I)` and `m = s − |I|`,
`pC_x |I[x → y]⟩ = |I[x → y]⟩ − m^{-1/2} |+_{x,I}⟩ + m^{-1/2} |I⟩`. -/
theorem pC_single_set (x y : Fin s) (I : Database s) (hx : x ∉ I.domain) (hy : y ∉ I.image) :
    Compression.pC x (EuclideanSpace.single (I.set x y) 1) =
      EuclideanSpace.single (I.set x y) 1 -
        ((Real.sqrt ((s - I.size : ℕ) : ℝ))⁻¹ : ℂ) • plusState x I +
        ((Real.sqrt ((s - I.size : ℕ) : ℝ))⁻¹ : ℂ) • EuclideanSpace.single I 1 := by
  let J : CompressionIndex.Base x := ⟨I, hx⟩
  let y' : CompressionIndex.Fresh J.val := ⟨y, hy⟩
  have := CompressionIndex.fresh_nonempty J
  have hsingle : EuclideanSpace.single (I.set x y) (1 : ℂ) =
      Compression.embedBlock x J (EuclideanSpace.single (some y') 1) :=
    (Compression.embedBlock_single x J (some y') 1).symm
  rw [hsingle, Compression.pC_embedBlock, CompressionBlock.compression_apply,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
    UniformState.emptyKet_some, UniformState.extensionUniform_some, embedBlock_add,
    embedBlock_smul, embedBlock_sub, Compression.embedBlock_empty, ← hsingle,
    ← Compression.plusState, compression_plusState_eq x I hx]
  simp only [Complex.conj_ofReal, map_zero, mul_zero, one_mul, zero_sub]
  rw [amplitude_fresh_eq x J]
  change _ = _ - _ • _ + _ • Compression.ket I
  module

open CompressionIndex in
/-- The squared norm of a database state is the sum of the squared norms of its compression
blocks. -/
theorem norm_sq_eq_sum_coordinates (x : Fin s) (ψ : Compression.State s) :
    ‖ψ‖ ^ 2 = ∑ K : Base x, ‖Compression.coordinates x ψ K‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← (databaseEquiv x).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

open CompressionIndex in
private theorem norm_sq_embedBlock (x : Fin s) (J : Base x)
    (v : EuclideanSpace ℂ (Option (Fresh J.val))) :
    ‖Compression.embedBlock x J v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [norm_sq_eq_sum_coordinates x, Finset.sum_eq_single J, Compression.coordinates_embedBlock_self]
  · intro K _ hK
    rw [Compression.coordinates_embedBlock_other x J K v hK, norm_zero,
      zero_pow two_ne_zero]
  · intro h
    exact absurd (Finset.mem_univ J) h

/-- In one compression block, a vector supported on a single extension `some y` is moved by
`pC − 1` by exactly `√2` times the uniform amplitude times its norm. -/
theorem norm_compressionBlock_sub_sq {α : Type*} [Fintype α] (v : EuclideanSpace ℂ (Option α))
    (y : α) (hv : ∀ o, o ≠ some y → v o = 0) :
    ‖CompressionBlock.compression α v - v‖ ^ 2 =
      2 * UniformState.amplitude α ^ 2 * ‖v‖ ^ 2 := by
  have : Nonempty α := ⟨y⟩
  set c := v (some y) with hc
  have hvs : v = EuclideanSpace.single (some y) c := by
    ext o
    by_cases ho : o = some y
    · subst ho
      simp [hc]
    · simp [hv o ho, ho]
  have hdiff : CompressionBlock.compression α v - v =
      (-(c * (UniformState.amplitude α : ℂ))) •
        (UniformState.extensionUniform α - UniformState.emptyKet α) := by
    rw [CompressionBlock.compression_apply, add_sub_cancel_left, hvs,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
      UniformState.emptyKet_some, UniformState.extensionUniform_some]
    simp only [Complex.conj_ofReal, map_zero, mul_zero, zero_sub]
  have hue : ‖UniformState.extensionUniform α - UniformState.emptyKet α‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), UniformState.extensionUniform_inner_emptyKet,
      UniformState.extensionUniform_norm, UniformState.emptyKet_norm]
    norm_num
  rw [hdiff, norm_smul, mul_pow, hue, hvs, PiLp.norm_single, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (UniformState.amplitude_nonneg α)]
  ring

/-- **[WT26, Proposition 2.6]**, first part: if `x ∈ Dom(I)`, then
`‖(pC_x − 1)|I⟩‖² = 2 / (s − |I| + 1)`. -/
theorem norm_pC_single_sub_sq (x : Fin s) (I : Database s) (hx : x ∈ I.domain) :
    ‖Compression.pC x (EuclideanSpace.single I 1) - EuclideanSpace.single I 1‖ ^ 2 =
      2 / ((s - I.size + 1 : ℕ) : ℝ) := by
  obtain ⟨y, hy⟩ := (Database.mem_domain I x).mp hx
  let J : CompressionIndex.Base x := ⟨I.erase x, I.erase_undefined x⟩
  have hyJ : y ∉ J.val.image := Database.erased_value_fresh I x y hy
  let y' : CompressionIndex.Fresh J.val := ⟨y, hyJ⟩
  have hset : J.val.set x y = I := Database.set_erase_of_mem I x y hy
  have hsingle : EuclideanSpace.single I (1 : ℂ) =
      Compression.embedBlock x J (EuclideanSpace.single (some y') 1) := by
    rw [Compression.embedBlock_single, CompressionIndex.decode_some]
    exact congrArg (fun K => EuclideanSpace.single K (1 : ℂ)) hset.symm
  have hsize : J.val.size + 1 = I.size := by
    rw [← Database.set_size_of_fresh J.val x y J.property hyJ, hset]
  have hm : s - J.val.size = s - I.size + 1 := by
    have := I.size_le
    omega
  have : Nonempty (CompressionIndex.Fresh J.val) := ⟨y'⟩
  have hcard := UniformState.card_mul_amplitude_sq (CompressionIndex.Fresh J.val)
  rw [CompressionIndex.card_fresh, hm] at hcard
  rw [hsingle, Compression.pC_embedBlock, ← embedBlock_sub, norm_sq_embedBlock,
    norm_compressionBlock_sub_sq _ y' (fun o ho => by simp [ho]), PiLp.norm_single, norm_one,
    one_pow, mul_one, eq_div_iff (by positivity)]
  linear_combination 2 * hcard

open CompressionIndex in
private theorem coordinates_sub (x : Fin s) (ψ φ : Compression.State s) (K : Base x) :
    Compression.coordinates x (ψ - φ) K =
      Compression.coordinates x ψ K - Compression.coordinates x φ K := by
  ext o
  simp

/-- In one compression block of `m'` fresh values, a vector supported on a single extension is
moved by `pC − 1` by at most `(2/m)^{1/2}` times its norm whenever `0 < m ≤ m'`. -/
theorem norm_compressionBlock_sub_sq_le {α : Type*} [Fintype α]
    (v : EuclideanSpace ℂ (Option α)) (y : α) (hv : ∀ o, o ≠ some y → v o = 0) (m : ℕ)
    (hm : 0 < m) (hcard : v ≠ 0 → m ≤ Fintype.card α) :
    ‖CompressionBlock.compression α v - v‖ ^ 2 ≤ 2 / m * ‖v‖ ^ 2 := by
  rw [norm_compressionBlock_sub_sq v y hv]
  by_cases h0 : v = 0
  · simp [h0]
  have : Nonempty α := ⟨y⟩
  have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hamp : UniformState.amplitude α ^ 2 = 1 / Fintype.card α := by
    rw [eq_div_iff hpos.ne', mul_comm]
    exact UniformState.card_mul_amplitude_sq α
  rw [hamp, mul_one_div]
  gcongr
  exact_mod_cast hcard h0

open CompressionIndex in
/-- [WT26, Proposition 2.6] for one oracle register: if `φ` is supported on databases `I` with
`I(x) = y` and `|I| ≤ r`, then `‖(pC_x − 1) φ‖² ≤ 2 / (s − r + 1) · ‖φ‖²`. -/
theorem norm_pC_sub_sq_le_of_lookup (x : Fin s) (r : ℕ) (y : Fin s) (φ : Compression.State s)
    (hφ : ∀ I, φ I ≠ 0 → I.lookup x = some y ∧ I.size ≤ r) :
    ‖Compression.pC x φ - φ‖ ^ 2 ≤ 2 / ((s - r + 1 : ℕ) : ℝ) * ‖φ‖ ^ 2 := by
  rw [norm_sq_eq_sum_coordinates x, norm_sq_eq_sum_coordinates x, Finset.mul_sum]
  refine Finset.sum_le_sum fun K _ => ?_
  rw [coordinates_sub, Compression.coordinates_pC]
  have key : ∀ o, Compression.coordinates x φ K o ≠ 0 →
      ∃ z : Fresh K.val, o = some z ∧ z.val = y ∧ K.val.size + 1 ≤ r := by
    intro o ho
    rw [Compression.coordinates_apply] at ho
    obtain ⟨hl, hs⟩ := hφ _ ho
    rw [lookup_decode] at hl
    cases o with
    | none => simp at hl
    | some z =>
      refine ⟨z, rfl, by simpa using hl, ?_⟩
      rwa [decode_some_size] at hs
  obtain ⟨y', hy'⟩ : ∃ y' : Fresh K.val,
      ∀ o, o ≠ some y' → Compression.coordinates x φ K o = 0 := by
    by_cases h : ∃ z : Fresh K.val, z.val = y
    · obtain ⟨z, hz⟩ := h
      refine ⟨z, fun o ho => ?_⟩
      by_contra hne
      obtain ⟨z', rfl, hz', -⟩ := key o hne
      exact ho (congrArg some (Subtype.ext (hz'.trans hz.symm)))
    · obtain ⟨z⟩ := fresh_nonempty K
      refine ⟨z, fun o _ => ?_⟩
      by_contra hne
      obtain ⟨z', -, hz', -⟩ := key o hne
      exact h ⟨z', hz'⟩
  refine norm_compressionBlock_sub_sq_le _ y' hy' _ (by omega) fun hne => ?_
  obtain ⟨o, ho⟩ : ∃ o, Compression.coordinates x φ K o ≠ 0 := by
    refine not_forall.mp fun h => hne ?_
    ext o
    simpa using h o
  obtain ⟨z, -, -, hsz⟩ := key o ho
  rw [card_fresh]
  have := base_size_lt K
  omega

/-- The squared norm of a two-register state is the sum over the first register of the squared
norms of its slices. -/
theorem norm_sq_eq_sum_slices {W X : Type*} [Fintype W] [Fintype X]
    (ψ : EuclideanSpace ℂ (W × X)) :
    ‖ψ‖ ^ 2 = ∑ a, ‖(WithLp.toLp 2 fun J => ψ (a, J) : EuclideanSpace ℂ X)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.norm_sq_eq]

/-- **[WT26, Proposition 2.6]**, second part: let `ζ` be supported on databases `I` with
`x ∈ Dom(I)` and `|I| ≤ r`, whose value `I(x)` is recorded in the workspace (`I(x) = val a` on the
support). Then `‖(pC_x − 1) ζ‖ ≤ (2 / (s − r + 1))^{1/2} ‖ζ‖`. -/
theorem norm_compression_sub_le {W : Type*} [Fintype W] (x : Fin s) (r : ℕ) (val : W → Fin s)
    (ζ : EuclideanSpace ℂ (W × Database s))
    (hζ : ∀ a I, ζ (a, I) ≠ 0 → I.lookup x = some (val a) ∧ I.size ≤ r) :
    ‖CompressedQuery.compression W x ζ - ζ‖ ≤
      Real.sqrt (2 / ((s - r + 1 : ℕ) : ℝ)) * ‖ζ‖ := by
  have hsq : ‖CompressedQuery.compression W x ζ - ζ‖ ^ 2 ≤
      2 / ((s - r + 1 : ℕ) : ℝ) * ‖ζ‖ ^ 2 := by
    rw [norm_sq_eq_sum_slices, norm_sq_eq_sum_slices ζ, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hslice : (WithLp.toLp 2 fun J => (CompressedQuery.compression W x ζ - ζ) (a, J) :
        EuclideanSpace ℂ (Database s)) =
        Compression.pC x (WithLp.toLp 2 fun J => ζ (a, J)) - WithLp.toLp 2 fun J => ζ (a, J) := by
      ext I
      simp [CompressedQuery.compression_apply]
    rw [hslice]
    exact norm_pC_sub_sq_le_of_lookup x r (val a) _ fun I hI => hζ a I hI
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  exact hsq

/-- Erasing one point lowers the size of a database by at most one. -/
theorem size_le_size_erase_add_one (I : Database s) (x : Fin s) :
    I.size ≤ (I.erase x).size + 1 := by
  have h := Finset.pred_card_le_card_erase (s := I.domain) (a := x)
  rw [Database.size, Database.size, Database.erase_domain]
  omega

open CompressionIndex in
/-- `pC_x` acts within the compression fibers, so it preserves the support property "the base
`I.erase x` satisfies `Q`". -/
theorem supportedOn_pC_erase (x : Fin s) (Q : Database s → Prop) {φ : Compression.State s}
    (hφ : SupportedOn (fun I => Q (I.erase x)) φ) :
    SupportedOn (fun I => Q (I.erase x)) (Compression.pC x φ) := by
  intro I hI
  obtain ⟨⟨K, o⟩, rfl⟩ := decode_surjective x I
  simp only [erase_decode] at hI
  have hzero : Compression.coordinates x φ K = 0 := by
    ext o'
    rw [Compression.coordinates_apply, PiLp.zero_apply]
    exact hφ _ fun h => hI (by simpa only [erase_decode] using h)
  change Compression.coordinates x (Compression.pC x φ) K o = 0
  rw [Compression.pC_zero_block x φ K hzero, PiLp.zero_apply]

/-- The compression with a workspace preserves the support property "the base `I.erase x`
satisfies `Q`". -/
theorem supportedOn_compression_erase {Y : Type*} [Fintype Y] (x : Fin s)
    (Q : Database s → Prop) {ψ : EuclideanSpace ℂ (Y × Database s)}
    (hψ : SupportedOn (fun p => Q (p.2.erase x)) ψ) :
    SupportedOn (fun p => Q (p.2.erase x)) (CompressedQuery.compression Y x ψ) := by
  rintro ⟨a, I⟩ hI
  rw [CompressedQuery.compression_apply]
  exact supportedOn_pC_erase x Q (fun J hJ => hψ (a, J) hJ) I hI

private theorem supportedOn_linearLift {X : Type*} [Fintype X] (e : Equiv.Perm X)
    {q q' : X → Prop} (he : ∀ p, q (e.symm p) → q' p) {ψ : EuclideanSpace ℂ X}
    (hψ : SupportedOn q ψ) : SupportedOn q' (Query.linearLift e ψ) := by
  intro p hp
  change ψ (e.symm p) = 0
  exact hψ _ fun h => hp (he p h)

/-- The forward core `pC · P · pC` of `cpO` changes the database size by at most one. -/
theorem isBanded_compression_lookup (Aux : Type*) [Fintype Aux] (encode : Encoding s w)
    (x : Fin s) :
    IsBanded fun ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database s) =>
      CompressedQuery.compression (Aux × Bits w) x
        (Query.linearLift (lookupBasis Aux encode x)
          (CompressedQuery.compression (Aux × Bits w) x ψ)) := by
  intro r ψ hψ
  let Q : Database s → Prop := fun J => r ≤ J.size + 1 ∧ J.size ≤ r
  have h1 : SupportedOn (fun p => Q (p.2.erase x)) ψ := by
    intro p hp
    refine hψ p fun hr => hp ⟨?_, ?_⟩
    · exact hr ▸ size_le_size_erase_add_one p.2 x
    · exact hr ▸ Database.erase_size_le p.2 x
  have h3 := supportedOn_linearLift (lookupBasis Aux encode x) (fun _ h => h)
    (supportedOn_compression_erase x Q h1)
  intro p hp
  refine supportedOn_compression_erase x Q h3 p fun hQ => hp ⟨?_, ?_⟩
  · exact hQ.1.trans (Nat.add_le_add_right (Database.erase_size_le p.2 x) 1)
  · exact (size_le_size_erase_add_one p.2 x).trans (Nat.add_le_add_right hQ.2 1)

/-- **[WT26, Observation 2.7]**, second part: `cpO` changes the database size by at most one. -/
theorem isBanded_cpQuery (Aux : Type*) [Fintype Aux] (encode : Encoding s w) (inv : Bool)
    (x : Fin s) : IsBanded (cpQuery Aux encode inv x) := by
  intro r ψ hψ
  cases inv
  · simp only [cpQuery, Bool.false_eq_true, ↓reduceIte, LinearIsometryEquiv.trans_apply]
    exact isBanded_compression_lookup Aux encode x r ψ hψ
  · simp only [cpQuery, ↓reduceIte, LinearIsometryEquiv.trans_apply]
    have hF : SupportedOn (fun p => p.2.size = r)
        (CompressedQuery.flip (Aux × Bits w) ψ) :=
      supportedOn_linearLift BasisLookup.flip
        (fun p h => (Database.inverse_size p.2).symm.trans h) hψ
    exact supportedOn_linearLift BasisLookup.flip
      (fun p h => by rwa [← Database.inverse_size p.2])
      (isBanded_compression_lookup Aux encode x r _ hF)

end Ordinary

section Levels

variable {Aux : Type*} [Fintype Aux]

/-- Coordinates of the standard query: `O_x |a, z, π⟩ = |a, z ⊕ encode (π^{±1} x), π⟩`. -/
theorem permQuery_apply (encode : Encoding s w) (inv : Bool) (x : Fin s)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s))) (a : Aux) (z : Bits w)
    (π : Equiv.Perm (Fin s)) :
    permQuery Aux encode inv x ψ ((a, z), π) =
      ψ ((a, xor z (encode (Query.permutationAnswer inv π x))), π) :=
  rfl

/-- Each workspace slice of a standard query selects, for every answer `y`, the input slice at
the shifted answer register `z ⊕ encode y` (Kim's `AnswerSelection.select`). -/
theorem slice_permQuery (encode : Encoding s w) (inv : Bool) (x : Fin s)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s))) (a : Aux) (z : Bits w) :
    WorkspaceKnowledge.slice (permQuery Aux encode inv x ψ) (a, z) =
      AnswerSelection.select inv x
        (fun y => WorkspaceKnowledge.slice ψ (a, xor z (encode y))) := by
  ext π
  rfl

/-- An answer projection `Π_{π^{±1}(x) = y}` raises the level by at most one, for every `t`
(saturation `H_{s,≤t} = H_{s,≤s}` for `t ≥ s`). -/
theorem answerProjection_mem_levelLE_succ (inv : Bool) (x y : Fin s) {t : ℕ}
    {v : EuclideanSpace ℂ (Equiv.Perm (Fin s))} (hv : v ∈ levelLE s t) :
    AnswerSelection.projection inv x y v ∈ levelLE s (t + 1) := by
  unfold levelLE at hv ⊢
  by_cases ht : t < s
  · rw [Nat.min_eq_left ht.le] at hv
    rw [Nat.min_eq_left (Nat.succ_le_of_lt ht)]
    exact AnswerSelection.projection_mem_succ ht inv x y hv
  · rw [Nat.min_eq_right (by omega), KnowledgeSpace.full_eq_top]
    exact Submodule.mem_top

/-- An answer projection is a diagonal projector, hence symmetric. -/
theorem inner_answerProjection_comm (inv : Bool) (x y : Fin s)
    (u v : EuclideanSpace ℂ (Equiv.Perm (Fin s))) :
    inner ℂ u (AnswerSelection.projection inv x y v) =
      inner ℂ (AnswerSelection.projection inv x y u) v := by
  simp only [PiLp.inner_apply, AnswerSelection.projection_apply]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs <;> simp

/-- **[WT26, Observation 2.7]**, first part (upward): a standard query maps `H_{s,≤t}` into
`H_{s,≤t+1}`, with an arbitrary workspace. -/
theorem supported_permQuery_succ (encode : Encoding s w) (inv : Bool) (x : Fin s) {t : ℕ}
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s))}
    (hψ : WorkspaceKnowledge.Supported (levelLE s t) ψ) :
    WorkspaceKnowledge.Supported (levelLE s (t + 1)) (permQuery Aux encode inv x ψ) := by
  rintro ⟨a, z⟩
  rw [slice_permQuery, AnswerSelection.select_eq_sum]
  exact Submodule.sum_mem _ fun y _ => answerProjection_mem_levelLE_succ inv x y (hψ _)

/-- **[WT26, Observation 2.7]**, first part (downward): a standard query maps
`H_{s,≤t+1}^⊥` into `H_{s,≤t}^⊥`, with an arbitrary workspace. -/
theorem orthogonal_permQuery (encode : Encoding s w) (inv : Bool) (x : Fin s) {t : ℕ}
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s))}
    (hψ : WorkspaceKnowledge.Supported (levelLE s (t + 1))ᗮ ψ) :
    WorkspaceKnowledge.Supported (levelLE s t)ᗮ (permQuery Aux encode inv x ψ) := by
  rintro ⟨a, z⟩
  rw [slice_permQuery, AnswerSelection.select_eq_sum, Submodule.mem_orthogonal]
  intro u hu
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro y _
  rw [inner_answerProjection_comm]
  exact (Submodule.mem_orthogonal _ _).mp (hψ _) _
    (answerProjection_mem_levelLE_succ inv x y hu)

variable {W : Type*} [Fintype W]

/-- **[WT26, (13)]**: `I_s |T_⊥⟩ = |⊥⟩`, with an arbitrary workspace state. -/
theorem iso_productState_uniform (φ : EuclideanSpace ℂ W) :
    iso W s (WorkspaceKnowledge.productState φ (ConsistentState.vector Database.empty)) =
      WorkspaceKnowledge.productState φ (EuclideanSpace.single Database.empty 1) := by
  rw [iso, HiddenIsometry.onOracle_productState, PolarEmbedding.candidate_uniform]

/-- **[WT26, (13)]**, `Π_{≤t,I} I_s = I_s Π_{s,≤t}`: `I_s` maps `H_{s,≤t}` (with workspace) to
databases of size at most `t`. -/
theorem supportedOn_iso_of_level {t : ℕ} {ψ : EuclideanSpace ℂ (W × Equiv.Perm (Fin s))}
    (hψ : WorkspaceKnowledge.Supported (levelLE s t) ψ) :
    SupportedOn (fun p => p.2.size ≤ t) (iso W s ψ) := by
  rintro ⟨a, I⟩ hI
  simp only [not_le] at hI
  have ha := hψ a
  rw [levelLE, Nat.min_eq_left (hI.le.trans I.size_le)] at ha
  exact PolarDegree.candidate_apply_eq_zero_of_mem_K ha I hI

/-- **[WT26, (13)]**, complementary part: `I_s` maps `H_{s,≤t}^⊥` (with workspace) to databases
of size greater than `t`. -/
theorem supportedOn_iso_of_orthogonal {t : ℕ} {ψ : EuclideanSpace ℂ (W × Equiv.Perm (Fin s))}
    (hψ : WorkspaceKnowledge.Supported (levelLE s t)ᗮ ψ) :
    SupportedOn (fun p => t < p.2.size) (iso W s ψ) := by
  rintro ⟨a, I⟩ hI
  simp only [not_lt] at hI
  exact PolarOrthogonal.candidate_apply_eq_zero_of_orthogonal_K (Nat.min_le_right t s)
    (WorkspaceKnowledge.slice ψ a) (hψ a) I (le_min hI I.size_le)

/-- The slice of a vector on `(Aux × Y) × R` at an auxiliary basis state `a`, keeping the
answer and oracle registers. -/
def auxSlice {Aux Y R : Type*} (ψ : EuclideanSpace ℂ ((Aux × Y) × R)) (a : Aux) :
    EuclideanSpace ℂ (Y × R) :=
  WithLp.toLp 2 fun p => ψ ((a, p.1), p.2)

private theorem auxSlice_compression (x : Fin s)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database s)) (a : Aux) :
    auxSlice (CompressedQuery.compression (Aux × Bits w) x ψ) a =
      CompressedQuery.compression (Bits w) x (auxSlice ψ a) := by
  ext ⟨z, I⟩
  simp only [auxSlice, CompressedQuery.compression_apply]

private theorem auxSlice_lookup (encode : Encoding s w) (x : Fin s)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database s)) (a : Aux) :
    auxSlice (Query.linearLift (lookupBasis Aux encode x) ψ) a =
      Query.ordinaryLookup encode x (auxSlice ψ a) :=
  rfl

private theorem auxSlice_flip {Y : Type*} [Fintype Y]
    (ψ : EuclideanSpace ℂ ((Aux × Y) × Database s)) (a : Aux) :
    auxSlice (CompressedQuery.flip (Aux × Y) ψ) a = CompressedQuery.flip Y (auxSlice ψ a) :=
  rfl

/-- On each auxiliary slice, `cpQuery` is Kim's ordinary compressed query (forward or inverse). -/
theorem auxSlice_cpQuery (encode : Encoding s w) (inv : Bool) (x : Fin s)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database s)) (a : Aux) :
    auxSlice (cpQuery Aux encode inv x ψ) a =
      (if inv then CompressedQuery.inverseOrdinary encode x
        else CompressedQuery.ordinary encode x) (auxSlice ψ a) := by
  cases inv <;>
    simp only [cpQuery, Bool.false_eq_true, ite_false, ite_true,
      LinearIsometryEquiv.trans_apply, auxSlice_compression, auxSlice_lookup,
      auxSlice_flip, CompressedQuery.inverseOrdinary, CompressedQuery.ordinary_apply]

/-- On each auxiliary slice, `permQuery` is Kim's exact ordinary query. -/
theorem auxSlice_permQuery (encode : Encoding s w) (inv : Bool) (x : Fin s)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s))) (a : Aux) :
    auxSlice (permQuery Aux encode inv x ψ) a =
      Query.exactOrdinary encode inv x (auxSlice ψ a) :=
  rfl

/-- On each auxiliary slice, `iso` is Kim's `onOracle` of the polar embedding. -/
theorem auxSlice_iso {Y : Type*} [Fintype Y]
    (ψ : EuclideanSpace ℂ ((Aux × Y) × Equiv.Perm (Fin s))) (a : Aux) :
    auxSlice (iso (Aux × Y) s ψ) a =
      HiddenIsometry.onOracle Y (PolarEmbedding.candidate s) (auxSlice ψ a) :=
  rfl

/-- The squared norm is the sum of the squared norms of the auxiliary slices. -/
theorem norm_sq_eq_sum_auxSlice {Y R : Type*} [Fintype Y] [Fintype R]
    (ψ : EuclideanSpace ℂ ((Aux × Y) × R)) :
    ‖ψ‖ ^ 2 = ∑ a, ‖auxSlice ψ a‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, auxSlice]

/-- Kim's fixed-workspace bound (`ordinary_error_le` with `conditioning_bound`), in the form of
(18) for the answer register alone. -/
theorem norm_ordinary_iso_sub_le {N t : ℕ} (encode : Encoding (N + 1) w) (inv : Bool)
    (x : Fin (N + 1)) (ht : 4 * (t + 1) ≤ N + 1)
    {ψ : EuclideanSpace ℂ (Bits w × Equiv.Perm (Fin (N + 1)))}
    (hψ : WorkspaceKnowledge.Supported (levelLE (N + 1) t) ψ) :
    ‖(if inv then CompressedQuery.inverseOrdinary encode x
        else CompressedQuery.ordinary encode x)
        (HiddenIsometry.onOracle (Bits w) (PolarEmbedding.candidate (N + 1)) ψ) -
      HiddenIsometry.onOracle (Bits w) (PolarEmbedding.candidate (N + 1))
        (Query.exactOrdinary encode inv x ψ)‖ ≤ 4 / Real.sqrt (N + 1 : ℕ) * ‖ψ‖ := by
  have hlevel : min t (N + 1) = t := Nat.min_eq_left (by omega)
  have hs : WorkspaceKnowledge.Supported (KnowledgeSpace.K (N + 1) t) ψ := by
    simpa only [levelLE, hlevel] using hψ
  have he := ConditioningLocalBound.ordinary_error_le encode inv x
    (2 / Real.sqrt (N + 1 : ℕ)) (by positivity)
    (FiniteSoundness.conditioning_bound N (t + 1) ht) (by omega) hs
  convert he using 1
  ring

/-- **[WT26, (18)]** (Kim's `FiniteSoundness.conditioning_bound` and
`ConditioningLocalBound.ordinary_error_le`, applied slice by slice over the workspace): on
`H_{s,≤t}` with `4(t + 1) ≤ s`, `‖(cpO_x I_s − I_s O_x) ψ‖ ≤ (4/√s) ‖ψ‖`, for every direction and
workspace. -/
theorem norm_cpQuery_iso_sub_le (encode : Encoding s w) (inv : Bool) (x : Fin s) {t : ℕ}
    (ht : 4 * (t + 1) ≤ s) {ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s))}
    (hψ : WorkspaceKnowledge.Supported (levelLE s t) ψ) :
    ‖cpQuery Aux encode inv x (iso (Aux × Bits w) s ψ) -
        iso (Aux × Bits w) s (permQuery Aux encode inv x ψ)‖ ≤
      4 / Real.sqrt s * ‖ψ‖ := by
  cases s with
  | zero => omega
  | succ N =>
    let δ := cpQuery Aux encode inv x (iso (Aux × Bits w) (N + 1) ψ) -
      iso (Aux × Bits w) (N + 1) (permQuery Aux encode inv x ψ)
    have he (a : Aux) : ‖auxSlice δ a‖ ≤ 4 / Real.sqrt (N + 1 : ℕ) * ‖auxSlice ψ a‖ := by
      have hδ : auxSlice δ a =
          (if inv then CompressedQuery.inverseOrdinary encode x
            else CompressedQuery.ordinary encode x)
            (HiddenIsometry.onOracle (Bits w) (PolarEmbedding.candidate (N + 1))
              (auxSlice ψ a)) -
          HiddenIsometry.onOracle (Bits w) (PolarEmbedding.candidate (N + 1))
            (Query.exactOrdinary encode inv x (auxSlice ψ a)) := by
        change auxSlice (cpQuery Aux encode inv x (iso (Aux × Bits w) (N + 1) ψ)) a -
          auxSlice (iso (Aux × Bits w) (N + 1) (permQuery Aux encode inv x ψ)) a = _
        rw [auxSlice_cpQuery, auxSlice_iso, auxSlice_iso, auxSlice_permQuery]
      rw [hδ]
      exact norm_ordinary_iso_sub_le encode inv x ht fun z => hψ (a, z)
    have he2 : ‖δ‖ ^ 2 ≤ (4 / Real.sqrt (N + 1 : ℕ)) ^ 2 * ‖ψ‖ ^ 2 := by
      rw [norm_sq_eq_sum_auxSlice δ, norm_sq_eq_sum_auxSlice ψ, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (he a) 2
    change ‖δ‖ ≤ _
    apply (sq_le_sq₀ (norm_nonneg δ) (by positivity)).mp
    simpa only [mul_pow] using he2

end Levels

section Support

variable {X : Type*}

/-- Support on `p` implies support on any weaker `q`. -/
theorem supportedOn_mono {p q : X → Prop} (hpq : ∀ x, p x → q x) {ψ : EuclideanSpace ℂ X}
    (hψ : SupportedOn p ψ) : SupportedOn q ψ :=
  fun x hx => hψ x fun hp => hx (hpq x hp)

/-- Support on `p` and on `q` is support on `p ∧ q`. -/
theorem supportedOn_and {p q : X → Prop} {ψ : EuclideanSpace ℂ X} (hp : SupportedOn p ψ)
    (hq : SupportedOn q ψ) : SupportedOn (fun x => p x ∧ q x) ψ := by
  intro x hx
  by_cases h : p x
  · exact hq x fun h' => hx ⟨h, h'⟩
  · exact hp x h

/-- Support on `p` is preserved by sums. -/
theorem supportedOn_add {p : X → Prop} {ψ φ : EuclideanSpace ℂ X} (hψ : SupportedOn p ψ)
    (hφ : SupportedOn p φ) : SupportedOn p (ψ + φ) := by
  intro x hx
  rw [PiLp.add_apply, hψ x hx, hφ x hx, add_zero]

/-- Support on `p` is preserved by differences. -/
theorem supportedOn_sub {p : X → Prop} {ψ φ : EuclideanSpace ℂ X} (hψ : SupportedOn p ψ)
    (hφ : SupportedOn p φ) : SupportedOn p (ψ - φ) := by
  intro x hx
  rw [PiLp.sub_apply, hψ x hx, hφ x hx, sub_zero]

/-- Support on `p` is preserved by finite sums. -/
theorem supportedOn_sum {p : X → Prop} {ι : Type*} (S : Finset ι) (ψ : ι → EuclideanSpace ℂ X)
    (hψ : ∀ i ∈ S, SupportedOn p (ψ i)) : SupportedOn p (∑ i ∈ S, ψ i) := by
  intro x hx
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hψ i hi x hx

/-- Vectors with disjoint supports are orthogonal. -/
theorem inner_eq_zero_of_supportedOn [Fintype X] {p q : X → Prop} {ψ φ : EuclideanSpace ℂ X}
    (hψ : SupportedOn p ψ) (hφ : SupportedOn q φ) (hpq : ∀ x, p x → q x → False) :
    inner ℂ ψ φ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hp : p x
  · rw [hφ x fun hq => hpq x hp hq, inner_zero_right]
  · rw [hψ x hp, inner_zero_left]

end Support

section Slices

variable {A O : Type*} [Fintype A] [Fintype O]

/-- `⟪|a⟩ ⊗ k, χ⟫ = ⟪k, χ_a⟫`. -/
theorem inner_productState_single (a : A) (k : EuclideanSpace ℂ O)
    (χ : EuclideanSpace ℂ (A × O)) :
    inner ℂ (WorkspaceKnowledge.productState (EuclideanSpace.single a 1) k) χ =
      inner ℂ k (WorkspaceKnowledge.slice χ a) := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type, apply_ite, Finset.sum_ite_irrel]

/-- Slicewise orthogonal decomposition: every vector is the sum of one with slices in `K` (of no
larger norm) and one with slices in `Kᗮ`. -/
theorem exists_supported_decomposition (K : Submodule ℂ (EuclideanSpace ℂ O))
    (χ : EuclideanSpace ℂ (A × O)) :
    ∃ χ₁ : EuclideanSpace ℂ (A × O), WorkspaceKnowledge.Supported K χ₁ ∧
      WorkspaceKnowledge.Supported Kᗮ (χ - χ₁) ∧ ‖χ₁‖ ≤ ‖χ‖ := by
  let χ₁ : EuclideanSpace ℂ (A × O) :=
    WithLp.toLp 2 fun p => K.starProjection (WorkspaceKnowledge.slice χ p.1) p.2
  have hslice : ∀ a, WorkspaceKnowledge.slice χ₁ a =
      K.starProjection (WorkspaceKnowledge.slice χ a) := fun a => rfl
  refine ⟨χ₁, fun a => ?_, fun a => ?_, ?_⟩
  · rw [hslice]
    exact K.starProjection_apply_mem _
  · have h : WorkspaceKnowledge.slice (χ - χ₁) a =
        WorkspaceKnowledge.slice χ a - WorkspaceKnowledge.slice χ₁ a := rfl
    rw [h, hslice]
    exact K.sub_starProjection_mem_orthogonal _
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), HiddenIsometry.norm_sq_eq_sum_slices,
      HiddenIsometry.norm_sq_eq_sum_slices]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hslice]
    gcongr
    exact K.norm_starProjection_apply_le _

end Slices

section IsoAdjoint

variable {W : Type*} [Fintype W]

/-- `⟪u, I_s† v⟫ = ⟪I_s u, v⟫`. -/
theorem inner_iso_adjoint_right (u : EuclideanSpace ℂ (W × Equiv.Perm (Fin s)))
    (v : EuclideanSpace ℂ (W × Database s)) :
    inner ℂ u (ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap v) =
      inner ℂ (iso W s u) v :=
  ContinuousLinearMap.adjoint_inner_right _ u v

/-- `I_s† I_s = 1`. -/
theorem iso_adjoint_iso (ψ : EuclideanSpace ℂ (W × Equiv.Perm (Fin s))) :
    ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap (iso W s ψ) = ψ := by
  have h := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self
    (iso W s).toContinuousLinearMap).mp (fun x => (iso W s).norm_map x)
  exact congrArg (fun T => T ψ) h

/-- `I_s†` is a contraction. -/
theorem norm_iso_adjoint_le (v : EuclideanSpace ℂ (W × Database s)) :
    ‖ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap v‖ ≤ ‖v‖ := by
  calc _ ≤ ‖ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖v‖ := by
        gcongr
        rw [LinearIsometryEquiv.norm_map]
        exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖v‖ := one_mul _

/-- `I_s(u) ⊥ (1 − Π_K) v`. -/
theorem inner_iso_sub_iso_adjoint (u : EuclideanSpace ℂ (W × Equiv.Perm (Fin s)))
    (v : EuclideanSpace ℂ (W × Database s)) :
    inner ℂ (iso W s u)
      (v - iso W s (ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap v)) = 0 := by
  rw [← inner_iso_adjoint_right, map_sub, iso_adjoint_iso, sub_self, inner_zero_right]

/-- `‖I_s† v‖² + ‖(1 − Π_K) v‖² = ‖v‖²`. -/
theorem norm_sq_iso_adjoint_add (v : EuclideanSpace ℂ (W × Database s)) :
    ‖ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap v‖ ^ 2 +
        ‖v - iso W s (ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap v)‖ ^ 2 =
      ‖v‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_iso_sub_iso_adjoint (ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap v) v)
  rw [add_sub_cancel, LinearIsometry.norm_map] at h
  rw [sq, sq, sq, h]

/-- If `v` is supported on databases of size at most `t`, then `I_s† v ∈ H_{s,≤t}` (with
workspace). -/
theorem supported_iso_adjoint_of_le {t : ℕ} {v : EuclideanSpace ℂ (W × Database s)}
    (hv : SupportedOn (fun p => p.2.size ≤ t) v) :
    WorkspaceKnowledge.Supported (levelLE s t)
      (ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap v) := by
  intro a
  rw [← Submodule.orthogonal_orthogonal (levelLE s t), Submodule.mem_orthogonal]
  intro k hk
  rw [← inner_productState_single, inner_iso_adjoint_right]
  exact inner_eq_zero_of_supportedOn
    (supportedOn_iso_of_orthogonal (WorkspaceKnowledge.supported_productState _ _ hk)) hv
    fun _ h₁ h₂ => by omega

/-- If `v` is supported on databases of size greater than `t`, then `I_s† v ∈ H_{s,≤t}ᗮ` (with
workspace). -/
theorem supported_iso_adjoint_of_lt {t : ℕ} {v : EuclideanSpace ℂ (W × Database s)}
    (hv : SupportedOn (fun p => t < p.2.size) v) :
    WorkspaceKnowledge.Supported (levelLE s t)ᗮ
      (ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap v) := by
  intro a
  rw [Submodule.mem_orthogonal]
  intro k hk
  rw [← inner_productState_single, inner_iso_adjoint_right]
  exact inner_eq_zero_of_supportedOn
    (supportedOn_iso_of_level (WorkspaceKnowledge.supported_productState _ _ hk)) hv
    fun _ h₁ h₂ => by omega

/-- `Π_K = I_s I_s†` preserves support on a band of database sizes. -/
theorem supportedOn_iso_iso_adjoint {a b : ℕ} {v : EuclideanSpace ℂ (W × Database s)}
    (hv : SupportedOn (fun p => a ≤ p.2.size ∧ p.2.size ≤ b) v) :
    SupportedOn (fun p => a ≤ p.2.size ∧ p.2.size ≤ b)
      (iso W s (ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap v)) := by
  have hb : SupportedOn (fun p => p.2.size ≤ b)
      (iso W s (ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap v)) :=
    supportedOn_iso_of_level (supported_iso_adjoint_of_le (supportedOn_mono (fun _ h => h.2) hv))
  rcases a with _ | a
  · exact supportedOn_mono (fun _ h => ⟨Nat.zero_le _, h⟩) hb
  · have ha : SupportedOn (fun p => a < p.2.size)
        (iso W s (ContinuousLinearMap.adjoint (iso W s).toContinuousLinearMap v)) :=
      supportedOn_iso_of_orthogonal
        (supported_iso_adjoint_of_lt (supportedOn_mono (fun _ h => h.1) hv))
    exact supportedOn_and ha hb

end IsoAdjoint

section ExactPrelims

/-- An involutive unitary is self-adjoint. -/
theorem isSelfAdjoint_of_involutive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (e : E ≃ₗᵢ[ℂ] E) (he : ∀ v, e (e v) = v) :
    IsSelfAdjoint (e.toContinuousLinearEquiv : E →L[ℂ] E) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', LinearIsometryEquiv.adjoint_eq_symm]
  ext v
  exact e.symm_apply_eq.mpr (he v).symm

variable (Aux : Type*) [Fintype Aux] (encode : Encoding s w) (inv : Bool) (x : Fin s)

/-- The standard query `O_x` is an involution. -/
theorem permQuery_involutive (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s))) :
    permQuery Aux encode inv x (permQuery Aux encode inv x ψ) = ψ := by
  refine CompressedQuery.linearLift_involutive _ ?_ ψ
  rintro ⟨⟨a, z⟩, π⟩
  simp [permQueryBasis, Query.registerBasis, xorPerm]

/-- The extended lookup `P` is an involution. -/
private theorem lookup_involutive (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database s)) :
    Query.linearLift (lookupBasis Aux encode x)
      (Query.linearLift (lookupBasis Aux encode x) ψ) = ψ := by
  refine CompressedQuery.linearLift_involutive _ ?_ ψ
  rintro ⟨⟨a, z⟩, I⟩
  simp [lookupBasis, Query.registerBasis, xorPerm]

/-- `cpO_x` is an involution (`pC`, `P` and `F` are). -/
theorem cpQuery_involutive (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database s)) :
    cpQuery Aux encode inv x (cpQuery Aux encode inv x ψ) = ψ := by
  cases inv <;> simp [cpQuery, lookup_involutive]

/-- `cpO_x` is self-adjoint, in inner-product form. -/
theorem inner_cpQuery_left (u v : EuclideanSpace ℂ ((Aux × Bits w) × Database s)) :
    inner ℂ (cpQuery Aux encode inv x u) v = inner ℂ u (cpQuery Aux encode inv x v) := by
  conv_lhs => rw [← cpQuery_involutive Aux encode inv x v]
  exact LinearIsometryEquiv.inner_map_map _ _ _

/-- `cpO` maps vectors supported on sizes `≤ t` to vectors supported on sizes `≤ t + 1`. -/
theorem supportedOn_cpQuery_le {t : ℕ} {φ : EuclideanSpace ℂ ((Aux × Bits w) × Database s)}
    (hφ : SupportedOn (fun p => p.2.size ≤ t) φ) :
    SupportedOn (fun p => p.2.size ≤ t + 1) (cpQuery Aux encode inv x φ) := by
  have hsum : ∑ r ∈ Finset.range (t + 1),
      diagProj (fun p : (Aux × Bits w) × Database s => p.2.size = r) φ = φ := by
    ext p
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [diagProj_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (hφ p fun hp => h (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))).symm
  rw [← hsum, map_sum]
  refine supportedOn_sum _ _ fun r hr => ?_
  have hr' : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  refine supportedOn_mono (fun p hp => by omega) (isBanded_cpQuery Aux encode inv x r _ ?_)
  intro p hp
  rw [diagProj_apply, ite_eq_right hp]

/-- `cpÔ_x ψ = I_s O_x I_s† ψ + (1 − Π_K) cpO_x (1 − Π_K) ψ`, unfolded on a vector. -/
theorem exactCpQuery_apply (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database s)) :
    exactCpQuery Aux encode inv x ψ =
      iso (Aux × Bits w) s (permQuery Aux encode inv x
        (ContinuousLinearMap.adjoint (iso (Aux × Bits w) s).toContinuousLinearMap ψ)) +
      (cpQuery Aux encode inv x (ψ - iso (Aux × Bits w) s
          (ContinuousLinearMap.adjoint (iso (Aux × Bits w) s).toContinuousLinearMap ψ)) -
        iso (Aux × Bits w) s (ContinuousLinearMap.adjoint
          (iso (Aux × Bits w) s).toContinuousLinearMap
          (cpQuery Aux encode inv x (ψ - iso (Aux × Bits w) s
            (ContinuousLinearMap.adjoint (iso (Aux × Bits w) s).toContinuousLinearMap ψ))))) :=
  rfl

end ExactPrelims

section Exact

variable (Aux : Type*) [Fintype Aux] (encode : Encoding s w) (inv : Bool) (x : Fin s)

/-- **[WT26, Lemma 2.8]**: `cpÔ_x` is self-adjoint. -/
theorem isSelfAdjoint_exactCpQuery : IsSelfAdjoint (exactCpQuery Aux encode inv x) := by
  have hO := isSelfAdjoint_of_involutive (permQuery Aux encode inv x)
    (permQuery_involutive Aux encode inv x)
  have hC := isSelfAdjoint_of_involutive (cpQuery Aux encode inv x)
    (cpQuery_involutive Aux encode inv x)
  let I : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s)) →L[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × Database s) := (iso (Aux × Bits w) s).toContinuousLinearMap
  have hS : ContinuousLinearMap.adjoint (1 - I ∘L ContinuousLinearMap.adjoint I) =
      1 - I ∘L ContinuousLinearMap.adjoint I := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have h2 := hC.conj_adjoint (1 - I ∘L ContinuousLinearMap.adjoint I)
  rw [hS] at h2
  exact (hO.conj_adjoint I).add h2

/-- **[WT26, Lemma 2.8]**: `cpÔ_x` is a contraction. -/
theorem norm_exactCpQuery_le (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database s)) :
    ‖exactCpQuery Aux encode inv x ψ‖ ≤ ‖ψ‖ := by
  rw [exactCpQuery_apply]
  set φ := ψ - iso (Aux × Bits w) s
    (ContinuousLinearMap.adjoint (iso (Aux × Bits w) s).toContinuousLinearMap ψ) with hφ
  set u := cpQuery Aux encode inv x φ with hu
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_iso_sub_iso_adjoint (permQuery Aux encode inv x
      (ContinuousLinearMap.adjoint (iso (Aux × Bits w) s).toContinuousLinearMap ψ)) u)
  rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map] at h1
  have h2 := norm_sq_iso_adjoint_add u
  have h3 := norm_sq_iso_adjoint_add ψ
  have hu' : ‖u‖ = ‖φ‖ := LinearIsometryEquiv.norm_map _ _
  rw [hu'] at h2
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq, h1]
  nlinarith [sq_nonneg ‖ContinuousLinearMap.adjoint (iso (Aux × Bits w) s).toContinuousLinearMap u‖]

/-- **[WT26, Lemma 2.8]**: exact intertwining, `cpÔ_x I_s = I_s O_x`. -/
theorem exactCpQuery_iso (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Equiv.Perm (Fin s))) :
    exactCpQuery Aux encode inv x (iso (Aux × Bits w) s ψ) =
      iso (Aux × Bits w) s (permQuery Aux encode inv x ψ) := by
  simp only [exactCpQuery_apply, iso_adjoint_iso, sub_self, map_zero, add_zero]

/-- **[WT26, Lemma 2.8]**: `cpÔ_x` changes the database size by at most one. -/
theorem isBanded_exactCpQuery : IsBanded (exactCpQuery Aux encode inv x) := by
  intro r ψ hψ
  rw [exactCpQuery_apply]
  have hφ : SupportedOn (fun p => p.2.size = r) (ψ - iso (Aux × Bits w) s
      (ContinuousLinearMap.adjoint (iso (Aux × Bits w) s).toContinuousLinearMap ψ)) := by
    have hψ' : SupportedOn (fun p => r ≤ p.2.size ∧ p.2.size ≤ r) ψ :=
      supportedOn_mono (fun _ h => ⟨h.ge, h.le⟩) hψ
    exact supportedOn_mono (fun _ h => le_antisymm h.2 h.1)
      (supportedOn_sub hψ' (supportedOn_iso_iso_adjoint hψ'))
  have hu := isBanded_cpQuery Aux encode inv x r _ hφ
  refine supportedOn_add ?_ (supportedOn_sub hu ?_)
  · have hle := supported_iso_adjoint_of_le (W := Aux × Bits w)
      (supportedOn_mono (fun _ h => h.le) hψ)
    have hup := supportedOn_iso_of_level (supported_permQuery_succ encode inv x hle)
    rcases Nat.lt_or_ge r 2 with hr | hr
    · exact supportedOn_mono (fun _ h => ⟨by omega, h⟩) hup
    · obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
      have hlow := supportedOn_iso_of_orthogonal (orthogonal_permQuery encode inv x
        (supported_iso_adjoint_of_lt (t := q + 1) (W := Aux × Bits w)
          (supportedOn_mono (fun _ h => by omega) hψ)))
      exact supportedOn_mono (fun _ h => ⟨by omega, h.2⟩) (supportedOn_and hlow hup)
  · exact supportedOn_mono (fun _ h => ⟨by omega, h.2⟩)
      (supportedOn_iso_iso_adjoint (a := r - 1) (b := r + 1)
        (supportedOn_mono (fun _ h => ⟨by omega, h.2⟩) hu))

/-- **[WT26, Lemma 2.8, (15)]**: on databases of size at most `t` with `4(t + 2) ≤ s`,
`‖(cpÔ_x − cpO_x) ψ‖ ≤ (8/√s) ‖ψ‖`, for every direction and workspace. -/
theorem norm_exactCpQuery_sub_le {t : ℕ} (ht : 4 * (t + 2) ≤ s)
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database s)}
    (hψ : SupportedOn (fun p => p.2.size ≤ t) ψ) :
    ‖exactCpQuery Aux encode inv x ψ - cpQuery Aux encode inv x ψ‖ ≤ 8 / Real.sqrt s * ‖ψ‖ := by
  rw [exactCpQuery_apply]
  set I' := ContinuousLinearMap.adjoint (iso (Aux × Bits w) s).toContinuousLinearMap with hI'
  set φ := ψ - iso (Aux × Bits w) s (I' ψ) with hφ
  have hφI : I' φ = 0 := by rw [hφ, map_sub, hI', iso_adjoint_iso, sub_self]
  have hCψ : cpQuery Aux encode inv x ψ =
      cpQuery Aux encode inv x (iso (Aux × Bits w) s (I' ψ)) + cpQuery Aux encode inv x φ := by
    rw [← map_add, hφ, add_sub_cancel]
  have hid : iso (Aux × Bits w) s (permQuery Aux encode inv x (I' ψ)) +
        (cpQuery Aux encode inv x φ - iso (Aux × Bits w) s (I' (cpQuery Aux encode inv x φ))) -
        cpQuery Aux encode inv x ψ =
      -(cpQuery Aux encode inv x (iso (Aux × Bits w) s (I' ψ)) -
          iso (Aux × Bits w) s (permQuery Aux encode inv x (I' ψ))) -
        iso (Aux × Bits w) s (I' (cpQuery Aux encode inv x φ)) := by
    rw [hCψ]
    abel
  rw [hid]
  have hs : 0 ≤ 4 / Real.sqrt s := by positivity
  -- the first term: `‖(cpO I_s − I_s O) I_s† ψ‖`
  have hA : ‖cpQuery Aux encode inv x (iso (Aux × Bits w) s (I' ψ)) -
      iso (Aux × Bits w) s (permQuery Aux encode inv x (I' ψ))‖ ≤ 4 / Real.sqrt s * ‖ψ‖ :=
    (norm_cpQuery_iso_sub_le encode inv x (by omega) (supported_iso_adjoint_of_le hψ)).trans
      (mul_le_mul_of_nonneg_left (norm_iso_adjoint_le ψ) hs)
  -- the second term: `‖I_s† cpO (1 − Π_K) ψ‖`
  have hφt : SupportedOn (fun p => p.2.size ≤ t) φ := by
    have hψ' : SupportedOn (fun p => 0 ≤ p.2.size ∧ p.2.size ≤ t) ψ :=
      supportedOn_mono (fun _ h => ⟨Nat.zero_le _, h⟩) hψ
    exact supportedOn_mono (fun _ h => h.2) (supportedOn_sub hψ' (supportedOn_iso_iso_adjoint hψ'))
  have hφn : ‖φ‖ ≤ ‖ψ‖ := by
    have h := norm_sq_iso_adjoint_add ψ
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    nlinarith [sq_nonneg ‖I' ψ‖]
  set χ := I' (cpQuery Aux encode inv x φ) with hχ
  obtain ⟨χ₁, hχ₁, hχ₂, hn⟩ := exists_supported_decomposition (levelLE s (t + 1)) χ
  have hCφ := supportedOn_cpQuery_le Aux encode inv x hφt
  have e2 : inner ℂ (iso (Aux × Bits w) s (χ - χ₁)) (cpQuery Aux encode inv x φ) = 0 :=
    inner_eq_zero_of_supportedOn (supportedOn_iso_of_orthogonal hχ₂) hCφ
      fun _ h₁ h₂ => by omega
  have e3 : inner ℂ (iso (Aux × Bits w) s (permQuery Aux encode inv x χ₁)) φ = 0 := by
    rw [← inner_iso_adjoint_right, ← hI', hφI, inner_zero_right]
  have e4 : inner ℂ χ χ = inner ℂ (cpQuery Aux encode inv x (iso (Aux × Bits w) s χ₁) -
      iso (Aux × Bits w) s (permQuery Aux encode inv x χ₁)) φ := by
    rw [inner_sub_left, e3, sub_zero, inner_cpQuery_left]
    have hsplit : iso (Aux × Bits w) s χ = iso (Aux × Bits w) s χ₁ +
        iso (Aux × Bits w) s (χ - χ₁) := by
      rw [← map_add, add_sub_cancel]
    conv_lhs => rw [hχ, inner_iso_adjoint_right]
    rw [← hχ, hsplit, inner_add_left, e2, add_zero]
  have hD := norm_cpQuery_iso_sub_le encode inv x (t := t + 1) (by omega) hχ₁
  have hsq : ‖χ‖ * ‖χ‖ ≤ ‖χ‖ * (4 / Real.sqrt s * ‖φ‖) := by
    calc ‖χ‖ * ‖χ‖ = RCLike.re (inner ℂ χ χ) := by rw [inner_self_eq_norm_sq, sq]
      _ ≤ ‖inner ℂ χ χ‖ := RCLike.re_le_norm _
      _ ≤ ‖cpQuery Aux encode inv x (iso (Aux × Bits w) s χ₁) -
          iso (Aux × Bits w) s (permQuery Aux encode inv x χ₁)‖ * ‖φ‖ := by
        rw [e4]
        exact norm_inner_le_norm _ _
      _ ≤ 4 / Real.sqrt s * ‖χ₁‖ * ‖φ‖ := by gcongr
      _ ≤ 4 / Real.sqrt s * ‖χ‖ * ‖φ‖ := by gcongr
      _ = ‖χ‖ * (4 / Real.sqrt s * ‖φ‖) := by ring
  have hB : ‖χ‖ ≤ 4 / Real.sqrt s * ‖ψ‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hφn hs)
    rcases (norm_nonneg χ).eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    · exact le_of_mul_le_mul_left hsq hpos
  calc ‖-(cpQuery Aux encode inv x (iso (Aux × Bits w) s (I' ψ)) -
          iso (Aux × Bits w) s (permQuery Aux encode inv x (I' ψ))) -
        iso (Aux × Bits w) s χ‖
      ≤ ‖cpQuery Aux encode inv x (iso (Aux × Bits w) s (I' ψ)) -
          iso (Aux × Bits w) s (permQuery Aux encode inv x (I' ψ))‖ +
        ‖iso (Aux × Bits w) s χ‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
    _ ≤ 4 / Real.sqrt s * ‖ψ‖ + 4 / Real.sqrt s * ‖ψ‖ := by
        rw [LinearIsometry.norm_map]
        exact add_le_add hA hB
    _ = 8 / Real.sqrt s * ‖ψ‖ := by ring

end Exact

end QuantumQueryProblems.WeldedTrees.PermOracle
