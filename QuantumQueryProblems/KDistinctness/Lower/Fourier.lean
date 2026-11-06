import QuantumQueryProblems.KDistinctness.Lower.EqualElement

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The transfer operator of the Equal Element Problem in the Fourier basis

[Bel26, Section 4.2]. The reference distribution is uniform on `Z_qⁿ` (`unifZ n q`), with the
Fourier characters `|σ̂⟩` (`FinDist.fourierVec`). Write a vector of the input register as
`ϕ = ∑_σ α_σ |σ̂⟩` (`fourierCoeff ϕ σ = α_σ`). For a type `μ` and `τ ∈ Z_q^μ`, let `S[μ, τ]` be
the strings `σ` whose block sums are `τ`, that is `∑_{i∈B} σ(i) = τ(B)` for every block `B`
(`blockSum`). Proposition 4.5 says that the transfer operator `Υ_μ` sends `|σ̂⟩` to the Fourier
vector `|μ, τ̂⟩` of the block sums. Claim 4.6 restricts this to a family `F` of record sets:
`Υ^F_μ ϕ = ∑_τ (∑_{σ ∈ S[μ, τ], supp σ ∈ F} α_σ) |μ, τ̂⟩`. By Parseval's identity (4.5),

    ‖Υ^F ϕ‖² = (1/|M|) ∑_μ ∑_τ |∑_{σ ∈ S[μ, τ], supp σ ∈ F μ} α_σ|²    (`qNormSq_knowOp_mulVec`),

where the factor `1/|M|` comes from the uniform distribution on the types, as in [Bel26, (6.1)].
The statement also restricts to the types in a set `A`, as needed for anti-concentration, where
the valid outputs depend only on the type.

## Main definitions

* `unifZ n q`: the uniform distribution on `Z_qⁿ`.
* `blockSum P σ`: the block sums of `σ`.
* `foldSq P F α = ∑_τ |∑_{σ ∈ S[P, τ], supp σ ∈ F} α_σ|²`.

The Fourier coefficients `fourierCoeff ϕ σ = α_σ`, the support `zsupp σ`, Fourier inversion,
Parseval's identity, and the record projections and knowledge operators in the Fourier basis
are the library's (`QuantumQueryComplexity/Quantum/Records/ZqFourier.lean`).
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

/-- **The reference distribution**: uniform on `Z_qⁿ`. -/
noncomputable abbrev unifZ (n q : ℕ) [NeZero q] : FinDist (Fin n → ZMod q) :=
  uniform (Fin n → ZMod q)

/-- **The block sums** `τ(B) = ∑_{i∈B} σ(i)` of `σ` [Bel26, (4.6)]. -/
def blockSum (P : Part n) (σ : Fin n → ZMod q) : P.parts → ZMod q :=
  fun B => ∑ i ∈ B.1, σ i

/-- `∑_τ |∑_{σ ∈ S[P, τ], supp σ ∈ F} α_σ|²`, the squared norm of `Υ^F_μ ϕ` for a type `μ` with
partition `P` [Bel26, Claim 4.6 and (4.5)]. -/
noncomputable def foldSq (P : Part n) (F : Set (Finset (Fin n))) (α : (Fin n → ZMod q) → ℂ) :
    ℝ := by
  classical exact ∑ τ : P.parts → ZMod q,
    Complex.normSq (∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ ∧ zsupp σ ∈ F), α σ)

/-! ## The Equal Element transfer operator in the Fourier basis -/

/-- On a lift `z↑P`, the character `σ` is the character of the block sums of `σ` at `z`
[Bel26, Proposition 4.5]. -/
theorem prod_zqChar_liftBlocks (P : Part n) (σ : Fin n → ZMod q) (z : P.parts → ZMod q) :
    ∏ i, zqChar (σ i) (liftBlocks P z i) = ∏ B : P.parts, zqChar (blockSum P σ B) (z B) := by
  have h1 : ∏ i, zqChar (σ i) (liftBlocks P z i)
      = ∏ i ∈ P.parts.biUnion id, zqChar (σ i) (liftBlocks P z i) := by
    rw [P.biUnion_parts]
  rw [h1, Finset.prod_biUnion P.disjoint, ← Finset.prod_coe_sort P.parts]
  refine Finset.prod_congr rfl fun B _ => ?_
  rw [blockSum, ← prod_zqChar_left]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hz : liftBlocks P z i = z B := congrArg z (Subtype.ext (P.part_eq_of_mem B.2 hi))
  rw [hz]

/-- Grouping a sum over `σ` by the block sums `τ = blockSum P σ`. -/
theorem sum_ite_mul_prod_zqChar_blockSum (P : Part n) (G : Set (Finset (Fin n)))
    [DecidablePred (· ∈ G)] (α : (Fin n → ZMod q) → ℂ) (z : P.parts → ZMod q) :
    (∑ σ, if zsupp σ ∈ G then α σ * ∏ B : P.parts, zqChar (blockSum P σ B) (z B) else 0)
      = ∑ τ : P.parts → ZMod q,
          (∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ ∧ zsupp σ ∈ G), α σ)
            * ∏ B : P.parts, zqChar (τ B) (z B) := by
  simp_rw [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : zsupp σ ∈ G
  · simp [h, ite_mul]
  · simp [h]

variable {M : Type} [Fintype M] [DecidableEq M]

/-! ## Reindexing the relaxed inputs by block values -/

/-- Every relaxed input has positive mass. -/
theorem relaxedDist_mass_pos [Nonempty M] (part : M → Part n) (ω : RInput part q) :
    0 < (relaxedDist part q).mass ω := by
  change 0 < 1 / ((Fintype.card M : ℝ) * (q : ℝ) ^ (part (rType ω)).parts.card)
  have := NeZero.pos q
  positivity

/-- The relaxed input `(μ, z↑μ)` of type `μ` with block values `z`. -/
noncomputable def liftInput [Nonempty M] (part : M → Part n) (μ : M)
    (z : (part μ).parts → ZMod q) : (relaxedDist part q).Supp :=
  ⟨⟨(μ, liftBlocks (part μ) z), isBlockConst_liftBlocks _ _⟩, relaxedDist_mass_pos part _⟩

/-- `(μ, z) ↦ (μ, z↑μ)` is a bijection onto the relaxed inputs. -/
theorem liftInput_bijective [Nonempty M] (part : M → Part n) :
    Function.Bijective
      (fun p : (μ : M) × ((part μ).parts → ZMod q) => liftInput part p.1 p.2) := by
  constructor
  · rintro ⟨μ, z⟩ ⟨μ', z'⟩ h
    have h1 : μ = μ' := congrArg (fun ω : (relaxedDist part q).Supp => ω.1.1.1) h
    subst h1
    have h2 : liftBlocks (part μ) z = liftBlocks (part μ) z' :=
      congrArg (fun ω : (relaxedDist part q).Supp => ω.1.1.2) h
    rw [liftBlocks_injective _ h2]
  · rintro ⟨⟨⟨μ, x⟩, hx⟩, hpos⟩
    obtain ⟨z, hz⟩ := exists_liftBlocks_of_isBlockConst hx
    exact ⟨⟨μ, z⟩, Subtype.ext (Subtype.ext (by simp [liftInput, hz]))⟩

/-- A sum over the relaxed inputs is a sum over the types and the block values. -/
theorem sum_supp_relaxedDist [Nonempty M] (part : M → Part n) {N : Type*} [AddCommMonoid N]
    (g : (relaxedDist part q).Supp → N) :
    ∑ ω, g ω = ∑ μ, ∑ z : (part μ).parts → ZMod q, g (liftInput part μ z) :=
  calc ∑ ω, g ω = ∑ p : (μ : M) × ((part μ).parts → ZMod q), g (liftInput part p.1 p.2) :=
        (Fintype.sum_bijective _ (liftInput_bijective part) _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_sigma _

/-- **The squared norm of `Υ^F ϕ` on the rows of type `μ`** [Bel26, Claim 4.6 and (4.5)]. -/
theorem sum_normSq_knowOp_liftInput [Nonempty M] (part : M → Part n)
    (F : M → Set (Finset (Fin n))) (ϕ : (unifZ n q).Supp → ℂ) (μ : M) :
    ∑ z : (part μ).parts → ZMod q, Complex.normSq
        ((knowOp (unifZ n q) (relaxedDist part q) rRead rType F *ᵥ ϕ) (liftInput part μ z))
      = 1 / (Fintype.card M : ℝ) * foldSq (part μ) (F μ) (fourierCoeff ϕ) := by
  classical
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hM : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hval : ∀ z : (part μ).parts → ZMod q, Complex.normSq
      ((knowOp (unifZ n q) (relaxedDist part q) rRead rType F *ᵥ ϕ) (liftInput part μ z))
        = 1 / ((Fintype.card M : ℝ) * (q : ℝ) ^ (part μ).parts.card)
          * Complex.normSq (∑ σ, if zsupp σ ∈ F μ then
              fourierCoeff ϕ σ * ∏ B : (part μ).parts, zqChar (blockSum (part μ) σ B) (z B)
            else 0) := by
    intro z
    have hν : (relaxedDist part q).mass (liftInput part μ z).1
        = 1 / ((Fintype.card M : ℝ) * (q : ℝ) ^ (part μ).parts.card) := rfl
    have hρ : (unifZ n q).mass (rRead (liftInput part μ z).1) = 1 / (q : ℝ) ^ n := by
      simp [uniform_mass]
    have hsum : (∑ σ, if zsupp σ ∈ F (rType (liftInput part μ z).1) then
          fourierCoeff ϕ σ * fourierVec σ (rRead (liftInput part μ z).1) else 0)
        = (∑ σ, if zsupp σ ∈ F μ then
            fourierCoeff ϕ σ * ∏ B : (part μ).parts, zqChar (blockSum (part μ) σ B) (z B)
          else 0) / ((Real.sqrt q : ℝ) : ℂ) ^ n := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change (if zsupp σ ∈ F μ then
          fourierCoeff ϕ σ * fourierVec σ (liftBlocks (part μ) z) else 0) = _
      rw [fourierVec_eq, Fintype.card_fin, prod_zqChar_liftBlocks]
      split_ifs
      · ring
      · rw [zero_div]
    rw [knowOp_mulVec_apply, hν, hρ, hsum, Complex.normSq_mul, Complex.normSq_div, map_pow,
      Complex.normSq_ofReal, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    field_simp
  rw [Finset.sum_congr rfl fun z _ => hval z, ← Finset.mul_sum]
  simp_rw [sum_ite_mul_prod_zqChar_blockSum]
  rw [sum_normSq_sum_mul_prod_zqChar, Fintype.card_coe]
  unfold foldSq
  field_simp

/-- **The knowledge operators in the Fourier basis** [Bel26, Proposition 4.5, Claim 4.6 and
(4.5)]: for any family of record sets `F μ` per type, `‖Υ^F ϕ‖²` restricted to the types in `A`
is `(1/|M|) ∑_{μ ∈ A} ∑_τ |∑_{σ ∈ S[μ, τ], supp σ ∈ F μ} α_σ|²`. With `F μ` all sets this is the
transfer operator `Υ` itself, with `F = L` the knowledge operator `Υ⁺`, with `F = Lᶜ` the
operator `Υ⁻`, and with `F = ∂ᵢL` the operator `Υ^{∂i}`. -/
theorem qNormSq_knowOp_mulVec [Nonempty M] (part : M → Part n) (F : M → Set (Finset (Fin n)))
    (A : Finset M) (ϕ : (unifZ n q).Supp → ℂ) :
    qNormSq (fun ω : (relaxedDist part q).Supp =>
        if rType ω.1 ∈ A then (knowOp (unifZ n q) (relaxedDist part q) rRead rType F *ᵥ ϕ) ω
        else 0)
      = (1 / (Fintype.card M : ℝ)) * ∑ μ ∈ A, foldSq (part μ) (F μ) (fourierCoeff ϕ) := by
  have hμ : ∀ μ, ∑ z : (part μ).parts → ZMod q, Complex.normSq
      (if rType (liftInput part μ z).1 ∈ A then
        (knowOp (unifZ n q) (relaxedDist part q) rRead rType F *ᵥ ϕ) (liftInput part μ z) else 0)
        = if μ ∈ A then 1 / (Fintype.card M : ℝ) * foldSq (part μ) (F μ) (fourierCoeff ϕ)
          else 0 := by
    intro μ
    change ∑ z : (part μ).parts → ZMod q, Complex.normSq (if μ ∈ A then
        (knowOp (unifZ n q) (relaxedDist part q) rRead rType F *ᵥ ϕ) (liftInput part μ z)
        else 0) = _
    by_cases h : μ ∈ A
    · simp only [h, ↓reduceIte]
      exact sum_normSq_knowOp_liftInput part F ϕ μ
    · simp [h]
  rw [qNormSq_def, sum_supp_relaxedDist part, Finset.sum_congr rfl fun μ _ => hμ μ,
    Fintype.sum_ite_mem, Finset.mul_sum]

/-- **Column-wise form** of `qNormSq_knowOp_mulVec`, for a joint vector `ψ`. -/
theorem jNormSq_knowOp_mul [Nonempty M] (part : M → Part n) (F : M → Set (Finset (Fin n)))
    (A : Finset M) {B : Type} [Fintype B] (ψ : JVec (unifZ n q).Supp B) :
    jNormSq (fun (ω : (relaxedDist part q).Supp) (b : B) =>
        if rType ω.1 ∈ A then (knowOp (unifZ n q) (relaxedDist part q) rRead rType F * ψ) ω b
        else 0)
      = (1 / (Fintype.card M : ℝ))
        * ∑ b, ∑ μ ∈ A, foldSq (part μ) (F μ) (fourierCoeff fun x => ψ x b) := by
  rw [Finset.mul_sum,
    ← Finset.sum_congr rfl fun b _ => qNormSq_knowOp_mulVec part F A (fun x => ψ x b)]
  simp only [jNormSq, qNormSq_def]
  rw [Finset.sum_comm]
  rfl

end QuantumQueryProblems.KDistinctness.Lower
