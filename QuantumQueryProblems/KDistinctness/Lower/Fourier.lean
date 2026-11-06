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
* `fourierCoeff ϕ σ`: the Fourier coefficient `α_σ = ⟨σ̂|ϕ⟩`.
* `zsupp σ`, `blockSum P σ`: the support of `σ` and its block sums.
* `foldSq P F α = ∑_τ |∑_{σ ∈ S[P, τ], supp σ ∈ F} α_σ|²`.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

/-- **The reference distribution**: uniform on `Z_qⁿ`. -/
noncomputable abbrev unifZ (n q : ℕ) [NeZero q] : FinDist (Fin n → ZMod q) :=
  uniform (Fin n → ZMod q)

/-- **The Fourier coefficient** `α_σ = ⟨σ̂|ϕ⟩` of a vector `ϕ` of the input register
[Bel26, (3.16)]. -/
noncomputable def fourierCoeff (ϕ : (unifZ n q).Supp → ℂ) (σ : Fin n → ZMod q) : ℂ :=
  ∑ x : (unifZ n q).Supp, star (fourierVec σ x.1) * ϕ x

/-- The support of `σ ∈ Z_qⁿ`. -/
def zsupp (σ : Fin n → ZMod q) : Finset (Fin n) :=
  univ.filter fun i => σ i ≠ 0

/-- **The block sums** `τ(B) = ∑_{i∈B} σ(i)` of `σ` [Bel26, (4.6)]. -/
def blockSum (P : Part n) (σ : Fin n → ZMod q) : P.parts → ZMod q :=
  fun B => ∑ i ∈ B.1, σ i

/-- `∑_τ |∑_{σ ∈ S[P, τ], supp σ ∈ F} α_σ|²`, the squared norm of `Υ^F_μ ϕ` for a type `μ` with
partition `P` [Bel26, Claim 4.6 and (4.5)]. -/
noncomputable def foldSq (P : Part n) (F : Set (Finset (Fin n))) (α : (Fin n → ZMod q) → ℂ) :
    ℝ := by
  classical exact ∑ τ : P.parts → ZMod q,
    Complex.normSq (∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ ∧ zsupp σ ∈ F), α σ)

variable {M : Type} [Fintype M] [DecidableEq M]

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
      = (1 / (Fintype.card M : ℝ)) * ∑ μ ∈ A, foldSq (part μ) (F μ) (fourierCoeff ϕ) := sorry

end QuantumQueryProblems.KDistinctness.Lower
