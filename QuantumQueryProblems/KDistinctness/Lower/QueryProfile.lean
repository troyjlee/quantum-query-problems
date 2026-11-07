import QuantumQueryProblems.KDistinctness.Lower.Orbit

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The query profile

[Bel26, Sections 6.5 and 6.6]. For a highlighted collection, the **query profile** `Ξ` keeps the
part of a state whose index register holds an element of the highlighted block of the type
(`hlXi`, [Bel26, Definition 6.11]). Query gain happens only there (Claim 6.12,
`knowOp_boundary_eq_zero_of_not_hlXi`). With this, the library's refined query-gain bound
[Bel26, Lemma 6.13] (`FinDist.jNormSq_knowOp_jOracle_sub_le`) reads

    ‖Υ⁺ψ_{t+1}‖² − ‖Υ⁺ψ_t‖² ≤ 2‖ΞΥ⁺ψ'_t‖ (‖Ψ^∂ψ'_t‖ + ‖Ψ^∂ψ_{t+1}‖) + (‖Ψ^∂ψ'_t‖ + ‖Ψ^∂ψ_{t+1}‖)².

**Lemma 6.14** (`jNormSq_xiMask_knowOp_le`): for the k-distinctness collections `M_ℓ` with
`1 ≤ ℓ ≤ k − 1`, the query profile of the knowledge is small on every algorithm state,
`‖ΞΥ⁺_ℓ ψ'_t‖² ≤ k 4^k / m`. Inclusion–exclusion over `J ⊆ B` writes `β⁺[μ, τ]` with `2^ℓ` terms
`β[μ_J, τ_J]`, `μ_J ∈ M◦_{|J|}`; each `(μ_j, τ_j)` arises from few `(μ, τ, J)`, and Claim 6.5
(exact) bounds `|M◦_j|/|M_ℓ|`. With `‖Υ◦_j ψ'_t‖ = 1` [Bel26, (3.30)] this gives
`2^ℓ · ℓ 2^ℓ / m ≤ k 4^k / m`.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

variable {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]

/-- **The query profile** [Bel26, Definition 6.11]: on a relaxed input of type `μ`, the index
register values in the highlighted block `hl μ` (and not the idle value `none`). -/
def hlXi (part : M → Part n) (hl : M → Finset (Fin n)) (ω : (relaxedDist part q).Supp) :
    Option (Fin n) → Prop
  | none => False
  | some i => i ∈ hl (rType ω.1)

instance (part : M → Part n) (hl : M → Finset (Fin n)) (ω : (relaxedDist part q).Supp) :
    DecidablePred (hlXi part hl ω) := fun o => by
  cases o <;> unfold hlXi <;> infer_instance

/-- **Claim 6.12**: there is no query gain outside the query profile. If `i` is not in the
highlighted block of `μ`, the boundary `∂ᵢ` of the supersets of `hl μ` is empty. -/
theorem knowOp_boundary_eq_zero_of_not_hlXi (part : M → Part n) (hl : M → Finset (Fin n))
    (ω : (relaxedDist part q).Supp) (i : Fin n) (x : (unifZ n q).Supp)
    (h : ¬ hlXi part hl ω (some i)) :
    knowOp (unifZ n q) (relaxedDist part q) rRead rType (boundary (hlKnow hl) i) ω x = 0 := by
  sorry

/-- **Lemma 6.14** [Bel26]: for the collection `M_ℓ` with `1 ≤ ℓ ≤ k − 1`, after `t` phase
queries, `‖ΞΥ⁺_ℓ ψ'_t‖² ≤ k 4^k / m`. -/
theorem jNormSq_xiMask_knowOp_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k - 1) [Nonempty (HlColl P₀ k ℓ)] {O W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) O W) (t : ℕ) :
    jNormSq (xiMask (hlXi (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) hlCollHl)
        (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q) rRead
          rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A t))
      ≤ k * 4 ^ k / m := by
  sorry

end QuantumQueryProblems.KDistinctness.Lower
