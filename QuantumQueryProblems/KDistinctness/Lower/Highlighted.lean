import QuantumQueryProblems.KDistinctness.Lower.Fourier

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Highlighted collections and the query gain

[Bel26, Sections 6.1 and 6.2]. A highlighted collection is a finite type of types `M` with
partitions `part : M → Part n` and highlighted blocks `hl : M → Finset (Fin n)`; its knowledge
system is the supersets of the highlighted block (`hlKnow hl`). Belovs bounds the query gain of
one collection by the knowledge of another, obtained by splitting an element off the highlighted
block, and bounds the knowledge of a collection with a highlighted singleton by the norm of the
unhighlighted collection.

* **Claim 6.4** (`foldSq_boundary_le_of_isSplitOff`): if `P` is obtained from `Q` by splitting
  `i` off the highlighted block `B`, then `‖Υ^{∂i}_Q ϕ‖ ≤ ‖Υ⁺_P ϕ‖`. In the Fourier basis,
  `S^{∂i}[Q, τ] = S⁺[P, τ']` for an injective `τ ↦ τ'`.
* **Lemma 6.6** (`jNormSq_gainOp_le_of_isSplitOff`): if splitting `i` off the highlighted block
  maps the collection `M₂` injectively into `M₁`, then `‖Ψ^∂_{M₂} ψ‖² ≤ (|M₁|/|M₂|) ‖Υ⁺_{M₁} ψ‖²`
  for every joint vector `ψ`.
* **Lemma 6.8** (`jNormSq_knowOp_singleton_le`): if the highlighted collection `Mh` highlights
  each singleton of each partition of the collection `Mu` exactly once, and every partition of
  `Mu` has at least `s` singletons, then `‖Υ⁺_{Mh} ψ‖² ≤ (t/s) ‖Υ_{Mu} ψ‖²` for `ψ` with at most
  `t` records.

[Bel26] states these for orbits of a partition under the symmetric group, with the uniform
distribution on the orbit. Here the collections are arbitrary finite types with the uniform
distribution, and the counting that orbits provide is in the hypotheses.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

/-- **Claim 6.4**, per type: if `P` is obtained from `Q` by splitting `i` off its highlighted
block `B`, then `‖Υ^{∂i}_Q ϕ‖² ≤ ‖Υ⁺_P ϕ‖²`. Here `∂ᵢ` of the supersets of `B` consists of the
sets `S` with `B ⊄ S` and `B ⊆ S ∪ {i}`, and `P` highlights `B \ {i}`. -/
theorem foldSq_boundary_le_of_isSplitOff {Q P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (h : IsSplitOff Q B i P) (α : (Fin n → ZMod q) → ℂ) :
    foldSq Q {S | ¬ B ⊆ S ∧ B ⊆ insert i S} α ≤ foldSq P {S | B.erase i ⊆ S} α := sorry

/-- **Lemma 6.6** [Bel26]: let `sp μ i` be the type of `M₁` obtained from `μ ∈ M₂` by splitting
`i` off its highlighted block, injective in `μ` for each `i`. Then the query gain of `M₂` is
bounded by the knowledge of `M₁`: `‖Ψ^∂_{M₂} ψ‖² ≤ (|M₁|/|M₂|) ‖Υ⁺_{M₁} ψ‖²`. -/
theorem jNormSq_gainOp_le_of_isSplitOff {M₂ M₁ : Type} [Fintype M₂] [DecidableEq M₂]
    [Nonempty M₂] [Fintype M₁] [DecidableEq M₁] [Nonempty M₁]
    (part₂ : M₂ → Part n) (hl₂ : M₂ → Finset (Fin n))
    (part₁ : M₁ → Part n) (hl₁ : M₁ → Finset (Fin n)) (sp : M₂ → Fin n → M₁)
    (hsp : ∀ μ i, i ∈ hl₂ μ →
      IsSplitOff (part₂ μ) (hl₂ μ) i (part₁ (sp μ i)) ∧ hl₁ (sp μ i) = (hl₂ μ).erase i)
    (hinj : ∀ i, Set.InjOn (fun μ => sp μ i) {μ | i ∈ hl₂ μ})
    {W : Type} [Fintype W] [DecidableEq W]
    (ψ : JVec (unifZ n q).Supp (QBasis (Fin n) (ZMod q) W)) :
    jNormSq (gainOp (unifZ n q) (relaxedDist part₂ q) rRead rType (hlKnow hl₂) ψ)
      ≤ (Fintype.card M₁ / Fintype.card M₂ : ℝ)
        * jNormSq (knowOp (unifZ n q) (relaxedDist part₁ q) rRead rType (hlKnow hl₁) * ψ) :=
  sorry

/-- **Lemma 6.8** [Bel26]: let the highlighted collection `Mh` consist of the partitions of `Mu`
(through `unhl`) with one singleton highlighted, each singleton of each partition exactly once,
and let every partition of `Mu` have at least `s > 0` singletons. Then for `ψ` with at most `t`
records, `‖Υ⁺_{Mh} ψ‖² ≤ (t/s) ‖Υ_{Mu} ψ‖²`. -/
theorem jNormSq_knowOp_singleton_le {Mu Mh : Type} [Fintype Mu] [DecidableEq Mu] [Nonempty Mu]
    [Fintype Mh] [DecidableEq Mh] [Nonempty Mh]
    (partU : Mu → Part n) (partH : Mh → Part n) (hlH : Mh → Finset (Fin n)) (unhl : Mh → Mu)
    {s : ℕ} (hs : 0 < s)
    (hpart : ∀ μ, partH μ = partU (unhl μ))
    (hhl : ∀ μ, ∃ a, hlH μ = {a} ∧ ({a} : Finset (Fin n)) ∈ (partH μ).parts)
    (hcover : ∀ ν a, ({a} : Finset (Fin n)) ∈ (partU ν).parts → ∃! μ, unhl μ = ν ∧ hlH μ = {a})
    (hsing : ∀ ν, s ≤ (partU ν).singletons.card)
    {B : Type} [Fintype B] (t : ℕ) (ψ : JVec (unifZ n q).Supp B)
    (hψ : (unifZ n q).recLe t * ψ = ψ) :
    jNormSq (knowOp (unifZ n q) (relaxedDist partH q) rRead rType (hlKnow hlH) * ψ)
      ≤ (t / s : ℝ) * jNormSq (xferOp (unifZ n q) (relaxedDist partU q) rRead * ψ) := sorry

end QuantumQueryProblems.KDistinctness.Lower
