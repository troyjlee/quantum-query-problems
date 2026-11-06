import Mathlib.Analysis.Complex.Basic

set_option linter.style.header false

/-!
# Local alterations

[Bel26, Lemma 5.3], the counting core. To show that a part `A` of a family of squared amplitudes
`|β_p|²` is small, give each `a ∈ A` many labels `d ∈ Δ_a`, and for each label a set `N_{a,d}` of
alterations whose squared amplitudes together dominate `|β_a|²` up to a factor `C`. If every `a`
has at least `K` labels, and every `p` is an alteration of at most `K'` pairs `(a, d)`, then

    K ∑_{a ∈ A} |β_a|² ≤ C K' ∑_p |β_p|².

[Bel26] states the lemma directly for the coefficients `β⁻[μ, τ]` of `Υ⁻ϕ`, and concludes
`‖Π Υ⁻ ϕ‖ = O(√(K'/K)) ‖Υ⁻ ϕ‖`. Here the counting is separate; the translation to norms is the
Fourier formula `qNormSq_knowOp_mulVec`, used in the proof of `ed_antiConc`.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset

/-- **Local alterations** [Bel26, Lemma 5.3]: `K ∑_{a ∈ A} |β_a|² ≤ C K' ∑_p |β_p|²` when every
`a ∈ A` has at least `K` labels, each label's alterations dominate `|β_a|²` up to `C`, and every
`p` is an alteration for at most `K'` pairs `(a, d)`. -/
theorem local_alterations {P D : Type} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]
    (β : P → ℂ) (A : Finset P) (Δ : P → Finset D) (N : P → D → Finset P) {C K K' : ℝ}
    (hC : 0 ≤ C)
    (hloc : ∀ a ∈ A, ∀ d ∈ Δ a, Complex.normSq (β a) ≤ C * ∑ p ∈ N a d, Complex.normSq (β p))
    (hK : ∀ a ∈ A, K ≤ (Δ a).card)
    (hK' : ∀ p, (((A ×ˢ univ).filter fun ad : P × D => ad.2 ∈ Δ ad.1 ∧ p ∈ N ad.1 ad.2).card : ℝ)
      ≤ K') :
    K * ∑ a ∈ A, Complex.normSq (β a) ≤ C * K' * ∑ p, Complex.normSq (β p) := sorry

end QuantumQueryProblems.KDistinctness.Lower
