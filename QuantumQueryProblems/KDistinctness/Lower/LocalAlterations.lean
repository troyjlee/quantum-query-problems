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
    K * ∑ a ∈ A, Complex.normSq (β a) ≤ C * K' * ∑ p, Complex.normSq (β p) := by
  classical
  -- the multiplicity of `p` as an alteration
  set mult : P → ℝ := fun p =>
    (((A ×ˢ univ).filter fun ad : P × D => ad.2 ∈ Δ ad.1 ∧ p ∈ N ad.1 ad.2).card : ℝ) with hmult
  have hmult_eq : ∀ p, mult p = ∑ a ∈ A, ∑ d ∈ Δ a, if p ∈ N a d then (1 : ℝ) else 0 := by
    intro p
    simp only [hmult]
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ Δ a)]
    have h1 : ∑ x ∈ univ.filter (· ∈ Δ a),
        ((if x ∈ Δ a ∧ p ∈ N a x then 1 else 0 : ℕ) : ℝ)
          = ∑ d ∈ Δ a, if p ∈ N a d then (1 : ℝ) else 0 := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun d hd => ?_
      by_cases hp : p ∈ N a d <;> simp [hd, hp]
    have h2 : ∑ x ∈ univ.filter (fun x => x ∉ Δ a),
        ((if x ∈ Δ a ∧ p ∈ N a x then 1 else 0 : ℕ) : ℝ) = 0 :=
      Finset.sum_eq_zero fun d hd => by simp [(Finset.mem_filter.mp hd).2]
    rw [h1, h2, add_zero]
  calc K * ∑ a ∈ A, Complex.normSq (β a)
      ≤ ∑ a ∈ A, ∑ d ∈ Δ a, Complex.normSq (β a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a ha => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hK a ha) (Complex.normSq_nonneg _)
    _ ≤ ∑ a ∈ A, ∑ d ∈ Δ a, C * ∑ p ∈ N a d, Complex.normSq (β p) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun d hd => hloc a ha d hd
    _ = C * ∑ p, Complex.normSq (β p) * mult p := by
        simp_rw [← Finset.mul_sum]
        congr 1
        simp_rw [hmult_eq, Finset.mul_sum, mul_ite, mul_one, mul_zero]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ C * ∑ p, Complex.normSq (β p) * K' := by
        gcongr with p
        · exact Complex.normSq_nonneg _
        · exact hK' p
    _ = C * K' * ∑ p, Complex.normSq (β p) := by
        rw [← Finset.sum_mul]; ring

end QuantumQueryProblems.KDistinctness.Lower
