import QuantumQueryProblems.WeldedTrees.WordOracle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The hybrid argument for word-XOR queries, averaged over a coupling

[BBBV97]; [WT26, proof of Lemma 4.13]. Let `π` be a coupling of two distributions on inputs:
its first coordinate `ω` has law `ρ` and its second `ω'` has law `ρ'` (`IsCoupling π ρ ρ'`).
Suppose that for every `ω'` and every query `i`, the inputs `read ω` and `read ω'` disagree at `i`
with probability at most `ε` *conditioned on `ω'`*. Then the states after `q` word-XOR queries
are close on average, and the probability of an acceptance event under `ρ'` is at most twice
the probability of the same event under `ρ`, plus `8 q² ε`.

**The conditioning direction.** The hybrid argument writes `ψ_q(ω') − ψ_q(ω)` as a sum, over the
queries `j < q`, of a unitary applied to `(O_ω' − O_ω) ψ_j(ω')`, where `ψ_j(ω')` is the state of
the run on `ω'` before query `j + 1`. That state may depend on `ω'` in any way, so the
disagreement must be small at every query for every fixed `ω'`; an average over `ω'` would not
suffice. The hypothesis is therefore conditioned on the second coordinate, the distribution
whose acceptance probability is bounded. It is stated without division, as
`∑_ω π(ω, ω') [read ω i ≠ read ω' i] ≤ ε ρ'(ω')`, so it needs no positivity side condition.
The sign `0 ≤ ε` is a separate hypothesis: for an empty query type the disagreement hypothesis
is vacuous, and the conclusions would fail for negative `ε`.

**Acceptance.** The acceptance event `Acc` is a predicate on outputs that does not depend on the
input, so the bound compares one event under two input distributions. A success relation that
depends on the input, such as "the output is a path in the hidden graph", is transferred
through a verifier: an algorithm that checks its output with further queries and then accepts
or rejects ([WT26, Algorithm 3.9 and Section 4.5]).

**The constants.** For inputs `x`, `x'` and a state `φ`,
`‖(O_x − O_x')φ‖² ≤ 4 ∑_{i : x i ≠ x' i} ‖Π_i φ‖²`, where `Π_i` projects onto query index `i`.
Cauchy–Schwarz over the `q` hybrid steps gives the factor `q²`, and
`‖Πψ'‖² ≤ 2‖Πψ‖² + 2‖ψ − ψ'‖²` gives the factor `2`.

This file is generic: it says nothing about welded trees. It belongs with the word-oracle
prototype (`WordOracle.lean`) that milestone P1 of `docs/welded-trees/FORMALIZATION_PLAN.md`
moves to the library.

## Main definitions

* `IsCoupling π ρ ρ'`: `π` is a distribution on pairs with marginals `ρ` and `ρ'`.

## Main statements

* `sum_mass_qNormSq_wordState_sub_le`: `E_π ‖ψ_q(ω) − ψ_q(ω')‖² ≤ 4 q² ε`.
* `avgWordSuccessProb_le_of_coupling`: `p_ρ'(Acc) ≤ 2 p_ρ(Acc) + 8 q² ε`.
-/

namespace QuantumQueryProblems.WeldedTrees

open Matrix QuantumQueryComplexity

variable {ι κ W : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype W] [DecidableEq W] {O Ω : Type} [Fintype Ω]

/-- **A coupling** of `ρ` and `ρ'`: a distribution on pairs whose first marginal is `ρ` and whose
second marginal is `ρ'`. -/
def IsCoupling (π : FinDist (Ω × Ω)) (ρ ρ' : FinDist Ω) : Prop :=
  (∀ ω, ∑ ω', π.mass (ω, ω') = ρ.mass ω) ∧ ∀ ω', ∑ ω, π.mass (ω, ω') = ρ'.mass ω'

/-- **The averaged hybrid bound** [BBBV97]: if, conditioned on the second coordinate, the inputs
of a coupling disagree at each query with probability at most `ε`, then the states after `q`
word-XOR queries are at mean squared distance at most `4 q² ε`. -/
theorem sum_mass_qNormSq_wordState_sub_le {π : FinDist (Ω × Ω)} {ρ ρ' : FinDist Ω}
    (hπ : IsCoupling π ρ ρ') (read : Ω → ι → Hot κ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ ω' i, ∑ ω, (if read ω i = read ω' i then 0 else π.mass (ω, ω')) ≤ ε * ρ'.mass ω')
    (A : QAlg ι (Hot κ) O W) (q : ℕ) :
    ∑ p, π.mass p * qNormSq (wordState A (read p.1) q - wordState A (read p.2) q) ≤
      4 * (q : ℝ) ^ 2 * ε := by
  sorry

/-- **Acceptance transfers along the coupling**: under the hypothesis of
`sum_mass_qNormSq_wordState_sub_le`, the probability that the output satisfies an
input-independent acceptance predicate `Acc` is, under `ρ'`, at most twice that under `ρ` plus
`8 q² ε`. -/
theorem avgWordSuccessProb_le_of_coupling {π : FinDist (Ω × Ω)} {ρ ρ' : FinDist Ω}
    (hπ : IsCoupling π ρ ρ') (read : Ω → ι → Hot κ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ ω' i, ∑ ω, (if read ω i = read ω' i then 0 else π.mass (ω, ω')) ≤ ε * ρ'.mass ω')
    (A : QAlg ι (Hot κ) O W) (q : ℕ) (Acc : O → Prop) [DecidablePred Acc] :
    avgWordSuccessProb ρ' A q read (fun _ => Acc) ≤
      2 * avgWordSuccessProb ρ A q read (fun _ => Acc) + 8 * (q : ℝ) ^ 2 * ε := by
  sorry

end QuantumQueryProblems.WeldedTrees
