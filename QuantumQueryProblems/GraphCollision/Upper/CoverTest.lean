import QuantumQueryComplexity.Quantum.PromiseOr
import QuantumQueryComplexity.Quantum.Amplitude.CoherentPrep
import QuantumQueryProblems.GraphCollision.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The cover test: a cover of small marked volume

[CGKLPZ26, Lemma 2.7 and Algorithm 11]. `U` is a known vertex cover of the known graph `G` on
`n` vertices. The test accepts every positive input and rejects every negative input with
marked volume `vol(G, U, x) ≤ b`, each with error `ε`, using

    coverBudget n |U| b ε = ⌈10⁶ (√|U| + √b) (1 + ln(n + 1))² (1 + ln(1/ε))⌉

queries (`exists_coverTest`). An empty cover means no edge and no queries.

Construction (one base test of error at most `1/3`, then a majority vote):
* group the vertices of `U` of positive degree by `2^g ≤ deg < 2^{g+1}`; there are at most
  `Γ = ⌊log₂ n⌋ + 1` groups;
* for each nonempty group, estimate its marked count by `r̂` (`exists_count`, error `1/(10Γ)`).
  Accept if `r̂ · 2^g > 2b`; on a negative input within the bound a good estimate has
  `r̂ 2^g ≤ 2 r 2^g ≤ 2 vol ≤ 2b`. Skip the group if `r̂ = 0`;
* otherwise run the verified amplified trial (`AmpSetup.amplified`) three times. The trial
  prepares a uniform marked group vertex `u` (`exists_coherentPrep_blank`, precision
  `1/(8√(2r̂))`), then searches `N(u)` coherently with a clock-randomized Grover base. It
  succeeds with probability at least `9/(128 r̂)` if some marked group vertex has a marked
  neighbour. The trial accepts only a verified marked edge, so it never accepts a negative
  input;
* a majority of `12⌈log₂(1/ε)⌉` base tests reaches error `ε`.

A collision has an endpoint in the cover, hence in some group. Per group the cost is
`Õ(√|U_g| + √(r̂ 2^g)) ≤ Õ(√|U| + √b)`. A numerical evaluation of the exact budgets of the
construction (scratchpad `u2/cover.py`) gives a base-test ratio of at most `3.9·10³` against
`(√|U| + √b + 1)(1 + ln(n + 1))²`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The budget of the cover test**: `⌈10⁶ (√u + √b) (1 + ln(n + 1))² (1 + ln(1/ε))⌉`. -/
noncomputable def coverBudget (n u b : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 6 * (Real.sqrt u + Real.sqrt b) * (1 + Real.log (n + 1)) ^ 2 *
      (1 + Real.log (1 / ε))⌉₊

/-- **The cover test** [CGKLPZ26, Lemma 2.7]: if `U` covers every edge of `G`, one algorithm with
`coverBudget n |U| b ε` queries accepts every positive input and rejects every negative input
with `vol(G, U, x) ≤ b`, each with probability at least `1 − ε`. -/
theorem exists_coverTest (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (hU : ∀ u v, G.Adj u v → u ∈ U ∨ v ∈ U) (b : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (coverBudget (Fintype.card V) U.card b ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x ∧ markedVol G U x ≤ b) ε := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
