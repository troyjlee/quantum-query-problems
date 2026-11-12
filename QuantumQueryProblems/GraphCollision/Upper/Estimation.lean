import QuantumQueryProblems.GraphCollision.Upper.Extraction

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Simultaneous estimates of the common-neighbour sums

[CGKLPZ26, Section 4.2 Part 4: Lemma 4.6 and Algorithm 8]. For a source set `A` of size `a`, rows
`u ∈ A` and `f_u = ∑_{w ∈ A ∩ M} c_uw = coefSum G u (A ∩ M)`, one algorithm, chosen before the
input together with a map `z` from its outcomes to estimate vectors, uses

    estimateBudget n a R v δ ε = ⌈10⁵ (√a + √(a R v/δ²)) (1 + ln(n + 1)) (1 + ln(1/ε))⌉

queries on every execution, and, for `0 < v ≤ δ²`, on every input with at most `R` marked
vertices in `A` whose rows all split (`RowSplit G A x δ v u`, the conclusion (4.2) of Lemma 4.5),
returns estimates with `|z_u − f_u| ≤ 26 δ` for **every** `u ∈ A` simultaneously, except with
probability `ε` (`exists_estimateSums`). The exceptional sets of `RowSplit` are used only in the
proof; the algorithm does not know them.

Construction (for `ε < 1` and `A` nonempty; each of the three steps with error `ε/3`):
1. estimate `r = |A ∩ M|` by `r̂` (`exists_count`); if `r̂ = 0` or `r̂ > 2R`, return `z = 0`;
2. with `h = ⌈24 r̂ v/δ²⌉ + 1` and `2j + 1` batches, `j = ⌈ln(n/ε)/ln(3/2)⌉`, take `(2j + 1) h`
   independent uniform marked samples from `A` (`exists_sample`); if sampling fails, return `z = 0`;
3. for every row `u`, return the median over the batches of the batch averages
   `(r̂/h) ∑_{i ≤ h} c_{u w_i}`.

Proof. On a good count estimate (`r/2 ≤ r̂ ≤ 2r`, `|r̂ − r| ≤ √r/2`) and for one row `u`, split a
batch average along `E_u`. The part outside `E_u` has variance at most
`r̂² v/(h r) ≤ 2 r̂ v/h ≤ δ²/12`, so it is within `δ` of its mean except with probability `1/12`
(Chebyshev); its mean is within `|r̂ − r| √(r v)/r ≤ √v/2 ≤ δ/2` of `∑_{w ∈ (A \ E_u) ∩ M} c_uw`.
The part on `E_u` is nonnegative with mean at most `2δ`, so it is below `24δ` except with
probability `1/12` (Markov), and its true value is at most `δ`. So a batch average is within
`25.5 δ` of `f_u` with probability at least `5/6`, and the median of `2j + 1` independent batches
fails with probability at most `(2/3)^j/3 ≤ ε/(3n)`; a union bound over the rows gives the
simultaneous bound. If `r = 0`, a good estimate is `0` and `z = 0 = f`.

Cost: counting `3000 (√a + 1)(1 + ln(3/ε))`, and, for `0 < r̂ ≤ min(a, 2R)`, sampling
`80 ((2j + 1) h + 1 + ln(3/ε)) √(a/r̂)` with `h √(a/r̂) ≤ 24 √(2aR) v/δ² + 2 √a` and `v/δ² ≤ 1`.

**Change from the paper.** As in Lemma 4.1, the caller declares a bound `R` on `r = |A ∩ M|` and an
estimate above `2R` returns `z = 0`; the paper's cost `Õ(√a + √(a r v/δ²))` holds conditionally on
a good count estimate, while here the budget, in terms of `R`, holds on every execution. The
caller of Algorithm 8 has such a bound (`|A ∩ M| ≤ a p`, Lemma C.1).
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The estimation budget** for `n` vertices, a source of size `a`, a declared count bound `R`,
`v`, `δ` and error `ε`: `⌈10⁵ (√a + √(a R v/δ²)) (1 + ln(n + 1)) (1 + ln(1/ε))⌉`. -/
noncomputable def estimateBudget (n a : ℕ) (R v δ ε : ℝ) : ℕ :=
  ⌈10 ^ 5 * (Real.sqrt a + Real.sqrt (a * R * v / δ ^ 2)) * (1 + Real.log (n + 1)) *
      (1 + Real.log (1 / ε))⌉₊

/-- **Simultaneous estimates of the common-neighbour sums** [CGKLPZ26, Lemma 4.6 and
Algorithm 8]: for `0 < v ≤ δ²`, one algorithm with a finite outcome type and an estimate map `z`,
both fixed before the input, uses `estimateBudget n |A| R v δ ε` queries, and on every input with
`|A ∩ M| ≤ R` whose rows `u ∈ A` all split (`RowSplit G A x δ v u`), it returns, except with
probability `ε`, an outcome whose estimates satisfy `|z_u − ∑_{w ∈ A ∩ M} c_uw| ≤ 26 δ` for every
`u ∈ A`. -/
theorem exists_estimateSums (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (R : ℝ)
    {v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) (hε0 : 0 < ε) :
    ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (z : O → V → ℝ)
      (P : (V → Bool) → O → ℝ),
      Realizes (id : (V → Bool) → V → Bool) (estimateBudget (Fintype.card V) A.card R v δ ε) P ∧
      ∀ x, ((A ∩ marked x).card : ℝ) ≤ R → (∀ u ∈ A, RowSplit G A x δ v u) →
        1 - ε ≤ ∑ o, if ∀ u ∈ A, |z o u - coefSum G u (A ∩ marked x)| ≤ 26 * δ then P x o
          else 0 := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
