import QuantumQueryProblems.GraphCollision.Upper.CoverTest
import QuantumQueryProblems.GraphCollision.Upper.Estimation
import QuantumQueryProblems.GraphCollision.Upper.LeastSquares

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Piece reduction

[CGKLPZ26, Section 4.2: Lemma 4.4, and Lemma 4.7 with Algorithm 9]. `n = |V|`; `ln` is
`Real.log`; `Realizes id q P` is one algorithm, chosen before the input, with exactly `q`
value-oracle queries and outcome law `P`.

* `exists_sampleSides` (Lemma 4.4): marked-neighbourhood sampling (Lemma 4.1) on both sides `A`
  and `B` of a graph, with declared count bounds `R_A`, `R_B`, thresholds `θ_A`, `θ_B` and error
  `ε/2` each. A reported collision is always real; on a positive input a collision is reported or
  survives, except with probability `ε`; and if `|A ∩ M| ≤ R_A` and `|B ∩ M| ≤ R_B`, then, except
  with probability `ε`, a collision is reported or every vertex has at most `θ_A` marked
  neighbours in `A` and at most `θ_B` in `B` in the residual graph. (For a piece of Appendix C,
  `piece_bounds` supplies `R_A = a p`, `R_B = b p` with `p = min(1, γℓ/m)` when its marked volume
  is at most `ℓ`, on the original active side sets, before any deletion; deletions change neither
  those sets nor their marked counts.)
* `exists_reduceVolume` (Lemma 4.7): Algorithm 9 on a bipartite graph with disjoint sides `A`, `B`
  of sizes `a`, `b`, degrees at most `d_A ≥ 1`, `d_B ≥ 1`, and `m` edges, with parameters
  `p ≥ 0`, `θ_A, θ_B, δ, τ_A, τ_B, s_A, s_B > 0`, `v_A = 2 s_A θ_A d_A ≤ δ²`,
  `v_B = 2 s_B θ_B d_B ≤ δ²`. Its output is `none` (**Yes**) or an edge list `E' ⊆ E(G)`
  (the retained graph `edgeGraph E'`). With `reduceBudget` queries on **every** execution:
  on a positive input a collision is reported or survives in `edgeGraph E'`, except with
  probability `ε`; and on a negative input with `|A ∩ M| ≤ a p` and `|B ∩ M| ≤ b p`, except with
  probability `ε`, the routine returns some `E'` whose marked volume is at most
  `a τ_A + b τ_B + 4 √(26 a b p δ)`.

Algorithm 9 (each of its seven calls with error `ε/7`):
1. sample marked neighbourhoods on `A` (count bound `a p`, threshold `θ_A`) and on `B` (`b p`,
   `θ_B`) (Lemma 4.4 with total error `2ε/7`, so `ε/7` per side); report a collision if found;
2. extract dense regions for the rows of `A`, then of `B` (Lemma 4.5); report a collision if a
   test accepts;
3. estimate the common-neighbour sums of each side (Lemma 4.6, sharp budget, count bounds `a p`,
   `b p`, `v_A`, `v_B`), giving `|e_v| ≤ η = 26 δ` on `A ∪ B` on a good execution;
4. `S = psiMin` for `k_A = a p`, `k_B = b p` and `P = thresholdSet S A B τ_A τ_B` (Lemma 4.3);
5. test the edges with an endpoint outside `P` with the cover test (Lemma 2.7), cover `V \ P` and
   bound `⌊b_out⌋`, `b_out = 104 p δ (d_A b/τ_A² + d_B a/τ_B²)` (`reduceCover`: Lemma 4.3's outside
   cover bound with `η = 26 δ`); report a collision if it accepts;
6. return the edges of `G[P]` (the current graph with every vertex outside `P` isolated).

**Changes from the paper.** (1) **No timeout.** The paper returns **Yes** when a global budget is
exceeded, because its cost bound holds only on good negative executions within the count bounds.
Here every call has a fixed budget on every execution (declared count bounds in Lemmas 4.1 and
4.6, known data in Lemma 4.5, a declared volume bound in Lemma 2.7, a cover of size at most `n`),
so the budget, `reduceBudget`, holds on every execution and no cutoff is needed; acceptance on
positive inputs needs no count bound. (2) Ambient size `n` in two local budgets, a chosen weaker
form: the sampling terms carry `√n` (Lemma 4.1 on the whole vertex type) instead of `√(a + b)`,
and the cover test is padded to a cover of size `n` (`coverBudget n n …`) instead of `|V \ P|`.
In Lemma 4.8 every piece cost is compared with `t ≥ √n`, which absorbs both. (3) Explicit
constants: `η = 26 δ`, `c_0 = 104`, error `ε/7` per call.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Lemma 4.6 with the sharp budget

Stated here for review; its proof reuses the private machinery of `Upper/Estimation.lean`, so the
proof loop moves `sharpEstimateBudget` and `exists_estimateSums_sharp` there, unchanged. -/

/-- **The sharp estimation budget** [CGKLPZ26, (4.3) as used in Lemmas 4.7–4.8]:
`⌈10⁵ (√a + √(a R) v/δ²) (1 + ln(n + 1)) (1 + ln(1/ε))⌉`. Since `v ≤ δ²`,
`√(a R) v/δ² ≤ √(a R v/δ²)`, so it is at most `estimateBudget`; Lemma 4.8 needs the sharp form. -/
noncomputable def sharpEstimateBudget (n a : ℕ) (R v δ ε : ℝ) : ℕ :=
  ⌈10 ^ 5 * (Real.sqrt a + Real.sqrt (a * R) * v / δ ^ 2) * (1 + Real.log (n + 1)) *
      (1 + Real.log (1 / ε))⌉₊

/-- **Simultaneous estimates with the sharp budget** [CGKLPZ26, Lemma 4.6 with (4.3) as used in
Lemma 4.7]: `exists_estimateSums` with `sharpEstimateBudget n |A| R v δ ε` queries. The sampling
cost `((2j + 1) h) √(a/r̂)` with `h = ⌈24 r̂ v/δ²⌉ + 1` is at most
`(2j + 1)(24 √(2 a R) v/δ² + 2 √a)` for `0 < r̂ ≤ 2R`. -/
theorem exists_estimateSums_sharp (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (R : ℝ) {v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) (hε0 : 0 < ε) :
    ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (z : O → V → ℝ)
      (P : (V → Bool) → O → ℝ),
      Realizes (id : (V → Bool) → V → Bool)
        (sharpEstimateBudget (Fintype.card V) A.card R v δ ε) P ∧
      ∀ x, ((A ∩ marked x).card : ℝ) ≤ R → (∀ u ∈ A, RowSplit G A x δ v u) →
        1 - ε ≤ ∑ o, if ∀ u ∈ A, |z o u - coefSum G u (A ∩ marked x)| ≤ 26 * δ then P x o
          else 0 := by
  sorry

/-- **The outside-cover bound** of Algorithm 9 [CGKLPZ26, Lemmas 4.3 and 4.7]:
`b_out = 104 p δ (d_A b/τ_A² + d_B a/τ_B²)` (Lemma 4.3's `4 p η (…)` with `η = 26 δ`). -/
noncomputable def reduceCover (a b dA dB : ℕ) (p δ τA τB : ℝ) : ℝ :=
  104 * p * δ * (dA * b / τA ^ 2 + dB * a / τB ^ 2)

/-- **The budget of Algorithm 9** [CGKLPZ26, Lemma 4.7]: the sum of its seven calls with error
`ε/7` each — sampling on both sides (count bounds `a p`, `b p`), extraction on both sides,
estimation on both sides (sharp budget, `v_A = 2 s_A θ_A d_A`, `v_B = 2 s_B θ_B d_B`), and the
cover test with a cover of size at most `n` and bound `⌊b_out⌋`. -/
noncomputable def reduceBudget (n a b m dA dB : ℕ) (p θA θB δ τA τB sA sB ε : ℝ) : ℕ :=
  sampleNbrBudget n a (a * p) θA (ε / 7) + sampleNbrBudget n b (b * p) θB (ε / 7) +
    extractBudget n m sA θA θB dA δ (ε / 7) + extractBudget n m sB θB θA dB δ (ε / 7) +
    sharpEstimateBudget n a (a * p) (2 * sA * θA * dA) δ (ε / 7) +
    sharpEstimateBudget n b (b * p) (2 * sB * θB * dB) δ (ε / 7) +
    coverBudget n n ⌊reduceCover a b dA dB p δ τA τB⌋₊ (ε / 7)

open Classical in
/-- **Sampling on both sides** [CGKLPZ26, Lemma 4.4]: Lemma 4.1 on `A` (count bound `R_A`,
threshold `θ_A`) and then on `B` (`R_B`, `θ_B`), each with error `ε/2`; `none` reports a
collision, `some D` returns the residual graph `isolate G D`. A reported collision is real; on a
positive input a collision is reported or survives, except with probability `ε`; and if
`|A ∩ M| ≤ R_A` and `|B ∩ M| ≤ R_B`, then, except with probability `ε`, a collision is reported or
every vertex has at most `θ_A` marked neighbours in `A` and at most `θ_B` in `B`. -/
theorem exists_sampleSides (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (RA RB : ℝ) {θA θB ε : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (sampleNbrBudget (Fintype.card V) A.card RA θA (ε / 2) +
          sampleNbrBudget (Fintype.card V) B.card RB θB (ε / 2)) P ∧
      (∀ x, ¬ HasCollision G x → P x none = 0) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ((A ∩ marked x).card : ℝ) ≤ RA → ((B ∩ marked x).card : ℝ) ≤ RB →
        1 - ε ≤ P x none + ∑ D, if NbrBounded (isolate G D) A x θA ∧
          NbrBounded (isolate G D) B x θB then P x (some D) else 0 := by
  sorry

open Classical in
/-- **Piece reduction** [CGKLPZ26, Lemma 4.7 and Algorithm 9]: on a bipartite graph with disjoint
sides `A`, `B`, degrees at most `d_A ≥ 1`, `d_B ≥ 1`, and parameters with `v_A, v_B ≤ δ²`, one
algorithm with `reduceBudget n |A| |B| |E(G)| d_A d_B p θ_A θ_B δ τ_A τ_B s_A s_B ε` queries on
every execution returns `none` (**Yes**) or an edge list `E' ⊆ E(G)`; on a positive input a
collision is reported or survives in `edgeGraph E'`, except with probability `ε`; and on a
negative input with `|A ∩ M| ≤ |A| p` and `|B ∩ M| ≤ |B| p`, except with probability `ε`, it
returns an edge list of marked volume at most `|A| τ_A + |B| τ_B + 4 √(26 |A| |B| p δ)`. -/
theorem exists_reduceVolume (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {dA dB : ℕ} (hdA1 : 1 ≤ dA) (hdB1 : 1 ≤ dB) (hdA : ∀ v ∈ A, G.degree v ≤ dA)
    (hdB : ∀ v ∈ B, G.degree v ≤ dB) {p θA θB δ τA τB sA sB ε : ℝ} (hp : 0 ≤ p)
    (hθA : 0 < θA) (hθB : 0 < θB) (hδ : 0 < δ) (hτA : 0 < τA) (hτB : 0 < τB) (hsA : 0 < sA)
    (hsB : 0 < sB) (hvA : 2 * sA * θA * dA ≤ δ ^ 2) (hvB : 2 * sB * θB * dB ≤ δ ^ 2)
    (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Option (Finset (Sym2 V)) → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (reduceBudget (Fintype.card V) A.card B.card G.edgeFinset.card dA dB p θA θB δ τA τB sA
          sB ε) P ∧
      (∀ x E', P x (some E') ≠ 0 → E' ⊆ G.edgeFinset) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ E', if HasCollision (edgeGraph E') x then P x (some E') else 0) ∧
      ∀ x, ¬ HasCollision G x → ((A ∩ marked x).card : ℝ) ≤ A.card * p →
        ((B ∩ marked x).card : ℝ) ≤ B.card * p →
        1 - ε ≤ ∑ E', if (markedVol (edgeGraph E') univ x : ℝ) ≤
          A.card * τA + B.card * τB + 4 * Real.sqrt (26 * A.card * B.card * p * δ)
          then P x (some E') else 0 := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
