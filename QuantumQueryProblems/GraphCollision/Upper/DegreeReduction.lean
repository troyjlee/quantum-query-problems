import QuantumQueryProblems.GraphCollision.Upper.MarkedSampling
import QuantumQueryProblems.GraphCollision.Upper.FewMarked

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Degree reduction

[CGKLPZ26, Lemma 4.2 and Algorithm 6]. The known graph `G` on `n` vertices and a degree bound
`d ≥ 1`. The routine either reports a collision (`none`) or returns a vertex set `D` whose
residual graph `isolate G D` has **maximum degree at most `d` on every execution**
(`exists_capDegrees`). Using

    capDegreesBudget n d ε = ⌈10¹⁴ n^{3/4} / d^{1/4} (1 + ln(n + 1))³ (1 + ln(1/ε))⌉

queries on every execution:
* on a positive input, a collision is reported or survives in the residual graph, except with
  probability `ε`;
* on a negative input, a collision is reported with probability at most `ε`.

Construction (for `d < n` and `ε < 1`; otherwise no query is needed). Let
`k = ⌈(n/d)^{3/2}⌉`, and let `T` be the least `t` with `n/2^t ≤ 4k`. For `i < T`, with
`R_i = n/2^i`, `H_i = highDegree G_i d` and threshold `θ_i = R_i d/(8n)`, run
`exists_sampleNbr G_i H_i R_i` with error `ε/(2T)`, stop on a reported collision, and otherwise
continue with `G_{i+1} = isolate G_i D_i`. Finally run the few-marked test (Lemma 2.9,
`exists_fewMarkedTest`) with count bound `4k` and error `ε/2` on the edges of `G_T` at
`H_T = highDegree G_T d` (`H_T` covers them), report a collision if it accepts, and otherwise
return the residual graph `isolate G_T H_T`. Every vertex of `H_T` is isolated there and every
other vertex already had degree at most `d`, so the degree bound holds on every execution.

**The invariant** `|M ∩ H_i| ≤ R_i`: it holds for `i = 0`. If every vertex of `G_{i+1}` has at most
`θ_i` marked neighbours in `H_i`, counting in two ways (`card_highDegree_marked_le`, with
`H_{i+1} ⊆ H_i`) gives `d |M ∩ H_{i+1}| ≤ n θ_i = R_i d/8`, so `|M ∩ H_{i+1}| ≤ R_{i+1}`. On a
negative input the final test then has its promise `|M ∩ H_T| ≤ R_T ≤ 4k`.

**Budget.** Call `i` costs `O(√n + √(n R_i)/θ_i) = O(√n + n 2^{i/2}/d)`; the second terms
grow geometrically and sum to `O(n^{3/2}/(d√k)) = O(n^{3/4}/d^{1/4})`, `T√n` is
`O(log n · n^{3/4}/d^{1/4})`, and the final test costs `O(√n (1 + 4k)^{1/6}) = O(n^{3/4}/d^{1/4})`.

**Change from the paper.** Algorithm 6 aborts with **No** when a global budget is exceeded. Here
every call has a fixed budget, because the sampling routine takes the invariant's bound `R_i` as
its declared count bound (`exists_sampleNbr`), so the stated budget holds on every execution and
no cutoff is needed.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The high-degree vertices** `H = {u : deg_G u > d}`. -/
def highDegree (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Finset V :=
  univ.filter fun u => d < G.degree u

/-- **Counting in two ways** [CGKLPZ26, proof of Lemma 4.2]: if every vertex of `G'` has at
most `θ` marked neighbours in `H`, and every vertex of degree more than `d` in `G'` lies in `H`,
then `d · |M ∩ H'| ≤ n θ` for `H' = highDegree G' d`. -/
theorem card_highDegree_marked_le (G' : SimpleGraph V) [DecidableRel G'.Adj] (H : Finset V)
    (x : V → Bool) (d : ℕ) {θ : ℝ} (hθ : NbrBounded G' H x θ) (hH : highDegree G' d ⊆ H) :
    (d : ℝ) * (highDegree G' d ∩ marked x).card ≤ Fintype.card V * θ := by
  sorry

/-- **The degree-reduction budget** for `n` vertices, degree bound `d` and error `ε`:
`⌈10¹⁴ n^{3/4} / d^{1/4} (1 + ln(n + 1))³ (1 + ln(1/ε))⌉`. -/
noncomputable def capDegreesBudget (n d : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 14 * (n : ℝ) ^ ((3 : ℝ) / 4) / (d : ℝ) ^ ((1 : ℝ) / 4) * (1 + Real.log (n + 1)) ^ 3 *
      (1 + Real.log (1 / ε))⌉₊

open Classical in
/-- **Degree reduction** [CGKLPZ26, Lemma 4.2 and Algorithm 6]: `none` reports a collision,
`some D` returns the residual graph `isolate G D`. With the fixed budget
`capDegreesBudget n d ε`: every returned residual graph has maximum degree at most `d`; on a
positive input a collision is reported or survives, except with probability `ε`; on a negative
input a collision is reported with probability at most `ε`. -/
theorem exists_capDegrees (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (capDegreesBudget (Fintype.card V) d ε) P ∧
      (∀ x D, P x (some D) ≠ 0 → ∀ v, (isolate G D).degree v ≤ d) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ¬ HasCollision G x → P x none ≤ ε := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
