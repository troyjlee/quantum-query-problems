import QuantumQueryProblems.GraphCollision.Upper.VolumeReduction
import QuantumQueryProblems.GraphCollision.Upper.DegreeReduction
import QuantumQueryProblems.GraphCollision.Reductions
import QuantumQueryComplexity.Quantum.IndexCopy
import QuantumQueryComplexity.Quantum.Simulation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 1.1: graph collision with `Õ(n^{11/17})` queries

[CGKLPZ26, Theorem 1.1 and its proof, Section 4.3]. For every known graph `G` on a finite vertex
type with `n = |V|` vertices and every error `ε > 0`, one algorithm with

    upperBudget n ε = ⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉

value queries decides graph collision with error at most `ε` on every input (`exists_upper`,
`theorem_1_1`). Corollaries: the bounded-error query complexity is at most `upperBudget n (1/3)`,
hence at most `3·10³⁹ n^{11/17} (1 + ln(n + 1))²⁰` (`theorem_1_1_boundedErrorQQuery`,
`theorem_1_1_real`); in the XOR oracle model, twice the budget (`theorem_1_1_xor`,
`theorem_1_1_xorQQuery`); and for each `a : ℕ`, error `n^{-a}` with
`highProbBudget n a = ⌈10³⁹ (a + 1) n^{11/17} (1 + ln(n + 1))²¹⌉` queries
(`theorem_1_1_high_probability`, the paper's "with high probability").

The algorithm, with `d = ⌈n^{7/17}⌉` and error `ε/2` for each stage:
1. degree reduction (Lemma 4.2, `exists_capDegrees`): report a collision, or return `D` with every
   degree of `isolate G D` at most `d` on every outcome of positive probability;
2. on the residual graph `H = isolate G (D ∪ highDegree (isolate G D) d)` (which is `isolate G D`
   on those outcomes, and has every degree at most `d` on every outcome), run the low-degree
   algorithm (Lemma 4.8, `exists_lowDegree`) on the bipartite double cover of `H` (Lemma 2.3,
   `doubleCover`), on `2n` labels, with the copied input `(v, b) ↦ x v`; each query to the copied
   input is one query to `x` (`Realizes.reindex`).

Cost. `capDegreesBudget n d (ε/2) ≤ 10¹⁴ n^{3/4} d^{-1/4} L³ (1 + ln(2/ε)) + 1` with
`n^{3/4} d^{-1/4} ≤ n^{11/17}`, and `lowDegBudget (2n) d (ε/2) ≤ 10³² T (1 + ln(2n + 1))²⁰
(1 + ln(2/ε)) + 1` with `T = max((2n)^{13/22} d^{3/22}, (2n)^{1/2} d^{1/3}) ≤ 1.8 n^{11/17}` (from
`d ≤ 2 n^{7/17}`: `13/22 + (7/17)(3/22) = 11/17` and `1/2 + (7/17)/3 = 65/102 < 11/17`); with
`1 + ln(2n + 1) ≤ 2 (1 + ln(n + 1))` and `1 + ln(2/ε) ≤ 1.7 (1 + ln(1/ε))` for `ε < 1`, the sum is
below `3.21·10³⁸ n^{11/17} L²⁰ (1 + ln(1/ε)) + 2 ≤ upperBudget n ε`.

Correctness. On a positive input, degree reduction reports or keeps a collision in `isolate G D`
(on its support `H = isolate G D`), and the double cover has a collision of the copied input
(`hasCollision_doubleCover_iff`), which the low-degree algorithm accepts; on a negative input
degree reduction reports with probability at most `ε/2`, and `H ≤ G` has no collision. Each stage
errs with probability at most `ε/2`.

**Changes from the paper.** (1) High probability comes from the error parameter (every subroutine
costs `1 + ln(1/ε)`), not from `O(log n)` repetitions with a majority vote. (2) No separate case for
bounded `n`: the bound holds for every `n` with one constant (for `n ≤ 1` there is no edge). (3) The
graph is on any finite vertex type, not only `Fin n`. (4) Error `ε/2` per stage (the paper uses
`1/6` each for total error `1/3`). (5) Explicit constants: `10³⁹`, `(1 + ln(n + 1))²⁰` (the paper's
`Õ`); `L = 1 + ln(n + 1)` instead of `1 + log(2n)`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The query budget of Theorem 1.1** for `n` vertices and error `ε`:
`⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉`. -/
noncomputable def upperBudget (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
      (1 + Real.log (1 / ε))⌉₊

/-- **The high-probability budget** for `n` vertices and error `n^{-a}`:
`⌈10³⁹ (a + 1) n^{11/17} (1 + ln(n + 1))²¹⌉`. -/
noncomputable def highProbBudget (n a : ℕ) : ℕ :=
  ⌈10 ^ 39 * (a + 1) * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 21⌉₊

/-- **Theorem 1.1** [CGKLPZ26], as an outcome law: for every known graph `G` and every `ε > 0`, one
algorithm with `upperBudget n ε` value queries accepts every positive input and rejects every
negative input, each with probability at least `1 − ε`. -/
theorem exists_upper (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (upperBudget (Fintype.card V) ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x) ε := by
  sorry

/-- **Theorem 1.1** [CGKLPZ26]: for every known graph `G` and every `ε > 0`, some algorithm on a
finite workspace computes graph collision on `G` with error at most `ε` in `upperBudget n ε` value
queries. -/
theorem theorem_1_1 (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (upperBudget (Fintype.card V) ε) id (graphCollision G) ε := by
  sorry

/-- **Theorem 1.1** [CGKLPZ26], query complexity: `Q₂(gc_G) ≤ upperBudget n (1/3)`. -/
theorem theorem_1_1_boundedErrorQQuery (G : SimpleGraph V) [DecidableRel G.Adj] :
    boundedErrorQQuery (graphCollision G) ≤ upperBudget (Fintype.card V) (1 / 3) := by
  sorry

/-- **Theorem 1.1** [CGKLPZ26], query complexity with an explicit constant:
`Q₂(gc_G) ≤ 3·10³⁹ n^{11/17} (1 + ln(n + 1))²⁰`. -/
theorem theorem_1_1_real (G : SimpleGraph V) [DecidableRel G.Adj] :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      3 * 10 ^ 39 * (Fintype.card V : ℝ) ^ ((11 : ℝ) / 17) *
        (1 + Real.log (Fintype.card V + 1)) ^ 20 := by
  sorry

/-- **Theorem 1.1** [CGKLPZ26], XOR oracle: `2 · upperBudget n ε` XOR queries suffice for error
`ε`. -/
theorem theorem_1_1_xor (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      XorComputesWithErrorOn A (2 * upperBudget (Fintype.card V) ε) id (graphCollision G) ε := by
  sorry

/-- **Theorem 1.1** [CGKLPZ26], XOR-oracle query complexity: at most `2 · upperBudget n (1/3)`. -/
theorem theorem_1_1_xorQQuery (G : SimpleGraph V) [DecidableRel G.Adj] :
    xorQQueryOn id (graphCollision G) (1 / 3) ≤ 2 * upperBudget (Fintype.card V) (1 / 3) := by
  sorry

/-- **Theorem 1.1 with high probability** [CGKLPZ26]: for each `a : ℕ`, some algorithm on a finite
workspace computes graph collision on `G` with error at most `n^{-a}` in `highProbBudget n a`
value queries. -/
theorem theorem_1_1_high_probability (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (highProbBudget (Fintype.card V) a) id (graphCollision G)
        ((Fintype.card V : ℝ) ^ (-(a : ℝ))) := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
