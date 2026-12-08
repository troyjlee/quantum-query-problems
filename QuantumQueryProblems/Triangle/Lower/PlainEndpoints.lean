import QuantumQueryProblems.Triangle.Upper.PlainEndpoints
import QuantumQueryProblems.Triangle.Lower.Theorem51

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The triangle lower bounds in the standard XOR model

`Lower.theorem_5_1`, `Lower.theorem_1_1` and `Lower.detection_lower` bound algorithms in the
library's XOR model, with an idle index and a blank answer; in the last two the query register
ranges over `Sym2 (Fin N)`, diagonal pairs included. Here the three bounds are restated in the
library's standard model
(`QuantumQueryComplexity.Quantum.PlainOracle`): the query register ranges over the **pairs of
distinct vertices** (`OffDiag N`), the answer register is a bit, and a query maps `|e, b, w⟩` to
`|e, b ⊕ [e ∈ E(G)], w⟩`. The index type `OffDiag N` and the read `offRead` are those of the
upper bound (`Upper.PlainEndpoints`). In Theorem 5.1 the query register ranges over the edges of
the host graph, as in the XOR form.

A standard-model algorithm is a library XOR-model algorithm on the same workspace with the same
output distribution after every number of queries (`Plain.PAlg.toXor`, `qProb_toXor_state`);
this alone gives Theorem 5.1. For Theorem 1.1 and detection, its queries to `OffDiag N` are then
extended to `Sym2 (Fin N)` (`QAlg.restrictIdx`) along the inclusion of the distinct pairs: the
extended algorithm never queries a diagonal pair and reads on `adjRead G` exactly what the
original reads on `offRead G`. Both steps keep the query count, so the constants are those of the
XOR model.

* `theorem_5_1_plain`: Cornelissen–Gilani–Zhou, Theorem 5.1, with `C₀ = 1` and `C₁ = 2200`.
* `theorem_1_1_plain`: Cornelissen–Gilani–Zhou, Theorem 1.1, `N^{13/12}/50000 ≤ t`.
* `detection_lower_plain`: triangle detection, `N^{13/12}/(2·10¹⁶) ≤ t`.
-/

namespace QuantumQueryProblems.Triangle.Plain

open QuantumQueryComplexity QuantumQueryComplexity.Plain Lower

/-- **The embedding preserves relational success**: after `t` queries on input `a`, `A.toXor`
announces a good output with the probability with which `A` does. -/
private lemma goodProb_toXor_state {ι O W : Type} [Fintype ι] [DecidableEq ι] [Fintype O]
    [DecidableEq O] [Fintype W] [DecidableEq W] (A : PAlg ι O W) (Good : O → Prop)
    [DecidablePred Good] (a : ι → Bool) (t : ℕ) :
    goodProb A.toXor.readout Good (xorState A.toXor a t)
      = goodProb A.readout Good (A.state a t) := by
  rw [goodProb_eq_sum, goodProb_eq_sum]
  simp only [qProb_toXor_state]

/-- **From the standard model to the XOR model on `Sym2 (Fin N)`**: the extension of `A.toXor`
along the inclusion of the distinct pairs succeeds on `adjRead G` with the probability with which
`A` succeeds on `offRead G`, for every relation. -/
lemma xorSuccessProbOn_toXor_restrictIdx {N : ℕ} {O W : Type} [Fintype O] [DecidableEq O]
    [Fintype W] [DecidableEq W] (A : PAlg (OffDiag N) O W) (t : ℕ)
    (Good : SimpleGraph (Fin N) → O → Prop) [∀ G, DecidablePred (Good G)]
    (G : SimpleGraph (Fin N)) :
    xorSuccessProbOn (A.toXor.restrictIdx fun e : OffDiag N => some e.1) t adjRead Good G
      = goodProb A.readout (Good G) (A.state (offRead G) t) := by
  rw [xorSuccessProbOn_restrictIdx, xorSuccessProbOn]
  exact goodProb_toXor_state A (Good G) (offRead G) t

/-- **[CGZ] Theorem 5.1 in the standard model.** For a host graph `G` with at least one triangle
and a density `p` with `p ≤ 1/(10√Δ)` and `log(2m) ≤ Δp`, every algorithm on any finite workspace
making `t` standard XOR queries to the edges of `G` has average success `σ` under the planted
distribution `μ⁺ = posMix G q` with `√σ ≤ 2200 (t + 3) Δ^{1/3} / (√M p^{1/6})`. Success after `t`
queries on the input `y` labelled by the triangle `T` is outputting a triangle present in `y`
(`TriOut`). -/
theorem theorem_5_1_plain {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty (Tri G)] (q : Density)
    (hp : q.p ≤ 1 / (10 * Real.sqrt (G.maxDegree : ℝ)))
    (hlog : Real.log (2 * (G.edgeFinset.card : ℝ)) ≤ G.maxDegree * q.p)
    {W : Type} [Fintype W] [DecidableEq W] (A : PAlg (Coord G) (V × V × V) W) (t : ℕ) :
    Real.sqrt (∑ ty, (posMix G q).mass ty *
        goodProb A.readout (fun o => TriOut G ty.2 o) (A.state ty.2 t))
      ≤ 2200 * ((t : ℝ) + 3) * (G.maxDegree : ℝ) ^ ((1 : ℝ) / 3)
          / (Real.sqrt (Fintype.card (Tri G) : ℝ) * q.p ^ ((1 : ℝ) / 6)) := by
  have h := theorem_5_1 G q hp hlog A.toXor t
  simp only [FinDist.avgXorSuccessProb, xorSuccessProbOn, goodProb_toXor_state] at h
  exact h

/-- **[CGZ] Theorem 1.1 in the standard model.** For `N ≥ 3·10⁸`, an algorithm on any finite
workspace making `t` standard XOR queries to the pairs of distinct vertices, that outputs a
triangle with probability at least `2/3` on every `N`-vertex graph containing one, has
`N^{13/12}/50000 ≤ t`. Nothing is assumed on triangle-free graphs. -/
theorem theorem_1_1_plain {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ goodProb A.readout (fun o => IsTriangleOut G o) (A.state (offRead G) t)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ≤ t :=
  theorem_1_1 hN _ t fun G hG => (hA G hG).trans_eq
    (xorSuccessProbOn_toXor_restrictIdx A t (fun G o => IsTriangleOut G o) G).symm

/-- **Triangle detection in the standard model.** For `N ≥ 3·10⁸`, an algorithm on any finite
workspace making `t` standard XOR queries to the pairs of distinct vertices, that says whether
the graph contains a triangle, correctly with probability at least `2/3` on every `N`-vertex
graph, has `N^{13/12}/(2·10¹⁶) ≤ t`. -/
theorem detection_lower_plain {N : ℕ} (hN : 300000000 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ goodProb A.readout (fun b => IsDetectOut G b) (A.state (offRead G) t)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t :=
  detection_lower hN _ t fun G => (hA G).trans_eq
    (xorSuccessProbOn_toXor_restrictIdx A t (fun G b => IsDetectOut G b) G).symm

end QuantumQueryProblems.Triangle.Plain
