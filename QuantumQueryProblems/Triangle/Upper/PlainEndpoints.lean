import QuantumQueryProblems.Triangle.Upper.Main
import QuantumQueryComplexity.Quantum.PlainSimulation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The triangle upper bound in the standard XOR model

The endpoints of `Upper.Main` read a graph through `Sym2 (Fin N)`, diagonal pairs included (they
read `0`), with the library's XOR oracle (idle query index, blank answer). Here both algorithms
are restated in the library's standard model (`QuantumQueryComplexity.Quantum.PlainOracle`): the
query register ranges over the **pairs of distinct vertices** (`OffDiag N`), the answer register is
a bit, and a query maps `|e, b, w⟩` to `|e, b ⊕ [e ∈ E(G)], w⟩`.

The XOR-model algorithm is restricted from `Sym2 (Fin N)` to the distinct pairs, each diagonal pair
being a known zero (`QAlg.restrictIdx`), and simulated in the standard model with the same query
count (`QAlg.toPlain`), parking the query register at the pair `{0, 1}`; this needs `N ≥ 2`. The
simulation preserves the probability of every output (`Plain.qProb_toPlain_state`), hence the
success probability for a relation even when a graph has several triangles. The finder is first
simulated by XOR queries at twice the count (`QAlg.simToXor`).

* `detection_upper_plain`: at most `K_D N^{5/4}` standard queries, correct with probability at
  least `2/3` on every graph.
* `finding_upper_plain`: at most `2 K_F N^{5/4}` standard queries, a triangle with probability at
  least `2/3` on every graph containing one.
-/

namespace QuantumQueryProblems.Triangle.Plain

open QuantumQueryComplexity QuantumQueryComplexity.Plain Finset Lower Upper

/-- **The pairs of distinct vertices** of `Fin N`: the index type of the standard adjacency
oracle. -/
abbrev OffDiag (N : ℕ) : Type := {e : Sym2 (Fin N) // ¬ e.IsDiag}

/-- **The standard adjacency read**: the bit of the pair `{u, v}` of distinct vertices is `1` iff
`uv` is an edge. -/
noncomputable def offRead {N : ℕ} (G : SimpleGraph (Fin N)) : OffDiag N → Bool :=
  fun e => adjRead G e.1

/-- A pair of distinct vertices, for `N ≥ 2`. -/
private def offDiagPoint {N : ℕ} (hN : 2 ≤ N) : OffDiag N :=
  ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Sym2.mk_isDiag_iff, Fin.ext_iff]⟩

/-- **The restriction to the distinct pairs**: a diagonal pair is a known zero. -/
private noncomputable def offIdx {N : ℕ} (e : Sym2 (Fin N)) : Option (OffDiag N) :=
  if h : e.IsDiag then none else some ⟨e, h⟩

/-- The library read is the standard read padded with zeros on the diagonal. -/
private lemma padRead_offIdx {N : ℕ} (G : SimpleGraph (Fin N)) :
    padRead offIdx (offRead G) = adjRead G := by
  funext e
  by_cases h : e.IsDiag
  · have he : e ∉ G.edgeSet := fun he => G.not_isDiag_of_mem_edgeSet he h
    simp [padRead, offIdx, h, adjRead, he]
  · simp [padRead, offIdx, h, offRead]

/-- **The standard simulation preserves relational success**: after `t` queries, `B.toPlain i₀`
announces a good output with the probability with which `B` does after `t` XOR queries. -/
private lemma goodProb_toPlain_state {κ O W : Type} [Fintype κ] [DecidableEq κ] [Fintype O]
    [DecidableEq O] [Fintype W] [DecidableEq W] (B : QAlg κ Bool O W) (i₀ : κ)
    (Good : O → Prop) [DecidablePred Good] (a : κ → Bool) (t : ℕ) :
    goodProb (B.toPlain i₀).readout Good ((B.toPlain i₀).state a t)
      = goodProb B.readout Good (xorState B a t) := by
  rw [goodProb_eq_sum, goodProb_eq_sum]
  simp only [qProb_toPlain_state]

/-- **The restriction to the distinct pairs preserves relational success.** -/
private lemma xorSuccessProbOn_restrictIdx_offIdx {N : ℕ} {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool O W) (t : ℕ) (Good : SimpleGraph (Fin N) → O → Prop)
    [∀ G, DecidablePred (Good G)] (G : SimpleGraph (Fin N)) :
    xorSuccessProbOn (A.restrictIdx offIdx) t offRead Good G
      = xorSuccessProbOn A t adjRead Good G := by
  have h := xorSuccessProbOn_restrictIdx A offIdx t offRead Good G
  simp only [padRead_offIdx] at h
  exact h

/-- **Triangle detection in the standard model.** For `N ≥ 2`, some algorithm on a finite
workspace decides, on every `N`-vertex graph, whether it contains a triangle, correctly with
probability at least `2/3`, using at most `K_D N^{5/4}` standard XOR queries to the pairs of
distinct vertices, `K_D = 16793600`. -/
theorem detection_upper_plain {N : ℕ} (hN : 2 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : PAlg (OffDiag N) Bool W) (t : ℕ),
      (t : ℝ) ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N),
        2 / 3 ≤ goodProb A.readout (fun b => IsDetectOut G b) (A.state (offRead G) t) := by
  obtain ⟨W, hW, hW', A, t, ht, hA⟩ := detection_upper N
  refine ⟨_, _, _, (A.restrictIdx offIdx).toPlain (offDiagPoint hN), t, ht, fun G => ?_⟩
  rw [goodProb_toPlain_state]
  exact (hA G).trans_eq (xorSuccessProbOn_restrictIdx_offIdx A t _ G).symm

/-- **Triangle finding in the standard model.** For `N ≥ 2`, some algorithm on a finite workspace
returns three pairwise adjacent vertices with probability at least `2/3` on every `N`-vertex graph
containing a triangle, using at most `2 K_F N^{5/4}` standard XOR queries to the pairs of distinct
vertices, `K_F = 10¹¹ K_D + 1200`. -/
theorem finding_upper_plain {N : ℕ} (hN : 2 ≤ N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : PAlg (OffDiag N) (Fin N × Fin N × Fin N) W) (t : ℕ),
      (t : ℝ) ≤ 2 * findUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ goodProb A.readout (fun o => IsTriangleOut G o) (A.state (offRead G) t) := by
  obtain ⟨W, hW, hW', A, q, hq, hA⟩ := finding_upper (N := N) (by omega)
  refine ⟨_, _, _, ((A.simToXor q).restrictIdx offIdx).toPlain (offDiagPoint hN), 2 * q, ?_,
    fun G hG => ?_⟩
  · push_cast
    linarith
  · rw [goodProb_toPlain_state]
    refine (hA G hG).trans_eq ?_
    rw [← xorSuccessProbOn_simToXor, ← xorSuccessProbOn_restrictIdx_offIdx]
    rfl

end QuantumQueryProblems.Triangle.Plain
