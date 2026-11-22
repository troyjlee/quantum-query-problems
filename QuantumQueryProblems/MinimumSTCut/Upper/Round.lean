import QuantumQueryProblems.MinimumSTCut.Upper.MinorityCertificate

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# The deterministic acquisition round on a peeled exact graph

This theorem takes an accepted-gain certificate, not a presupposed cut or
minority-volume certificate. The spectral lemmas produce the former, while
this module assembles the coarse fold and the actual graph incidence bounds.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem coarsens_respects_parts {P Q : Partition V} (h : Coarsens Q P)
    (C : Finset V) (hC : C ∈ Q.parts) : Respects P C := by
  rw [respects_iff_pairwise]
  intro A hA u hu v hv
  obtain ⟨B, hB, hAB⟩ := h A hA
  have hBuv := Q.part_eq_of_mem hB (hAB hu)
  have hBvv := Q.part_eq_of_mem hB (hAB hv)
  rw [← Q.part_eq_iff_mem hC, ← Q.part_eq_iff_mem hC, hBuv, hBvv]

/-- The actual coarse partition produced by a one-pass fold over retained cuts. -/
noncomputable def roundCoarse (s t : V) (retained : Finset (Finset V))
    (r : ℚ) (hr : 0 < r) : Partition V :=
  coarseFold (t := ⌈r / 64⌉₊) (Nat.ceil_pos.mpr (by positivity))
    (terminalCoarse s t) retained.toList

theorem roundCoarse_respects_parts {old : Partition V} {s t : V}
    (hs : Respects old {s}) (ht : Respects old {t}) (retained : Finset (Finset V))
    (hlegal : ∀ S ∈ retained, Respects old S) {r : ℚ} (hr : 0 < r)
    (P : Finset V) (hP : P ∈ (roundCoarse s t retained r hr).parts) : Respects old P := by
  classical
  apply coarseFold_preserves (old := old) (P := terminalCoarse s t)
    (Nat.ceil_pos.mpr (by positivity : 0 < r / 64)) retained.toList ?_ ?_ P hP
  · exact coarsens_respects_parts (nextAtoms_coarsens (retained := ∅) old hs ht
      (by simp))
  · intro S hs
    exact hlegal S (mem_toList.mp hs)

theorem roundCoarse_small {s t : V} {retained : Finset (Finset V)} {r : ℚ} (hr : 0 < r)
    (P S : Finset V) (hP : P ∈ (roundCoarse s t retained r hr).parts)
    (hS : S ∈ retained) : 64 * ((minority P S).card : ℚ) < r := by
  have hstop := coarseFold_stable (P := terminalCoarse s t)
    (Nat.ceil_pos.mpr (by positivity : 0 < r / 64)) retained.toList S
    (mem_toList.mpr hS) P hP
  have hcard := minority_card_lt hstop
  have hg := (Nat.lt_ceil.mp hcard : ((minority P S).card : ℚ) < r / 64)
  linarith

/-- The one-round integer cap for actual graph records. Every mark lies in the
next partition boundary, belongs to the residual graph and carries a current
band's minimum weight. The only gain premise is the retained-move bound. -/
theorem graph_round_marks_le_cap (G : WGraph V) (B : EdgeBank V) (hB : B.ExactFor G)
    (old : Partition V) (s t : V) (hs : Respects old {s}) (ht : Respects old {t})
    (retained : Finset (Finset V)) (hlegal : ∀ S ∈ retained, Respects old S)
    {r K h : ℚ} (hr : 0 < r) (hrn : r ≤ Fintype.card V) (hK : 0 ≤ K) (hh : 0 < h)
    (hsCost : cutWeight G {s} ≤ K) (htCost : cutWeight G {t} ≤ K)
    (hcost : ∀ S ∈ retained, cutWeight G S ≤ 2 * K)
    (hmin : ∀ v, ∀ u ∈ G.nbrs v, 1 ≤ G.w v u)
    (hband : ∀ v, ∀ u ∈ residualNeighbors G B old v, r * G.w v u ≤ G.deg v)
    (hpeel : ∀ v, (residualNeighbors G B old v).Nonempty →
      3 * (knownNeighbors G B v).card < 2 * G.deg v)
    (hgain : ∀ P ∈ (roundCoarse s t retained r hr).parts, ∀ S ∈ retained,
      ∀ Y ⊆ minority P S, Respects old Y →
        cutWeight G S - cutWeight G (move S Y) ≤
          3 / 8 * (∑ v ∈ Y, residualDegree G B old v))
    (marks : Finset (Sym2 V)) {N : ℕ} (hslot : marks.card ≤ N)
    (hmark : ∀ e ∈ marks, e ∈ residualEdges G B old ∧
      (nextAtoms retained s t).part (recordEnds e).1 ≠
        (nextAtoms retained s t).part (recordEnds e).2)
    (hweight : ∀ e ∈ marks, h / (2 * r) ≤ G.wPair e) :
    marks.card ≤ min N ⌊2340 * Fintype.card V * K / h⌋₊ := by
  classical
  let P := roundCoarse s t retained r hr
  let u := fun e : Sym2 V => (recordEnds e).1
  let v := fun e : Sym2 V => (recordEnds e).2
  have hnon (e : Sym2 V) (he : e ∈ G.edges) : 0 ≤ G.wPair e := (mem_filter.mp he).2.le
  have hinit : coarseRecordWeight G.edges G.wPair u v (terminalCoarse s t) ≤ 2 * K := by
    have hi := terminalCoarse_weight_le G.edges G.wPair u v hnon s t
    rw [shoreRecordWeight_eq_cutWeight, shoreRecordWeight_eq_cutWeight] at hi
    linarith
  have hcoarse : coarseRecordWeight G.edges G.wPair u v P ≤ 130 * Fintype.card V * K / r :=
    coarseFold_weight_cap hr hrn hK (terminalCoarse s t) retained.toList
      G.edges G.wPair u v hnon hinit (fun S hS => by
        rw [shoreRecordWeight_eq_cutWeight]; exact hcost S (mem_toList.mp hS))
  refine round_marks_le_cap G.edges (residualEdges G B old) marks G.wPair u v
    (filter_subset _ _) hnon P retained s t ?_ ?_ hr hh hcoarse ?_ hmark hslot hweight
  · exact respects_earlier_shore _ _ _ (terminalCoarse_respects_source s t)
  · exact respects_earlier_shore _ _ _ (terminalCoarse_respects_sink s t)
  · intro A hA
    exact graph_minority_volume_certificate G B hB old A
      (roundCoarse_respects_parts hs ht retained hlegal hr A hA) retained hlegal hr
      (fun S hS => roundCoarse_small hr A S hA hS) hmin hband hpeel (hgain A hA)

end QuantumQueryProblems.MinimumSTCut.Upper
