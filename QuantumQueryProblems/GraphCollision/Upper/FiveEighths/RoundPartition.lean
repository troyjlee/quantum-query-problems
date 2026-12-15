import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RoundPartitionMerge

/-!
# One full round of the graph collision algorithm

Partition the known graph into almost regular pieces. Run the supplied
piece procedures on their incident labels. Merge the two types of children
separately. The cost and error increase by at most the number of pieces.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {P U W ε : ℝ} {q : ℕ}

/-- Each piece is a subgraph of the original graph. -/
theorem partition_piece_le {E : ι → Finset (Sym2 V)}
    (he : univ.biUnion E = G.edgeFinset) (i : ι) : edgeGraph (E i) ≤ G := by
  intro u v e
  have huv : s(u,v) ∈ E i :=
    (SimpleGraph.fromEdgeSet_adj (E i : Set (Sym2 V))).mp e |>.1
  apply (G.mem_edgeSet).mp
  apply SimpleGraph.mem_edgeFinset.mp
  rw [← he]
  exact mem_biUnion.mpr ⟨i, mem_univ _, huv⟩

/-- A piece in a partition of an edge finset has no diagonal pairs,
so taking its graph preserves the edge list exactly. -/
theorem partition_piece_edges {E : ι → Finset (Sym2 V)}
    (he : univ.biUnion E = G.edgeFinset) (i : ι) : (edgeGraph (E i)).edgeFinset = E i := by
  ext e
  have hsub (h : e ∈ E i) : e ∈ G.edgeSet := by
    apply SimpleGraph.mem_edgeFinset.mp
    rw [← he]
    exact mem_biUnion.mpr ⟨i, mem_univ _, h⟩
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, edgeGraph,
      SimpleGraph.fromEdgeSet_adj]
    exact ⟨And.left, fun h => ⟨h, G.ne_of_adj ((G.mem_edgeSet).mp (hsub h))⟩⟩

/-- Recover the input graph as the supremum of its piece graphs. -/
theorem partition_sup_eq {E : ι → Finset (Sym2 V)}
    (he : univ.biUnion E = G.edgeFinset) :
    univ.sup (fun i => edgeGraph (E i)) = G := by
  apply le_antisymm (Finset.sup_le fun i _ => partition_piece_le he i)
  intro u v e
  have huv : s(u,v) ∈ G.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ((G.mem_edgeSet).mpr e)
  rw [← he] at huv
  obtain ⟨i, hi, hm⟩ := mem_biUnion.mp huv
  exact (Finset.le_sup (f := fun i => edgeGraph (E i)) hi)
    ((SimpleGraph.fromEdgeSet_adj (E i : Set (Sym2 V))).mpr ⟨hm, G.ne_of_adj e⟩)

open Classical in
/-- Lift the one-piece procedure over a full partition. The input graph
may have arbitrary isolated labels. The assumption on P gives a uniform
bound for the accumulated child volumes and error. -/
theorem roundPartition (s : Sides G A B)
    (hp : (partCount (Fintype.card V) : ℝ) ≤ P) (_hp1 : 1 ≤ P)
    (hu : 0 ≤ U) (hw : 0 ≤ W) (he : 0 ≤ ε)
    (piece : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G →
      0 < H.edgeFinset.card → ∀ dA dB,
      IsPiece H A B (partGamma (Fintype.card V)) dA dB →
      Procedure q ε (StepInput H (pieceSide H A) (pieceSide H B) U W)
        (StepGood H (pieceSide H A) (pieceSide H B) P U W 1)) :
    Procedure (partCount (Fintype.card V) * q) (P * ε)
      (StepInput G A B U W) (StepGood G A B P U W P) := by
  obtain ⟨j, E, dA, dB, hj, hn, _, hE, hpieces⟩ :=
    exists_partition G A B s.disj s.bip
  let F := fun i => edgeGraph (E i)
  have htest (i : Fin j) (_ : i ∈ univ) :
      Procedure q ε (StepInput G A B U W) (PartialRound G (F i) A B P U W 1) := by
    have hsub := partition_piece_le hE i
    have hne : 0 < (edgeGraph (E i)).edgeFinset.card := by
      rw [partition_piece_edges hE i]
      exact card_pos.mpr (hn i)
    exact procedure_partialRound hsub he
      (piece _ hsub hne (dA i) (dB i) (hpieces i))
  have hall := procedure_roundSup univ F he htest
  have hg : univ.sup F = G := partition_sup_eq hE
  rw [hg, card_univ, Fintype.card_fin] at hall
  have hj' : (j : ℝ) ≤ P := (Nat.cast_le.mpr hj).trans hp
  refine hall.weaken (fun _ => id) ?_ (Nat.mul_le_mul_right _ hj)
    (mul_le_mul_of_nonneg_right hj' he)
  exact fun _ _ o ho => ((partialRound_self o).mp ho).weaken hu hw hj'

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
