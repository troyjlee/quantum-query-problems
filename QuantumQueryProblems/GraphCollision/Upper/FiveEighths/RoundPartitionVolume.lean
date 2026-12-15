import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Step

/-!
# Volume and support operations for the piece partition

Subadditivity suffices when merging children. No disjointness or agreement
between their selected vertex sets is needed.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} {A B : Finset V} {x : V → Bool}
variable {P U W c c' : ℝ}

/-- The marked volume is subadditive under graph union. -/
theorem volume_sup_le (F H : SimpleGraph V) (A : Finset V) (x : V → Bool) :
    volume (F ⊔ H) A x ≤ volume F A x + volume H A x := by
  classical
  rw [volume_eq, volume_eq, volume_eq, ← Nat.cast_add, Nat.cast_le]
  unfold markedVol
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  have hn : (F ⊔ H).neighborFinset v = F.neighborFinset v ∪ H.neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, mem_union, SimpleGraph.sup_adj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn,
    ← F.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  exact card_union_le _ _

/-- Subsets of the marked vertex cover cost no more than the whole cover. -/
theorem volume_side_mono (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B)
    (x : V → Bool) : volume G A x ≤ volume G B x := by
  classical
  rw [volume_eq, volume_eq, Nat.cast_le]
  exact sum_le_sum_of_subset (inter_subset_inter h (Subset.refl _))

/-- The volume of a subgraph of the piece has the same value when measured
on the full side or only at the labels incident with the piece. -/
theorem volume_pieceSide_eq [DecidableRel G.Adj] (le : H ≤ G)
    (A : Finset V) (x : V → Bool) :
    volume H (pieceSide G A) x = volume H A x := by
  classical
  rw [volume_eq, volume_eq]
  congr 1
  apply sum_subset (inter_subset_inter (filter_subset _ _) (Subset.refl _))
  intro v hv hn
  obtain ⟨hvA, hvM⟩ := mem_inter.mp hv
  have h0 : G.degree v = 0 := by
    by_contra h
    exact hn (mem_inter.mpr ⟨mem_filter.mpr ⟨hvA, h⟩, hvM⟩)
  exact Nat.eq_zero_of_le_zero ((SimpleGraph.degree_le_of_le le).trans_eq h0)

/-- Restrict the original sides to labels of positive degree. -/
theorem Sides.pieceSide [DecidableRel G.Adj] (s : Sides G A B) :
    Sides G (pieceSide G A) (pieceSide G B) := by
  refine ⟨s.disj.mono (filter_subset _ _) (filter_subset _ _), ?_⟩
  intro u v e
  have hu : G.degree u ≠ 0 := ((G.degree_pos_iff_exists_adj u).mpr ⟨v, e⟩).ne'
  have hv : G.degree v ≠ 0 := ((G.degree_pos_iff_exists_adj v).mpr ⟨u, e.symm⟩).ne'
  rcases s.bip u v e with h | h
  · exact Or.inl ⟨mem_filter.mpr ⟨h.1, hu⟩, mem_filter.mpr ⟨h.2, hv⟩⟩
  · exact Or.inr ⟨mem_filter.mpr ⟨h.1, hu⟩, mem_filter.mpr ⟨h.2, hv⟩⟩

/-- Transfer the input promise only when this piece can witness a collision
or the original graph is negative. On the remaining inputs it is legitimate
to call the piece procedure outside its promise. -/
theorem StepInput.on_piece [DecidableRel H.Adj] (h : StepInput G A B U W x)
    (le : H ≤ G) (guard : ¬HasCollision G x ∨ HasCollision H x) :
    StepInput H (pieceSide H A) (pieceSide H B) U W x := by
  refine ⟨h.1.mono le (filter_subset _ _) (filter_subset _ _), ?_⟩
  intro hn
  obtain ⟨ha, hb⟩ := h.2 (guard.resolve_right hn)
  rw [volume_pieceSide_eq (le_refl H), volume_pieceSide_eq (le_refl H)]
  exact ⟨(volume_mono le A x).trans ha, (volume_mono le B x).trans hb⟩

/-- Increasing the coefficient in the two child volume bounds is allowed. -/
theorem StepGood.weaken {o : StepOutput V} (h : StepGood G A B P U W c x o)
    (hu : 0 ≤ U) (hw : 0 ≤ W) (hc : c ≤ c') :
    StepGood G A B P U W c' x o := by
  rcases o with _ | ⟨F, K⟩
  · exact h
  · obtain ⟨hf, hk, hv, hp⟩ := h
    refine ⟨hf, hk, ?_, hp⟩
    intro hn
    obtain ⟨h1, h2, h3, h4⟩ := hv hn
    refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩ <;> gcongr

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
