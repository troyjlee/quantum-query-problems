import QuantumQueryProblems.MinimumSTCut.Upper.LayerGraph

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-!
# The successful deterministic sweep round

On a successful spectral event, the finite retained family preserves every
legal old optimum, and acquisition of the next-partition boundary cannot
overflow the advertised mark cap.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {V I F : Type} [Fintype V] [DecidableEq V] [DecidableEq I]

/-- An admissible group move stays in the old atom domain, avoids both
terminals, and moves a set from one side of the shore. -/
def AdmissibleMove (old : Partition V) (s t : V) (S Y : Finset V) : Prop :=
  Respects old Y ∧ s ∉ Y ∧ t ∉ Y ∧ (Y ⊆ S ∨ Disjoint S Y)

theorem admissible_feasible {old : Partition V} {s t : V} {S Y : Finset V}
    (hS : Feasible old s t S) (hY : AdmissibleMove old s t S Y) :
    Feasible old s t (move S Y) := by
  have hst := hS.1
  unfold IsSTShore at hst
  refine ⟨?_, respects_move hS.2 hY.1⟩
  unfold IsSTShore
  simp only [move, mem_union, mem_sdiff]
  refine ⟨Or.inl ⟨hst.1, hY.2.1⟩, ?_⟩
  rintro (ht | ht)
  · exact hst.2 ht.1
  · exact hY.2.2.1 ht.1

/-- The retained family is finite and evaluated from rational public state. -/
noncomputable def retainedCuts (M : GraphLayerData V I F) (B : EdgeBank V)
    (old : Partition V) (s t : V) (K : ℚ) (ref : Finset V) : Finset (Finset V) := by
  classical
  exact univ.filter fun S => Feasible old s t S ∧ PassesCost (M.sketchedCost B) S ref ∧
    ∀ Y, AdmissibleMove old s t S Y → M.PassesMove B K S Y

theorem mem_retainedCuts {M : GraphLayerData V I F} {B : EdgeBank V}
    {old : Partition V} {s t : V} {K : ℚ} {ref S : Finset V} :
    S ∈ retainedCuts M B old s t K ref ↔
      Feasible old s t S ∧ PassesCost (M.sketchedCost B) S ref ∧
        ∀ Y, AdmissibleMove old s t S Y → M.PassesMove B K S Y := by
  simp [retainedCuts]

theorem optimum_mem_retainedCuts (M : GraphLayerData V I F) (G : WGraph V) (B : EdgeBank V)
    (old : Partition V) {s t : V} {K : ℚ} (hK : 0 < K) (h : M.Good G B old K)
    (hB : B.ExactFor G) {ref S : Finset V} (href : IsSketchMinimum (M.sketchedCost B) old s t ref)
    (hopt : IsMinSTShore G s t S) (hS : Respects old S) (hcost : cutWeight G S ≤ 2 * K) :
    S ∈ retainedCuts M B old s t K ref := by
  refine mem_retainedCuts.mpr ⟨⟨hopt.1, hS⟩,
    optimum_passes_cost (M.cut_agreement G B old h hB s t) href hopt hS, ?_⟩
  intro Y hY
  apply M.nonimproving_passesMove G B old hK h hB S Y hS hY.1 hY.2.2.2 hcost
  exact hopt.2 _ (admissible_feasible ⟨hopt.1, hS⟩ hY).1

/-- The partition update coarsens the old atoms without gluing the two
sides of any old-legal true optimum. -/
theorem successful_nextAtoms_preserves_optimum (M : GraphLayerData V I F)
    (G : WGraph V) (B : EdgeBank V) (old : Partition V) {s t : V} {K : ℚ}
    (hK : 0 < K) (h : M.Good G B old K) (hB : B.ExactFor G)
    {ref S : Finset V} (href : IsSketchMinimum (M.sketchedCost B) old s t ref)
    (hopt : IsMinSTShore G s t S) (hS : Respects old S) (hcost : cutWeight G S ≤ 2 * K) :
    Respects (nextAtoms (retainedCuts M B old s t K ref) s t) S := by
  apply MinimumCut.Upper.AL.atomise_respects
  exact mem_insert_of_mem (mem_insert_of_mem
    (optimum_mem_retainedCuts M G B old hK h hB href hopt hS hcost))

theorem successful_nextAtoms_coarsens (M : GraphLayerData V I F) (B : EdgeBank V)
    {old : Partition V} {s t : V} {K : ℚ} {ref : Finset V}
    (hs : Respects old {s}) (ht : Respects old {t}) :
    Coarsens (nextAtoms (retainedCuts M B old s t K ref) s t) old := by
  exact nextAtoms_coarsens old hs ht (fun _ hS => (mem_retainedCuts.mp hS).1.2)

private theorem terminal_not_mem_minority {P : Partition V} {a : V} {A : Finset V}
    (hterm : Respects P {a}) (hA : A ∈ P.parts) (S : Finset V) :
    a ∉ minority A S := by
  intro h
  have ha := minority_subset A S h
  obtain hA' | hA' := hterm A hA
  · have heq : A = {a} := subset_antisymm hA' (singleton_subset_iff.mpr ha)
    subst A
    unfold minority at h
    by_cases haS : a ∈ S
    · have hdiff : ({a} : Finset V) \ S = ∅ := by
        ext x
        by_cases hxa : x = a
        · subst x
          simp [haS]
        · simp [hxa]
      rw [hdiff] at h
      split_ifs at h with hc
      · have hz : ({a} ∩ S : Finset V) = ∅ := card_eq_zero.mp (by simpa using hc)
        rw [hz] at h
        simp at h
      · simp at h
    · have hinter : ({a} : Finset V) ∩ S = ∅ := by ext x; simp [haS]
      rw [hinter] at h
      simp at h
  · exact (mem_compl.mp (hA' ha)) (mem_singleton_self a)

private theorem minority_move_admissible {old coarse : Partition V} {s t : V} {P S Y : Finset V}
    (hP : P ∈ coarse.parts) (hs : Respects coarse {s}) (ht : Respects coarse {t})
    (hY : Y ⊆ minority P S) (hYL : Respects old Y) : AdmissibleMove old s t S Y := by
  refine ⟨hYL, terminal_not_mem_minority hs hP S ∘ @hY s,
    terminal_not_mem_minority ht hP S ∘ @hY t, ?_⟩
  unfold minority at hY
  split_ifs at hY
  · exact Or.inl (hY.trans inter_subset_right)
  · exact Or.inr (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hY hb)).2 ha)

/-- Full deterministic no-overflow statement on the successful spectral
event. It uses the actual retained family, built without querying the true
graph, and derives the required minority gains rather than assuming them. -/
theorem successful_round_marks_le_cap (M : GraphLayerData V I F)
    (G : WGraph V) (B : EdgeBank V) (hB : B.ExactFor G)
    (old : Partition V) (s t : V) (hst : s ≠ t) (hs : Respects old {s}) (ht : Respects old {t})
    {r K h : ℚ} (hr : 0 < r) (hrn : r ≤ Fintype.card V) (hK : 0 < K) (hh : 0 < h)
    (hsCost : cutWeight G {s} ≤ K) (htCost : cutWeight G {t} ≤ K)
    (hgood : M.Good G B old K) (ref : Finset V)
    (href : IsSketchMinimum (M.sketchedCost B) old s t ref)
    (hmin : ∀ v, ∀ u ∈ G.nbrs v, 1 ≤ G.w v u)
    (hband : ∀ v, ∀ u ∈ residualNeighbors G B old v, r * G.w v u ≤ G.deg v)
    (hpeel : ∀ v, (residualNeighbors G B old v).Nonempty →
      3 * (knownNeighbors G B v).card < 2 * G.deg v)
    (marks : Finset (Sym2 V)) {N : ℕ} (hslot : marks.card ≤ N)
    (hmark : ∀ e ∈ marks, e ∈ residualEdges G B old ∧
      (nextAtoms (retainedCuts M B old s t K ref) s t).part (recordEnds e).1 ≠
        (nextAtoms (retainedCuts M B old s t K ref) s t).part (recordEnds e).2)
    (hweight : ∀ e ∈ marks, h / (2 * r) ≤ G.wPair e) :
    marks.card ≤ min N ⌊2340 * Fintype.card V * K / h⌋₊ := by
  classical
  let keep := retainedCuts M B old s t K ref
  have hlegal : ∀ S ∈ keep, Respects old S := fun _ hS => (mem_retainedCuts.mp hS).1.2
  have hcost : ∀ S ∈ keep, cutWeight G S ≤ 2 * K := by
    intro S hS
    have hp := mem_retainedCuts.mp hS
    have hstart : Feasible old s t {s} := ⟨isSTShore_singleton hst, hs⟩
    exact candidate_cutWeight_le_two (M.cut_agreement G B old hgood hB s t) href
      hp.1 hstart hsCost hp.2.1
  refine graph_round_marks_le_cap G B hB old s t hs ht keep hlegal hr hrn hK.le hh
    hsCost htCost hcost hmin hband hpeel ?_ marks hslot hmark hweight
  intro P hP S hS Y hY hYL
  let coarse := roundCoarse s t keep r hr
  have hsrc : Respects coarse {s} :=
    respects_earlier_shore _ _ _ (terminalCoarse_respects_source s t)
  have hsnk : Respects coarse {t} :=
    respects_earlier_shore _ _ _ (terminalCoarse_respects_sink s t)
  have hMove := minority_move_admissible hP hsrc hsnk hY hYL
  have hPS := roundCoarse_respects_parts hs ht keep hlegal hr P hP
  have hXL : Respects old (minority P S) := by
    unfold minority
    split_ifs
    · exact respects_inter hPS (hlegal S hS)
    · exact respects_sdiff hPS (hlegal S hS)
  exact M.passing_minority_gain_le G B old hK hgood hB hr hmin hband hpeel
    S (minority P S) Y (hlegal S hS) hYL hXL hY (roundCoarse_small hr P S hP hS)
    hMove.2.2.2 (hcost S hS) ((mem_retainedCuts.mp hS).2.2 Y hMove)

end QuantumQueryProblems.MinimumSTCut.Upper
