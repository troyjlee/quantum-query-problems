import QuantumQueryProblems.MinimumSTCut.Upper.BandCoverage

set_option linter.style.header false
set_option linter.style.haveILetI false

/-! The two physical predicates for spectral sketches and band acquisition. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper
open Finset MinimumCut

variable {n : ℕ}

/-- Sketch all residual old-crossing entries; do not screen by the current band. -/
noncomputable def sketchKeep (B : EdgeBank (Fin n)) (old : Partition (Fin n))
    (v u : Fin n) (_w : ℚ) : Bool := by
  classical
  exact decide (B.record s(v, u) = none ∧ old.part v ≠ old.part u)

/-- Acquisition additionally tests the current band and next-partition crossing. -/
noncomputable def acquireKeep (d : Fin n → ℕ) (B : EdgeBank (Fin n))
    (old next : Partition (Fin n)) (j : ℕ) (v u : Fin n) (w : ℚ) : Bool := by
  classical
  exact decide (sketchKeep B old v u w = true ∧
    ratioIndex n (min (d v) (d u)) w = j ∧ next.part v ≠ next.part u)

theorem sketchKeep_spec (G : WGraph (Fin n)) (B : EdgeBank (Fin n))
    (old : Partition (Fin n)) (v u : Fin n) (hpos : 0 < G.w v u) :
    sketchKeep B old v u (G.w v u) = true ↔ s(v, u) ∈ residualEdges G B old := by
  unfold sketchKeep residualEdges
  rw [decide_eq_true_iff, mem_filter, mem_edges_mk]
  change _ ↔ 0 < G.w v u ∧ B.record s(v, u) = none ∧ Crosses old s(v, u)
  simp [crosses_mk, hpos]

theorem acquireKeep_spec (G : WGraph (Fin n)) (B : EdgeBank (Fin n))
    (old next : Partition (Fin n)) (j : ℕ) (v u : Fin n) (hpos : 0 < G.w v u) :
    acquireKeep G.deg B old next j v u (G.w v u) = true ↔
      s(v, u) ∈ residualEdges G B old ∧ edgeRatioIndex G s(v, u) = j ∧ Crosses next s(v, u) := by
  unfold acquireKeep edgeRatioIndex
  simp only [decide_eq_true_iff, sketchKeep_spec G B old v u hpos, edgeMinDegree_mk,
    WGraph.wPair_mk, crosses_mk]

/-- The exact undirected marks for one physical degree bucket. -/
noncomputable def bandMarks (G : WGraph (Fin n)) (B : EdgeBank (Fin n))
    (old next : Partition (Fin n)) (j h : ℕ) : Finset (Sym2 (Fin n)) :=
  (residualEdges G B old).filter fun e =>
    h ≤ edgeMinDegree G.deg e ∧ edgeMinDegree G.deg e < 2 * h ∧
      edgeRatioIndex G e = j ∧ Crosses next e

theorem bandMarks_card_le_slots {G : WGraph (Fin n)} (nb : NbrTable n) (hnb : IsNbrTable G nb)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n)) (j h : ℕ) :
    (bandMarks G B old next j h).card ≤ Fintype.card (BucketSlot G.deg h) := by
  classical
  let keep e := e ∈ residualEdges G B old ∧ edgeRatioIndex G e = j ∧ Crosses next e
  letI : Fintype (LiveSlot hnb h keep) := Fintype.ofFinite _
  letI : Fintype (BucketEdge G h keep) := Fintype.ofFinite _
  have memiff (e : Sym2 (Fin n)) : e ∈ bandMarks G B old next j h ↔
      e ∈ G.edges ∧ h ≤ edgeMinDegree G.deg e ∧ edgeMinDegree G.deg e < 2 * h ∧ keep e := by
    unfold bandMarks
    rw [mem_filter]
    constructor
    · rintro ⟨hr, hl, hu, hj, hq⟩
      exact ⟨(mem_filter.mp hr).1, hl, hu, hr, hj, hq⟩
    · rintro ⟨_, hl, hu, hr, hj, hq⟩
      exact ⟨hr, hl, hu, hj, hq⟩
  let eqv : (bandMarks G B old next j h) ≃ BucketEdge G h keep :=
    { toFun := fun e => ⟨e.val, (memiff e.val).mp e.prop⟩
      invFun := fun e => ⟨e.val, (memiff e.val).mpr e.prop⟩
      left_inv := fun e => Subtype.ext rfl
      right_inv := fun e => Subtype.ext rfl }
  rw [← Fintype.card_coe, Fintype.card_congr (eqv.trans (ownerSlotEquiv hnb h keep).symm)]
  exact Fintype.card_le_of_injective Subtype.val
    (Subtype.val_injective : Function.Injective (Subtype.val : LiveSlot hnb h keep → _))

theorem bandMarks_minWeight {G : WGraph (Fin n)} (hw : SweepWeights G)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n)) {j h : ℕ}
    {e : Sym2 (Fin n)} (he : e ∈ bandMarks G B old next j h) :
    (h : ℚ) / (2 * ratioLower n j) ≤ G.wPair e := by
  obtain ⟨hr, hl, _, hj, _⟩ := mem_filter.mp he
  have hG : e ∈ G.edges := (mem_filter.mp hr).1
  have hd := edgeMinDegree_pos_lt G hG
  have hi := (ratioIndex_spec hd.1 hd.2 (hw e hG).1 (hw e hG).2).2
  change InRatioBand n (edgeRatioIndex G e) (edgeMinDegree G.deg e) (G.wPair e) at hi
  rw [hj] at hi
  apply (div_le_iff₀ (show 0 < 2 * ratioLower n j by positivity [ratioLower_pos n j])).mpr
  have hcast : (h : ℚ) ≤ edgeMinDegree G.deg e := by exact_mod_cast hl
  nlinarith only [hi.2, hcast]

/-- Acquiring all owner buckets learns all new crossing edges in the band. -/
theorem coveredBefore_step_of_buckets {G : WGraph (Fin n)}
    {B B' : EdgeBank (Fin n)} {P Q : Partition (Fin n)} {j : ℕ}
    (hcoarse : Coarsens Q P) (hprefix : CoveredBefore G B P j)
    (hExt : BankExtends B' B)
    (hnew : ∀ b < bandCountBase n, ∀ e ∈ bandMarks G B P Q j (2 ^ b),
      (B'.record e).isSome) :
    CoveredBefore G B' Q (j + 1) := by
  apply coveredBefore_step hcoarse hprefix hExt
  intro e re he hj
  have hed := edgeMinDegree_pos_lt G (mem_filter.mp re).1
  have hh := bucketIndex_spec hed.1 hed.2
  exact hnew _ hh.1 e (mem_filter.mpr ⟨re, hh.2.1, hh.2.2, hj, he⟩)


/-- The acquisition no-overflow theorem on actual array slots, without assuming
either the residual band lower bound or owner cardinality premise. -/
theorem successful_physical_band_no_overflow {I F : Type} [DecidableEq I]
    (M : GraphLayerData (Fin n) I F) (G : WGraph (Fin n)) (nb : NbrTable n)
    (hnb : IsNbrTable G nb) (B : EdgeBank (Fin n)) (hB : B.ExactFor G)
    (old : Partition (Fin n)) (s t : Fin n) (hst : s ≠ t)
    (hs : Respects old {s}) (ht : Respects old {t}) (hw : SweepWeights G)
    {K : ℚ} (hK : 0 < K) (hsCost : cutWeight G {s} ≤ K) (htCost : cutWeight G {t} ≤ K)
    (hgood : M.Good G B old K) (ref : Finset (Fin n))
    (href : IsSketchMinimum (M.sketchedCost B) old s t ref)
    {j h : ℕ} (hj : j < 2 * bandCountBase n) (hh : 0 < h)
    (hprefix : CoveredBefore G B old j)
    (hpeel : ∀ v, (residualNeighbors G B old v).Nonempty →
      3 * (knownNeighbors G B v).card < 2 * G.deg v) :
    let next := nextAtoms (retainedCuts M B old s t K ref) s t
    (bandMarks G B old next j h).card ≤
      min (Fintype.card (BucketSlot G.deg h)) ⌊2340 * (n : ℚ) * K / h⌋₊ := by
  dsimp only
  let next := nextAtoms (retainedCuts M B old s t K ref) s t
  have hn : 1 < n := by
    have ht := t.isLt
    have hs := s.isLt
    by_contra! hz
    apply hst
    apply Fin.ext
    omega
  have hmin : ∀ v, ∀ u ∈ G.nbrs v, 1 ≤ G.w v u := by
    intro v u hu
    exact (hw _ ((mem_edges_mk G v u).mpr (mem_filter.mp hu).2)).1
  have h := successful_round_marks_le_cap M G B hB old s t hst hs ht (ratioLower_pos n j)
    (by simpa using ratioLower_le_size hn hj) hK (by exact_mod_cast hh)
    hsCost htCost hgood ref href hmin (residual_row_band_lower hw hprefix) hpeel
    (bandMarks G B old next j h) (bandMarks_card_le_slots nb hnb B old next j h)
    (fun e he => ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.2.2.2⟩)
    (fun e he => bandMarks_minWeight hw B old next he)
  simpa using h

end QuantumQueryProblems.MinimumSTCut.Upper
