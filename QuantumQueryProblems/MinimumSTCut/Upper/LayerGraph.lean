import QuantumQueryProblems.MinimumSTCut.Upper.ResidualLayers

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Spectral layer certificates on the fixed graph
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {V I F : Type} [Fintype V] [DecidableEq V] [DecidableEq I]

/-- Known degree labels, and one finite padded spectral record list per layer. -/
structure GraphLayerData (V I F : Type) where
  layers : Finset I
  index : Sym2 V → I
  scale : I → ℚ
  accuracy : I → ℚ
  sketch : I → Finset F
  src : I → F → V
  dst : I → F → V
  weight : I → F → ℚ

namespace GraphLayerData

variable (M : GraphLayerData V I F) (G : WGraph V) (B : EdgeBank V) (old : Partition V)

noncomputable def edges (i : I) : Finset (Sym2 V) :=
  (residualEdges G B old).filter fun e => M.index e = i

noncomputable def trueForm (i : I) : (V → ℚ) → (V → ℚ) → ℚ :=
  layerForm (M.edges G B old i) (fun e => (recordEnds e).1)
    (fun e => (recordEnds e).2) G.wPair

def sketchForm (i : I) : (V → ℚ) → (V → ℚ) → ℚ :=
  layerForm (M.sketch i) (M.src i) (M.dst i) (M.weight i)

noncomputable def trueDegree (Y : Finset V) (i : I) : ℚ :=
  layerVolume (M.edges G B old i) (fun e => (recordEnds e).1)
    (fun e => (recordEnds e).2) G.wPair Y

def sketchDegree (Y : Finset V) (i : I) : ℚ :=
  layerVolume (M.sketch i) (M.src i) (M.dst i) (M.weight i) Y

/-- This function depends only on the bank and the sketch, not the hidden graph. -/
def sketchedCost (S : Finset V) : ℚ :=
  cutWeight (internalBank B univ) S +
    ∑ i ∈ M.layers, M.sketchForm i (indicator S) (indicator S)

def sketchedGain (S Y : Finset V) : ℚ :=
  M.sketchedCost B S - M.sketchedCost B (move S Y)

/-- Conditions verified by a successful layer-sparsification round. -/
structure Good (K : ℚ) : Prop where
  coverage : ∀ e ∈ residualEdges G B old, M.index e ∈ M.layers
  scale_nonneg : ∀ i, 0 ≤ M.scale i
  scale_le : ∀ i ∈ M.layers, M.scale i ≤ K
  scale_degree : ∀ i ∈ M.layers, ∀ e ∈ M.edges G B old i,
    M.scale i ≤ G.deg (recordEnds e).1 ∧ M.scale i ≤ G.deg (recordEnds e).2
  accuracy_le : ∀ i ∈ M.layers, M.accuracy i ≤ sweepAccuracy
  accuracy_sq : ∀ i ∈ M.layers, K * (M.accuracy i)^2 ≤ sweepAccuracy ^ 2 * M.scale i
  sketch_nonneg : ∀ i e, 0 ≤ M.weight i e
  sketch_no_loop : ∀ i, ∀ e ∈ M.sketch i, M.src i e ≠ M.dst i e
  sandwich : ∀ i ∈ M.layers, ∀ x : V → ℚ,
    |M.sketchForm i x x - M.trueForm G B old i x x| ≤ M.accuracy i * M.trueForm G B old i x x

theorem residual_degree_sum {K : ℚ} (h : M.Good G B old K) (Y : Finset V) :
    (∑ i ∈ M.layers, M.trueDegree G B old Y i) = ∑ v ∈ Y, residualDegree G B old v := by
  rw [residual_incidence_sum]
  unfold trueDegree layerVolume edges
  exact residual_fiber_sum _ _ _ h.coverage _

theorem cutWeight_eq_banked_plus_layers {K : ℚ} (h : M.Good G B old K) (hB : B.ExactFor G)
    (S : Finset V) (hS : Respects old S) :
    cutWeight G S = cutWeight (internalBank B univ) S +
      ∑ i ∈ M.layers, M.trueForm G B old i (indicator S) (indicator S) := by
  rw [cutWeight_eq_bank_add_residual G B hB old S hS]
  congr 1
  simp only [trueForm, layerForm_cut, shoreRecordWeight, edges]
  symm
  exact residual_fiber_sum _ _ _ h.coverage _

private theorem all_edges_nonneg (e : Sym2 V) : 0 ≤ G.wPair e := by
  induction e using Sym2.ind with
  | h u v => exact G.nonneg u v

private theorem true_edges_loopless (i : I) (e : Sym2 V) (he : e ∈ M.edges G B old i) :
    (recordEnds e).1 ≠ (recordEnds e).2 := by
  have hr : e ∈ residualEdges G B old := (mem_filter.mp he).1
  have hg : e ∈ G.edges := (mem_filter.mp hr).1
  have hh : s((recordEnds e).1, (recordEnds e).2) ∈ G.edges := by rw [recordEnds_eq]; exact hg
  rw [mem_edges_mk] at hh
  intro heq
  rw [heq, G.loopless] at hh
  exact (lt_irrefl 0) hh

theorem sketch_degree_sandwich {K : ℚ} (h : M.Good G B old K)
    (Y : Finset V) {i : I} (hi : i ∈ M.layers) :
    (1 - sweepAccuracy) * M.trueDegree G B old Y i ≤ M.sketchDegree Y i ∧
      M.sketchDegree Y i ≤ (1 + sweepAccuracy) * M.trueDegree G B old Y i := by
  unfold sketchDegree trueDegree
  rw [layerVolume_singletons _ _ _ _ Y (h.sketch_no_loop i),
    layerVolume_singletons _ _ _ _ Y (M.true_edges_loopless G B old i)]
  simp only [mul_sum]
  constructor <;> apply sum_le_sum <;> intro v _
  all_goals
    have hL : 0 ≤ M.trueForm G B old i (indicator {v}) (indicator {v}) :=
      layerForm_nonneg (M.edges G B old i) _ _ _ (all_edges_nonneg G) (indicator {v})
    have hh := h.sandwich i hi (indicator {v})
    have hε := mul_le_mul_of_nonneg_right (h.accuracy_le i hi) hL
    change 0 ≤ M.trueForm G B old i (indicator {v}) (indicator {v}) at hL
    change M.accuracy i * M.trueForm G B old i (indicator {v}) (indicator {v}) ≤ _ at hε
    have hab := abs_le.mp (hh.trans hε)
    dsimp only [trueForm, sketchForm] at hab
  · linarith [hab.1]
  · linarith [hab.2]


theorem trueDegree_nonneg (Y : Finset V) (i : I) : 0 ≤ M.trueDegree G B old Y i :=
  layerVolume_nonneg _ _ _ _ (all_edges_nonneg G) _

theorem sketchDegree_nonneg {K : ℚ} (h : M.Good G B old K) (Y : Finset V) (i : I) :
    0 ≤ M.sketchDegree Y i :=
  layerVolume_nonneg _ _ _ _ (h.sketch_nonneg i) _

theorem weighted_hat_bounds {K : ℚ} (h : M.Good G B old K) (Y : Finset V) :
    let D := ∑ i ∈ M.layers, M.trueDegree G B old Y i
    let Dhat := ∑ i ∈ M.layers, M.sketchDegree Y i
    let J := ∑ i ∈ M.layers, M.scale i * M.trueDegree G B old Y i
    let Jhat := ∑ i ∈ M.layers, M.scale i * M.sketchDegree Y i
    (0 ≤ Dhat ∧ Dhat ≤ 5 * D / 4) ∧ (0 ≤ Jhat ∧ Jhat ≤ 5 * J / 4) := by
  dsimp only
  have hpt i (hi : i ∈ M.layers) :
      M.sketchDegree Y i ≤ (5/4 : ℚ) * M.trueDegree G B old Y i := by
    have hb := (M.sketch_degree_sandwich G B old h Y hi).2
    have hd := M.trueDegree_nonneg G B old Y i
    norm_num [sweepAccuracy] at hb
    linarith
  constructor
  · refine ⟨sum_nonneg (fun i _ => M.sketchDegree_nonneg G B old h Y i), ?_⟩
    have hu := sum_le_sum hpt
    rw [← mul_sum] at hu
    linarith
  · refine ⟨sum_nonneg (fun i _ =>
      mul_nonneg (h.scale_nonneg i) (M.sketchDegree_nonneg G B old h Y i)), ?_⟩
    have hu := sum_le_sum (s := M.layers) fun i hi => mul_le_mul_of_nonneg_left
      (hpt i hi) (h.scale_nonneg i)
    have he : (∑ i ∈ M.layers, M.scale i * ((5/4 : ℚ) * M.trueDegree G B old Y i)) =
        (5/4 : ℚ) * ∑ i ∈ M.layers, M.scale i * M.trueDegree G B old Y i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [he] at hu
    linarith

theorem trueGain_error {K : ℚ} (hK : 0 ≤ K) (h : M.Good G B old K) (hB : B.ExactFor G)
    (S Y : Finset V) (hS : Respects old S) (hY : Respects old Y)
    (hSide : Y ⊆ S ∨ Disjoint S Y) :
    GainError K (cutWeight G S - cutWeight G (move S Y)) (M.sketchedGain B S Y)
      (∑ i ∈ M.layers, M.trueForm G B old i (indicator S) (indicator S))
      (∑ i ∈ M.layers, M.trueDegree G B old Y i)
      (∑ i ∈ M.layers, M.scale i * M.trueDegree G B old Y i) := by
  apply gainError_of_record_sandwiches M.layers (M.edges G B old)
    (fun _ e => (recordEnds e).1) (fun _ e => (recordEnds e).2)
    (fun _ => G.wPair) (fun _ => all_edges_nonneg G)
    M.sketch M.src M.dst M.weight M.accuracy M.scale hK h.scale_nonneg h.accuracy_sq
    S Y hSide h.sandwich
  rw [M.cutWeight_eq_banked_plus_layers G B old h hB S hS,
    M.cutWeight_eq_banked_plus_layers G B old h hB (move S Y) (respects_move hS hY)]
  unfold sketchedGain sketchedCost trueForm sketchForm
  simp only [sum_sub_distrib]
  ring

theorem true_cut_le {K : ℚ} (h : M.Good G B old K) (hB : B.ExactFor G)
    (S : Finset V) (hS : Respects old S) :
    (∑ i ∈ M.layers, M.trueForm G B old i (indicator S) (indicator S)) ≤ cutWeight G S := by
  rw [M.cutWeight_eq_banked_plus_layers G B old h hB S hS]
  exact le_add_of_nonneg_left (cutWeight_nonneg _ _)

theorem active_vertex {K : ℚ} (h : M.Good G B old K) (Y : Finset V) (i : I)
    (hi : i ∈ M.layers) (hD : 0 < M.trueDegree G B old Y i) :
    ∃ x ∈ Y, (residualNeighbors G B old x).Nonempty ∧ M.scale i ≤ G.deg x := by
  classical
  have he : ∃ e ∈ M.edges G B old i, (recordEnds e).1 ∈ Y ∨ (recordEnds e).2 ∈ Y := by
    by_contra! hnone
    have hz : M.trueDegree G B old Y i = 0 := by
      unfold trueDegree layerVolume
      apply sum_eq_zero
      intro e hm
      obtain ⟨ha, hb⟩ := hnone e hm
      simp [indicator, ha, hb]
    rw [hz] at hD
    exact (lt_irrefl _) hD
  obtain ⟨e, he, hY⟩ := he
  have hr : e ∈ residualEdges G B old := (mem_filter.mp he).1
  have ha := h.scale_degree i hi e he
  have hr₁ : s((recordEnds e).1, (recordEnds e).2) ∈ residualEdges G B old := by
    rwa [recordEnds_eq]
  have hr₂ : s((recordEnds e).2, (recordEnds e).1) ∈ residualEdges G B old := by
    rwa [Sym2.eq_swap]
  rw [mem_residualEdges_mk] at hr₁ hr₂
  rcases hY with hY | hY
  · exact ⟨_, hY, ⟨_, hr₁⟩, ha.1⟩
  · exact ⟨_, hY, ⟨_, hr₂⟩, ha.2⟩


/-- Actual rational predicate implemented from this round's finite sketches. -/
def PassesMove (K : ℚ) (S Y : Finset V) : Prop :=
  PassesGain K (M.sketchedGain B S Y)
    (∑ i ∈ M.layers, M.sketchDegree Y i)
    (∑ i ∈ M.layers, M.scale i * M.sketchDegree Y i)

theorem passing_minority_gain_le {K r : ℚ} (hK : 0 < K) (h : M.Good G B old K)
    (hB : B.ExactFor G) (hr : 0 < r)
    (hmin : ∀ v, ∀ u ∈ G.nbrs v, 1 ≤ G.w v u)
    (hband : ∀ v, ∀ u ∈ residualNeighbors G B old v, r * G.w v u ≤ G.deg v)
    (hpeel : ∀ v, (residualNeighbors G B old v).Nonempty →
      3 * (knownNeighbors G B v).card < 2 * G.deg v)
    (S X Y : Finset V) (hS : Respects old S) (hY : Respects old Y)
    (hX : Respects old X) (hYX : Y ⊆ X) (hs : 64 * (X.card : ℚ) < r)
    (hSide : Y ⊆ S ∨ Disjoint S Y)
    (hcost : cutWeight G S ≤ 2 * K) (hpass : M.PassesMove B K S Y) :
    cutWeight G S - cutWeight G (move S Y) ≤
      3 / 8 * ∑ v ∈ Y, residualDegree G B old v := by
  have hsum := M.residual_degree_sum G B old h Y
  have hj := minority_diagonal_bounds G B old X Y hX hYX hr hs hmin hband hpeel
    M.layers (M.trueDegree G B old Y) M.scale (fun i _ => M.trueDegree_nonneg G B old Y i)
    h.scale_le (M.active_vertex G B old h Y) hsum
  dsimp only at hj
  have hC := (M.true_cut_le G B old h hB S hS).trans hcost
  have hhat := M.weighted_hat_bounds G B old h Y
  dsimp only at hhat
  have he := M.trueGain_error G B old hK.le h hB S Y hS hY hSide
  have hD : 0 ≤ ∑ i ∈ M.layers, M.trueDegree G B old Y i :=
    sum_nonneg fun i _ => M.trueDegree_nonneg G B old Y i
  have hJ : 0 ≤ ∑ i ∈ M.layers, M.scale i * M.trueDegree G B old Y i :=
    sum_nonneg fun i _ => mul_nonneg (h.scale_nonneg i) (M.trueDegree_nonneg G B old Y i)
  rw [← hsum]
  have hh := gain_le_three_eighths_of_passes hK hC hD hJ hj.1 hj.2 hhat.1 hhat.2 he hpass
  linarith

theorem cut_agreement {K : ℚ} (h : M.Good G B old K) (hB : B.ExactFor G) (s t : V) :
    CutAgreement G (M.sketchedCost B) old s t := by
  intro S hS
  rw [M.cutWeight_eq_banked_plus_layers G B old h hB S hS.2]
  unfold sketchedCost
  have hpos : 0 ≤ cutWeight (internalBank B univ) S := cutWeight_nonneg _ _
  have hα : 0 ≤ sweepAccuracy := by norm_num [sweepAccuracy]
  have hscale := mul_nonneg hα hpos
  have hs i (hi : i ∈ M.layers) :
      (1 - sweepAccuracy) * M.trueForm G B old i (indicator S) (indicator S) ≤
          M.sketchForm i (indicator S) (indicator S) ∧
        M.sketchForm i (indicator S) (indicator S) ≤
          (1 + sweepAccuracy) * M.trueForm G B old i (indicator S) (indicator S) := by
    have hL : 0 ≤ M.trueForm G B old i (indicator S) (indicator S) :=
      layerForm_nonneg _ _ _ _ (all_edges_nonneg G) _
    have hbound := (h.sandwich i hi (indicator S)).trans
      (mul_le_mul_of_nonneg_right (h.accuracy_le i hi) hL)
    have ht := abs_le.mp hbound
    constructor <;> linarith [ht.1, ht.2]
  have hlo := sum_le_sum (s := M.layers) fun i hi => (hs i hi).1
  have hhi := sum_le_sum (s := M.layers) fun i hi => (hs i hi).2
  rw [← mul_sum] at hlo hhi
  constructor <;> linarith


theorem weighted_hat_lower {K : ℚ} (h : M.Good G B old K) (Y : Finset V) :
    let D := ∑ i ∈ M.layers, M.trueDegree G B old Y i
    let Dhat := ∑ i ∈ M.layers, M.sketchDegree Y i
    let J := ∑ i ∈ M.layers, M.scale i * M.trueDegree G B old Y i
    let Jhat := ∑ i ∈ M.layers, M.scale i * M.sketchDegree Y i
    3 * D / 4 ≤ Dhat ∧ 3 * J / 4 ≤ Jhat := by
  dsimp only
  have hpt i (hi : i ∈ M.layers) :
      (3/4 : ℚ) * M.trueDegree G B old Y i ≤ M.sketchDegree Y i := by
    have hb := (M.sketch_degree_sandwich G B old h Y hi).1
    have hd := M.trueDegree_nonneg G B old Y i
    norm_num [sweepAccuracy] at hb
    linarith
  constructor
  · have hlo := sum_le_sum hpt
    rw [← mul_sum] at hlo
    linarith
  · have hlo := sum_le_sum (s := M.layers) fun i hi => mul_le_mul_of_nonneg_left
      (hpt i hi) (h.scale_nonneg i)
    have he : (∑ i ∈ M.layers, M.scale i * ((3/4 : ℚ) * M.trueDegree G B old Y i)) =
        (3/4 : ℚ) * ∑ i ∈ M.layers, M.scale i * M.trueDegree G B old Y i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [he] at hlo
    linarith

theorem nonimproving_passesMove {K : ℚ} (hK : 0 < K) (h : M.Good G B old K)
    (hB : B.ExactFor G) (S Y : Finset V) (hS : Respects old S) (hY : Respects old Y)
    (hSide : Y ⊆ S ∨ Disjoint S Y) (hcost : cutWeight G S ≤ 2 * K)
    (hgain : cutWeight G S ≤ cutWeight G (move S Y)) : M.PassesMove B K S Y := by
  have he := M.trueGain_error G B old hK.le h hB S Y hS hY hSide
  have hC := (M.true_cut_le G B old h hB S hS).trans hcost
  have hhat := M.weighted_hat_lower G B old h Y
  dsimp only at hhat
  have hD : 0 ≤ ∑ i ∈ M.layers, M.trueDegree G B old Y i :=
    sum_nonneg fun i _ => M.trueDegree_nonneg G B old Y i
  have hJ : 0 ≤ ∑ i ∈ M.layers, M.scale i * M.trueDegree G B old Y i :=
    sum_nonneg fun i _ => mul_nonneg (h.scale_nonneg i) (M.trueDegree_nonneg G B old Y i)
  exact passesGain_of_nonimproving hK hC hD hJ hhat.1 hhat.2 (sub_nonpos.mpr hgain) he

end GraphLayerData
end QuantumQueryProblems.MinimumSTCut.Upper
