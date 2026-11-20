import QuantumQueryProblems.MinimumSTCut.Upper.RecordSums

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# The concrete per-part minority certificate
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Actual gain from a legal move, lower bounded by known internal gain and
three directed-weight sums in the true graph. -/
theorem minority_move_graph_lower (G : WGraph V) (B : EdgeBank V) (hB : B.ExactFor G)
    (old : Partition V) (P S X Y : Finset V) (hX : X = P ∩ S)
    (hY : Y ⊆ X) (hlegal : Respects old Y) :
    cutWeight (internalBank B P) X - cutWeight (internalBank B P) (X \ Y) +
      (∑ v ∈ Y, residualDegree G B old v) -
      2 * (∑ v ∈ Y, residualWeightTo G B old v X) -
      2 * (∑ v ∈ Y, outsideWeightAt G P v) ≤
      cutWeight G S - cutWeight G (move S Y) := by
  classical
  let R := residualEdges G B old
  let bank : Sym2 V → Bool := fun e => (B.record e).isSome
  let res : Sym2 V → Bool := fun e => decide (e ∈ R)
  let u := fun e : Sym2 V => (recordEnds e).1
  let v := fun e : Sym2 V => (recordEnds e).2
  have hpos (e : Sym2 V) (he : e ∈ G.edges) : 0 < G.wPair e := (mem_filter.mp he).2
  have hsep (e : Sym2 V) (_ : e ∈ G.edges) : ¬ (bank e = true ∧ res e = true) := by
    rintro ⟨hb, hr⟩
    have hr' : e ∈ R := of_decide_eq_true hr
    have hn := (mem_filter.mp hr').2.1
    simp [bank, hn] at hb
  have hinert (e : Sym2 V) (he : e ∈ G.edges) (hb : bank e = false) (hr : res e = false) :
      u e ∈ Y ↔ v e ∈ Y := by
    have huve : s(u e, v e) = e := recordEnds_eq e
    refine inert_of_unbanked_nonresidual G B old Y hlegal ?_ ?_ ?_
    · have h := hpos e he
      rwa [← huve, WGraph.wPair_mk] at h
    · rw [huve]
      cases h : B.record e with
      | none => rfl
      | some a => simp [bank, h] at hb
    · rw [← mem_residualEdges_mk, huve]
      exact of_decide_eq_false hr
  have hG := minority_move_record_lower G.edges u v G.wPair (fun e he => (hpos e he).le)
    P S X Y hX hY bank res hsep hinert
  dsimp only at hG
  have hKnown :
      (∑ e ∈ G.edges, G.wPair e *
        (if bank e = true ∧ u e ∈ P ∧ v e ∈ P
          then cutUnit X (u e) (v e) - cutUnit (X \ Y) (u e) (v e) else 0)) =
      cutWeight (internalBank B P) X - cutWeight (internalBank B P) (X \ Y) := by
    rw [internalBank_cutWeight_eq G B hB, internalBank_cutWeight_eq G B hB,
      ← sum_sub_distrib]
    unfold bankedInside
    rw [sum_filter]
    apply sum_congr rfl
    intro e _
    change _ =
      if bank e = true ∧ u e ∈ P ∧ v e ∈ P then
        G.wPair e * cutUnit X (u e) (v e) -
          G.wPair e * cutUnit (X \ Y) (u e) (v e) else 0
    split_ifs <;> ring
  have hRes (f : Sym2 V → ℚ) :
      (∑ e ∈ G.edges, G.wPair e * (if res e = true then f e else 0)) =
      ∑ e ∈ R, G.wPair e * f e := by
    have heq : R = G.edges.filter fun e => res e = true := by
      ext e
      have hr : res e = true ↔ e ∈ R := decide_eq_true_iff
      simp only [mem_filter, hr]
      exact ⟨fun h => ⟨filter_subset _ _ h, h⟩, fun h => h.2⟩
    rw [heq, sum_filter]
    apply sum_congr rfl
    intro e _
    split_ifs <;> simp
  rw [hKnown, hRes, hRes, ← residual_incidence_sum G B old Y,
    ← residual_into_sum G B old Y X, ← outside_record_sum G P Y,
    shoreRecordWeight_eq_cutWeight, shoreRecordWeight_eq_cutWeight] at hG
  exact hG

/-- A passing physical move supplies the deletion premise of the common
submodular potential. The side may be the complement of the oriented retained
shore; the caller can orient it using `shoreRecordWeight_move_gain_compl`. -/
theorem graph_minorityPotential_deletes (G : WGraph V) (B : EdgeBank V) (hB : B.ExactFor G)
    (old : Partition V) (P S X Y : Finset V) (hX : X = P ∩ S)
    (hlegalX : Respects old X) (hY : Y ⊆ X) (hlegalY : Respects old Y)
    {r : ℚ} (hr : 0 < r) (hsmall : 64 * (X.card : ℚ) < r)
    (hmin : ∀ v, ∀ u ∈ G.nbrs v, 1 ≤ G.w v u)
    (hband : ∀ v, ∀ u ∈ residualNeighbors G B old v, r * G.w v u ≤ G.deg v)
    (hpeel : ∀ v, (residualNeighbors G B old v).Nonempty →
      3 * (knownNeighbors G B v).card < 2 * G.deg v)
    (hupper : cutWeight G S - cutWeight G (move S Y) ≤
      3 / 8 * (∑ v ∈ Y, residualDegree G B old v)) :
    minorityPotential (internalBank B P) (residualDegree G B old) (outsideWeightAt G P) X ≤
      minorityPotential (internalBank B P) (residualDegree G B old)
        (outsideWeightAt G P) (X \ Y) := by
  apply minorityPotential_delete_of_gain _ _ _ hY hupper
  have hlo := minority_move_graph_lower G B hB old P S X Y hX hY hlegalY
  have hI := minority_residual_internal_le G B old X Y hlegalX hY hr hsmall hmin hband hpeel
  linarith


private theorem respects_minority {old : Partition V} {P S : Finset V}
    (hP : Respects old P) (hS : Respects old S) : Respects old (minority P S) := by
  unfold minority
  split_ifs
  · exact respects_inter hP hS
  · exact respects_sdiff hP hS

private theorem gain_compl_eq (G : WGraph V) (S Y : Finset V) :
    cutWeight G Sᶜ - cutWeight G (move Sᶜ Y) =
      cutWeight G S - cutWeight G (move S Y) := by
  rw [move_compl, cutWeight_compl, cutWeight_compl]

/-- Concrete per-part minority-volume certificate, stated in exactly the
record sums used by the acquisition cap. -/
theorem graph_minority_volume_certificate (G : WGraph V) (B : EdgeBank V) (hB : B.ExactFor G)
    (old : Partition V) (P : Finset V) (hP : Respects old P) (retained : Finset (Finset V))
    (hlegal : ∀ S ∈ retained, Respects old S)
    {r : ℚ} (hr : 0 < r)
    (hsmall : ∀ S ∈ retained, 64 * ((minority P S).card : ℚ) < r)
    (hmin : ∀ v, ∀ u ∈ G.nbrs v, 1 ≤ G.w v u)
    (hband : ∀ v, ∀ u ∈ residualNeighbors G B old v, r * G.w v u ≤ G.deg v)
    (hpeel : ∀ v, (residualNeighbors G B old v).Nonempty →
      3 * (knownNeighbors G B v).card < 2 * G.deg v)
    (hgain : ∀ S ∈ retained, ∀ Y ⊆ minority P S, Respects old Y →
      cutWeight G S - cutWeight G (move S Y) ≤ 3 / 8 * (∑ v ∈ Y, residualDegree G B old v)) :
    (∑ e ∈ residualEdges G B old,
      G.wPair e * incidenceCharge (minorityUnion retained P) (recordEnds e).1 (recordEnds e).2) ≤
      4 * ∑ e ∈ G.edges,
        G.wPair e * outgoingCharge P (minorityUnion retained P)
          (recordEnds e).1 (recordEnds e).2 := by
  classical
  let pieces := retained.image (minority P)
  have hUnion : pieces.biUnion id = minorityUnion retained P := by
    ext v
    constructor
    · intro hv
      obtain ⟨X, hX, hxv⟩ := mem_biUnion.mp hv
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hX
      exact mem_biUnion.mpr ⟨S, hS, hxv⟩
    · intro hv
      obtain ⟨S, hS, hv⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨minority P S, mem_image_of_mem _ hS, hv⟩
  rw [← residual_incidence_sum, ← outside_record_sum, ← hUnion]
  refine minorityUnion_volume_le (legal := Respects old) (respects_empty old)
    (fun _ _ hX hY => respects_union hX hY) (fun _ _ hX hY => respects_sdiff hX hY)
    (internalBank B P) (residualDegree G B old) (outsideWeightAt G P) pieces ?_ ?_
  · intro X hX
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hX
    exact respects_minority hP (hlegal S hS)
  · intro X hX Y hY hYlegal
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hX
    have hXL := respects_minority hP (hlegal S hS)
    have hsmall' := hsmall S hS
    have hgain' := hgain S hS Y hY hYlegal
    by_cases hsize : (P ∩ S).card ≤ (P \ S).card
    · have hdef : minority P S = P ∩ S := ite_eq_left hsize
      exact graph_minorityPotential_deletes G B hB old P S (minority P S) Y
        hdef hXL hY hYlegal hr hsmall' hmin hband hpeel hgain'
    · have hdef : minority P S = P ∩ Sᶜ := by
        unfold minority
        rw [ite_eq_right hsize]
        ext x
        simp
      exact graph_minorityPotential_deletes G B hB old P Sᶜ (minority P S) Y
        hdef hXL hY hYlegal hr hsmall' hmin hband hpeel (by simpa only [gain_compl_eq] using hgain')

end QuantumQueryProblems.MinimumSTCut.Upper
