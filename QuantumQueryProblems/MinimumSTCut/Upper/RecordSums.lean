import QuantumQueryProblems.MinimumSTCut.Upper.GraphRecords

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-!
# Incidence sums on the unordered edge table
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Records of positive residual edges in the fixed graph. -/
noncomputable def residualEdges (G : WGraph V) (B : EdgeBank V) (old : Partition V) :
    Finset (Sym2 V) := by
  classical
  exact G.edges.filter fun e =>
    B.record e = none ∧ old.part (recordEnds e).1 ≠ old.part (recordEnds e).2

theorem mem_edges_mk (G : WGraph V) (v u : V) : s(v, u) ∈ G.edges ↔ 0 < G.w v u := by
  simp [WGraph.edges]

private theorem orientation_cases (v u : V) :
    recordEnds (s(v, u) : Sym2 V) = (v, u) ∨ recordEnds (s(v, u) : Sym2 V) = (u, v) := by
  have h := recordEnds_eq (s(v, u) : Sym2 V)
  rw [Sym2.eq_iff] at h
  simpa only [Prod.ext_iff] using h

theorem mem_residualEdges_mk (G : WGraph V) (B : EdgeBank V) (old : Partition V) (v u : V) :
    s(v, u) ∈ residualEdges G B old ↔ u ∈ residualNeighbors G B old v := by
  unfold residualEdges residualNeighbors
  rw [mem_filter, mem_filter, mem_edges_mk]
  have hswap : (s(u,v) : Sym2 V) = s(v,u) := Sym2.eq_swap
  rw [hswap]
  rcases orientation_cases v u with h | h
  · simp [h, WGraph.nbrs, ne_comm]
  · simp [h, WGraph.nbrs]

private theorem recordEnds_ne (G : WGraph V) {e : Sym2 V} (he : e ∈ G.edges) :
    (recordEnds e).1 ≠ (recordEnds e).2 := by
  have hh : s((recordEnds e).1, (recordEnds e).2) ∈ G.edges := (recordEnds_eq e).symm ▸ he
  rw [mem_edges_mk] at hh
  intro heq
  rw [heq, G.loopless] at hh
  exact (lt_irrefl _) hh

private theorem sum_row_pair (G : WGraph V) (F : Finset (Sym2 V)) (hF : F ⊆ G.edges)
    (X : Finset V) (v : V) :
    (∑ u ∈ X.filter (fun u => s(v,u) ∈ F), G.w v u) =
      ∑ e ∈ F, G.wPair e *
        ((if v = (recordEnds e).1 ∧ (recordEnds e).2 ∈ X then 1 else 0) +
          (if v = (recordEnds e).2 ∧ (recordEnds e).1 ∈ X then 1 else 0)) := by
  classical
  let good := fun e => (v = (recordEnds e).1 ∧ (recordEnds e).2 ∈ X) ∨
    (v = (recordEnds e).2 ∧ (recordEnds e).1 ∈ X)
  have hsum : (∑ u ∈ X.filter (fun u => s(v,u) ∈ F), G.w v u) =
      ∑ e ∈ F.filter good, G.wPair e := by
    refine sum_bij (fun u _ => s(v, u)) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨huX, huF⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨huF, ?_⟩
      rcases orientation_cases v u with h | h
      · exact Or.inl (by simpa [h] using huX)
      · exact Or.inr (by simpa [h] using huX)
    · intro u _ z _ he
      rw [Sym2.eq_iff] at he
      rcases he with ⟨_, h⟩ | ⟨h₁, h₂⟩
      · exact h
      · exact h₂.trans h₁
    · intro e he
      obtain ⟨heF, h⟩ := mem_filter.mp he
      rcases h with ⟨hv, hn⟩ | ⟨hv, hn⟩
      · refine ⟨(recordEnds e).2, mem_filter.mpr ⟨hn, ?_⟩, ?_⟩ <;> rw [hv, recordEnds_eq]
        exact heF
      · have hEq : s(v,(recordEnds e).1) = e := by
          rw [hv, Sym2.eq_swap]
          exact recordEnds_eq e
        exact ⟨(recordEnds e).1, mem_filter.mpr ⟨hn, by rwa [hEq]⟩, hEq⟩
    · intro u _
      rw [WGraph.wPair_mk]
  rw [hsum, sum_filter]
  apply sum_congr rfl
  intro e he
  have hne := recordEnds_ne G (hF he)
  by_cases ha : v = (recordEnds e).1 ∧ (recordEnds e).2 ∈ X <;>
    by_cases hb : v = (recordEnds e).2 ∧ (recordEnds e).1 ∈ X
  · exact False.elim (hne (ha.1.symm.trans hb.1))
  · rw [ite_eq_left (show good e from Or.inl ha), ite_eq_left ha, ite_eq_right hb]
    ring
  · rw [ite_eq_left (show good e from Or.inr hb), ite_eq_right ha, ite_eq_left hb]
    ring
  · rw [ite_eq_right (show ¬ good e from fun h => h.elim ha hb),
      ite_eq_right ha, ite_eq_right hb]
    ring

/-- Directed row sums between two sets agree with the unordered incidence
records; a record may contribute twice when both directed incidences qualify. -/
theorem record_into_sum (G : WGraph V) (F : Finset (Sym2 V)) (hF : F ⊆ G.edges)
    (Y X : Finset V) :
    (∑ v ∈ Y, ∑ u ∈ X.filter (fun u => s(v,u) ∈ F), G.w v u) =
      ∑ e ∈ F, G.wPair e * intoMinority Y X (recordEnds e).1 (recordEnds e).2 := by
  classical
  calc
    _ = ∑ v ∈ Y, ∑ e ∈ F, G.wPair e *
        ((if v = (recordEnds e).1 ∧ (recordEnds e).2 ∈ X then 1 else 0) +
          (if v = (recordEnds e).2 ∧ (recordEnds e).1 ∈ X then 1 else 0)) :=
      sum_congr rfl fun v _ => sum_row_pair G F hF X v
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← mul_sum]
      congr 1
      rw [sum_add_distrib]
      unfold intoMinority
      congr 1
      all_goals
        have hsum (a b : V) :
            (∑ v ∈ Y, if v = a ∧ b ∈ X then (1 : ℚ) else 0) =
              if a ∈ Y ∧ b ∈ X then 1 else 0 := by
          by_cases hb : b ∈ X
          · simp [hb]
          · simp [hb]
        exact hsum _ _


theorem residual_into_sum (G : WGraph V) (B : EdgeBank V) (old : Partition V)
    (Y X : Finset V) :
    (∑ v ∈ Y, residualWeightTo G B old v X) =
      ∑ e ∈ residualEdges G B old,
        G.wPair e * intoMinority Y X (recordEnds e).1 (recordEnds e).2 := by
  classical
  rw [← record_into_sum G (residualEdges G B old) (filter_subset _ _) Y X]
  apply sum_congr rfl
  intro v _
  unfold residualWeightTo
  congr 1
  ext u
  simp only [mem_inter, mem_filter, mem_residualEdges_mk]
  exact and_comm

theorem residual_incidence_sum (G : WGraph V) (B : EdgeBank V) (old : Partition V)
    (Y : Finset V) :
    (∑ v ∈ Y, residualDegree G B old v) =
      ∑ e ∈ residualEdges G B old,
        G.wPair e * incidenceCharge Y (recordEnds e).1 (recordEnds e).2 := by
  have h := residual_into_sum G B old Y (univ : Finset V)
  simpa [residualWeightTo, residualDegree, intoMinority, incidenceCharge] using h

/-- True weight from `Y` to the outside of coarse part `P`, with one
directed incidence per moved endpoint. -/
def outsideWeightAt (G : WGraph V) (P : Finset V) (v : V) : ℚ :=
  ∑ u ∈ Pᶜ, G.w v u

theorem outside_record_sum (G : WGraph V) (P Y : Finset V) :
    (∑ v ∈ Y, outsideWeightAt G P v) =
      ∑ e ∈ G.edges, G.wPair e * outgoingCharge P Y (recordEnds e).1 (recordEnds e).2 := by
  classical
  have h := record_into_sum G G.edges (fun _ h => h) Y Pᶜ
  rw [← show (∑ e ∈ G.edges, G.wPair e * outgoingCharge P Y (recordEnds e).1 (recordEnds e).2) =
      (∑ e ∈ G.edges, G.wPair e * intoMinority Y Pᶜ (recordEnds e).1 (recordEnds e).2) by
    simp only [outgoingCharge, intoMinority, mem_compl]] at h
  rw [← h]
  apply sum_congr rfl
  intro v _
  unfold outsideWeightAt
  rw [sum_filter]
  apply sum_congr rfl
  intro u _
  split_ifs with hp
  · rfl
  · exact le_antisymm (not_lt.mp (hp ∘ (mem_edges_mk G v u).mpr)) (G.nonneg v u)


/-- Known graph restricted to records whose endpoints both belong to the part. -/
def internalBank (B : EdgeBank V) (P : Finset V) : WGraph V where
  w v u := if v ∈ P ∧ u ∈ P then B.graph.w v u else 0
  symm v u := by
    rw [B.graph.symm v u]
    by_cases hv : v ∈ P <;> by_cases hu : u ∈ P <;> simp [hv, hu]
  loopless v := by simp [B.graph.loopless v]
  nonneg v u := by
    split_ifs
    · exact B.graph.nonneg v u
    · exact le_rfl

noncomputable def bankedInside (G : WGraph V) (B : EdgeBank V) (P : Finset V) :
    Finset (Sym2 V) :=
  G.edges.filter fun e => (B.record e).isSome ∧ (recordEnds e).1 ∈ P ∧ (recordEnds e).2 ∈ P

private theorem mem_bankedInside (G : WGraph V) (B : EdgeBank V) (P : Finset V) (v u : V) :
    s(v,u) ∈ bankedInside G B P ↔
      0 < G.w v u ∧ (B.record s(v,u)).isSome ∧ v ∈ P ∧ u ∈ P := by
  unfold bankedInside
  rw [mem_filter, mem_edges_mk]
  rcases orientation_cases v u with he | he
  · simp only [he]
  · simp [he, and_comm]

/-- An exact bank supplies precisely the known internal contributions to the
graph cut of `S`. -/
theorem internalBank_cutWeight_eq (G : WGraph V) (B : EdgeBank V) (hB : B.ExactFor G)
    (P S : Finset V) :
    cutWeight (internalBank B P) S =
      ∑ e ∈ bankedInside G B P, G.wPair e * cutUnit S (recordEnds e).1 (recordEnds e).2 := by
  classical
  let F := bankedInside G B P
  have hf : F ⊆ G.edges := filter_subset _ _
  have h := record_into_sum G F hf S Sᶜ
  have hunit (x y : V) : intoMinority S Sᶜ x y = cutUnit S x y := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      norm_num [intoMinority, cutUnit, hx, hy]
  simp only [hunit] at h
  rw [← h]
  unfold cutWeight
  apply sum_congr rfl
  intro v _
  rw [sum_filter]
  apply sum_congr rfl
  intro u _
  have hm := mem_bankedInside G B P v u
  change (if v ∈ P ∧ u ∈ P then (B.record s(v,u)).getD 0 else 0) = _
  by_cases hpu : v ∈ P ∧ u ∈ P
  · rw [ite_eq_left hpu]
    cases hr : B.record s(v,u) with
    | none =>
      have hnone : s(v,u) ∉ F := fun h' => by
        have hh := (hm.mp h').2.1
        simp [hr] at hh
      simp [hnone]
    | some z =>
      have he : G.w v u = z := by simpa using hB _ z hr
      by_cases hz : 0 < G.w v u
      · have hp : s(v,u) ∈ F := hm.mpr ⟨hz, by simp [hr], hpu⟩
        simp [hp, he]
      · have hzero : G.w v u = 0 := le_antisymm (not_lt.mp hz) (G.nonneg _ _)
        have hp : s(v,u) ∉ F := fun hm' => hz (hm.mp hm').1
        simp [hp, ← he, hzero]
  · rw [ite_eq_right hpu]
    have hp : s(v,u) ∉ F := fun h' => hpu (hm.mp h').2.2
    simp [hp]

end QuantumQueryProblems.MinimumSTCut.Upper
