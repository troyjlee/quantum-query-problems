import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RectanglesBounds

/-!
# Incidences under rectangle deletion

A surviving edge lies in few of the lists formed at a threshold. Counting
these incidences from the centers bounds the number of exceptional rows.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {A B : Finset V} {d d' P C q c r p : ℝ}

/-- A family indexed by its selected centers. The graph queried in each list is the
restriction of the original graph to the indicated pair of sets. -/
structure RectangleFamily (V : Type) where
  centers : Finset V
  rows : V → Finset V
  cols : V → Finset V

def RectangleFamily.Hits (F : RectangleFamily V) (v w : V) : Prop :=
  ∃ u ∈ F.centers, v ∈ F.rows u ∧ w ∈ F.cols u

/-- The family drawn from S. Only centers having at least r eligible rows are used. -/
def rectangleFamily (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V)
    (c r : ℝ) : RectangleFamily V where
  centers := (A.filter fun u => r ≤ ((rectangleRows G A u c).card : ℝ)) ∩ S
  rows := fun u => rectangleRows G A u c
  cols := fun u => G.neighborFinset u

/-- Delete the edges tested in one family. -/
def removeRectangles (G : SimpleGraph V) (F : RectangleFamily V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ ¬F.Hits v w ∧ ¬F.Hits w v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

theorem removeRectangles_le (G : SimpleGraph V) (F : RectangleFamily V) :
    removeRectangles G F ≤ G := fun _ _ h => h.1

/-- Delete edges at a set of exceptional vertices. -/
def removeExceptional (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ v ∉ X ∧ w ∉ X
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

theorem removeExceptional_le (G : SimpleGraph V) (X : Finset V) :
    removeExceptional G X ≤ G := fun _ _ h => h.1

/-- Candidate centers of an oriented edge before the selected lists are deleted. -/
def centersFor (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (c r : ℝ) (e : V × V) : Finset V :=
  A.filter (fun u => r ≤ ((rectangleRows G A u c).card : ℝ) ∧
    e.1 ∈ rectangleRows G A u c ∧ e.2 ∈ G.neighborFinset u)

/-- All oriented incidences between A and B, with A first. -/
def crossingPairs (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter fun e => G.Adj e.1 e.2

theorem card_crossingPairs_le (fr : RectangleFrame G A B P d d') :
    ((crossingPairs G A B).card : ℝ) ≤ A.card * (P * d) := by
  rw [crossingPairs, ← sum_boole, sum_product]
  calc
    _ ≤ ∑ _ ∈ A, P * d := by
      refine sum_le_sum fun u hu => le_trans ?_ (fr.row u hu)
      rw [sum_boole, ← G.card_neighborFinset_eq_degree]
      norm_cast
      exact card_le_card fun w hw => (G.mem_neighborFinset _ w).mpr (mem_filter.mp hw).2
    _ = _ := by simp

/-- In the surviving graph, each large row contributes at least rc incidences
with the lists formed in the original graph. -/
theorem row_incidence_lower (fr : RectangleFrame G A B P d d')
    (le : H ≤ G) (hc : 0 ≤ c) {u : V} (hu : u ∈ A)
    (hr : r ≤ ((rectangleRows H A u c).card : ℝ)) :
    r * c ≤ ∑ e ∈ crossingPairs H A B, if u ∈ centersFor G A c r e then (1 : ℝ) else 0 := by
  have hrg : r ≤ ((rectangleRows G A u c).card : ℝ) :=
    hr.trans (by exact_mod_cast card_le_card (rectangleRows_mono le u))
  rw [crossingPairs, sum_filter, sum_product]
  calc
    _ ≤ ((rectangleRows H A u c).card : ℝ) * c := mul_le_mul_of_nonneg_right hr hc
    _ = ∑ _ ∈ rectangleRows H A u c, c := by simp
    _ ≤ ∑ v ∈ rectangleRows H A u c, rowCodegree H u v :=
      sum_le_sum fun _ hv => (mem_filter.mp hv).2
    _ ≤ ∑ v ∈ rectangleRows H A u c, ∑ w ∈ B, if H.Adj v w then
          (if u ∈ centersFor G A c r (v, w) then (1 : ℝ) else 0) else 0 := by
      apply sum_le_sum
      intro v hv
      have hsub : commonNeighbors H u v ⊆ B :=
        (inter_subset_left.trans (fr.mono le |>.nbrs u hu))
      calc
        _ = ∑ _ ∈ commonNeighbors H u v, (1 : ℝ) := by simp [rowCodegree]
        _ ≤ ∑ w ∈ commonNeighbors H u v, if H.Adj v w then
            (if u ∈ centersFor G A c r (v, w) then (1 : ℝ) else 0) else 0 := by
          apply sum_le_sum
          intro w hw
          obtain ⟨huw, hvw⟩ := mem_inter.mp hw
          have hw' : u ∈ centersFor G A c r (v, w) :=
            mem_filter.mpr ⟨hu, hrg, rectangleRows_mono le u hv, rect_neighbors_mono le u huw⟩
          rw [ite_eq_left ((H.mem_neighborFinset _ w).mp hvw), ite_eq_left hw']
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> norm_num)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)

/-- Count all incidences, first by row and then by surviving edge. -/
theorem exceptional_card_mul_le (fr : RectangleFrame G A B P d d') (le : H ≤ G)
    (hc : 0 ≤ c) {W : ℝ} (hW : 0 ≤ W)
    (small : ∀ e ∈ crossingPairs H A B, ((centersFor G A c r e).card : ℝ) ≤ W) :
    ((A.filter fun u => r ≤ ((rectangleRows H A u c).card : ℝ)).card : ℝ) * (r * c) ≤
      A.card * (P * d) * W := by
  let X := A.filter fun u => r ≤ ((rectangleRows H A u c).card : ℝ)
  calc
    _ = ∑ _ ∈ X, r * c := by simp [X]
    _ ≤ ∑ u ∈ X, ∑ e ∈ crossingPairs H A B,
        if u ∈ centersFor G A c r e then (1 : ℝ) else 0 :=
      sum_le_sum fun u hu =>
        row_incidence_lower fr le hc (mem_filter.mp hu).1 (mem_filter.mp hu).2
    _ ≤ ∑ _ ∈ crossingPairs H A B, W := by
      rw [sum_comm]
      apply sum_le_sum
      intro e he
      rw [sum_boole]
      exact le_trans (Nat.cast_le.mpr (card_le_card fun _ hu => (mem_filter.mp hu).2))
        (small e he)
    _ = ((crossingPairs H A B).card : ℝ) * W := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_crossingPairs_le (fr.mono le)) hW

/-- If all edges with many candidate centers are covered, then every surviving
edge has few candidate centers. -/
theorem surviving_centers_le {S : Finset V} {W : ℝ}
    (hit : ∀ e ∈ A ×ˢ B, W ≤ ((centersFor G A c r e).card : ℝ) →
      (centersFor G A c r e ∩ S).Nonempty)
    (le : H ≤ removeRectangles G (rectangleFamily G A S c r)) :
    ∀ e ∈ crossingPairs H A B, ((centersFor G A c r e).card : ℝ) ≤ W := by
  intro e he
  obtain ⟨heAB, heH⟩ := mem_filter.mp he
  by_contra! h
  obtain ⟨u, hu⟩ := hit e heAB h.le
  obtain ⟨hu', huS⟩ := mem_inter.mp hu
  obtain ⟨huA, huR, hev, hew⟩ := mem_filter.mp hu'
  exact (le heH).2.1 ⟨u, mem_inter.mpr ⟨mem_filter.mpr ⟨huA, huR⟩, huS⟩, hev, hew⟩

/-- With all centers selected, every list is empty after deletion. -/
theorem surviving_centers_zero
    (le : H ≤ removeRectangles G (rectangleFamily G A univ c r)) :
    ∀ e ∈ crossingPairs H A B, ((centersFor G A c r e).card : ℝ) ≤ 0 := by
  intro e he
  obtain ⟨_, heH⟩ := mem_filter.mp he
  have he' : centersFor G A c r e = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨huA, huR, hev, hew⟩ := mem_filter.mp hu
    exact (le heH).2.1
      ⟨u, mem_inter.mpr ⟨mem_filter.mpr ⟨huA, huR⟩, mem_univ _⟩, hev, hew⟩
  simp [he']

/-- Deleting the edges at all remaining large centers establishes the new threshold. -/
theorem exceptional_step_bound (hc : 0 < c) (hr : 0 < r)
    (le : H ≤ removeExceptional G (A.filter fun u =>
        r ≤ ((rectangleRows G A u c).card : ℝ))) (u : V) (hu : u ∈ A) :
    ((rectangleRows H A u c).card : ℝ) < r := by
  by_contra! h
  have hu' : r ≤ ((rectangleRows G A u c).card : ℝ) :=
    h.trans (Nat.cast_le.mpr (card_le_card
      (rectangleRows_mono (le.trans (removeExceptional_le _ _)) u)))
  have hne : 0 < (rectangleRows H A u c).card := by exact_mod_cast hr.trans_le h
  obtain ⟨v, hv⟩ := card_pos.mp hne
  have hm : 0 < (commonNeighbors H u v).card := by
    exact_mod_cast hc.trans_le (mem_filter.mp hv).2
  obtain ⟨w, hw⟩ := card_pos.mp hm
  exact (le ((H.mem_neighborFinset _ _).mp (mem_inter.mp hw).1)).2.1
    (mem_filter.mpr ⟨hu, hu'⟩)


/-- The selection rate p may exceed one. In that case take all centers.
The two upper bounds control the number of tests and the occurrence count
of each possible marked column. -/
theorem exists_rectangle_sample (fr : RectangleFrame G A B P d d')
    (c r : ℝ) (hp : 0 < p) (hP : 8 ≤ P)
    (hpA : 1 ≤ p * A.card) (hpD : 1 ≤ p * d')
    (events : (B.card : ℝ) + 1 + A.card * B.card < Real.exp P) :
    ∃ S : Finset V,
      ((A ∩ S).card : ℝ) ≤ 4 * P * p * A.card ∧
      (∀ w ∈ B, ((A ∩ G.neighborFinset w ∩ S).card : ℝ) ≤ 4 * P * p * d') ∧
      (∀ e ∈ A ×ˢ B, 2 * P / p ≤ ((centersFor G A c r e).card : ℝ) →
        (centersFor G A c r e ∩ S).Nonempty) := by
  have hP0 : 0 < P := by linarith
  have col (w : V) (hw : w ∈ B) : ((A ∩ G.neighborFinset w).card : ℝ) ≤ P * d' := by
    apply le_trans _ (fr.col w hw)
    rw [← G.card_neighborFinset_eq_degree]
    exact_mod_cast card_le_card (inter_subset_right : A ∩ G.neighborFinset w ⊆ _)
  by_cases hp1 : 1 ≤ p
  · refine ⟨univ, ?_, ?_, ?_⟩
    · rw [inter_univ]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by nlinarith)
    · intro w hw
      rw [inter_univ]
      have hnn := (Nat.cast_nonneg _).trans (col w hw)
      apply le_trans (col w hw)
      calc
        P * d' ≤ (4 * p) * (P * d') := le_mul_of_one_le_left hnn (by linarith)
        _ = _ := by ring
    · intro e _ he
      rw [inter_univ, card_pos.symm]
      exact_mod_cast lt_of_lt_of_le (show 0 < 2 * P / p by positivity) he
  let I := insert (none : Option V) (B.image some)
  let U : Option V → Finset V
    | none => A
    | some w => A ∩ G.neighborFinset w
  have bound : (I.card : ℝ) + (A ×ˢ B).card < Real.exp P := by
    apply lt_of_le_of_lt _ events
    have hI : I.card ≤ B.card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    rw [card_product]
    exact_mod_cast Nat.add_le_add_right hI (A.card * B.card)
  obtain ⟨S, hU, hW⟩ := exists_balancedCenters I U (A ×ˢ B) (centersFor G A c r)
    hp.le (le_of_not_ge hp1) bound
  refine ⟨S, ?_, ?_, ?_⟩
  · have hs := hU none (by simp [I])
    change ((A ∩ S).card : ℝ) ≤ 2 * (p * A.card + P) at hs
    nlinarith [mul_le_mul_of_nonneg_left hpA hP0.le,
      mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ p * A.card)]
  · intro w hw
    have hs := hU (some w) (by simp [I, hw])
    change ((A ∩ G.neighborFinset w ∩ S).card : ℝ) ≤
      2 * (p * (A ∩ G.neighborFinset w).card + P) at hs
    nlinarith [mul_le_mul_of_nonneg_left hpD hP0.le,
      mul_le_mul_of_nonneg_left (col w hw) hp.le]
  · intro e he hw
    apply hW e he
    rw [mul_comm p]
    exact (div_le_iff₀ hp).mp hw

/-- Mark occurrences over a sampled family. The bound holds for every
marking satisfying the global column cap, even though the choice of S
depends only on the graph. -/
theorem rectangle_mark_sum_le (fr : RectangleFrame G A B P d d') (x : V → Bool)
    {S : Finset V} {M : ℝ}
    (mult : ∀ w ∈ B, ((A ∩ G.neighborFinset w ∩ S).card : ℝ) ≤ M) :
    ∑ u ∈ (rectangleFamily G A S c r).centers,
      (((rectangleFamily G A S c r).cols u ∩ marked x).card : ℝ) ≤
       ((B ∩ marked x).card : ℝ) * M := by
  let F := rectangleFamily G A S c r
  have hx (u : V) (hu : u ∈ F.centers) :
      ((F.cols u ∩ marked x).card : ℝ) =
      ∑ w ∈ B ∩ marked x, if G.Adj u w then (1 : ℝ) else 0 := by
    rw [sum_boole]
    have hn := fr.nbrs u (mem_filter.mp (mem_inter.mp hu).1).1
    have eq : F.cols u ∩ marked x = (B ∩ marked x).filter (G.Adj u) := by
      ext w
      change (w ∈ G.neighborFinset u ∩ marked x) ↔ _
      simp only [mem_filter, mem_inter]
      exact ⟨fun h => ⟨⟨hn h.1, h.2⟩, (G.mem_neighborFinset _ _).mp h.1⟩,
        fun h => ⟨(G.mem_neighborFinset _ _).mpr h.2, h.1.2⟩⟩
    rw [eq]
  change ∑ u ∈ F.centers, ((F.cols u ∩ marked x).card : ℝ) ≤ _
  rw [sum_congr rfl hx, sum_comm]
  apply le_trans _ (show ∑ _ ∈ B ∩ marked x, M ≤ ((B ∩ marked x).card : ℝ) * M by simp)
  refine sum_le_sum fun w hw => le_trans ?_ (mult w (mem_inter.mp hw).1)
  rw [sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  obtain ⟨hu', huw⟩ := mem_filter.mp hu
  obtain ⟨huA, huS⟩ := mem_inter.mp hu'
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp huA).1,
    (G.mem_neighborFinset _ _).mpr huw.symm⟩, huS⟩

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
