import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.PreprocessCost
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Degree and incidence estimates on the rectangular piece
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
variable {A B S : Finset V} {X Y D R t θ : ℝ} {x : V → Bool}

/-- All rows still above the degree threshold. -/
def degreeRows (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (D : ℝ) : Finset V := A.filter (fun u => D < (G.degree u : ℝ))

theorem degreeRows_mono (le : H ≤ G) : degreeRows H A D ⊆ degreeRows G A D := by
  intro u hu
  obtain ⟨huA, hd⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨huA,hd.trans_le (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le le))⟩

theorem Sides.degree_sum (s : Sides G A B) :
    ∑ v ∈ A, G.degree v = G.edgeFinset.card :=
  SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges (s := A) (t := B)
    ⟨disjoint_coe.mpr s.disj, fun _ _ e => s.bip _ _ e⟩

theorem Sides.volume_le_B (s : Sides G A B) (hS : S ⊆ A) (hb : NbrBounded G S x θ) :
    (markedVol G S x : ℝ) ≤ (B.card : ℝ) * θ := by
  rw [markedVol_eq_sum_card, Nat.cast_sum]
  rw [← sum_subset (subset_univ B) (fun w _ hw => ?_)]
  · calc
      _ ≤ ∑ _ ∈ B, θ := by
        refine sum_le_sum fun w _ => ?_
        simpa only [markedNbrs, inter_assoc] using hb w
      _ = _ := by simp
  · have he : G.neighborFinset w ∩ S ∩ marked x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨he,huS⟩ := mem_inter.mp (mem_inter.mp hu).1
      exact hw (s.row (hS huS) ((G.mem_neighborFinset _ _).mp he).symm)
    simp [he]

/-- Sampling marked neighborhoods halves the marked count among high rows. -/
theorem DegreeParams.high_marked_decay (h : DegreeParams A B X Y t) (s : Sides G A B)
    (le : H ≤ G) (hR : degreeCount X Y t ≤ R)
    (hb : NbrBounded H (degreeRows G A (degreeCut X Y t)) x (degreeThreshold X Y t R)) :
    ((degreeRows H A (degreeCut X Y t) ∩ marked x).card : ℝ) ≤ R / 2 := by
  let D := degreeCut X Y t
  have pos : 0 < D := h.cut_pos
  have hy := h.positive
  have ht := h.threshold_pos hR
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = ∑ _ ∈ degreeRows H A D ∩ marked x, D := by simp [D]
    _ ≤ ∑ u ∈ degreeRows H A D ∩ marked x, (H.degree u : ℝ) :=
      sum_le_sum fun _ hu => (mem_filter.mp (mem_inter.mp hu).1).2.le
    _ ≤ (markedVol H (degreeRows G A D) x : ℝ) := by
      rw [markedVol, Nat.cast_sum]
      exact sum_le_sum_of_subset_of_nonneg
        (inter_subset_inter (degreeRows_mono le) (Subset.refl _)) (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ (B.card : ℝ) * degreeThreshold X Y t R :=
      (s.mono le).volume_le_B (filter_subset _ _) hb
    _ ≤ Y * degreeThreshold X Y t R := mul_le_mul_of_nonneg_right h.cols ht.le
    _ = R / 2 * D := by unfold D degreeThreshold; field_simp

theorem isolate_degreeRows_bound (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hD : 0 ≤ D) (u : V) (hu : u ∈ A) :
    ((isolate G (degreeRows G A D)).degree u : ℝ) ≤ D := by
  by_cases hi : D < (G.degree u : ℝ)
  · have hmem : u ∈ degreeRows G A D := mem_filter.mpr ⟨hu,hi⟩
    have hzero : (isolate G (degreeRows G A D)).neighborFinset u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      exact (((isolate G _).mem_neighborFinset _ _).mp hv).2.1 hmem
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hzero, card_empty, Nat.cast_zero]
    exact hD
  · have sub : isolate G (degreeRows G A D) ≤ G := fun _ _ e => e.1
    exact (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le sub)).trans (le_of_not_gt hi)

theorem DegreeParams.edges_le (h : DegreeParams A B X Y t) (s : Sides G A B)
    (hdeg : ∀ u ∈ A, (G.degree u : ℝ) ≤ degreeCut X Y t) :
    (G.edgeFinset.card : ℝ) ≤ (X * Y) ^ 2 / t ^ 4 := by
  rw [← s.degree_sum, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ A, degreeCut X Y t := sum_le_sum hdeg
    _ = (A.card : ℝ) * degreeCut X Y t := by simp
    _ ≤ X * degreeCut X Y t := mul_le_mul_of_nonneg_right h.rows h.cut_pos.le
    _ = _ := by unfold degreeCut; ring

theorem Sides.restrict_rows (s : Sides G A B) (hS : S ⊆ A) :
    Sides (isolate G (A \ S)) B S := by
  refine ⟨s.disj.symm.mono_right hS, ?_⟩
  intro u v e
  have aux (w : V) (hw : w ∈ A) (hne : w ∉ A \ S) : w ∈ S :=
    by_contra fun h => hne (mem_sdiff.mpr ⟨hw,h⟩)
  rcases s.bip _ _ e.1 with h | h
  · exact Or.inr ⟨aux _ h.1 e.2.1, h.2⟩
  · exact Or.inl ⟨h.1, aux _ h.2 e.2.2⟩

theorem Sides.high_or_low (s : Sides G A B) (hS : S ⊆ A) (hc : HasCollision G x) :
    HasCollision (isolate G (A \ S)) x ∨ HasCollision (isolate G S) x := by
  have rev : Sides G B A := ⟨s.disj.symm, fun u v e => (s.bip u v e).symm⟩
  apply (hasCollision_sup x).mp
  rw [rev.split hS]
  exact hc

theorem nested_isolate (G : SimpleGraph V) (S T : Finset V) :
    isolate (isolate G S) T = isolate G (S ∪ T) := by
  ext v w
  simp only [isolate, mem_union]
  tauto

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
