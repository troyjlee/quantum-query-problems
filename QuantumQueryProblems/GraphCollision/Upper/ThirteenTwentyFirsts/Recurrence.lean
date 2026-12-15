import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Quota
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Shape
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.LocalReduction
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Rounds

set_option linter.style.header false

/-!
# Recursive calls on the product of the sides

At a piece we can orient the smaller marked volume as the row volume.
The branch arithmetic uses the trivial edge bound ab, so the partition
can start on the original graph without any edge-count preprocessing.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}
variable {X Y U W δ P t ε : ℝ} {k L l dA dB : ℕ}

omit [DecidableEq V] in
theorem edges_le_product [DecidableRel G.Adj] (h : Sides G A B) :
    (G.edgeFinset.card : ℝ) ≤ A.card * (B.card : ℝ) := by
  classical
  have hv := h.volume_le_product (fun _ => true)
  rw [volume_eq] at hv
  simpa [markedVol,marked,h.degree_sum] using hv

open Classical in
theorem ordered_piece [DecidableRel G.Adj] (methods : LocalMethods V k)
    (o : Overhead (Fintype.card V) P ε 400 L l) (h : Sides G A B)
    (shape : Shape X Y t) (hs : FitsSides A B X Y)
    (hm : 0 < G.edgeFinset.card) (hp : IsPiece G A B (partGamma (Fintype.card V)) dA dB)
    (hu : t ^ 2 < U) (ho : U ≤ W) (sub : Calls A B P (pieceQuota k P t) δ) (he : 0 ≤ δ) :
    Procedure (stepQuota k P t) (P ^ 4 * ε + (δ + δ))
      (BothInput G (pieceSide G A) (pieceSide G B) U W)
      (StepGood G (pieceSide G A) (pieceSide G B) P U W 1) := by
  have hP := o.pos
  have he' := o.error
  have hc := hs.mono (C := pieceSide G A) (D := pieceSide G B)
    (filter_subset _ _) (filter_subset _ _)
  obtain ⟨ha,hb⟩ := hc.both shape.order shape.size
  by_cases hm' : t ^ 2 < G.edgeFinset.card
  · obtain ⟨hr,hc',fr,hin⟩ := regular_data h hm o.gamma hp
    obtain ⟨s,q,sc,h₁,h₂⟩ := shape.caps hc hr hc' ho hu hm'
    have pr := regular methods o h.pieceSide fr sc shape.one hb (edges_le_product h.pieceSide)
    have sub' := sub.mono (S := pieceSide G A) (T := pieceSide G B)
      (filter_subset _ _) (filter_subset _ _)
    refine Procedure.bind (pr.weaken ?_ (fun _ _ _ => id) le_rfl le_rfl) (by positivity)
      (discharge_both h.pieceSide sub' he (h₁.trans_le (min_le_left _ _))
        (h₂.trans_le (min_le_left _ _)))
    intro x hx
    apply hin s q sc.hq.le x
    rw [h₁,h₂]
    exact hx.1.cap h.pieceSide
  · have pr := h.pieceSide.exists_cover o.large shape.one ha he' o.log o.log_error
    have budget : elementaryBudget P t ≤ stepQuota k P t :=
      ((o.elementary_le_sub shape.one).trans (small_quota _ o.one shape.one)).trans
        (Nat.le_add_right _ _)
    have err : ε ≤ P ^ 4 * ε + (δ + δ) :=
      (le_mul_of_one_le_left he'.le (one_le_pow₀ o.one)).trans (le_add_of_nonneg_right
        (by positivity))
    refine Procedure.map (pr.weaken (fun x _ _ =>
      (h.pieceSide.volume_le_edges x).trans (le_of_not_gt hm')) (fun _ _ _ => id) budget err)
      (fun a => if a then none else some (⊥,⊥)) ?_
    intro x _ a ok
    split
    next ha => exact ok.mp ha
    next ha =>
      have hu' := (sq_nonneg _).trans hu.le
      have hw' := hu'.trans ho
      exact ⟨bot_le,bot_le,fun _ => by
        simp only [bottom_volume,one_mul]
        exact ⟨by positivity,hw',hu',by positivity⟩,fun hc => (ha (ok.mpr hc)).elim⟩

open Classical in
theorem incident [DecidableRel G.Adj] (methods : LocalMethods V k)
    (o : Overhead (Fintype.card V) P ε 400 L l) (h : Sides G A B)
    (shape : Shape X Y t) (hs : FitsSides A B X Y)
    (hm : 0 < G.edgeFinset.card) (hp : IsPiece G A B (partGamma (Fintype.card V)) dA dB)
    (hu : t ^ 2 < U) (hw : t ^ 2 < W) (sub : Calls A B P (pieceQuota k P t) δ) (he : 0 ≤ δ) :
    Procedure (stepQuota k P t) (P ^ 4 * ε + (δ + δ))
      (BothInput G (pieceSide G A) (pieceSide G B) U W)
      (StepGood G (pieceSide G A) (pieceSide G B) P U W 1) := by
  rcases le_total U W with le | le
  · exact ordered_piece methods o h shape hs hm hp hu le sub he
  · have hs' : FitsSides B A X Y := (hs.imp And.symm And.symm).symm
    have hp' : IsPiece G B A (partGamma (Fintype.card V)) dB dA :=
      ⟨hp.2.1,hp.1,hp.2.2.symm⟩
    exact flip_step (ordered_piece methods o h.flip shape hs' hm hp' hw le sub.flip he)

theorem invocation (methods : LocalMethods V k)
    (o : Overhead (Fintype.card V) P ε 400 L l) (h : Sides G A B)
    (shape : Shape X Y t) (hs : FitsSides A B X Y) (ha : 1 ≤ A.card * B.card)
    (sub : Calls A B P (pieceQuota k P t) (localError (A.card * B.card) P ε)) :
    Test G A B (totalQuota k P t) (↑(A.card * B.card) * P ^ 12 * ε) := by
  classical
  have hp := o.pos
  have he := o.error
  have hcount : (A.card : ℝ) * B.card ≤ 2 ^ (2 * L) := by
    have hA := (Nat.cast_le (α := ℝ) |>.mpr (card_le_univ A)).trans o.level.le
    have hB := (Nat.cast_le (α := ℝ) |>.mpr (card_le_univ B)).trans o.level.le
    rw [two_mul,pow_add]
    exact mul_le_mul hA hB (by positivity) (by positivity)
  obtain ⟨hA,hB⟩ := hs.both shape.order shape.size
  have err : ((↑(2 * L : ℕ) : ℝ) + 1) ^ 2 * roundError (A.card * B.card) P ε ≤
      ↑(A.card * B.card) * P ^ 12 * ε := by
    refine le_trans ?_ (o.global_error ha)
    rw [Nat.cast_add,Nat.cast_one]
    exact le_add_of_nonneg_left (by positivity)
  refine Test.weaken (matching_steps h o.large shape.one hA hB (o.roundError_pos _) o.log
    (o.log_roundError _) hcount (Nat.le_add_right _ _) ?_) (totalQuota_le o shape.one k) err
  intro H le U W hu hw
  have hδ : 0 ≤ localError (A.card * B.card) P ε := by unfold localError; positivity
  rw [← localError_add]
  refine (both_partition (h.mono le) o.count ((sq_nonneg _).trans hu.le)
    ((sq_nonneg _).trans hw.le) (by positivity) ?_).weaken
      (fun _ => id) (fun _ _ _ => id) (Nat.le_add_left _ _) le_rfl
  intro F inst hf hm dA dB piece
  exact incident methods o (h.mono (hf.trans le)) shape hs hm piece hu hw sub hδ

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
