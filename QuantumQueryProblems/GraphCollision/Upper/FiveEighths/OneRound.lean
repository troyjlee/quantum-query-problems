import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.IncidentSides
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RoundPartition

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Calling the smaller procedure on exceptional rows and summing one round
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {P m ε δ t X Y U W : ℝ} {dA dB J L l b : ℕ}

def Decides (G : SimpleGraph V) (A B : Finset V) (b : ℕ) (δ : ℝ) : Prop :=
  Procedure b δ (Thin G A B) (fun x out => out = true ↔ HasCollision G x)

def Smaller (A B : Finset V) (P : ℝ) (J b : ℕ) (δ : ℝ) : Prop :=
  ∀ S ⊆ A, (S.card : ℝ) ≤ 2 * A.card / P ^ J → ∀ T ⊆ B,
    ∀ H : SimpleGraph V, Sides H S T → Decides H S T b δ

theorem Smaller.mono {C D : Finset V} (h : Smaller A B P J b δ) (hp : 0 < P)
    (ha : C ⊆ A) (hb : D ⊆ B) : Smaller C D P J b δ := by
  intro S hs hm T ht H hg
  refine h S (hs.trans ha) (hm.trans ?_) T (ht.trans hb) H hg
  gcongr

open Classical in
/-- Testing the row-restricted graph discharges all obligations on the
exceptional set. It uses the original mark oracle. -/
theorem discharge (h : Sides G A B) (sub : Smaller A B P J b δ)
    (he : 0 ≤ δ) (hu : m ≤ U) {m' : ℝ} (hw : m' ≤ W)
    (o : Children V) :
    Procedure b δ (fun x => StepInput G A B U W x ∧ ChildrenGood G A B P (P ^ J) m m' x o)
      (StepGood G A B P U W 1) := by
  classical
  rcases o with _ | ⟨S,F,K⟩
  · exact Procedure.ret none (fun _ hx => hx.2) he
  by_cases hsize : S ⊆ A ∧ (S.card : ℝ) ≤ 2 * A.card / P ^ J
  · let H := isolate G (A \ S)
    have le : H ≤ G := fun _ _ e => e.1
    have pr := sub S hsize.1 hsize.2 B (Subset.refl _) H (h.restrict_rows hsize.1).flip
    unfold Decides at pr
    refine Procedure.map (pr.weaken
      (fun _ hx => hx.1.1.mono le hsize.1 (Subset.refl _)) (fun _ _ _ => id) le_rfl le_rfl)
      (fun accept => if accept then none else some (F,K)) ?_
    intro x hx accept ok
    obtain ⟨_,_,lf,lk,neg,pos⟩ := hx.2
    split
    next ha =>
      obtain ⟨u,v,e,hu',hv⟩ := ok.mp ha
      exact ⟨u,v,le e,hu',hv⟩
    next ha =>
      refine ⟨lf,lk,fun hn => ?_,fun hc => ?_⟩
      · obtain ⟨h₁,h₂,h₃,h₄⟩ := neg hn
        simp only [one_mul]
        exact ⟨h₁.trans (by gcongr),h₂.trans hw,h₃.trans hu,h₄.trans (by gcongr)⟩
      · refine (pos hc).resolve_left ?_
        rintro ⟨u,hs,v,e,hu',hv⟩
        have hv' := h.row (hsize.1 hs) e
        exact ha (ok.mpr ⟨u,v,⟨e,fun hn => (mem_sdiff.mp hn).2 hs,
          fun hn => disjoint_left.mp h.disj (mem_sdiff.mp hn).1 hv'⟩,hu',hv⟩)
  · exact Procedure.ret none (fun _ hx => (hsize ⟨hx.2.1,hx.2.2.1⟩).elim) he

/-- Either orientation of the original side bounds is allowed. -/
def FitsSides (A B : Finset V) (X Y : ℝ) : Prop :=
  (A.card : ℝ) ≤ X ∧ (B.card : ℝ) ≤ Y ∨ (A.card : ℝ) ≤ Y ∧ (B.card : ℝ) ≤ X

theorem FitsSides.mono {C D : Finset V} (h : FitsSides A B X Y)
    (ha : C ⊆ A) (hb : D ⊆ B) : FitsSides C D X Y := by
  have ha' := Nat.cast_le (α := ℝ) |>.mpr (card_le_card ha)
  have hb' := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hb)
  exact h.imp (fun k => ⟨ha'.trans k.1,hb'.trans k.2⟩) (fun k => ⟨ha'.trans k.1,hb'.trans k.2⟩)

theorem FitsSides.both (h : FitsSides A B X Y) (hxy : Y ≤ X) (ht : X ≤ t ^ 2) :
    (A.card : ℝ) ≤ t ^ 2 ∧ (B.card : ℝ) ≤ t ^ 2 :=
  h.elim (fun k => ⟨k.1.trans ht,k.2.trans (hxy.trans ht)⟩)
    (fun k => ⟨k.1.trans (hxy.trans ht),k.2.trans ht⟩)

structure Target (X Y P t : ℝ) (J : ℕ) : Prop where
  small : 1 ≤ Y
  order : Y ≤ X
  rect : X ≤ Y ^ 2
  one : 1 ≤ t
  size : X ≤ t ^ 2
  power : X ^ 3 * Y ^ 2 * (P ^ J) ^ 2 ≤ t ^ 8

noncomputable def pieceRoundBudget (P t : ℝ) (J b : ℕ) :=
  regularBudget P t J + b + elementaryBudget P t

open Classical in
theorem incident_step (o : Overhead (Fintype.card V) P ε J L l) (h : Sides G A B)
    (ht : Target X Y P t J) (hs : FitsSides A B X Y)
    (hm : 0 < G.edgeFinset.card) (hm0 : G.edgeFinset.card * t ^ 4 ≤ (X * Y) ^ 2)
    (hp : IsPiece G A B (partGamma (Fintype.card V)) dA dB)
    (hu : t ^ 2 < U) (hw : t ^ 2 < W) (sub : Smaller A B P J b δ) (he : 0 ≤ δ) :
    Procedure (pieceRoundBudget P t J b) (P ^ 4 * ε + δ + ε)
      (StepInput G (pieceSide G A) (pieceSide G B) U W)
      (StepGood G (pieceSide G A) (pieceSide G B) P U W 1) := by
  classical
  have hP := o.pos
  have he' := o.error
  have ht' := zero_lt_one.trans_le ht.one
  have hc := hs.mono (C := pieceSide G A) (D := pieceSide G B)
    (filter_subset _ _) (filter_subset _ _)
  obtain ⟨ha,hb⟩ := hc.both ht.order ht.size
  by_cases hm' : t ^ 2 < G.edgeFinset.card
  · obtain ⟨hr,hc',fr,hin⟩ := regular_data h hm o.gamma hp
    obtain ⟨s,q,hsc,h₁,h₂⟩ := capped_scale o hr hc' ht' (zero_lt_one.trans_le ht.small)
      ht.order ht.rect hc hm0 ht.power hu hw hm'
    have pr := regular_piece o h.pieceSide fr hsc ht.one ha hb
    have sub' := sub.mono (C := pieceSide G A) (D := pieceSide G B) hP
      (filter_subset _ _) (filter_subset _ _)
    refine Procedure.weaken (Procedure.bind (pr.weaken ?_ (fun _ _ _ => id) le_rfl le_rfl)
      he (discharge h.pieceSide sub' he (h₁.trans_le (min_le_left _ _))
        (h₂.trans_le (min_le_left _ _)))) (fun _ => id) (fun _ _ _ => id)
      (Nat.le_add_right _ _) (le_add_of_nonneg_right he'.le)
    intro x hx
    apply hin s q hsc.hq.le x
    rw [h₁,h₂]
    exact hx.cap h.pieceSide
  · have pr := h.pieceSide.exists_cover o.large ht.one ha he' o.log o.log_error
    refine Procedure.map (pr.weaken (fun x _ _ =>
      (h.pieceSide.volume_le_edges x).trans (le_of_not_gt hm')) (fun _ _ _ => id)
      (Nat.le_add_left _ _) (le_add_of_nonneg_left (by positivity)))
      (fun a => if a then none else some (⊥,⊥)) ?_
    intro x _ a ok
    split
    next ha => exact ok.mp ha
    next ha =>
      have hu' := (sq_nonneg _).trans hu.le
      have hw' := (sq_nonneg _).trans hw.le
      exact ⟨bot_le,bot_le,fun _ => by
        simp only [bottom_volume,one_mul]
        exact ⟨by positivity,hw',hu',by positivity⟩,fun hc => (ha (ok.mpr hc)).elim⟩

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
