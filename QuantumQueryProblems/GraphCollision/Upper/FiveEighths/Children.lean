import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Reduction
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Thin
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Slack
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RectanglesTest

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Two smaller volumes after the rectangle and prediction stages

A successful transcript either reports a collision or returns a small set of
rows and two subgraphs. On a negative input, one different volume bound
shrinks in each subgraph. On a positive input it suffices to retain a collision
or put one of its endpoints into the exceptional set.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} {A B : Finset V}
variable {P W m s q t σ θ η U U' : ℝ} {x : V → Bool}

open Classical in
/-- Real-valued volume with the adjacency decider chosen internally. -/
noncomputable def volume (G : SimpleGraph V) (A : Finset V) (x : V → Bool) : ℝ :=
  markedVol G A x

theorem volume_eq (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (x : V → Bool) :
    volume G A x = (markedVol G A x : ℝ) := by
  unfold volume
  congr

theorem volume_mono (le : H ≤ G) (A : Finset V) (x : V → Bool) :
    volume H A x ≤ volume G A x := by
  classical
  exact Nat.cast_le.mpr (vol_mono le A x)

theorem volume_nonneg (G : SimpleGraph V) (A : Finset V) (x : V → Bool) : 0 ≤ volume G A x :=
  Nat.cast_nonneg _

/-- A collision incident with an exceptional row. -/
def Incident (G : SimpleGraph V) (X : Finset V) (x : V → Bool) : Prop :=
  ∃ u ∈ X, ∃ v, G.Adj u v ∧ x u = true ∧ x v = true

theorem Incident.mono {X Y : Finset V} (h : Incident H X x) (le : H ≤ G) (sub : X ⊆ Y) :
    Incident G Y x := by
  obtain ⟨u,hu,v,e,hm,hn⟩ := h
  exact ⟨u,sub hu,v,le e,hm,hn⟩

abbrev Children (V : Type) := Option (Finset V × SimpleGraph V × SimpleGraph V)

/-- One invocation of the two-volume recurrence. In the signed branch the
second child is the empty graph. -/
def ChildrenGood (G : SimpleGraph V) (A B : Finset V) (P W U U' : ℝ)
    (x : V → Bool) : Children V → Prop
  | none => HasCollision G x
  | some (S,F,H) =>
    S ⊆ A ∧ (S.card : ℝ) ≤ 2 * A.card / W ∧ F ≤ G ∧ H ≤ G ∧
    (¬HasCollision G x → volume F A x ≤ U / P ^ 10 ∧ volume F B x ≤ U' ∧
      volume H A x ≤ U ∧ volume H B x ≤ U' / P ^ 10) ∧
    (HasCollision G x → Incident G S x ∨ HasCollision F x ∨ HasCollision H x)

theorem Sides.keep_collision (h : Sides H A B) (hu : Thin H A B x) (S L : Finset V) (hL : L ⊆ B) :
    HasCollision H x → Incident H S x ∨
      HasCollision (isolate (isolate H S) (B \ L)) x ∨
      signedPositive (isolate (isolate H S) L) A (B \ L) x := by
  intro hc
  obtain ⟨u,hu',v,hv,e,hxu,hxv⟩ := h.collision hc
  by_cases hvS : v ∈ S
  · exact Or.inl ⟨v,hvS,u,e.symm,hxv,hxu⟩
  by_cases huS : u ∈ S
  · exact Or.inl ⟨u,huS,v,e,hxu,hxv⟩
  have he : (isolate H S).Adj u v := ⟨e,huS,hvS⟩
  by_cases hl : u ∈ L
  · exact Or.inr (Or.inl ⟨u,v,⟨he,fun hn => (mem_sdiff.mp hn).2 hl,
      fun hn => disjoint_left.mp h.disj hv (mem_sdiff.mp hn).1⟩,hxu,hxv⟩)
  right
  right
  refine ⟨u,mem_sdiff.mpr ⟨hu',hl⟩,v,hv,⟨he,hl,?_⟩,hxu,hxv,?_⟩
  · exact fun hn => disjoint_left.mp h.disj hv (hL hn)
  · exact fun w hw ew => hu u hu' hxu v hv e hxv w hw ew.1.1

theorem bottom_volume (A : Finset V) (x : V → Bool) : volume ⊥ A x = 0 := by
  classical
  rw [volume_eq]
  simp [markedVol]

/-- Project a transcript to its two graphs. Check the size of the exceptional set
before using it, including on inputs where the estimates have no guarantee. -/
noncomputable def children (H : SimpleGraph V) [DecidableRel H.Adj] (A B X : Finset V)
    (τ W : ℝ) (test found : Bool) (o : Transcript V) : Children V :=
  let S := o.1
  let K := isolate H S
  let L := lowSet K o.2.1 B τ
  if found || o.2.2 then none
  else if S ⊆ A ∧ (S.card : ℝ) ≤ A.card / W then
    some (X ∪ S, isolate K (B \ L), if test then ⊥ else isolate K L)
  else none

noncomputable def readHigh (a b m s q t : ℝ) : Bool :=
  decide (crossTolerance a b m s q < signedTolerance a b m s t)

variable [DecidableRel H.Adj]

theorem children_correct (hg : Sides G A B) (le : H ≤ G) {X : Finset V}
    (hX : X ⊆ A) (hX' : (X.card : ℝ) ≤ A.card / W)
    (scale : Scale A.card B.card m s q t σ) (w : Slack P W σ)
    (hd : t ^ 3 ≤ A.card * (B.card : ℝ) * s)
    (hη : η = tolerance A.card B.card m s q t) (hθ : θ = A.card * s / t)
    (ht : Thin G A B x) (hvol : ¬HasCollision G x →
      volume G A x ≤ s ^ 2 * m ∧ volume G B x ≤ q * m)
    {test found : Bool} (hcase : test = readHigh A.card B.card m s q t)
    (hfound : if found then HasCollision G x else
      HasCollision G x → HasCollision H x ∨ Incident G X x)
    {o : Transcript V}
    (hr : Reduced G H A B (P * s ^ 2) (η ^ 2 / θ) (η / P ^ 60) (P * (m / B.card))
      (s ^ 2 * m / B.card / P ^ 12)
      (energyBound P (m / A.card) (m / B.card) (m / t ^ 2) q) test x o) :
    ChildrenGood G A B P W (s ^ 2 * m) (q * m) x
      (children H A B X (s ^ 2 * m / B.card / P ^ 12) W test found o) := by
  classical
  have he : 0 < η := hη.symm ▸ scale.tol_pos
  have hp := w.pos
  have hW : 0 < W := zero_lt_one.trans_le w.w_one
  have hm := scale.hm
  have hq := scale.hq
  have hsp := scale.hs
  have htp : 0 < θ := by rw [hθ]; have := scale.ha; have := scale.ht; positivity
  let K := isolate H o.1
  let L := lowSet K o.2.1 B (s ^ 2 * m / B.card / P ^ 12)
  have lK : K ≤ G := le_trans (show K ≤ H from fun _ _ e => e.1) le
  have lF : isolate K (B \ L) ≤ G := fun _ _ e => lK e.1
  have lH : isolate K L ≤ G := fun _ _ e => lK e.1
  have ng (hn : ¬HasCollision G x) := hr.1 hn
  have size (hn : ¬HasCollision G x) : o.1 ⊆ A ∧ (o.1.card : ℝ) ≤ A.card / W := by
    obtain ⟨_,hsub,hsize,_⟩ := ng hn
    refine ⟨hsub,?_⟩
    rw [le_div_iff₀ hW]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < η ^ 2 / θ)
    calc
      o.1.card * W * (η ^ 2 / θ) = o.1.card * (η ^ 2 / θ) * W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsize hW.le
      _ = A.card * (P * s ^ 2 * energyBound P (m / A.card) (m / B.card)
          (m / t ^ 2) q * W) := by ring
      _ ≤ _ := by
        rw [hη,hθ]
        exact mul_le_mul_of_nonneg_left (scale.exceptional w) (by positivity)
  unfold children
  dsimp only
  split
  next ha =>
    change HasCollision G x
    by_contra hn
    have hf : found = false := by
      cases found
      · rfl
      · exact (hn (by simpa using hfound)).elim
    simp [hf,(ng hn).1] at ha
  next ha =>
    have hc : o.2.2 = false := by
      cases h : o.2.2
      · rfl
      · simp [h] at ha
    have hf : found = false := by simpa [hc] using ha
    simp only [hf,Bool.false_eq_true,ite_false] at hfound
    split
    next hs =>
      let J := if test then (⊥ : SimpleGraph V) else isolate K L
      have lj : J ≤ G := by unfold J; split <;> first | exact bot_le | exact lH
      refine ⟨union_subset hX hs.1,?_,lF,lj,?_,?_⟩
      · refine le_trans (Nat.cast_le.mpr (card_union_le X o.1)) ?_
        push_cast
        rw [mul_div_assoc]
        linarith [hs.2]
      · intro hn
        have pred := (ng hn).2.2.2
        refine ⟨?_,(volume_mono lF B x).trans (hvol hn).2,
          (volume_mono lj A x).trans (hvol hn).1,?_⟩
        · rw [volume_eq]
          refine pred.low.trans ?_
          rw [hη]
          exact scale.low w hd
        · change volume J B x ≤ _
          unfold J
          split
          · rw [bottom_volume]
            positivity
          next hnot =>
            rw [hcase,readHigh,decide_eq_true_eq] at hnot
            rw [volume_eq]
            refine pred.high.trans ?_
            rw [hη,tolerance,max_eq_left (le_of_not_gt hnot)]
            exact scale.high w
      · intro col
        rcases hfound col with e | e
        · have ht' := ht.mono le (Subset.refl _) (Subset.refl _)
          rcases (hg.mono le).keep_collision ht' o.1 L (filter_subset _ _) e with h | h | h
          · exact Or.inl (h.mono le subset_union_right)
          · exact Or.inr (Or.inl h)
          · right
            right
            change HasCollision J x
            have hnot : test ≠ true := fun ht => Bool.false_ne_true (hc.symm.trans (hr.2 ht h))
            rw [show J = isolate K L by simp [J,hnot]]
            exact h.hasCollision
        · exact Or.inl (e.mono le_rfl subset_union_left)
    next hs =>
      change HasCollision G x
      by_contra hn
      exact hs (size hn)

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
