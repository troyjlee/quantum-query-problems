import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VolumeBudget
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.FromDense

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Closing the recursion with the single-bucket algorithm

The dense branch passes only original exceptional rows to the enclosing
recursion. In particular both residual volume graphs can be empty.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} {A B R T : Finset V}
variable {P m s t v U q ε : ℝ} {k L l : ℕ} {F F' : Bucket.Filter V} {x : V → Bool}


open QuantumQueryComplexity

lemma BucketMethod.dense (method : BucketMethod V k) (hk : 4100 ≤ k) :
    DenseMethod V k := by
  classical
  intro P ε m s q t L l o G _ A B c d
  have h := Bucket.loop method o d L c (Bucket.valid_id B le_rfl) le_rfl
    (Bucket.support_budget o d)
  have weak := h.weaken (pre' := LocalInput G A B k P m s q t)
    (fun _ => Bucket.start o c) (fun _ _ _ => id)
    (Bucket.total_quota o hk c.one) (Bucket.total_error o)
  refine weak.map (Option.map (fun S => (S,∅,⊥,⊥))) ?_
  rintro y _ (_|S) hy
  · exact hy
  obtain ⟨hs,hsz,hc⟩ := hy
  have hq := c.scale.hq
  have hm := d.hm
  have hp := o.pos
  refine ⟨⟨hs,hsz.trans (Bucket.total_rows o _)⟩,⟨empty_subset _,?_⟩,
    bot_le,bot_le,?_,fun hcol => Or.inl (hc hcol)⟩
  · rw [card_empty,Nat.cast_zero]; positivity
  intro _
  simp only [bottom_volume]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

lemma BucketMethod.localMethods (method : BucketMethod V k) (hk : 4100 ≤ k) :
    LocalMethods V k := DenseMethod.localMethods (method.dense hk) hk

variable [DecidableRel G.Adj] {X Y : ℝ}

theorem exists_rect_of_buckets (method : BucketMethod V k) (hk : 4100 ≤ k)
    (h : Sides G A B) (hs : FitsSides A B X Y) (hy : 1 ≤ Y) (hxy : Y ≤ X) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W),
      ComputesWithErrorOn alg (unrestrictedBudget (Fintype.card V) k (rectTarget X Y))
        id (graphCollision G) (1 / 16) := by
  obtain ⟨_,⟨W,fw,dw,alg,he⟩,yes,no⟩ := rectangular (method.localMethods hk) h hs hy hxy
  refine ⟨W,fw,dw,alg,fun y => ?_⟩
  rw [he y]
  by_cases hc : HasCollision G y
  · rw [(graphCollision_eq_true_iff y).mpr hc]
    exact yes y hc
  rw [Bool.eq_false_iff.mpr (mt (graphCollision_eq_true_iff y).mp hc)]
  exact no y hc

theorem rect_of_buckets (method : BucketMethod V k) (hk : 4100 ≤ k)
    (h : Sides G A B) (hs : FitsSides A B X Y) (hy : 1 ≤ Y) (hxy : Y ≤ X) :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      constant k * rectTarget X Y * (1 + Real.log (Fintype.card V + 1)) ^ logPower k := by
  obtain ⟨_,_,_,_,hx⟩ := exists_rect_of_buckets method hk h hs hy hxy
  have hq := qQueryOn_le (hx.mono (by norm_num : (1 : ℝ) / 16 ≤ 1 / 3))
  exact (Nat.cast_le.mpr hq).trans (unrestrictedBudget_le (by omega) _
    ((Real.one_le_sqrt.mpr (hy.trans hxy)).trans (le_max_left _ _)))

end
end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
