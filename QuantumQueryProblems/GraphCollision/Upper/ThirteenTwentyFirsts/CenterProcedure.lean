import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.CenterPlan

set_option linter.style.header false

/-!
# Operational row peeling

Restore all edges at exceptional rows before applying the existing
rectangle testing lemma. The test has no exceptional columns. Any
collision it leaves in the restored graph is handled by one of the
two promised outcomes for the original plan.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} {A B : Finset V}
variable {P d D C s T E q : ℝ} {J k l L : ℕ}

namespace Transpose

def restore (G H : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ (H.Adj v w ∨ v ∈ X ∨ w ∈ X)
  symm := ⟨by
    rintro v w ⟨e,he | hv | hw⟩
    · exact ⟨e.symm,.inl he.symm⟩
    · exact ⟨e.symm,.inr (.inr hv)⟩
    · exact ⟨e.symm,.inr (.inl hw)⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

omit [Fintype V] [DecidableEq V] in
theorem restored_collision {X : Finset V} {x : V → Bool}
    (hc : HasCollision (restore G H X) x) : HasCollision H x ∨ Incident G X x := by
  obtain ⟨u,v,⟨e,he | hu | hv⟩,mu,mv⟩ := hc
  · exact .inl ⟨u,v,he,mu,mv⟩
  · exact .inr ⟨u,hu,v,e,mu,mv⟩
  · exact .inr ⟨v,hv,u,e.symm,mv,mu⟩

theorem Plan.procedure (plan : Plan G H A B P q T E k) (hT : 0 ≤ T) (hl : 1 ≤ l) :
    ∃ X : Finset V, X ⊆ A ∧ (X.card : ℝ) ≤ E ∧
      Procedure (k * (4 * l * averageTestBudget (Fintype.card V) T)) (k * (1 / 2) ^ l)
        (rectanglePre G A P q) (rectanglePost G H X) := by
  classical
  obtain ⟨X,fs,hx,hX,hlen,hfits,hcov⟩ := plan.trace
  have plan' : RectanglePlan G (restore G H X) B A P q T 0 k := by
    refine ⟨fun _ _ h => h.1,∅,fs,empty_subset _,by simp,hlen,hfits,?_⟩
    intro v w e
    rcases hcov v w e with h | hv | hw | hit
    · exact .inl ⟨e,.inl h⟩
    · exact .inl ⟨e,.inr (.inl hv)⟩
    · exact .inl ⟨e,.inr (.inr hw)⟩
    · exact .inr (.inr (.inr hit))
  obtain ⟨Y,_,hY,proc⟩ := plan'.procedure (by positivity : (0 : ℝ) ≤ (1 / 2) ^ l)
    (fun F hF => hF.exists_averageTest_amplified G hT hl)
  refine ⟨X,hx,hX,proc.weaken (fun _ => id) ?_ le_rfl le_rfl⟩
  intro x _ o ho
  cases o
  · intro hc
    rcases ho hc with h | ⟨v,hv,_⟩
    · exact restored_collision h
    · have h : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr (show Y.Nonempty from ⟨v,hv⟩)
      exact (h.not_ge hY).elim
  · exact ho

theorem procedureOfRows [DecidableRel G.Adj]
    (param : RowParams (Fintype.card V) P d C q J L)
    (events : (A.card : ℝ) + 1 + A.card * B.card < Real.exp P)
    (fr : RectangleFrame G A B P d D) (hl : 1 ≤ l) :
    ∃ (H : SimpleGraph V) (X : Finset V),
      H ≤ G ∧ X ⊆ A ∧ (X.card : ℝ) ≤ A.card / P ^ J ∧
      (∀ [DecidableRel H.Adj], RectangleCaps H A d C q L) ∧
      Procedure (rectangleTestBudget (Fintype.card V) L l (rectangleBudget A P d C J))
        ((L : ℝ) ^ 2 * (1 / 2) ^ l) (rectanglePre G A P q) (rectanglePost G H X) := by
  obtain ⟨H,plan,caps⟩ := pruning param events fr
  have hbudget : 0 ≤ rectangleBudget A P d C J := by
    have := param.large
    have := param.row_degree
    have := param.scale
    unfold rectangleBudget
    positivity
  obtain ⟨X,hx,hX,proc⟩ := plan.procedure hbudget hl
  refine ⟨H,X,plan.sub,hx,hX,@caps,?_⟩
  rw [Nat.cast_pow] at proc
  exact proc

theorem procedure [DecidableRel G.Adj]
    (param : RectangleParams A B P d D C q J L)
    (events : (A.card : ℝ) + 1 + A.card * B.card < Real.exp P)
    (fr : RectangleFrame G A B P d D) (hl : 1 ≤ l) :
    ∃ (H : SimpleGraph V) (X : Finset V),
      H ≤ G ∧ X ⊆ A ∧ (X.card : ℝ) ≤ A.card / P ^ J ∧
      (∀ [DecidableRel H.Adj], RectangleCaps H A d C q L) ∧
      Procedure (rectangleTestBudget (Fintype.card V) L l (rectangleBudget A P d C J))
        ((L : ℝ) ^ 2 * (1 / 2) ^ l) (rectanglePre G A P q) (rectanglePost G H X) := by
  exact procedureOfRows (J := J) (L := L)
    ⟨param.large,param.logarithm,param.levels,param.row_degree,param.density,param.scale⟩
    events fr hl

end Transpose

theorem peeled_of_caps [DecidableRel G.Adj]
    (param : RectangleParams A B P d D (reducedScale P C) (s ^ 2) J L)
    (fr : RectangleFrame G A B P d D)
    (cap : RectangleCaps G A d (reducedScale P C) (s ^ 2) L) : Peeled G A d D C s P := by
  have hc := param.scale
  have hl : (Fintype.card V : ℝ) < reducedScale P C * 2 ^ L :=
    param.levels.trans_le (le_mul_of_one_le_left (by positivity) hc)
  have hd := param.row_degree
  have hD := param.col_degree
  intro u hu
  exact ⟨cap.energy fr (by linarith) (by linarith)
    (by linarith) param.density param.large param.logarithm hl hu,
    fun _ hh => cap.tail (by linarith) (by linarith)
      param.density param.large param.logarithm hl hu hh⟩

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
