import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Rectangles
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Procedure
import QuantumQueryComplexity.Quantum.PromiseOr

/-!
# Composing the tests of a rectangle plan

The tests can be run sequentially. Correct rejection requires a bound
on the column marks only for inputs with no collision. A positive input
need only be detected when its collision has been deleted.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


open QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} {A B : Finset V}
variable {P q T D ε : ℝ} {k b : ℕ}

def RectangleFamily.Positive (F : RectangleFamily V) (G : SimpleGraph V)
    (x : V → Bool) : Prop :=
  ∃ i ∈ F.centers, ∃ v ∈ F.rows i, ∃ w ∈ F.cols i,
    G.Adj v w ∧ x v = true ∧ x w = true

def rectangleNegative (G : SimpleGraph V) (B : Finset V) (P q : ℝ) (x : V → Bool) : Prop :=
  ¬ HasCollision G x ∧ ((B ∩ marked x).card : ℝ) ≤ P * B.card * q

def rectanglePre (G : SimpleGraph V) (B : Finset V) (P q : ℝ) (x : V → Bool) : Prop :=
  ¬ HasCollision G x → ((B ∩ marked x).card : ℝ) ≤ P * B.card * q

private def rectangleSuccess (G : SimpleGraph V) (fs : List (RectangleFamily V))
    (x : V → Bool) (o : Bool) : Prop :=
  if o then HasCollision G x else ¬ ∃ F ∈ fs, F.Positive G x

private theorem rectangle_single (G : SimpleGraph V) (F : RectangleFamily V)
    (hε : 0 ≤ ε)
    (test : ∃ Q, Realizes (id : (V → Bool) → V → Bool) b Q ∧
      IsPromiseLaw Q (F.Positive G) (rectangleNegative G B P q) ε) :
    Procedure b ε (rectanglePre G B P q) (rectangleSuccess G [F]) := by
  classical
  obtain ⟨Q,hQ,hpos,hneg⟩ := test
  refine Procedure.test hQ id hε ?_
  intro x hx o ho
  cases o
  · simp only [rectangleSuccess, id_eq, Bool.false_eq_true, ite_false, List.mem_singleton,
      exists_eq_left, not_not] at ho
    refine ⟨?_, hpos x ho⟩
    obtain ⟨i, _, v, _, w, _, hvw, hv, hw⟩ := ho
    exact ⟨v, w, hvw, hv, hw⟩
  · change ¬HasCollision G x at ho
    refine ⟨?_, hneg x ⟨ho, hx ho⟩⟩
    simp only [rectangleSuccess, id_eq, Bool.not_true, Bool.false_eq_true, ite_false,
      List.mem_singleton, exists_eq_left]
    rintro ⟨i, _, v, _, w, _, hvw, hv, hw⟩
    exact ho ⟨v, w, hvw, hv, hw⟩

private theorem rectangle_list (G : SimpleGraph V) (fs : List (RectangleFamily V))
    (hε : 0 ≤ ε)
    (tests : ∀ F ∈ fs, ∃ Q, Realizes (id : (V → Bool) → V → Bool) b Q ∧
      IsPromiseLaw Q (F.Positive G) (rectangleNegative G B P q) ε) :
    Procedure (fs.length * b) (fs.length * ε)
      (rectanglePre G B P q) (rectangleSuccess G fs) := by
  induction fs with
  | nil =>
    exact Procedure.ret false (by simp [rectangleSuccess]) (by simp)
  | cons F fs ih =>
    have first := rectangle_single G F hε (tests F (List.mem_cons_self ..))
    have tail := ih (fun f hf => tests f (List.mem_cons_of_mem _ hf))
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm (fs.length * b) b,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((fs.length : ℝ) * ε) ε]
    refine first.bind (post := rectangleSuccess G (F :: fs)) (by positivity) ?_
    intro o
    cases o
    · refine tail.weaken (fun _ hx => hx.1) ?_ le_rfl le_rfl
      intro x hx o ho
      cases o
      · change ¬ ∃ f ∈ F :: fs, f.Positive G x
        rintro ⟨f,hf,hpos⟩
        rcases List.mem_cons.mp hf with h | h
        · exact hx.2 ⟨f, by simp [h], hpos⟩
        · exact ho ⟨f,h,hpos⟩
      · exact ho
    · exact Procedure.ret true (fun _ hx => hx.2) (by positivity)

/-- If all tested rectangles reject, every surviving collision either
remains in H or has an endpoint among the exceptional rows. -/
def rectanglePost (G H : SimpleGraph V) (X : Finset V) (x : V → Bool) (o : Bool) : Prop :=
  if o then HasCollision G x else
    HasCollision G x → HasCollision H x ∨
      ∃ u ∈ X, ∃ v, G.Adj u v ∧ x u = true ∧ x v = true

/-- Lift a uniform one-family test to an arbitrary rectangle plan. -/
theorem RectanglePlan.procedure [DecidableRel G.Adj] [DecidableRel H.Adj]
    (plan : RectanglePlan G H A B P q T D k) (hε : 0 ≤ ε)
    (tests : ∀ F : RectangleFamily V, F.Fits A B P q T →
      ∃ Q, Realizes (id : (V → Bool) → V → Bool) b Q ∧
        IsPromiseLaw Q (F.Positive G) (rectangleNegative G B P q) ε) :
    ∃ X : Finset V, X ⊆ A ∧ (X.card : ℝ) ≤ D ∧
      Procedure (k * b) (k * ε) (rectanglePre G B P q) (rectanglePost G H X) := by
  obtain ⟨X,fs,hx,hX,hlen,hfits,hcov⟩ := plan.collision_cover
  have hl := rectangle_list G fs hε (fun F hF => tests F (hfits F hF))
  refine ⟨X,hx,hX,hl.weaken (fun _ => id) ?_ (by gcongr) (by gcongr)⟩
  intro x _ o ho
  cases o
  · intro h
    rcases hcov x h with hh | he | hf
    · exact Or.inl hh
    · exact Or.inr he
    · exact (ho hf).elim
  · exact ho

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
