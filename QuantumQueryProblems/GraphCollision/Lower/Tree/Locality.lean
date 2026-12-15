import QuantumQueryProblems.GraphCollision.Lower.Tree.Action

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Locality at a prefix

A terminal index influences the flag count only at its own ancestors.
An orientation in another subtree therefore leaves the entire count at
the planted prefix unchanged, even when it changes flags higher up.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

lemma Shared.symm {i : Fin (k + 1)} {t u : Path X} (ht : Shared i t u) :
    Shared i u t := fun j hj => (ht j hj).symm

lemma Below.shared {i : Fin (k + 1)} {t u : Path X} {g : Node X}
    (hb : Below i t g) (hu : Through u g) : Shared i t u := by
  obtain ⟨w, hw, hi, hs⟩ := hb
  have he := (child_eq.mp (hw.trans hu.symm)).1
  exact fun j hj => (hs j hj).trans (congrFun he ⟨j, Nat.lt_of_lt_of_le hj hi⟩)

namespace Design

variable (D : Design A X Y) {e : D.edges} {i : Fin (k + 1)}

lemma req_below {a : A} {t : Path X} {g : Node X} {b : Bool}
    (hr : D.req a t (.inl g) b) (hb : Below i e.1.2.1 g) : Shared i t e.1.2.1 := by
  obtain ⟨j, P, l⟩ := g
  obtain ⟨u, hu, hi, hs⟩ := hb
  have hr' : P = pathPrefix t j := hr.1
  have hp : pathPrefix u j = P := congrArg Prod.fst
    (eq_of_heq (Sigma.mk.inj_iff.mp hu).2)
  exact fun v hv => (congrFun (hp.trans hr').symm ⟨v, Nat.lt_of_lt_of_le hv hi⟩).trans
    (hs v hv).symm

lemma count_eq {j l : D.Row e}
    (ha : ∀ a u, Shared i e.1.2.1 u → (j.1.1 a = some u ↔ l.1.1 a = some u))
    (ht : ∀ y : Path X × Y, Shared i e.1.2.1 y.1 → j.1.2 (.inr y) = l.1.2 (.inr y))
    (hg : ∀ g, Below i e.1.2.1 g → j.1.2 (.inl g) = l.1.2 (.inl g)) :
    D.count e j i = D.count e l i := by
  classical
  unfold count
  dsimp only
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine congrArg Finset.card (filter_congr fun a _ => ?_)
    exact exists_congr fun u => and_congr_left (ha a u)
  · refine congrArg Finset.card (filter_congr fun y _ => ?_)
    exact and_congr_left fun hy => by rw [ht y hy]
  · refine congrArg Finset.card (filter_congr fun g _ => ?_)
    by_cases hb : Below i e.1.2.1 g
    · rw [hg g hb]
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun y => ?_
      exact forall_congr' fun hy => by rw [ht y (hb.shared hy)]
    simp [hb]

lemma point_count_eq {a : A} (hne : ∀ t ∈ D.paths a, ¬Shared i t e.1.2.1)
    {t : Path X} (ht : t ∈ D.paths a) {j l : D.Row e}
    (ha : ∀ u, u ≠ a → j.1.1 u = l.1.1 u)
    (hh : ∀ h, (¬∃ b, D.req a t h b) → j.1.2 h = l.1.2 h) :
    D.count e j i = D.count e l i := by
  refine D.count_eq ?_ ?_ ?_
  · intro u w hw
    by_cases he : u = a
    · subst u
      exact iff_of_false (fun h => hne _ (j.2.1 _ _ h).1 hw.symm)
        (fun h => hne _ (l.2.1 _ _ h).1 hw.symm)
    rw [ha u he]
  · intro y hy
    apply hh
    rintro ⟨b, hb⟩
    have he : y.1 = t := hb.1
    exact hne t ht (he ▸ hy.symm)
  · intro g hg
    apply hh
    rintro ⟨b, hb⟩
    exact hne t ht (D.req_below hb hg)

lemma label_count_eq {y : Path X × Y} (hne : ¬Shared i y.1 e.1.2.1)
    {j l : D.Row e} (ha : j.1.1 = l.1.1)
    (hh : ∀ h, (¬∃ b, visibleReq y h b) → j.1.2 h = l.1.2 h) :
    D.count e j i = D.count e l i := by
  refine D.count_eq (fun a u _ => by rw [ha]) ?_ ?_
  · intro w hw
    apply hh
    rintro ⟨b, hb⟩
    have he : w = y := hb.1
    exact hne (he ▸ hw.symm)
  · intro g hg
    apply hh
    rintro ⟨b, hb⟩
    obtain ⟨v, he⟩ := hb.1
    subst g
    exact hne (hg.shared (show Through y.1 (child y.1 v (y.1 v)) from rfl)).symm

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
