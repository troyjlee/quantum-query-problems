import QuantumQueryProblems.GraphCollision.Lower.Tree.LabelSpace

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Releasing the constraints around a fixed column

The positive basis vectors expand into disjoint sets of common-basis
coordinates. The newly free indices are exactly the constraints imposed
by the planted point alone, other than the active path and planted label.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges}

def released (e : D.edges) (j : D.Row e) : Finset (Register X Y) := by
  classical
  exact univ.filter fun h => D.req e.1.1 e.1.2.1 h false ∧ h ≠ .inr e.1.2 ∧
    ¬ D.negative.forced j.1.1 h false

theorem mem_released (e : D.edges) (j : D.Row e) (h : Register X Y) :
    h ∈ D.released e j ↔ D.req e.1.1 e.1.2.1 h false ∧ h ≠ .inr e.1.2 ∧
      ¬ D.negative.forced j.1.1 h false := by simp [released]

theorem released_free {j : D.Row e} {h : Register X Y} (hh : h ∈ D.released e j) :
    ¬ ∃ d, (D.labelRule e.1.2).forced j.1.1 h d := by
  obtain ⟨hr,hne,hn⟩ := (D.mem_released _ _ _).mp hh
  rintro ⟨b,hb⟩
  cases b with
  | true => exact j.2.2.1 h false (.inl hr) (D.pin_monotone e _ _ _ hb)
  | false =>
    rcases hb with hp | hs
    · rcases h with ⟨i,P,g⟩ | y
      · exact Bool.false_ne_true hp.2.2
      exact hne (congrArg Sum.inr hp.1)
    exact hn (.inr hs)

theorem zero_released {j : D.Row e} {h : Register X Y} (hh : h ∈ D.released e j) :
    j.1.2 h = false := j.2.2.2 h false (.inl ((D.mem_released e j h).mp hh).1)

/-- Introduce the indicated standard-basis excitations on the newly free positions. -/
def emit (e : D.edges) (j : D.Row e) (S : Finset (Register X Y)) : D.LabelIdx e.1.2 :=
  ⟨(j.1.1,fun h => if h ∈ S ∧ h ∈ D.released e j then true else j.1.2 h),
    (D.anchor e j).2.1, (D.anchor e j).2.2.1, by
      intro h b hb
      have hn : h ∉ D.released e j := fun hh => D.released_free hh ⟨b,hb⟩
      simp only [hn, and_false, ite_false]
      exact j.2.2.2 h b (D.pin_monotone _ _ _ _ hb)⟩

@[simp] theorem emit_empty (e : D.edges) (j : D.Row e) : D.emit e j ∅ = D.anchor e j := by
  apply Subtype.ext
  apply Prod.ext rfl
  funext h
  simp [emit]

theorem emit_marker {j : D.Row e} {S : Finset (Register X Y)} (hs : S ⊆ D.released e j)
    (h : Register X Y) :
    (D.emit e j S).1.2 h = if h ∈ S then true else j.1.2 h := by
  by_cases he : h ∈ S
  · simp [emit,he,hs he]
  simp [emit,he]

theorem emit_unique (e : D.edges) (i j : D.Row e) (S T : Finset (Register X Y))
    (hs : S ⊆ D.released e i) (ht : T ⊆ D.released e j)
    (he : D.emit e i S = D.emit e j T) : i = j ∧ S = T := by
  have heq : i.1.1 = j.1.1 := congrArg (fun x => x.1.1) he
  have hrel : D.released e i = D.released e j := by
    ext h
    rw [D.mem_released, D.mem_released, heq]
  have hm (h : Register X Y) := congrArg (fun x => x.1.2 h) he
  have hx (h : Register X Y) :
      (if h ∈ S then true else i.1.2 h) = if h ∈ T then true else j.1.2 h :=
    (D.emit_marker hs h).symm.trans ((hm h).trans (D.emit_marker ht h))
  constructor
  · refine Subtype.ext (Prod.ext heq (funext fun h => ?_))
    by_cases hh : h ∈ D.released e i
    · exact (D.zero_released hh).trans (D.zero_released (hrel ▸ hh)).symm
    have hS : h ∉ S := fun h' => hh (hs h')
    have hT : h ∉ T := fun h' => hh (hrel.symm ▸ ht h')
    simpa only [ite_eq_right hS, ite_eq_right hT] using hx h
  ext h
  by_cases hh : h ∈ D.released e i
  · have hh' := D.zero_released (show h ∈ D.released e j from hrel ▸ hh)
    simpa [D.zero_released hh, hh'] using hx h
  have hS : h ∉ S := fun h' => hh (hs h')
  have hT : h ∉ T := fun h' => hh (hrel.symm ▸ ht h')
  simp [hS,hT]

theorem hidden_same (r s : ℝ) {j : D.Row e} {S : Finset (Register X Y)}
    (hs : S ⊆ D.released e j) (h : Register X Y) (hn : h ∉ D.released e j) (b : Bool) :
    (D.labelRule e.1.2).hidden (bias r s) (D.emit e j S) h b =
      (D.positive e).hidden (bias r s) j h b := by
  by_cases hp : ∃ d, (D.labelRule e.1.2).forced j.1.1 h d
  · obtain ⟨d,hd⟩ := hp
    rw [(D.labelRule e.1.2).hidden_forced _ (s := D.emit e j S) hd,
        (D.positive e).hidden_forced _ (D.pin_monotone _ _ _ _ hd)]
  have hf : ¬ ∃ d, (D.positive e).forced j.1.1 h d := by
    rintro ⟨d,hd⟩
    rcases hd with hfix | hforced
    · have hne : h ≠ .inr e.1.2 := by
        rintro rfl
        exact hp ⟨false,.inl ⟨rfl,rfl⟩⟩
      have hd0 : d = false := by
        rcases h with ⟨i,P,g⟩ | y
        · by_cases he : g = e.1.2.1 i
          · exact (hp ⟨true,.inl ⟨hfix.1,he,rfl⟩⟩).elim
          exact hfix.2.2.trans (by simp [he])
        exact hfix.2.2
      subst d
      exact hn ((D.mem_released _ _ _).mpr ⟨hfix,hne,
        fun hh => hp ⟨false,.inr (hh.resolve_left id)⟩⟩)
    exact hp ⟨d,.inr hforced⟩
  rw [(D.labelRule e.1.2).hidden_free _ (s := D.emit e j S) hp, D.emit_marker hs,
    ite_eq_right (fun he => hn (hs he)), (D.positive e).hidden_free _ hf]

def releaseMap (e : D.edges) (r s : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : Expansion (Register X Y) (D.LabelIdx e.1.2) (D.Row e) where
  free := D.released e
  first _ h := √(1 - bias r s h)
  second _ h := -√(bias r s h)
  unit := by
    rintro _ (_ | _) <;>
      simp [bias, Real.sq_sqrt, Real.sq_sqrt (sub_nonneg.mpr hr'),
        Real.sq_sqrt (sub_nonneg.mpr hs'), hr, hs]
  push := D.emit e
  unique := D.emit_unique e

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
