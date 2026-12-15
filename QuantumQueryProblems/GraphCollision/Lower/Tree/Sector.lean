import QuantumQueryProblems.GraphCollision.Lower.Tree.LabelExpansion

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Dropping an assigned point

Each prescribed orientation has disjoint supports in the unrestricted
assignment basis. The only newly free sites are demands exclusive to that
point, and the excitation probability depends on the prescribed bit.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {A H T : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
  [Fintype T] [DecidableEq T]

namespace Rule

variable (R : Rule A T H) [DecidableEq R.Index] {p : ℝ} {q : H → ℝ} {a : A} {t : T}

abbrev Sector (a : A) (t : T) := {j : R.Index // j.1.1 a = some t}

def reduced (a : A) (j : R.Index) : A → Option T := Function.update j.1.1 a none

@[simp] theorem reduced_self (a : A) (j : R.Index) : R.reduced a j a = none := by simp [reduced]

theorem reduced_off (j : R.Index) {u a : A} (hu : u ≠ a) :
    R.reduced a j u = j.1.1 u := Function.update_of_ne hu _ _

theorem reduced_forced {j : R.Index} {g : H} {b : Bool} (hh : R.forced (R.reduced a j) g b) :
    R.forced j.1.1 g b := by
  rcases hh with he | ⟨u,t,hu,ht⟩
  · exact Or.inl he
  by_cases h : u = a
  · simp [h] at hu
  exact .inr ⟨u,t,(R.reduced_off j h).symm.trans hu,ht⟩

def fresh (a : A) (j : R.Index) : Finset H := by
  classical
  exact univ.filter fun g =>
    (∃ b, R.forced j.1.1 g b) ∧ ¬∃ b, R.forced (R.reduced a j) g b

theorem mem_fresh (a : A) (j : R.Index) (g : H) :
    g ∈ R.fresh a j ↔ (∃ b, R.forced j.1.1 g b) ∧ ¬∃ b, R.forced (R.reduced a j) g b := by
  simp [fresh]

open Classical in
def forcedValue (j : R.Index) (g : H) : Bool := decide (R.forced j.1.1 g true)

theorem forced_value {j : R.Index} {g : H} {b : Bool} (hf : R.forced j.1.1 g b) :
    R.forcedValue j g = b := by
  classical
  cases b
  · exact decide_eq_false (j.2.2.1 g false hf)
  exact decide_eq_true hf

theorem fresh_demand (j : R.Sector a t) {g : H} (hg : g ∈ R.fresh a j.1) :
    R.demand a t g (R.forcedValue j.1 g) := by
  obtain ⟨⟨b,hb⟩,hn⟩ := (R.mem_fresh _ _ _).mp hg
  rw [R.forced_value hb]
  rcases hb with hf | ⟨u,w,hu,hw⟩
  · exact (hn ⟨b,.inl hf⟩).elim
  by_cases he : u = a
  · subst u
    exact (Option.some.inj (hu.symm.trans j.2)) ▸ hw
  exact (hn ⟨b,.inr ⟨u,w,(R.reduced_off _ he).trans hu,hw⟩⟩).elim

theorem zero_fresh {j : R.Index} {g : H} (hg : g ∈ R.fresh a j) : j.1.2 g = false := by
  obtain ⟨b,hb⟩ := ((R.mem_fresh _ _ _).mp hg).1
  exact j.2.2.2 _ _ hb

def releasePoint (a : A) (j : R.Index) (S : Finset H) : R.Index :=
  ⟨(R.reduced a j,fun g => if g ∈ S ∧ g ∈ R.fresh a j then true else j.1.2 g),
    by
      intro u t hu
      by_cases he : u = a
      · simp [he] at hu
      exact j.2.1 _ _ ((R.reduced_off _ he).symm.trans hu),
    fun _ _ h h' => j.2.2.1 _ _ (R.reduced_forced h) (R.reduced_forced h'),
    by
      intro g b h
      have hn : g ∉ R.fresh a j := fun hm => ((R.mem_fresh _ _ _).mp hm).2 ⟨b,h⟩
      simp only [hn, and_false, ite_false]
      exact j.2.2.2 g b (R.reduced_forced h)⟩

theorem release_marker {j : R.Index} {S : Finset H} (hS : S ⊆ R.fresh a j) (g : H) :
    (R.releasePoint a j S).1.2 g = if g ∈ S then true else j.1.2 g := by
  by_cases hg : g ∈ S
  · simp [releasePoint,hg,hS hg]
  simp [releasePoint,hg]

theorem release_unique (i j : R.Sector a t) (S T : Finset H) (hs : S ⊆ R.fresh a i.1)
    (ht : T ⊆ R.fresh a j.1) (he : R.releasePoint a i.1 S = R.releasePoint a j.1 T) :
    i = j ∧ S = T := by
  have hass : i.1.1.1 = j.1.1.1 := by
    funext u
    by_cases hu : u = a
    · subst u
      exact i.2.trans j.2.symm
    exact (R.reduced_off _ hu).symm.trans
      ((congrArg (fun l : R.Index => l.1.1 u) he).trans (R.reduced_off _ hu))
  have hrel : R.fresh a i.1 = R.fresh a j.1 := by
    ext g
    rw [R.mem_fresh, R.mem_fresh, reduced,reduced,hass]
  have hx (g : H) :
      (if g ∈ S then true else i.1.1.2 g) = if g ∈ T then true else j.1.1.2 g :=
    (R.release_marker hs g).symm.trans
      ((congrArg (fun l : R.Index => l.1.2 g) he).trans (R.release_marker ht g))
  constructor
  · refine Subtype.ext (Subtype.ext (Prod.ext hass (funext fun g => ?_)))
    by_cases hg : g ∈ R.fresh a i.1
    · exact (R.zero_fresh hg).trans (R.zero_fresh (hrel ▸ hg)).symm
    have hS : g ∉ S := fun h' => hg (hs h')
    have hT : g ∉ T := fun h' => hg (hrel.symm ▸ ht h')
    simpa only [ite_eq_right hS, ite_eq_right hT] using hx g
  ext g
  by_cases hg : g ∈ R.fresh a i.1
  · have hg' := R.zero_fresh (show g ∈ R.fresh a j.1 from hrel ▸ hg)
    simpa [R.zero_fresh hg, hg'] using hx g
  have hS : g ∉ S := fun h' => hg (hs h')
  have hT : g ∉ T := fun h' => hg (hrel.symm ▸ ht h')
  simp [hS,hT]

def pointMap (a : A) (t : T) (q : H → ℝ) (hq : ∀ g, 0 ≤ q g) (hq' : ∀ g, q g ≤ 1) :
    Expansion H R.Index (R.Sector a t) where
  free j := R.fresh a j.1
  first j g := rot (q g) false (R.forcedValue j.1 g)
  second j g := rot (q g) true (R.forcedValue j.1 g)
  unit j g := by
    cases R.forcedValue j.1 g <;>
      simp [rot,Real.sq_sqrt (hq g),Real.sq_sqrt (sub_nonneg.mpr (hq' g))]
  push j := R.releasePoint a j.1
  unique := R.release_unique

end Rule

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
