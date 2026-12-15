import QuantumQueryProblems.GraphCollision.Lower.Tree.Sector

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Count changes caused by dropping an assignment

The only visible flags that can disappear are ancestors of a newly marked
terminal label. All those labels lie on the dropped assignment's path,
so they have at most k distinct ancestors altogether.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

def localPoints (e : D.edges) (j : D.Row e) (l : Fin (k + 1)) : Finset A := by
  classical
  exact univ.filter fun u => ∃ t, j.1.1 u = some t ∧ Shared l e.1.2.1 t

def localFlag (e : D.edges) (j : D.Row e) (l : Fin (k + 1)) : Register X Y → Prop
  | .inl g => j.1.2 (.inl g) = true ∧ Below l e.1.2.1 g ∧
      ∀ y : Path X × Y, Through y.1 g → j.1.2 (.inr y) = false
  | .inr y => j.1.2 (.inr y) = true ∧ Shared l e.1.2.1 y.1

def localRegisters (e : D.edges) (j : D.Row e) (l : Fin (k + 1)) : Finset (Register X Y) := by
  classical
  exact univ.filter (D.localFlag e j l)

theorem count_local (e : D.edges) (j : D.Row e) (l : Fin (k + 1)) :
    D.count e j l = (D.localPoints e j l).card + (D.localRegisters e j l).card := by
  classical
  simp only [count,localPoints,localRegisters,card_filter,Fintype.sum_sum_type,localFlag]
  rw [add_assoc,add_comm (∑ _ : Path X × Y, _)]
  congr 3 <;> funext g <;> congr 1

variable {a : A} {t : Path X}

theorem local_points_release (l : Fin (k + 1)) (a : A) (j : D.Row e)
    (S : Finset (Register X Y)) :
    let i := (D.positive e).releasePoint a j S
    (D.localPoints e i l).card ≤ (D.localPoints e j l).card ∧
      (D.localPoints e j l).card ≤ (D.localPoints e i l).card + 1 := by
  classical
  let i := (D.positive e).releasePoint a j S
  have he (u : A) (hu : u ≠ a) : i.1.1 u = j.1.1 u := (D.positive e).reduced_off j hu
  constructor
  · refine card_le_card ?_
    intro u hu
    obtain ⟨w,hw,h⟩ := (mem_filter.mp hu).2
    have hn : u ≠ a := by
      rintro rfl
      have ho : none = some w := ((D.positive e).reduced_self _ j).symm.trans hw
      contradiction
    exact mem_filter.mpr ⟨mem_univ _,w,(he u hn).symm.trans hw,h⟩
  refine le_trans ?_ (card_insert_le a (D.localPoints e i l))
  refine card_le_card ?_
  intro u hu
  by_cases h : u = a
  · exact mem_insert.mpr (Or.inl h)
  obtain ⟨w,hw,hh⟩ := (mem_filter.mp hu).2
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,w,(he u h).trans hw,hh⟩)

theorem local_registers_release (l : Fin (k + 1)) (j : (D.positive e).Sector a t)
    {S : Finset (Register X Y)} (hS : S ⊆ (D.positive e).fresh a j.1) :
    let i := (D.positive e).releasePoint a j.1 S
    (D.localRegisters e i l).card ≤ (D.localRegisters e j.1 l).card + S.card ∧
      (D.localRegisters e j.1 l).card ≤ (D.localRegisters e i l).card + k := by
  classical
  let i := (D.positive e).releasePoint a j.1 S
  have he (g : Register X Y) : i.1.2 g = if g ∈ S then true else j.1.1.2 g :=
    (D.positive e).release_marker hS _
  have hone (g : Register X Y) (h : j.1.1.2 g = true) : i.1.2 g = true := by simp [he,h]
  constructor
  · refine le_trans ?_ (card_union_le (D.localRegisters e j.1 l) S)
    refine card_le_card ?_
    intro g hg
    by_cases hm : g ∈ S
    · exact mem_union_right _ hm
    have hv : D.localFlag e i l g := (mem_filter.mp hg).2
    have hval : i.1.2 g = j.1.1.2 g := (he g).trans (ite_eq_right hm)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    rcases g with g | y
    · refine ⟨hval.symm.trans hv.1,hv.2.1,fun y hy => ?_⟩
      exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true
        ((hv.2.2 y hy).symm.trans (hone _ h))
    exact ⟨hval.symm.trans hv.1,hv.2⟩
  let C : Finset (Register X Y) := univ.image fun m => Sum.inl (child t m (t m))
  have hc : C.card ≤ k := card_image_le.trans (by simp)
  refine le_trans ?_ ((card_union_le (D.localRegisters e i l) C).trans
    (Nat.add_le_add_left hc _))
  refine card_le_card ?_
  intro g hg
  by_cases hm : g ∈ C
  · exact mem_union_right _ hm
  have hv : D.localFlag e j.1 l g := (mem_filter.mp hg).2
  refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
  rcases g with g | y
  · refine ⟨hone _ hv.1,hv.2.1,fun y hy => ?_⟩
    have hn : Sum.inr y ∉ S := by
      intro hs
      have hp : y.1 = t := ((D.positive e).fresh_demand j (hS hs)).1
      rw [hp] at hy
      exact hm (mem_image.mpr ⟨g.1,mem_univ _,congrArg Sum.inl hy⟩)
    exact (he _).trans ((ite_eq_right hn).trans (hv.2.2 y hy))
  exact ⟨hone _ hv.1,hv.2⟩

theorem release_count (l : Fin (k + 1)) (j : (D.positive e).Sector a t)
    {S : Finset (Register X Y)} (hS : S ⊆ (D.positive e).fresh a j.1) :
    |(D.count e ((D.positive e).releasePoint a j.1 S) l : ℝ) - D.count e j.1 l| ≤
      (1 + (k : ℝ)) + S.card := by
  obtain ⟨ha,ha'⟩ := D.local_points_release l a j.1 S
  obtain ⟨hb,hb'⟩ := D.local_registers_release l j hS
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add,D.count_local,D.count_local]
    exact_mod_cast (show _ ≤ _ from by omega)
  rw [sub_le_iff_le_add,D.count_local,D.count_local]
  exact_mod_cast (show _ ≤ _ from by omega)

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
