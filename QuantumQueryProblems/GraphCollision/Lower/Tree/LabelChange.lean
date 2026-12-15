import QuantumQueryProblems.GraphCollision.Lower.Tree.CountChange
import QuantumQueryProblems.GraphCollision.Lower.Tree.Action

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Which counts may move under a single label query

Only the terminal bit and its ancestors may change. When both indices mark
that terminal, these ancestors are excluded from both counts.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {e : D.edges} {j l : D.Row e} {x : Path X × Y}

def pathTag (x : Path X × Y) (j : D.Row e) : Bool × (Fin k → Bool) :=
  (j.1.2 (.inr x), fun i => j.1.2 (.inl (child x.1 i (x.1 i))))

def Along (x : Path X × Y) (j l : D.Row e) : Prop :=
  j.1.1 = l.1.1 ∧ ∀ g, (¬∃ b, visibleReq x g b) → j.1.2 g = l.1.2 g

lemma Along.symm {D : Design A X Y} {e : D.edges} {j l : D.Row e} (h : D.Along x j l) :
    D.Along x l j := ⟨h.1.symm, fun g hg => (h.2 g hg).symm⟩

lemma tag_inj {u : D.Row e} (hj : D.Along x j u) (hl : D.Along x l u)
    (he : D.pathTag x j = D.pathTag x l) : j = l := by
  refine Subtype.ext (Prod.ext (hj.1.trans hl.1.symm) ?_)
  funext g
  by_cases hg : ∃ b, visibleReq x g b
  · obtain ⟨b, hb⟩ := hg
    rcases g with g | y
    · obtain ⟨i, rfl⟩ := hb.1
      exact congrFun (congrArg Prod.snd he) i
    obtain rfl := hb.1
    exact congrArg Prod.fst he
  exact (hj.2 g hg).trans (hl.2 g hg).symm

def labelBits (x : Path X × Y) : Finset (Register X Y) :=
  insert (.inr x) (univ.image fun i => Sum.inl (child x.1 i (x.1 i)))

theorem labelBits_card (x : Path X × Y) : (labelBits x).card ≤ k + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) 1)

lemma flags_label (h : D.Along x j l) (i : Fin (k + 1)) (g : Register X Y)
    (hf : D.localFlag e j i g) (hn : ¬D.localFlag e l i g) :
    g ∈ labelBits x ∧ (j.1.2 (.inr x) = false ∨ l.1.2 (.inr x) = false) := by
  have he (y : Path X × Y) (hy : y ≠ x) : j.1.2 (.inr y) = l.1.2 (.inr y) :=
    h.2 _ (by rintro ⟨_, hb⟩; exact hy hb.1)
  rcases g with g | y
  · have ha : Through x.1 g := by
      by_contra hm
      apply hn
      have hh : ¬∃ b, visibleReq x (.inl g) b := by
        rintro ⟨_, ⟨m, rfl⟩, _⟩
        exact hm rfl
      refine ⟨(h.2 _ hh).symm.trans hf.1, hf.2.1, fun y hy => ?_⟩
      exact (he y (by rintro rfl; exact hm hy)).symm.trans (hf.2.2 y hy)
    exact ⟨mem_insert_of_mem (mem_image.mpr ⟨g.1,mem_univ _,congrArg Sum.inl ha⟩),
      .inl (hf.2.2 x ha)⟩
  have hy : y = x := by
    by_contra hy
    exact hn ⟨(he _ hy).symm.trans hf.1,hf.2⟩
  subst y
  exact ⟨mem_insert_self _ _,.inr (Bool.eq_false_iff.mpr fun ht => hn ⟨ht,hf.2⟩)⟩

theorem label_change (h : D.Along x j l) (i : Fin (k + 1)) :
    D.count e j i ≤ D.count e l i + (k + 1) ∧
      (D.count e l i < D.count e j i →
        j.1.2 (.inr x) = false ∨ l.1.2 (.inr x) = false) := by
  classical
  have he : D.localPoints e j i = D.localPoints e l i := by
    ext a
    simp only [localPoints, mem_filter, h.1]
  have aux (g : Register X Y) (hg : g ∈ D.localRegisters e j i)
      (hn : g ∉ D.localRegisters e l i) :=
    D.flags_label h i g (mem_filter.mp hg).2 (fun hh => hn (mem_filter.mpr ⟨mem_univ _,hh⟩))
  simp only [count_local, he, Nat.add_assoc, Nat.add_le_add_iff_left, Nat.add_lt_add_iff_left]
  constructor
  · refine le_trans ?_ ((card_union_le (D.localRegisters e l i) (labelBits x)).trans
      (Nat.add_le_add_left (labelBits_card x) _))
    refine card_le_card fun g hg => mem_union.mpr (or_iff_not_imp_left.mpr fun hn => ?_)
    exact (aux g hg hn).1
  intro hlt
  obtain ⟨g,hg,hn⟩ := not_subset.mp (mt card_le_card hlt.not_ge)
  exact (aux g hg hn).2

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
