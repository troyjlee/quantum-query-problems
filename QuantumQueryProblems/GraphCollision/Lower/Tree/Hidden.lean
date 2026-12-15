import QuantumQueryProblems.GraphCollision.Lower.Tree.Design
import QuantumQueryProblems.GraphCollision.Lower.Tree.Certificate

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Hidden activation and eligibility

A flag is indexed by the parent path up to a level and a child at that level.
The bit under an inactive ancestor is immaterial and may be retained in the
physical input. A point has at most one eligible path. At that path all its
visible neighbours are unmarked. For each edge, setting its endpoints to one
and the other neighbours of those endpoints to zero plants a unique collision.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k : ℕ} {X : Fin k → Type} {A Y : Type}

/-- A prefix with i entries. -/
abbrev Prefix (X : Fin k → Type) (i : Fin k) := ∀ j : {j // j < i}, X j.1

/-- Each nonroot node is a prefix followed by one child. -/
abbrev Node (X : Fin k → Type) := Σ i, Prefix X i × X i

/-- Prefix of a terminal path. -/
def pathPrefix (t : Path X) (i : Fin k) : Prefix X i := fun j => t j.1

/-- The child attached to a prefix, viewed as a register identity. -/
def child (t : Path X) (i : Fin k) : X i ↪ Node X where
  toFun g := ⟨i, pathPrefix t i, g⟩
  inj' := by
    intro g h he
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

theorem child_level (t : Path X) (i : Fin k) (g : X i) : (child t i g).1 = i := rfl

theorem child_eq {t u : Path X} {i : Fin k} {g h : X i} :
    child t i g = child u i h ↔ pathPrefix t i = pathPrefix u i ∧ g = h := by
  constructor
  · intro he
    have hh : (pathPrefix t i, g) = (pathPrefix u i, h) :=
      (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    exact Prod.mk.inj hh
  rintro ⟨he, rfl⟩
  exact Sigma.mk.inj_iff.mpr ⟨rfl, he ▸ HEq.rfl⟩

/-- A hidden word is the set of active nodes and the set of final labels with bit one. -/
abbrev Word (X : Fin k → Type) (Y : Type) := Finset (Node X) × Finset (Path X × Y)

/-- Eligibility of all flags on a path. -/
def Active (u : Finset (Node X)) (t : Path X) : Prop :=
  ∀ i, child t i (t i) ∈ u

/-- The visible column bit includes all ancestor activations. -/
def Visible (w : Word X Y) (y : Path X × Y) : Prop :=
  Active w.1 y.1 ∧ y ∈ w.2

namespace Design

variable (D : Design A X Y)

/-- A point follows one active selected child at each level, then sees no marked
label among its choices in that terminal node. -/
def Eligible (a : A) (w : Word X Y) (t : Path X) : Prop :=
  t ∈ D.paths a ∧ Active w.1 t ∧
    (∀ i, ∀ g ∈ D.pick i a, child t i g ∈ w.1 → g = t i) ∧
    (∀ g ∈ D.last a, (t, g) ∉ w.2)

variable {D} {a : A} {w : Word X Y} {t u : Path X}

theorem Eligible.path_eq (h : D.Eligible a w t) (hu : u ∈ D.paths a)
    (ha : Active w.1 u) : u = t := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he : pathPrefix t i = pathPrefix u i := by
      funext j
      exact (ih j.1 j.2).symm
    have hf : child t i (u i) = child u i (u i) := child_eq.mpr ⟨he, rfl⟩
    exact h.2.2.1 i _ ((D.mem_paths _ _).mp hu i) (hf.symm ▸ ha i)

theorem Eligible.unique (h : D.Eligible a w t) (h' : D.Eligible a w u) : u = t :=
  h.path_eq h'.1 h'.2.1

theorem Eligible.excludes (h : D.Eligible a w t) {y : Path X × Y}
    (hy : D.Hit a y) : ¬ Visible w y := by
  rintro ⟨hp,hb⟩
  have he := h.path_eq ((D.mem_paths _ _).mpr hy.1) hp
  exact h.2.2.2 y.2 hy.2 (by rw [← he]; exact hb)

variable (D)

/-- Full input coordinates before dropping redundant registers. -/
abbrev Raw (A : Type) (X : Fin k → Type) (Y : Type) := Finset A × Word X Y

/-- Actual readout of the negative physical space. -/
def negRead (b : Raw A X Y) : A ⊕ (Path X × Y) → Bool := by
  classical
  exact Sum.elim (fun a => decide (a ∈ b.1 ∧ ∃ t, D.Eligible a b.2 t))
    (fun y => decide (Visible b.2 y))

theorem neg_point (b : Raw A X Y) (a : A) :
    D.negRead b (.inl a) = true ↔ a ∈ b.1 ∧ ∃ t, D.Eligible a b.2 t := by
  classical
  simp [negRead]

theorem neg_label (b : Raw A X Y) (y : Path X × Y) :
    D.negRead b (.inr y) = true ↔ Visible b.2 y := by
  classical
  simp [negRead]

theorem excludes (b : Raw A X Y) (a : A) (y : Path X × Y) (h : D.Hit a y)
    (hx : D.negRead b (.inl a) = true) (hy : D.negRead b (.inr y) = true) : False := by
  obtain ⟨_,t,ht⟩ := (D.neg_point _ _).mp hx
  exact ht.excludes h ((D.neg_label _ _).mp hy)

theorem no_collision (b : Raw A X Y) : ¬ HasCollision D.graph (D.negRead b) := by
  rintro ⟨(a | y), (u | x), h, hx, hy⟩
  · exact h
  · exact D.excludes b _ _ h hx hy
  · exact D.excludes b _ _ h hy hx
  · exact h

variable [Fintype A] [DecidableEq A] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [Fintype Y] [DecidableEq Y]

theorem neg_graph (b : Raw A X Y) : graphCollision D.graph (D.negRead b) = false :=
  Bool.eq_false_iff.mpr fun h => D.no_collision b ((graphCollision_eq_true_iff _).mp h)

/-- Input on the block with one designated planted edge. -/
def posRead (e : D.edges) (b : Raw A X Y) : A ⊕ (Path X × Y) → Bool :=
  Sum.elim
    (fun a => if D.Hit a e.1.2 then decide (a = e.1.1) else D.negRead b (.inl a))
    (fun y => if D.Hit e.1.1 y then decide (y = e.1.2) else D.negRead b (.inr y))

theorem planted (e : D.edges) (b : Raw A X Y) :
    D.posRead e b (.inl e.1.1) = true ∧ D.posRead e b (.inr e.1.2) = true := by
  have he : D.Hit e.1.1 e.1.2 := (D.mem_edges _ _).mp e.2
  simp [posRead, he]

theorem pos_graph (e : D.edges) (b : Raw A X Y) :
    graphCollision D.graph (D.posRead e b) = true :=
  (graphCollision_eq_true_iff _).mpr
    ⟨.inl e.1.1, .inr e.1.2, (D.graph_adj _ _).mpr ((D.mem_edges _ _).mp e.2), D.planted e b⟩

theorem unique_collision (e : D.edges) (b : Raw A X Y) (a : A) (y : Path X × Y)
    (h : D.Hit a y) (hx : D.posRead e b (.inl a) = true)
    (hy : D.posRead e b (.inr y) = true) : a = e.1.1 ∧ y = e.1.2 := by
  simp only [posRead, Sum.elim_inl, Sum.elim_inr] at hx hy
  by_cases ha : D.Hit a e.1.2
  · simp only [ha, ite_true, decide_eq_true_eq] at hx
    subst a
    exact ⟨rfl, by simpa [h] using hy⟩
  by_cases hy' : D.Hit e.1.1 y
  · simp only [hy', ite_true, decide_eq_true_eq] at hy
    exact (ha (hy ▸ h)).elim
  exact (D.excludes b a y h (by simpa [ha] using hx) (by simpa [hy'] using hy)).elim

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
