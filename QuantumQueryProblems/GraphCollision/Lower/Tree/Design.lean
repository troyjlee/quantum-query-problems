import QuantumQueryProblems.GraphCollision.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The finite branching design for graph collision

A point chooses a set of children at each level, shared by all parents at that
level, and a set of labels at every terminal node. An edge is a point with a
complete selected path and a selected final label.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset

noncomputable section

variable {k : ℕ}

/-- Paths to the terminal nodes, with a separate alphabet at every level. -/
abbrev Path (X : Fin k → Type) := ∀ i, X i

/-- The choices specifying the tree graph. -/
structure Design (A : Type) (X : Fin k → Type) (Y : Type) where
  pick : ∀ i, A → Finset (X i)
  last : A → Finset Y

namespace Design

variable {A Y : Type} {X : Fin k → Type} (D : Design A X Y)

/-- A column consists of the terminal node and one of its labels. -/
def Hit (a : A) (y : Path X × Y) : Prop :=
  (∀ i, y.1 i ∈ D.pick i a) ∧ y.2 ∈ D.last a

/-- The tree incidence graph. -/
def graph : SimpleGraph (A ⊕ (Path X × Y)) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inr y => D.Hit a y
    | Sum.inr y, Sum.inl a => D.Hit a y
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u h => by cases u <;> simp_all⟩

theorem graph_adj (a : A) (y : Path X × Y) :
    D.graph.Adj (Sum.inl a) (Sum.inr y) ↔ D.Hit a y := Iff.rfl

/-- Every point selects exactly the indicated numbers of children and final labels. -/
def Regular (z d : ℕ) : Prop :=
  (∀ i a, (D.pick i a).card = z) ∧ (∀ a, (D.last a).card = d)

/-- The selected terminal nodes of a point. -/
def paths (a : A) : Finset (Path X) := Fintype.piFinset (fun i => D.pick i a)

/-- The selected columns of a point. -/
def labels (a : A) : Finset (Path X × Y) := D.paths a ×ˢ D.last a

@[simp] theorem mem_paths (a : A) (t : Path X) :
    t ∈ D.paths a ↔ ∀ i, t i ∈ D.pick i a := Fintype.mem_piFinset

@[simp] theorem mem_labels (a : A) (y : Path X × Y) :
    y ∈ D.labels a ↔ D.Hit a y := by simp [labels, Hit]

variable {D} {z d : ℕ}

theorem Regular.card_paths (h : D.Regular z d) (a : A) :
    (D.paths a).card = z ^ k := by simp [paths, h.1]

theorem Regular.card_labels (h : D.Regular z d) (a : A) :
    (D.labels a).card = z ^ k * d := by simp [labels, h.card_paths, h.2]

variable (D) [Fintype A] [DecidableEq A] [∀ i, DecidableEq (X i)] [DecidableEq Y]

/-- The oriented edges of the graph, indexed by point and selected column. -/
def edges : Finset (A × (Path X × Y)) := univ.biUnion fun a =>
  (D.labels a).map ⟨Prod.mk a, fun _ _ h => congrArg Prod.snd h⟩

instance (a : A) (y : Path X × Y) : Decidable (D.Hit a y) := by
  unfold Hit
  infer_instance

instance : DecidableRel D.graph.Adj := fun u v => by
  cases u <;> cases v <;> unfold graph <;> infer_instance

/-- The points incident with one column. -/
def points (y : Path X × Y) : Finset A := univ.filter fun a => D.Hit a y

@[simp] theorem mem_points (y : Path X × Y) (a : A) : a ∈ D.points y ↔ D.Hit a y := by
  simp [points]

@[simp] theorem mem_edges (a : A) (y : Path X × Y) :
    (a, y) ∈ D.edges ↔ D.Hit a y := by
  constructor
  · intro hy
    obtain ⟨b, _, hb⟩ := mem_biUnion.mp hy
    obtain ⟨w, hw, he⟩ := mem_map.mp hb
    change (b, w) = (a, y) at he
    cases he
    exact (D.mem_labels _ _).mp hw
  · intro hy
    exact mem_biUnion.mpr ⟨a, mem_univ _, mem_map.mpr ⟨y, (D.mem_labels _ _).mpr hy, rfl⟩⟩

theorem Regular.card_edges {D : Design A X Y} (h : D.Regular z d) :
    D.edges.card = Fintype.card A * z ^ k * d := by
  rw [edges, card_biUnion]
  · simp [h.card_labels, mul_assoc]
  · intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    rintro p hp hp'
    obtain ⟨y, _, rfl⟩ := mem_map.mp hp
    obtain ⟨w, _, he⟩ := mem_map.mp hp'
    exact hab (congrArg Prod.fst he).symm

variable [∀ i, Fintype (X i)] [Fintype Y]

/-- The four codegree bounds used to charge exceptional siblings and final labels. -/
structure Sparse (z d : ℕ) : Prop where
  degree (y : Path X × Y) : ((D.points y).card : ℝ) ≤ 2 * ((z : ℝ) ^ k * d)
  sibling (y : Path X × Y) (i : Fin k) (g : X i) (hne : g ≠ y.1 i) :
    (((D.points y).filter fun a => g ∈ D.pick i a).card : ℝ) ≤
      2 * ((z : ℝ) ^ k * d) * z / Fintype.card (X i)
  other (y : Path X × Y) (g : Y) (hne : g ≠ y.2) :
    (((D.points y).filter fun a => g ∈ D.last a).card : ℝ) ≤
      2 * ((z : ℝ) ^ k * d) * d / Fintype.card Y
  overlap (a u : A) (hne : a ≠ u) :
    ((D.last a ∩ D.last u).card : ℝ) ≤ 2 * (d : ℝ) ^ 2 / Fintype.card Y

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
