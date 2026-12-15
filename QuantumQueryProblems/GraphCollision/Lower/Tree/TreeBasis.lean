import QuantumQueryProblems.GraphCollision.Lower.Tree.ProductBasis

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The tree assignment rules

The nonzero point index records a terminal path. Its requirements fix one
active child at each level and each selected sibling inactive. An additional
planted path is imposed in each positive block. The physical bits at the
planted edge are read separately, so the fixed hidden label bit at that
edge may be zero on both sides of the planting map.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k : ℕ} {X : Fin k → Type} {A Y : Type}

abbrev Register (X : Fin k → Type) (Y : Type) := Node X ⊕ (Path X × Y)
abbrev StringIdx (A : Type) (X : Fin k → Type) (Y : Type) := (A ⊕ Register X Y) → Bool

def bias (r s : ℝ) : Register X Y → ℝ := Sum.elim (fun _ => r) (fun _ => s)

scoped instance registerDecEq [∀ i, DecidableEq (X i)] [DecidableEq Y] :
    DecidableEq (Register X Y) := inferInstance

namespace Design

variable [DecidableEq A] [∀ i, DecidableEq (X i)] [DecidableEq Y] (D : Design A X Y)

/-- A selected orientation requires these physical bit values. -/
def req (a : A) (t : Path X) : Register X Y → Bool → Prop
  | .inl ⟨i,P,g⟩, b => P = pathPrefix t i ∧ g ∈ D.pick i a ∧ b = decide (g = t i)
  | .inr y, b => y.1 = t ∧ y.2 ∈ D.last a ∧ b = false

theorem req_exclusive {a : A} {t : Path X} {h : Register X Y} {b : Bool}
    (hb : D.req a t h b) : ¬ D.req a t h (!b) := by
  rintro hno
  rcases h with ⟨i,P,g⟩ | y <;> cases b <;> simp_all [req]

theorem clash {a : A} {t u : Path X} (ht : t ∈ D.paths a) (_hu : u ∈ D.paths a)
    (hne : t ≠ u) : ∃ h b, D.req a t h b ∧ D.req a u h (!b) := by
  let S := univ.filter fun i => t i ≠ u i
  have hne' : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := S.min' hne'
  have hi : t i ≠ u i := (mem_filter.mp (S.min'_mem hne')).2
  have he : pathPrefix t i = pathPrefix u i := by
    funext j
    exact by_contra fun h => j.2.not_ge (S.min'_le _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨.inl (child t i (t i)),true,?_,?_⟩
  · exact ⟨rfl,(D.mem_paths _ _).mp ht i,by simp [child]⟩
  exact ⟨he,(D.mem_paths _ _).mp ht i, by simp [child, hi]⟩

/-- Bare negative constraints. -/
def negative : Rule A (Path X) (Register X Y) where
  allow a t := t ∈ D.paths a
  fixed _ _ := False
  demand := D.req
  clash _ _ _ ht hu := D.clash ht hu

variable [Fintype A]

/-- The edge block deletes all points touching its planted column. -/
def positive (e : D.edges) : Rule A (Path X) (Register X Y) where
  allow a t := t ∈ D.paths a ∧ ¬ D.Hit a e.1.2
  fixed := D.req e.1.1 e.1.2.1
  demand := D.req
  clash _ _ _ ht hu := D.clash ht.1 hu.1

def emptyNeg : D.negative.Index :=
  ⟨(fun _ => none, fun _ => false), by simp [Rule.Valid, Rule.forced, negative]⟩

def emptyPos (e : D.edges) : (D.positive e).Index :=
  ⟨(fun _ => none, fun _ => false), by
    simp only [Rule.Valid, Rule.forced, positive, reduceCtorEq, false_and, exists_false,
      or_false, false_implies, implies_true, true_and, and_true]
    exact fun _ _ h => D.req_exclusive h⟩

variable [∀ i, Fintype (X i)] [Fintype Y]

/-- The bit string format used by the matrix and its translation into activation words. -/
def raw (x : StringIdx A X Y) : Raw A X Y :=
  (univ.filter (fun a => x (.inl a)),
    univ.filter (fun g => x (.inr (.inl g))), univ.filter (fun y => x (.inr (.inr y))))

abbrev Row (e : D.edges) := (D.positive e).Index

private abbrev indexDecEq {A T H : Type} [Fintype A] [DecidableEq A] [Fintype H]
    [DecidableEq H] [Fintype T] [DecidableEq T] (R : Rule A T H) :
    DecidableEq R.Index := inferInstance

scoped instance rowDecEq (e : D.edges) : DecidableEq (D.Row e) := indexDecEq (D.positive e)

theorem edge_hit (e : D.edges) : D.Hit e.1.1 e.1.2 := (D.mem_edges _ _).mp e.2

theorem absent_on {e : D.edges} (j : D.Row e) {a : A} (ha : D.Hit a e.1.2) :
    j.1.1 a = none := by
  cases hs : j.1.1 a with
  | none => rfl
  | some t => exact ((j.2.1 a t hs).2 ha).elim

/-- Physical coordinates of the positive product basis in one edge block. -/
def positiveMat (p r s : ℝ) (e : D.edges) : Matrix (StringIdx A X Y) (D.Row e) ℝ :=
  (D.positive e).basis p (bias r s)

theorem positiveMat_iso {p r s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) (e : D.edges) :
    (D.positiveMat p r s e)ᵀ * D.positiveMat p r s e = 1 := by
  exact (D.positive e).basis_iso hp hp' (q := bias r s)
    (by rintro (_ | _) <;> first | exact hr | exact hs)
    (by rintro (_ | _) <;> first | exact hr' | exact hs')

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
