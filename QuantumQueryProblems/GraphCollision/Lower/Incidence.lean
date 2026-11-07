import QuantumQueryProblems.GraphCollision.Basic
import Mathlib.FieldTheory.Finite.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The point–line incidence graph

[CGKLPZ26, Section 6]. Over a finite field `F` with `q` elements, points and nonvertical lines
are two disjoint copies of `F × F`. A point `(a, b)` lies on the line `(s, t)` when `b = s a + t`
(`Incident`). The Levi graph `G_q` (`incGraph F`) joins each point to the lines through it. It is
bipartite, with `2q²` vertices, every degree `q`, and `q³` edges. Two distinct points lie on at
most one common line, and none if they have the same first coordinate (a vertical pair); two
distinct lines meet in at most one point. The lower-bound proof uses exactly these two incidence
facts.

The field is arbitrary (no `ZMod q` model of a prime power): Theorem 1.2 later specialises to
`GaloisField 2 k`.

## Main definitions

* `Incident P L`, `IncVertex F = (F × F) ⊕ (F × F)` (points on the left, lines on the right).
* `incGraph F`: the incidence graph `G_q`.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset QuantumQueryProblems.GraphCollision

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- **Incidence** [CGKLPZ26, Section 6]: the point `(a, b)` lies on the nonvertical line `(s, t)`
iff `b = s a + t`. -/
def Incident (P L : F × F) : Prop := P.2 = L.1 * P.1 + L.2

instance (P L : F × F) : Decidable (Incident F P L) := by unfold Incident; infer_instance

/-- **The vertices of `G_q`**: points `Sum.inl (a, b)` and nonvertical lines `Sum.inr (s, t)`. -/
abbrev IncVertex : Type := (F × F) ⊕ (F × F)

/-- **The incidence graph `G_q`** [CGKLPZ26, Section 6]: each point is joined to the lines
through it; there are no other edges. -/
def incGraph : SimpleGraph (IncVertex F) where
  Adj u v := match u, v with
    | Sum.inl P, Sum.inr L => Incident F P L
    | Sum.inr L, Sum.inl P => Incident F P L
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u h => by cases u <;> simp_all⟩

instance : DecidableRel (incGraph F).Adj := fun u v => by
  cases u <;> cases v <;> unfold incGraph <;> infer_instance

variable {F}

/-- Two points are never adjacent. -/
theorem incGraph_not_adj_inl (P P' : F × F) : ¬ (incGraph F).Adj (Sum.inl P) (Sum.inl P') := by
  sorry

/-- Two lines are never adjacent. -/
theorem incGraph_not_adj_inr (L L' : F × F) : ¬ (incGraph F).Adj (Sum.inr L) (Sum.inr L') := by
  sorry

/-- A point and a line are adjacent iff they are incident. -/
theorem incGraph_adj_inl_inr (P L : F × F) :
    (incGraph F).Adj (Sum.inl P) (Sum.inr L) ↔ Incident F P L := by
  sorry

variable (F)

/-- `G_q` has `2q²` vertices. -/
theorem card_incVertex : Fintype.card (IncVertex F) = 2 * Fintype.card F ^ 2 := by
  sorry

/-- Every vertex of `G_q` has degree `q`: `q` lines through each point, `q` points on each
line. -/
theorem degree_incGraph (v : IncVertex F) : (incGraph F).degree v = Fintype.card F := by
  sorry

/-- `G_q` has `q³` edges. -/
theorem card_edgeFinset_incGraph : (incGraph F).edgeFinset.card = Fintype.card F ^ 3 := by
  sorry

variable {F}

/-- **Two distinct points lie on at most one common line** [CGKLPZ26, Section 6]. -/
theorem card_commonNeighbors_inl_le_one {P P' : F × F} (h : P ≠ P') :
    (commonNeighbors (incGraph F) (Sum.inl P) (Sum.inl P')).card ≤ 1 := by
  sorry

/-- **A vertical pair of points lies on no common line**: distinct points with the same first
coordinate have no common neighbour. -/
theorem commonNeighbors_inl_eq_empty {P P' : F × F} (h : P ≠ P') (h1 : P.1 = P'.1) :
    commonNeighbors (incGraph F) (Sum.inl P) (Sum.inl P') = ∅ := by
  sorry

/-- **Two distinct lines meet in at most one point** [CGKLPZ26, Section 6]. -/
theorem card_commonNeighbors_inr_le_one {L L' : F × F} (h : L ≠ L') :
    (commonNeighbors (incGraph F) (Sum.inr L) (Sum.inr L')).card ≤ 1 := by
  sorry

end QuantumQueryProblems.GraphCollision.Lower
