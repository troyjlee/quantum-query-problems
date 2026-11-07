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
  exact fun h => h

/-- Two lines are never adjacent. -/
theorem incGraph_not_adj_inr (L L' : F × F) : ¬ (incGraph F).Adj (Sum.inr L) (Sum.inr L') := by
  exact fun h => h

/-- A point and a line are adjacent iff they are incident. -/
theorem incGraph_adj_inl_inr (P L : F × F) :
    (incGraph F).Adj (Sum.inl P) (Sum.inr L) ↔ Incident F P L := by
  exact Iff.rfl

/-- A line and a point are adjacent iff they are incident. -/
theorem incGraph_adj_inr_inl (L P : F × F) :
    (incGraph F).Adj (Sum.inr L) (Sum.inl P) ↔ Incident F P L := Iff.rfl

variable (F)

/-- `G_q` has `2q²` vertices. -/
theorem card_incVertex : Fintype.card (IncVertex F) = 2 * Fintype.card F ^ 2 := by
  simp [Fintype.card_sum, Fintype.card_prod, two_mul, sq]

/-- The neighbours of a point `(a, b)` are the lines `(s, b - s a)`, `s ∈ F`. -/
theorem neighborFinset_inl (P : F × F) :
    (incGraph F).neighborFinset (Sum.inl P) =
      univ.image (fun s : F => (Sum.inr (s, P.2 - s * P.1) : IncVertex F)) := by
  ext v
  rcases v with Q | L
  · simp [incGraph_not_adj_inl]
  · simp only [SimpleGraph.mem_neighborFinset, incGraph_adj_inl_inr, Incident, mem_image,
      mem_univ, true_and, Sum.inr.injEq]
    constructor
    · intro h
      exact ⟨L.1, by ext <;> simp [h]⟩
    · rintro ⟨s, rfl⟩
      ring

/-- The neighbours of a line `(s, t)` are the points `(a, s a + t)`, `a ∈ F`. -/
theorem neighborFinset_inr (L : F × F) :
    (incGraph F).neighborFinset (Sum.inr L) =
      univ.image (fun a : F => (Sum.inl (a, L.1 * a + L.2) : IncVertex F)) := by
  ext v
  rcases v with P | M
  · simp only [SimpleGraph.mem_neighborFinset, incGraph_adj_inr_inl, Incident, mem_image,
      mem_univ, true_and, Sum.inl.injEq]
    constructor
    · intro h
      exact ⟨P.1, by ext <;> simp [h]⟩
    · rintro ⟨a, rfl⟩
      rfl
  · simp [incGraph_not_adj_inr]

/-- Every vertex of `G_q` has degree `q`: `q` lines through each point, `q` points on each
line. -/
theorem degree_incGraph (v : IncVertex F) : (incGraph F).degree v = Fintype.card F := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases v with P | L
  · rw [neighborFinset_inl, card_image_of_injective _
      (fun s s' h => (Prod.ext_iff.1 (Sum.inr_injective h)).1), card_univ]
  · rw [neighborFinset_inr, card_image_of_injective _
      (fun a a' h => (Prod.ext_iff.1 (Sum.inl_injective h)).1), card_univ]

/-- `G_q` has `q³` edges. -/
theorem card_edgeFinset_incGraph : (incGraph F).edgeFinset.card = Fintype.card F ^ 3 := by
  have h := (incGraph F).sum_degrees_eq_twice_card_edges
  simp only [degree_incGraph, sum_const, card_univ, card_incVertex, smul_eq_mul] at h
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  rw [← h]
  ring

variable {F}

/-- Membership in the common neighbours of `u` and `w` in `G_q`: adjacency to both. -/
theorem mem_commonNeighbors_incGraph {u w v : IncVertex F} :
    v ∈ commonNeighbors (incGraph F) u w ↔ (incGraph F).Adj u v ∧ (incGraph F).Adj w v := by
  simp [commonNeighbors]

/-- **Two distinct points lie on at most one common line** [CGKLPZ26, Section 6]. -/
theorem card_commonNeighbors_inl_le_one {P P' : F × F} (h : P ≠ P') :
    (commonNeighbors (incGraph F) (Sum.inl P) (Sum.inl P')).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  rw [mem_commonNeighbors_incGraph] at hx hy
  rcases x with Q | ⟨s, t⟩
  · exact absurd hx.1 (incGraph_not_adj_inl _ _)
  rcases y with Q | ⟨s', t'⟩
  · exact absurd hy.1 (incGraph_not_adj_inl _ _)
  obtain ⟨a, b⟩ := P
  obtain ⟨a', b'⟩ := P'
  simp only [incGraph_adj_inl_inr, Incident] at hx hy
  by_cases ha : a = a'
  · subst ha
    exact absurd (by rw [hx.1, hx.2]) h
  have hs : s = s' := by
    have h0 : (s - s') * (a - a') = 0 := by linear_combination -hx.1 + hx.2 + hy.1 - hy.2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 ha))
  subst hs
  have ht : t = t' := by linear_combination hy.1 - hx.1
  rw [ht]

/-- **A vertical pair of points lies on no common line**: distinct points with the same first
coordinate have no common neighbour. -/
theorem commonNeighbors_inl_eq_empty {P P' : F × F} (h : P ≠ P') (h1 : P.1 = P'.1) :
    commonNeighbors (incGraph F) (Sum.inl P) (Sum.inl P') = ∅ := by
  refine eq_empty_of_forall_notMem fun v hv => ?_
  rw [mem_commonNeighbors_incGraph] at hv
  rcases v with Q | ⟨s, t⟩
  · exact incGraph_not_adj_inl _ _ hv.1
  obtain ⟨a, b⟩ := P
  obtain ⟨a', b'⟩ := P'
  simp only [incGraph_adj_inl_inr, Incident] at hv h1
  subst h1
  exact h (by rw [hv.1, hv.2])

/-- **Two distinct lines meet in at most one point** [CGKLPZ26, Section 6]. -/
theorem card_commonNeighbors_inr_le_one {L L' : F × F} (h : L ≠ L') :
    (commonNeighbors (incGraph F) (Sum.inr L) (Sum.inr L')).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  rw [mem_commonNeighbors_incGraph] at hx hy
  rcases x with ⟨a, b⟩ | M
  swap
  · exact absurd hx.1 (incGraph_not_adj_inr _ _)
  rcases y with ⟨a', b'⟩ | M
  swap
  · exact absurd hy.1 (incGraph_not_adj_inr _ _)
  obtain ⟨s, t⟩ := L
  obtain ⟨s', t'⟩ := L'
  simp only [incGraph_adj_inr_inl, Incident] at hx hy
  by_cases hs : s = s'
  · subst hs
    have ht : t = t' := by linear_combination hx.2 - hx.1
    exact absurd (by rw [ht]) h
  have ha : a = a' := by
    have h0 : (s - s') * (a - a') = 0 := by linear_combination -hx.1 + hx.2 + hy.1 - hy.2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hs))
  subst ha
  have hb : b = b' := by linear_combination hx.1 - hy.1
  rw [hb]

end QuantumQueryProblems.GraphCollision.Lower
