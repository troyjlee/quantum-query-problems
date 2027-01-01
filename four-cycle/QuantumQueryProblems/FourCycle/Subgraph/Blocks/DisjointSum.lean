import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Fintype.EquivFin

set_option linter.style.header false

/-!
# Block transfer: cancelling a common finite summand

Milestone B0 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, fourth part, from the prototype
`DisjointSum.lean`. Graph theory only. B4 uses it to reduce **detecting `C` to detecting
`C ⊕g K`**: the input map `G ↦ G ⊕g K` appends the fixed graph `K`, so a detector for `C ⊕g K`
run on `G ⊕g K` decides `C ⊑ G` (plan, B4a).

**`disjoint_cancel`**: for any graphs `C`, `G` and a graph `K` on a finite vertex type,
`C ⊕g K ⊑ G ⊕g K ↔ C ⊑ G` (`⊕g` is Mathlib's disjoint sum `SimpleGraph.sum`). No connectivity
is assumed, and `C`, `G` need not be finite.

The forward direction follows an embedding `f` of `C ⊕g K` through `K` until it lands in `G`:
starting from `f (inl u)`, as long as the current vertex is `inr w`, step to `f (inr w)`
(`Visits`). These are iterates of `f`, not walks: successive points need not be adjacent.
Distinct starting points never meet (`origin`), because `f` is injective; the sequence from `u`
reaches the left summand (`reaches_left`), because otherwise the visited vertices of `K` would be
mapped injectively into themselves and onto them, so the starting vertex `f (inl u)` would also
be some `f (inr w)`; and the first vertex reached on the left is unique (`left_unique`).
Endpoints of every edge `u ~ v` of `C` leave together (`follows`): the points reached from `u`
and from `v` **at the same step** are adjacent in `G ⊕g K` (at the start because `f` maps the
edge `inl u ~ inl v` to an edge; at each later step because an edge of `G ⊕g K` between right
vertices is an edge of `K`, which `f` maps to an edge). An edge of `G ⊕g K` stays within one
summand, so the two sequences reach the left summand at the same step, in adjacent vertices of
`G`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open SimpleGraph Function
open scoped SimpleGraph

variable {V X W : Type} {C : SimpleGraph V} {G : SimpleGraph X} {K : SimpleGraph W}

/-- The points visited from `inl u`: follow `f` from `f (inl u)` while on the right summand. -/
private inductive Visits (f : (C ⊕g K).Copy (G ⊕g K)) (u : V) : X ⊕ W → Prop
  | start : Visits f u (f (.inl u))
  | next (w : W) : Visits f u (.inr w) → Visits f u (f (.inr w))

variable {f : (C ⊕g K).Copy (G ⊕g K)} {u v : V} {p : X ⊕ W}

private lemma origin (h : Visits f u p) (h' : Visits f v p) : u = v := by
  induction h with
  | start =>
    generalize he : f (.inl u) = q at h'
    cases h' with
    | start => exact Sum.inl.inj (f.injective he)
    | next => cases f.injective he
  | next w _ ih =>
    generalize he : f (.inr w) = q at h'
    cases h' with
    | start => cases f.injective he
    | next w' hw' =>
      obtain rfl := Sum.inr.inj (f.injective he)
      exact ih hw'

/-- The points from which following `f` along the right summand ends at `inl x`. -/
private inductive Ends (f : (C ⊕g K).Copy (G ⊕g K)) (x : X) : X ⊕ W → Prop
  | here : Ends f x (.inl x)
  | viaRight (w : W) : Ends f x (f (.inr w)) → Ends f x (.inr w)

private lemma from_start {x : X} (h : Visits f u p) (hx : Ends f x p) :
    Ends f x (f (.inl u)) := by
  induction h with
  | start => exact hx
  | next w _ ih => exact ih (.viaRight w hx)

private lemma to_end {x : X} (h : Visits f u p) (hx : Ends f x (f (.inl u))) :
    Ends f x p := by
  induction h with
  | start => exact hx
  | next _ _ ih => cases ih with | viaRight _ he => exact he

private lemma left_unique {x y : X} (h : Visits f u (.inl x)) (h' : Visits f u (.inl y)) :
    x = y := by
  cases to_end h (from_start h' .here)
  rfl

private lemma follows (h : Visits f u p) (huv : C.Adj u v) :
    ∃ q, Visits f v q ∧ (G ⊕g K).Adj p q := by
  induction h with
  | start =>
    exact ⟨_, .start, f.toHom.map_rel' (show (C ⊕g K).Adj (.inl u) (.inl v) from huv)⟩
  | next w _ ih =>
    obtain ⟨q, hq, ha⟩ := ih
    cases q with
    | inl => contradiction
    | inr z =>
      exact ⟨_, .next z hq, f.toHom.map_rel' (show (C ⊕g K).Adj (.inr w) (.inr z) from ha)⟩

private lemma reaches_left [Finite W] (f : (C ⊕g K).Copy (G ⊕g K)) (u : V) :
    ∃ x, Visits f u (.inl x) := by
  classical
  by_contra! h
  let T := {w : W // Visits f u (.inr w)}
  have right : ∀ p, Visits f u p → ∃ w : T, p = .inr w.val := by
    rintro (x | w) hw
    · exact (h x hw).elim
    · exact ⟨⟨w, hw⟩, rfl⟩
  obtain ⟨z, hz⟩ := right _ .start
  choose g hg using fun w : T => right _ (.next w.val w.property)
  have hin : Injective g := by
    intro a b h
    exact Subtype.ext (Sum.inr.inj (f.injective ((hg a).trans (h ▸ (hg b).symm))))
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective hin z
  have hwe := hg w
  rw [hw, ← hz] at hwe
  cases f.injective hwe

/-- **Cancelling a common finite summand.** Disjointly adjoining the same finite graph `K` to
the pattern and to the input does not change containment: `C ⊕g K ⊑ G ⊕g K ↔ C ⊑ G`. No
connectivity is needed. -/
theorem disjoint_cancel [Finite W] (C : SimpleGraph V) (G : SimpleGraph X) (K : SimpleGraph W) :
    (C ⊕g K) ⊑ (G ⊕g K) ↔ C ⊑ G := by
  constructor
  · rintro ⟨f⟩
    choose g hg using reaches_left f
    refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
    · intro u v huv
      -- Following an edge gives an endpoint with the right origin.
      obtain ⟨q, hq, ha⟩ := follows (hg u) huv
      cases q with
      | inr => contradiction
      | inl y =>
        have he : y = g v := by
          exact left_unique hq (hg v)
        exact he ▸ (show G.Adj (g u) y from ha)
    · intro u v he
      change g u = g v at he
      exact origin (hg u) (show Visits f v (.inl (g u)) from he.symm ▸ hg v)
  · rintro ⟨f⟩
    refine ⟨⟨f.toHom.sum SimpleGraph.Hom.id, ?_⟩⟩
    rintro (u | w) (v | x) h
    · exact congrArg Sum.inl (f.injective (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
