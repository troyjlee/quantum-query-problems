import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card

/-!
# Kernel checks for the strict 2-balance of the four patterns

Milestone S0 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`. For a pattern on `k` vertices,
numbered `0, …, k − 1`, a vertex set is coded as a bit mask below `2 ^ k`, and the edges as a list
of pairs of vertex numbers. `popc k m` counts the bits of `m` and `ecount L m` the listed pairs
with both ends among them. With `v = a + 2` vertices and `b + 1` edges, the strict 2-balance
`(v − 2)(|J| − 1) < (m − 1)(|supp J| − 2)` of the plan's `InterpHyp` is
`a |J| + 2 b < b |supp J| + a`, and `maskOK k L a b m` asks it of the edges spanned by the vertex
set `m`, unless that set is everything or spans at most one edge.

The four checks below run over all masks by evaluation in the kernel (`decide +kernel`, which
adds no axiom; `native_decide` is not used): `2⁵`, `2⁶`, `2⁶` and `2¹⁴` masks for `K₂,₃`, `K₃,₃`,
`C₆` and the Heawood graph. The Heawood check takes about a minute. `Subgraph.Patterns` proves
that each list and numbering match the pattern and derives the `strict2bal` field of `InterpHyp`
(`strict2bal_of_masks`); for the Heawood graph this replaces the hand argument of the plan's
milestone S0. The module imports no graph theory, so the checks are rebuilt only when this file
changes.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Balance

/-- The number of bits of `m` among the positions `0, …, k − 1`. -/
def popc (k m : ℕ) : ℕ := ((Finset.range k).filter fun i => m.testBit i).card

/-- The number of listed pairs with both ends among the bits of `m`. -/
def ecount (L : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  (L.filter fun p => m.testBit p.1 && m.testBit p.2).length

/-- The balance inequality for the vertex set coded by `m`: if it is not the whole vertex set,
it spans at most one listed pair or `a e + 2 b < b u + a`. -/
def maskOK (k : ℕ) (L : List (ℕ × ℕ)) (a b m : ℕ) : Bool :=
  decide (popc k m < k → ecount L m ≤ 1 ∨ a * ecount L m + 2 * b < b * popc k m + a)

/-- **The mask inequality** from a check over all masks below `2 ^ k`. -/
theorem maskOK_of_all {k a b : ℕ} {L : List (ℕ × ℕ)}
    (h : (List.range (2 ^ k)).all (maskOK k L a b) = true) {m : ℕ} (hm : m < 2 ^ k)
    (hu : popc k m < k) : ecount L m ≤ 1 ∨ a * ecount L m + 2 * b < b * popc k m + a := by
  have h' := List.all_eq_true.1 h m (List.mem_range.2 hm)
  rw [maskOK, decide_eq_true_eq] at h'
  exact h' hu

/-- The edges of `K₂,₃`, with `inl i ↦ i` and `inr j ↦ 2 + j`. -/
def k23Pairs : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]

/-- The edges of `K₃,₃`, with `inl i ↦ i` and `inr j ↦ 3 + j`. -/
def k33Pairs : List (ℕ × ℕ) :=
  [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

/-- The edges of `C₆ = cycleGraph 6`, with `i ↦ i`. -/
def c6Pairs : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)]

/-- The 21 edges of the Heawood graph, with `inl x ↦ x` and `inr y ↦ 7 + y`: the pairs
`(x, 7 + y)` with `y − x ∈ {0, 1, 3}` in `ZMod 7`. -/
def heawoodPairs : List (ℕ × ℕ) :=
  [(0, 7), (0, 8), (0, 10), (1, 8), (1, 9), (1, 11), (2, 9), (2, 10), (2, 12),
    (3, 10), (3, 11), (3, 13), (4, 11), (4, 12), (4, 7), (5, 12), (5, 13), (5, 8),
    (6, 13), (6, 7), (6, 9)]

/-- `K₂,₃`: `v = 5`, `m = 6`, so `a = 3`, `b = 5`. -/
theorem k23_masks : (List.range (2 ^ 5)).all (maskOK 5 k23Pairs 3 5) = true := by
  decide +kernel

/-- `K₃,₃`: `v = 6`, `m = 9`, so `a = 4`, `b = 8`. -/
theorem k33_masks : (List.range (2 ^ 6)).all (maskOK 6 k33Pairs 4 8) = true := by
  decide +kernel

/-- `C₆`: `v = 6`, `m = 6`, so `a = 4`, `b = 5`. -/
theorem c6_masks : (List.range (2 ^ 6)).all (maskOK 6 c6Pairs 4 5) = true := by
  decide +kernel

/-- The Heawood graph: `v = 14`, `m = 21`, so `a = 12`, `b = 20`. -/
theorem heawood_masks : (List.range (2 ^ 14)).all (maskOK 14 heawoodPairs 12 20) = true := by
  decide +kernel

end QuantumQueryProblems.FourCycle.Subgraph.Balance
