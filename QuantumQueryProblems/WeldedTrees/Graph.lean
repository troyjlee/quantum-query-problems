import QuantumQueryProblems.WeldedTrees.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees: the structural graph and its coloring

[WT26, Section 3.1]. The two binary trees of height `n` have `treeSize n = 2^{n+1} − 1` vertices
each. A **structural vertex** is a structural index in `[0, 2^{n+2} − 3]` (`SVert n`): the indices
below `treeSize n` form the entrance tree `T₁` in heap order (root `0`, children `2u + 1` and
`2u + 2` of `u`), and the index `treeSize n + u` is the vertex of heap index `u` of the exit tree
`T₂`. This is the paper's structural index `w(v)`: its recursion for `T₂`, `2w − 2^{n+1} + 2` and
`+ 3`, is `treeSize n + (2u + 1)` and `+ (2u + 2)` for `w = treeSize n + u`. The entrance is the
index `0` and the exit the index `treeSize n = 2^{n+1} − 1`.

The **column** of a vertex is its depth in `T₁`, and `2n + 1` minus its depth in `T₂`; columns
`n` and `n + 1` are the leaves, joined by the weld.

**The coloring.** Each vertex carries the color of the edge to its parent, its **parent color**
`χ(v)`: the root has the virtual color `0`, a left child has the color of its parent plus `1` and
a right child plus `2` (in `Fin 3`). So at every vertex the parent edge, the left child edge and
the right child edge have the colors `χ`, `χ + 1`, `χ + 2`: the coloring is proper, and the color
`0` is the one missing at each root (the paper's `α₁`, Lemma 3.2). Both trees use the same rule,
so a leaf and the leaf with the same heap index in the other tree (`swapSide`) have the same
parent color. A leaf has two weld edges, colored by the two colors other than its parent color.
This fixes one coloring as [WT26, Observation 3.1] allows ("we will fix some edge coloring").

## Main definitions

* `treeSize n`, `SVert n`; `SVert.InT1`, `SVert.loc` (heap index), `SVert.depth`, `SVert.col`.
* `SVert.entrance`, `SVert.exit`, `SVert.IsRoot`, `SVert.IsLeaf`.
* `SVert.parent?`, `SVert.child`, `SVert.swapSide`.
* `locColor`, `SVert.parentColor`: the parent colors.

## Main statements (to be proved in WT1)

* `SVert.card_col`: `|col(c)| = 2^{min(c, 2n+1−c)}`.
* `SVert.card_parentColor_depth`: the color counts of [WT26, Lemma 3.2] for this coloring.
-/

namespace QuantumQueryProblems.WeldedTrees

/-- **The number of vertices of one tree**, `2^{n+1} − 1`. -/
def treeSize (n : ℕ) : ℕ := 2 ^ (n + 1) - 1

theorem one_le_treeSize (n : ℕ) : 1 ≤ treeSize n := by
  have : 2 ≤ 2 ^ (n + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold treeSize
  omega

/-- **The structural vertices** [WT26, Section 3.1]: the structural indices `[0, 2^{n+2} − 3]`,
`T₁` first in heap order, then `T₂`. -/
abbrev SVert (n : ℕ) : Type := Fin (2 * treeSize n)

namespace SVert

variable {n : ℕ}

/-- The vertex lies in the entrance tree `T₁`. -/
def InT1 (v : SVert n) : Prop := (v : ℕ) < treeSize n

instance : DecidablePred (InT1 (n := n)) := fun v => inferInstanceAs (Decidable ((v : ℕ) < _))

/-- **The heap index** of a vertex in its tree. -/
def loc (v : SVert n) : ℕ := if v.InT1 then v else v - treeSize n

/-- **The depth** of a vertex in its tree. -/
def depth (v : SVert n) : ℕ := Nat.log 2 (v.loc + 1)

/-- **The column** `col(v)` [WT26, Section 3.1]: the depth in `T₁`, and `2n + 1` minus the depth
in `T₂`. -/
def col (v : SVert n) : ℕ := if v.InT1 then v.depth else 2 * n + 1 - v.depth

/-- **A root**: heap index `0` (the entrance or the exit). -/
def IsRoot (v : SVert n) : Prop := v.loc = 0

instance : DecidablePred (IsRoot (n := n)) := fun v => inferInstanceAs (Decidable (v.loc = 0))

/-- **A leaf**: depth `n` (columns `n` and `n + 1`). -/
def IsLeaf (v : SVert n) : Prop := v.depth = n

instance : DecidablePred (IsLeaf (n := n)) := fun v => inferInstanceAs (Decidable (v.depth = n))

/-- **The entrance** `r(T₁)`, structural index `0`. -/
def entrance : SVert n := ⟨0, by have := one_le_treeSize n; omega⟩

/-- **The exit** `r(T₂)`, structural index `2^{n+1} − 1`. -/
def exit : SVert n := ⟨treeSize n, by have := one_le_treeSize n; omega⟩

/-- The vertex of heap index `u` in the tree of `v` (and `v` itself if `u` is out of range). -/
def atLoc (v : SVert n) (u : ℕ) : SVert n :=
  if h : u < treeSize n then
    if v.InT1 then ⟨u, by omega⟩ else ⟨treeSize n + u, by omega⟩
  else v

/-- **The parent** `p(v)` [WT26, Section 3.1]; `none` at the roots. -/
def parent? (v : SVert n) : Option (SVert n) :=
  if v.loc = 0 then none else some (v.atLoc ((v.loc - 1) / 2))

/-- **The left (`false`) or right (`true`) child** (meaningful above the leaves). -/
def child (v : SVert n) (right : Bool) : SVert n :=
  v.atLoc (2 * v.loc + 1 + if right then 1 else 0)

/-- **The vertex with the same heap index in the other tree**; on leaves it is the template
pairing used to index the weld edges. -/
def swapSide (v : SVert n) : SVert n :=
  if h : v.InT1 then ⟨v + treeSize n, by unfold InT1 at h; omega⟩
  else ⟨v - treeSize n, by omega⟩

end SVert

/-- **The parent color of the heap index `u`**: `0` at the root, and the color of the parent plus
`1` for a left child (`u` odd) or plus `2` for a right child (`u` even). -/
def locColor : ℕ → Color
  | 0 => 0
  | u + 1 => locColor (u / 2) + if u % 2 = 0 then 1 else 2
decreasing_by omega

namespace SVert

variable {n : ℕ}

/-- **The parent color** `χ(v)` [WT26, Section 3.1], the color of the edge to the parent; at the
roots it is the missing color `0`. -/
def parentColor (v : SVert n) : Color := locColor v.loc

/-- **Column sizes**: `|col(c)| = 2^{min(c, 2n+1−c)}` [WT26, Section 3.1]. -/
theorem card_col (c : ℕ) (hc : c ≤ 2 * n + 1) :
    (Finset.univ.filter fun v : SVert n => v.col = c).card = 2 ^ min c (2 * n + 1 - c) := by
  sorry

/-- **The color counts** [WT26, Lemma 3.2] for this coloring: among the non-root vertices of
`T₁` at depth `c ≥ 1` (column `c`), the number with parent color `α` is `⌈2^c/3⌉` or `⌊2^c/3⌋`:
`(2^c + 2)/3` for `α = 0` and `c` even, `(2^c − 2)/3` for `α = 0` and `c` odd, `(2^c − 1)/3` for
`α ≠ 0` and `c` even, and `(2^c + 1)/3` for `α ≠ 0` and `c` odd. The same counts hold in `T₂` at
depth `c` (column `2n + 1 − c`). -/
theorem card_parentColor_depth (side : Bool) (c : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n) (α : Color) :
    (Finset.univ.filter fun v : SVert n =>
        decide v.InT1 = side ∧ v.depth = c ∧ v.parentColor = α).card =
      if α = 0 then (if Even c then (2 ^ c + 2) / 3 else (2 ^ c - 2) / 3)
      else (if Even c then (2 ^ c - 1) / 3 else (2 ^ c + 1) / 3) := by
  sorry

end SVert

end QuantumQueryProblems.WeldedTrees
