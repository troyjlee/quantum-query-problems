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

## Main statements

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

/-- The heap index of a vertex is below `treeSize n`. -/
private theorem hc_loc_lt (v : SVert n) : v.loc < treeSize n := by
  have := v.isLt
  unfold loc
  split_ifs with h
  · exact h
  · unfold InT1 at h
    omega

/-- The heap index of a `T₁` vertex. -/
private theorem hc_loc_of_inT1 {v : SVert n} (h : v.InT1) : v.loc = v := by
  unfold loc
  split_ifs
  rfl

/-- The heap index of a `T₂` vertex. -/
private theorem hc_loc_of_not_inT1 {v : SVert n} (h : ¬ v.InT1) : v.loc = v - treeSize n := by
  unfold loc
  split_ifs
  rfl

/-- Counting vertices of one side by a property of the heap index. -/
private theorem hc_card_side (side : Bool) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun v : SVert n => decide v.InT1 = side ∧ P v.loc).card =
      ((Finset.range (treeSize n)).filter P).card := by
  have ht := one_le_treeSize n
  refine Finset.card_nbij' (fun v => v.loc)
    (fun u => if h : u < treeSize n then
      (if side then (⟨u, by omega⟩ : SVert n) else ⟨treeSize n + u, by omega⟩)
      else entrance) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_range] at hv ⊢
    exact ⟨hc_loc_lt v, hv.2⟩
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.mem_univ,
      true_and] at hu ⊢
    simp only [hu.1, dite_true]
    cases side
    · simp [InT1, loc, hu.2]
    · simp [InT1, loc, hu.1, hu.2]
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
    simp only [hc_loc_lt v, dite_true]
    have := v.isLt
    by_cases h : v.InT1
    · have hl := hc_loc_of_inT1 h
      cases side
      · simp [h] at hv
      · simp only [ite_true, Fin.ext_iff]
        exact hl
    · have hl := hc_loc_of_not_inT1 h
      unfold InT1 at h
      cases side
      · simp only [Bool.false_eq_true, ite_false, Fin.ext_iff]
        omega
      · simp [InT1, h] at hv
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hu
    simp only [hu.1, dite_true]
    cases side <;> simp [loc, InT1, hu.1]

/-- Every vertex has depth at most `n`. -/
private theorem hc_depth_le (v : SVert n) : v.depth ≤ n := by
  have h := hc_loc_lt v
  have h2 : v.loc + 1 < 2 ^ (n + 1) := by
    have := Nat.one_le_two_pow (n := n + 1)
    unfold treeSize at h
    omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) h2)

/-- The column of a `T₁` vertex. -/
private theorem hc_col_of_inT1 {v : SVert n} (h : v.InT1) : v.col = v.depth := by
  unfold col
  split_ifs
  rfl

/-- The column of a `T₂` vertex. -/
private theorem hc_col_of_not_inT1 {v : SVert n} (h : ¬ v.InT1) :
    v.col = 2 * n + 1 - v.depth := by
  unfold col
  split_ifs
  rfl

/-- Heap level `c ≤ n` inside one tree is the interval `[2^c − 1, 2^(c+1) − 1)`. -/
private theorem hc_mem_level {c : ℕ} (hc : c ≤ n) (u : ℕ) :
    (u < treeSize n ∧ Nat.log 2 (u + 1) = c) ↔ (2 ^ c - 1 ≤ u ∧ u < 2 ^ (c + 1) - 1) := by
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
  have h1 : 2 ^ (c + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := Nat.one_le_two_pow (n := c)
  unfold treeSize
  omega

/-- Heap level `c ≤ n` has `2^c` indices below `treeSize n`. -/
private theorem hc_card_level {c : ℕ} (hc : c ≤ n) :
    ((Finset.range (treeSize n)).filter fun u => Nat.log 2 (u + 1) = c).card = 2 ^ c := by
  have e : ((Finset.range (treeSize n)).filter fun u => Nat.log 2 (u + 1) = c) =
      Finset.Ico (2 ^ c - 1) (2 ^ (c + 1) - 1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact hc_mem_level hc u
  rw [e, Nat.card_Ico, pow_succ]
  have := Nat.one_le_two_pow (n := c)
  omega

/-- **Column sizes**: `|col(c)| = 2^{min(c, 2n+1−c)}` [WT26, Section 3.1]. -/
private theorem hc_card_col (c : ℕ) (hc : c ≤ 2 * n + 1) :
    (Finset.univ.filter fun v : SVert n => v.col = c).card = 2 ^ min c (2 * n + 1 - c) := by
  rcases le_or_gt c n with h | h
  · have e : (Finset.univ.filter fun v : SVert n => v.col = c) =
        Finset.univ.filter fun v : SVert n =>
          decide v.InT1 = true ∧ (fun u => Nat.log 2 (u + 1) = c) v.loc := by
      apply Finset.filter_congr
      intro v _
      have := hc_depth_le v
      by_cases hv : v.InT1
      · simp [hc_col_of_inT1 hv, hv, depth]
      · simp only [hc_col_of_not_inT1 hv, hv, decide_false, Bool.false_eq_true, false_and,
          iff_false]
        omega
    rw [e, show min c (2 * n + 1 - c) = c by omega, ← hc_card_level h]
    exact hc_card_side true (fun u => Nat.log 2 (u + 1) = c)
  · have e : (Finset.univ.filter fun v : SVert n => v.col = c) =
        Finset.univ.filter fun v : SVert n =>
          decide v.InT1 = false ∧ (fun u => Nat.log 2 (u + 1) = 2 * n + 1 - c) v.loc := by
      apply Finset.filter_congr
      intro v _
      have := hc_depth_le v
      by_cases hv : v.InT1
      · simp only [hc_col_of_inT1 hv, hv, decide_true, Bool.true_eq_false, false_and,
          iff_false]
        omega
      · simp only [hc_col_of_not_inT1 hv, hv, decide_false, true_and]
        unfold depth
        omega
    rw [e, show min c (2 * n + 1 - c) = 2 * n + 1 - c by omega,
      ← hc_card_level (n := n) (c := 2 * n + 1 - c) (by omega)]
    exact hc_card_side false (fun u => Nat.log 2 (u + 1) = 2 * n + 1 - c)

/-- The parent color of a left child. -/
private theorem hc_locColor_odd (w : ℕ) : locColor (2 * w + 1) = locColor w + 1 := by
  rw [locColor]
  simp

/-- The parent color of a right child. -/
private theorem hc_locColor_even (w : ℕ) : locColor (2 * w + 2) = locColor w + 2 := by
  rw [show 2 * w + 2 = (2 * w + 1) + 1 by ring, locColor]
  have h1 : (2 * w + 1) / 2 = w := by omega
  have h2 : (2 * w + 1) % 2 = 1 := by omega
  simp [h1, h2]

/-- `2^c mod 3` is `1` for even `c` and `2` for odd `c`. -/
private theorem hc_two_pow_mod_three (c : ℕ) : 2 ^ c % 3 = if Even c then 1 else 2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ]
    by_cases h : Even c
    · simp only [h, ite_true] at ih
      simp only [Nat.even_add_one, h, not_true_eq_false, ite_false]
      omega
    · simp only [h, ite_false] at ih
      simp only [Nat.even_add_one, h, not_false_eq_true, ite_true]
      omega

/-- Heap level `c + 1` is the disjoint union of the left and right children of level `c`. -/
private theorem hc_level_succ (c : ℕ) :
    Finset.Ico (2 ^ (c + 1) - 1) (2 ^ (c + 1 + 1) - 1) =
      (Finset.Ico (2 ^ c - 1) (2 ^ (c + 1) - 1)).image (fun w => 2 * w + 1) ∪
        (Finset.Ico (2 ^ c - 1) (2 ^ (c + 1) - 1)).image (fun w => 2 * w + 2) := by
  have h1 : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
  have h2 : 2 ^ (c + 1 + 1) = 2 * 2 ^ (c + 1) := by ring
  have h0 := Nat.one_le_two_pow (n := c)
  ext u
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
  constructor
  · intro hu
    by_cases hp : u % 2 = 1
    · exact Or.inl ⟨u / 2, ⟨by omega, by omega⟩, by omega⟩
    · exact Or.inr ⟨u / 2 - 1, ⟨by omega, by omega⟩, by omega⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) <;> omega

/-- The color counts of heap level `c + 1` from those of level `c`. -/
private theorem hc_card_color_succ (c : ℕ) (α : Color) :
    ((Finset.Ico (2 ^ (c + 1) - 1) (2 ^ (c + 1 + 1) - 1)).filter fun u => locColor u = α).card =
      ((Finset.Ico (2 ^ c - 1) (2 ^ (c + 1) - 1)).filter fun u => locColor u = α - 1).card +
      ((Finset.Ico (2 ^ c - 1) (2 ^ (c + 1) - 1)).filter fun u => locColor u = α - 2).card := by
  have hd : Disjoint ((Finset.Ico (2 ^ c - 1) (2 ^ (c + 1) - 1)).image (fun w => 2 * w + 1))
      ((Finset.Ico (2 ^ c - 1) (2 ^ (c + 1) - 1)).image (fun w => 2 * w + 2)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, not_exists, not_and]
    rintro u ⟨a, -, rfl⟩ b - h
    omega
  have i1 : Function.Injective (fun w : ℕ => 2 * w + 1) := fun a b h => by
    simp only at h
    omega
  have i2 : Function.Injective (fun w : ℕ => 2 * w + 2) := fun a b h => by
    simp only at h
    omega
  rw [hc_level_succ, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd), Finset.filter_image,
    Finset.filter_image, Finset.card_image_of_injective _ i1,
    Finset.card_image_of_injective _ i2]
  simp only [hc_locColor_odd, hc_locColor_even, ← eq_sub_iff_add_eq]

/-- **The color counts of heap level `c`** (for every `c`, including the root level). -/
private theorem hc_card_color (c : ℕ) (α : Color) :
    ((Finset.Ico (2 ^ c - 1) (2 ^ (c + 1) - 1)).filter fun u => locColor u = α).card =
      if α = 0 then (if Even c then (2 ^ c + 2) / 3 else (2 ^ c - 2) / 3)
      else (if Even c then (2 ^ c - 1) / 3 else (2 ^ c + 1) / 3) := by
  induction c generalizing α with
  | zero =>
    have e : Finset.Ico (2 ^ 0 - 1) (2 ^ (0 + 1) - 1) = {0} := by decide
    rw [e, Finset.filter_singleton, locColor]
    fin_cases α <;> simp
  | succ c ih =>
    rw [hc_card_color_succ, ih, ih]
    have hm := hc_two_pow_mod_three c
    have h1 : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
    by_cases h : Even c
    · simp only [h, ite_true] at hm
      fin_cases α <;> simp [h, Nat.even_add_one, h1] <;> omega
    · simp only [h, ite_false] at hm
      fin_cases α <;> simp [h, Nat.even_add_one, h1] <;> omega

/-- **The color counts** [WT26, Lemma 3.2] for this coloring. -/
private theorem hc_card_parentColor_depth (side : Bool) (c : ℕ) (_hc1 : 1 ≤ c) (hcn : c ≤ n)
    (α : Color) :
    (Finset.univ.filter fun v : SVert n =>
        decide v.InT1 = side ∧ v.depth = c ∧ v.parentColor = α).card =
      if α = 0 then (if Even c then (2 ^ c + 2) / 3 else (2 ^ c - 2) / 3)
      else (if Even c then (2 ^ c - 1) / 3 else (2 ^ c + 1) / 3) := by
  rw [← hc_card_color c α]
  have e : ((Finset.range (treeSize n)).filter fun u =>
        Nat.log 2 (u + 1) = c ∧ locColor u = α) =
      (Finset.Ico (2 ^ c - 1) (2 ^ (c + 1) - 1)).filter fun u => locColor u = α := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    rw [← and_assoc, hc_mem_level hcn]
  rw [← e]
  exact hc_card_side side (fun u => Nat.log 2 (u + 1) = c ∧ locColor u = α)

/-- **Column sizes**: `|col(c)| = 2^{min(c, 2n+1−c)}` [WT26, Section 3.1]. -/
theorem card_col (c : ℕ) (hc : c ≤ 2 * n + 1) :
    (Finset.univ.filter fun v : SVert n => v.col = c).card = 2 ^ min c (2 * n + 1 - c) := by
  exact hc_card_col c hc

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
  exact hc_card_parentColor_depth side c hc1 hcn α

end SVert

end QuantumQueryProblems.WeldedTrees
