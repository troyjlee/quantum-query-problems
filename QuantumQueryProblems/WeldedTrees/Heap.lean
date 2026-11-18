import QuantumQueryProblems.WeldedTrees.Graph

/-!
# Welded trees: heap geometry of the structural vertices

Elementary facts about the heap indexing of `Graph.lean`, shared by the later files: the heap
index `SVert.loc` and the tree determine a vertex (`SVert.ext_loc`); `atLoc`, `child`,
`parent?` and `swapSide` move the heap index as expected (`SVert.atLoc_spec`, `SVert.child_spec`,
`SVert.parent?_spec`, `SVert.parent?_eq_some`, `SVert.swapSide_loc`); the parent of `u` is not a
leaf and its child of the parent color of `u` is `u` (`SVert.child_of_parent?`); depths are at
most `n` and drop by one towards the root (`SVert.depth_le`, `SVert.depth_parent`); `T₁` is
columns `[0, n]` (`SVert.InT1_iff_col`), a tree edge joins adjacent columns (`SVert.col_parent`),
the leaves are columns `n` and `n + 1` (`SVert.col_leaf`), and the roots are the entrance (column
`0`) and the exit (column `2n + 1`). The recursion of the parent colors is `locColor_left` and
`locColor_right`.
-/

namespace QuantumQueryProblems.WeldedTrees

variable {n : ℕ}

/-- `treeSize n = 2 * 2^n - 1`, in a form usable by `omega`. -/
theorem treeSize_eq_two_mul_pow (n : ℕ) : treeSize n = 2 * 2 ^ n - 1 := by
  unfold treeSize; rw [pow_succ]; ring_nf

/-- The heap index in `T₁`. -/
theorem SVert.loc_of_InT1 {v : SVert n} (h : v.InT1) : v.loc = v := by
  simp [SVert.loc, h]

/-- The heap index in `T₂`. -/
theorem SVert.loc_of_not_InT1 {v : SVert n} (h : ¬ v.InT1) : v.loc = v - treeSize n := by
  simp [SVert.loc, h]

/-- The heap index is below `treeSize n`. -/
theorem SVert.loc_lt (v : SVert n) : v.loc < treeSize n := by
  have := v.2
  by_cases h : v.InT1
  · rw [SVert.loc_of_InT1 h]; exact h
  · rw [SVert.loc_of_not_InT1 h]; simp only [SVert.InT1] at h; omega

/-- A vertex is determined by its tree and its heap index. -/
theorem SVert.ext_loc {v w : SVert n} (h1 : v.InT1 ↔ w.InT1) (h2 : v.loc = w.loc) : v = w := by
  have hv := v.2
  have hw := w.2
  apply Fin.ext
  by_cases hv1 : v.InT1
  · have hw1 := h1.1 hv1
    rw [SVert.loc_of_InT1 hv1, SVert.loc_of_InT1 hw1] at h2
    exact h2
  · have hw1 : ¬ w.InT1 := fun h => hv1 (h1.2 h)
    rw [SVert.loc_of_not_InT1 hv1, SVert.loc_of_not_InT1 hw1] at h2
    simp only [SVert.InT1] at hv1 hw1
    omega

/-- `atLoc` stays in the same tree and has the requested heap index. -/
theorem SVert.atLoc_spec (v : SVert n) {u : ℕ} (hu : u < treeSize n) :
    ((v.atLoc u).InT1 ↔ v.InT1) ∧ (v.atLoc u).loc = u := by
  by_cases h : v.InT1
  · have e : v.atLoc u = ⟨u, by omega⟩ := by simp [SVert.atLoc, hu, h]
    have h' : (v.atLoc u).InT1 := by rw [e]; exact hu
    refine ⟨iff_of_true h' h, ?_⟩
    rw [SVert.loc_of_InT1 h', e]
  · have e : v.atLoc u = ⟨treeSize n + u, by omega⟩ := by simp [SVert.atLoc, hu, h]
    have h' : ¬ (v.atLoc u).InT1 := by rw [e]; simp [SVert.InT1]
    refine ⟨iff_of_false h' h, ?_⟩
    rw [SVert.loc_of_not_InT1 h', e]
    simp

/-- `swapSide` flips the tree. -/
theorem SVert.swapSide_InT1 (v : SVert n) : v.swapSide.InT1 ↔ ¬ v.InT1 := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    rw [e]; simp only [SVert.InT1] at h ⊢; omega
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    rw [e]; simp only [SVert.InT1] at h ⊢; omega

/-- `swapSide` keeps the heap index. -/
theorem SVert.swapSide_loc (v : SVert n) : v.swapSide.loc = v.loc := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    have h' : ¬ v.swapSide.InT1 := by rw [SVert.swapSide_InT1]; exact not_not.2 h
    rw [SVert.loc_of_not_InT1 h', SVert.loc_of_InT1 h, e]
    simp
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    have h' : v.swapSide.InT1 := by rw [SVert.swapSide_InT1]; exact h
    rw [SVert.loc_of_InT1 h', SVert.loc_of_not_InT1 h, e]

/-- `swapSide` is an involution. -/
theorem SVert.swapSide_swapSide (v : SVert n) : v.swapSide.swapSide = v :=
  SVert.ext_loc (by rw [SVert.swapSide_InT1, SVert.swapSide_InT1, not_not])
    (by rw [SVert.swapSide_loc, SVert.swapSide_loc])

/-- `swapSide` keeps leaves. -/
theorem SVert.swapSide_IsLeaf (v : SVert n) : v.swapSide.IsLeaf ↔ v.IsLeaf := by
  simp only [SVert.IsLeaf, SVert.depth, SVert.swapSide_loc]

/-- `swapSide` keeps the depth. -/
theorem SVert.swapSide_depth (v : SVert n) : v.swapSide.depth = v.depth := by
  simp only [SVert.depth, SVert.swapSide_loc]

/-- `swapSide` keeps the parent color. -/
theorem SVert.swapSide_parentColor (v : SVert n) :
    v.swapSide.parentColor = v.parentColor := by
  simp only [SVert.parentColor, SVert.swapSide_loc]

/-- A vertex is not a leaf iff both of its children are in range. -/
theorem SVert.not_isLeaf_iff (v : SVert n) : ¬ v.IsLeaf ↔ 2 * v.loc + 2 < treeSize n := by
  have hl := SVert.loc_lt v
  have ht := treeSize_eq_two_mul_pow n
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hle : v.depth < n + 1 := by
    unfold SVert.depth
    exact Nat.log_lt_of_lt_pow (by omega) (by omega)
  unfold SVert.IsLeaf
  constructor
  · intro h
    have hd : v.depth < n := by omega
    unfold SVert.depth at hd
    have := Nat.lt_pow_of_log_lt (by norm_num) hd
    omega
  · intro h hd
    have : Nat.log 2 (v.loc + 1) < n := by
      apply Nat.log_lt_of_lt_pow (by omega)
      omega
    unfold SVert.depth at hd
    omega

/-- The recursion of `locColor` at a left child. -/
theorem locColor_left (u : ℕ) : locColor (2 * u + 1) = locColor u + 1 := by
  rw [locColor.eq_2]
  have h1 : 2 * u / 2 = u := by omega
  have h2 : 2 * u % 2 = 0 := by omega
  rw [h1, h2]
  simp

/-- The recursion of `locColor` at a right child. -/
theorem locColor_right (u : ℕ) : locColor (2 * u + 2) = locColor u + 2 := by
  rw [locColor.eq_2]
  have h1 : (2 * u + 1) / 2 = u := by omega
  have h2 : (2 * u + 1) % 2 = 1 := by omega
  rw [h1, h2]
  simp

/-- Arithmetic of the three colors. -/
theorem color_add_ne (x : Color) :
    x + 1 ≠ x ∧ x + 2 ≠ x ∧ x + 1 ≠ x + 2 := by
  revert x; decide

/-- The children of a non-leaf: same tree, heap index `2 loc + 1 + [right]`. -/
theorem SVert.child_spec {v : SVert n} (hl : ¬ v.IsLeaf) (r : Bool) :
    ((v.child r).InT1 ↔ v.InT1) ∧ (v.child r).loc = 2 * v.loc + 1 + (if r then 1 else 0) := by
  have h := (SVert.not_isLeaf_iff v).1 hl
  exact SVert.atLoc_spec v (by split_ifs <;> omega)

/-- The parent of a vertex: same tree, heap index `(loc − 1) / 2`. -/
theorem SVert.parent?_spec {u v : SVert n} (hp : u.parent? = some v) :
    u.loc ≠ 0 ∧ (v.InT1 ↔ u.InT1) ∧ v.loc = (u.loc - 1) / 2 := by
  unfold SVert.parent? at hp
  split_ifs at hp with h
  have e := Option.some.inj hp
  subst e
  have hl := SVert.loc_lt u
  exact ⟨h, SVert.atLoc_spec u (by omega)⟩

/-- Characterization of the parent. -/
theorem SVert.parent?_eq_some {u v : SVert n} (h0 : u.loc ≠ 0) (h1 : v.InT1 ↔ u.InT1)
    (h2 : v.loc = (u.loc - 1) / 2) : u.parent? = some v := by
  unfold SVert.parent?
  have hl := SVert.loc_lt u
  have ha := SVert.atLoc_spec u (u := (u.loc - 1) / 2) (by omega)
  simp only [h0, ↓reduceIte, Option.some.injEq]
  exact SVert.ext_loc (ha.1.trans h1.symm) (ha.2.trans h2.symm)

/-- **The child lemma**: the parent `v` of `u` is not a leaf, and its child of the parent color
of `u` is `u`. -/
theorem SVert.child_of_parent? {u v : SVert n} (hp : u.parent? = some v) :
    ¬ v.IsLeaf ∧ v.child (decide (u.parentColor = v.parentColor + 2)) = u := by
  obtain ⟨h0, h1, h2⟩ := SVert.parent?_spec hp
  have hl := SVert.loc_lt u
  have ht := treeSize_eq_two_mul_pow n
  have hvl : ¬ v.IsLeaf := by
    rw [SVert.not_isLeaf_iff]
    omega
  obtain ⟨-, -, c3⟩ := color_add_ne v.parentColor
  refine ⟨hvl, ?_⟩
  rcases Nat.even_or_odd (u.loc - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hu : u.loc = 2 * v.loc + 1 := by omega
    have hc : u.parentColor = v.parentColor + 1 := by
      simp only [SVert.parentColor, hu, locColor_left]
    rw [hc]
    have hch := SVert.child_spec hvl false
    simp only [c3, decide_false]
    exact SVert.ext_loc (hch.1.trans h1) (by rw [hch.2, hu]; simp)
  · have hu : u.loc = 2 * v.loc + 2 := by omega
    have hc : u.parentColor = v.parentColor + 2 := by
      simp only [SVert.parentColor, hu, locColor_right]
    rw [hc]
    have hch := SVert.child_spec hvl true
    simp only [decide_true]
    exact SVert.ext_loc (hch.1.trans h1) (by rw [hch.2, hu]; simp)

/-- The parent of a child of a non-leaf is that vertex. -/
theorem SVert.child_parent? {v : SVert n} (hl : ¬ v.IsLeaf) (r : Bool) :
    (v.child r).parent? = some v := by
  obtain ⟨h1, hloc⟩ := SVert.child_spec hl r
  exact SVert.parent?_eq_some (by rw [hloc]; omega) h1.symm (by rw [hloc]; split_ifs <;> omega)

/-- A non-root vertex has a parent. -/
theorem SVert.exists_parent {u : SVert n} (h : ¬ u.IsRoot) : ∃ p, u.parent? = some p := by
  unfold SVert.IsRoot at h
  unfold SVert.parent?
  simp [h]

/-- A vertex with a parent is not a root. -/
theorem SVert.not_isRoot_of_parent? {u v : SVert n} (hp : u.parent? = some v) :
    ¬ u.IsRoot :=
  (SVert.parent?_spec hp).1

/-- A vertex without a parent is a root. -/
theorem SVert.isRoot_of_parent?_none {u : SVert n} (hp : u.parent? = none) : u.IsRoot := by
  by_contra h
  obtain ⟨p, hp'⟩ := SVert.exists_parent h
  rw [hp] at hp'
  cases hp'

/-- Every vertex has depth at most `n`. -/
theorem SVert.depth_le (v : SVert n) : v.depth ≤ n := by
  have h := SVert.loc_lt v
  have h2 : v.loc + 1 < 2 ^ (n + 1) := by
    have := Nat.one_le_two_pow (n := n + 1)
    unfold treeSize at h
    omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) h2)

/-- The parent is one level up. -/
theorem SVert.depth_parent {u v : SVert n} (hp : u.parent? = some v) :
    v.depth + 1 = u.depth := by
  obtain ⟨h0, -, h2⟩ := SVert.parent?_spec hp
  unfold SVert.depth
  rw [h2]
  have e : (u.loc - 1) / 2 + 1 = (u.loc + 1) / 2 := by omega
  rw [e, Nat.log_div_base]
  have : 1 ≤ Nat.log 2 (u.loc + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

/-- The trees are determined by the columns: `T₁` is columns `[0, n]`, `T₂` columns
`[n + 1, 2n + 1]`. -/
theorem SVert.InT1_iff_col (v : SVert n) : v.InT1 ↔ v.col ≤ n := by
  have := SVert.depth_le v
  by_cases h : v.InT1
  · simp only [h, SVert.col, ↓reduceIte, true_iff]
    exact this
  · simp only [h, SVert.col, ↓reduceIte, false_iff]
    omega

/-- **Columns along a tree edge**: the parent is one column closer to the root of its tree. -/
theorem SVert.col_parent {u v : SVert n} (hp : u.parent? = some v) :
    (v.InT1 ↔ u.InT1) ∧ (u.InT1 → v.col + 1 = u.col) ∧ (¬ u.InT1 → v.col = u.col + 1) := by
  obtain ⟨-, h1, -⟩ := SVert.parent?_spec hp
  have hd := SVert.depth_parent hp
  have hdu := SVert.depth_le u
  refine ⟨h1, fun hu => ?_, fun hu => ?_⟩
  · have hv := h1.2 hu
    simp only [SVert.col, hu, hv, ↓reduceIte]
    omega
  · have hv : ¬ v.InT1 := fun h => hu (h1.1 h)
    simp only [SVert.col, hu, hv, ↓reduceIte]
    omega

/-- The columns of the leaves: `n` in `T₁`, `n + 1` in `T₂`. -/
theorem SVert.col_leaf {v : SVert n} (hl : v.IsLeaf) :
    (v.InT1 → v.col = n) ∧ (¬ v.InT1 → v.col = n + 1) := by
  unfold SVert.IsLeaf at hl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [SVert.col, h, ↓reduceIte, hl]
  · simp only [SVert.col, h, ↓reduceIte, hl]
    omega

/-- The roots are the entrance and the exit. -/
theorem SVert.eq_of_isRoot {v : SVert n} (h : v.IsRoot) :
    v = SVert.entrance ∨ v = SVert.exit := by
  unfold SVert.IsRoot at h
  have hv := v.2
  by_cases h1 : v.InT1
  · rw [SVert.loc_of_InT1 h1] at h
    left
    exact Fin.ext h
  · rw [SVert.loc_of_not_InT1 h1] at h
    simp only [SVert.InT1] at h1
    right
    apply Fin.ext
    simp only [SVert.exit]
    omega

/-- The entrance is in column `0`. -/
theorem SVert.col_entrance : (SVert.entrance : SVert n).col = 0 := by
  have := one_le_treeSize n
  have h1 : (SVert.entrance : SVert n).InT1 := by
    simp only [SVert.InT1, SVert.entrance]
    omega
  have h2 : (SVert.entrance : SVert n).loc = 0 := by rw [SVert.loc_of_InT1 h1]; rfl
  unfold SVert.col SVert.depth
  simp only [h1, ↓reduceIte, h2]
  simp

/-- The exit is in column `2n + 1`. -/
theorem SVert.col_exit : (SVert.exit : SVert n).col = 2 * n + 1 := by
  have h1 : ¬ (SVert.exit : SVert n).InT1 := by
    simp [SVert.InT1, SVert.exit]
  have h2 : (SVert.exit : SVert n).loc = 0 := by
    rw [SVert.loc_of_not_InT1 h1]
    simp [SVert.exit]
  unfold SVert.col SVert.depth
  simp only [h1, ↓reduceIte, h2]
  simp

end QuantumQueryProblems.WeldedTrees
