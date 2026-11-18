import QuantumQueryProblems.WeldedTrees.Compressed.Recording

/-!
# Abstract forests and reference distributions (WT4)

[WT26, Section 4.1], first part: the objects from which the good space is built.

**Points and regions.** Abstract vertices are placed at the points `x : Fin M` of the label
register, the structural indices `x + 1` (`Pt n`; the entrance `0` has no point, as in the
databases). `ptVert x` is the structural vertex at `x`, if any. The regions of [WT26, Section 4.1]
are sets of points: `V_mid ∪ V_bd` (`regionPts`, columns `n − ℓ − 1, …, n + ℓ + 1`), `V_bd`
(`bdPts`, columns `n − ℓ − 1, n − ℓ, n + ℓ, n + ℓ + 1`) and `V_weld` (`weldPts`, columns `n` and
`n + 1`). A boundary set `B` is admissible (`IsBdSet`) if `V_bd ⊆ B ⊆ (V_mid ∪ V_bd) ∖ V_weld`.

**The kernel** `κ_α(x, y)` [WT26, (50)] (`kappa`): `1/|E_b|` if `x` and `y` are endpoints on
opposite sides (tail and head) of edges of the same permuted class `b` of color `α`, and `0`
otherwise. `slot x α` is the permuted template edge `e_α(x)` at `x`: its class, whether `x` is its
head, and its point in `E_b`. Every endpoint of a permuted edge lies in `V_mid ∪ V_bd`.

**Abstract forests** [WT26, Section 4.1] (`AbsForest n m`): abstract vertices `Fin m`, a proper
edge coloring given by the neighbor of each vertex along each color (`nb u α`, a partial
involution without fixed points), no parallel edges and no cycles, and an injective partial
labeling `lab` (label-register values: `y` is the label `y + 1`). Every vertex has a label or an
edge: there are no unrecorded isolated components. `records H = |E(H)| + |Dom(λ_H)|`.

**Placements.** For an assignment `ϕ : Fin m → Pt n`:
* `IsDbOf H ϕ I`: `I = I_ϕ`, the database with `L(ϕ(u)) = λ_H(u)` and, for every abstract edge `uv`
  of color `α` with `ϕ(u)` the tail side and `ϕ(v)` the head side of a permuted class `b`, the
  record `C_b(e_α(ϕ(u))) = e_α(ϕ(v))`; `dbVec H ϕ = |I_ϕ⟩` (zero if the records do not form a
  database).
* An abstract edge is a weld if both endpoints are placed in `V_weld`; `treeComp H ϕ u` is the tree
  component `C^tree_u` (the component of `u` after removing the welds), `fixSet H ϕ u` the fixed set
  `S^fix_u` (`C^tree_u` and the vertices across its welds), and `fixedData H ϕ u` the fixed data
  `W^fix_u(ϕ) = (C^tree_u, ϕ|_{S^fix_u})`.

**Reference distributions.** `refWeight ℓ H ϕ = ∏_{uv ∈ E(H)} κ_{χ(uv)}(ϕ(u), ϕ(v))` and
`refDist ℓ H ϕ = refWeight ℓ H ϕ / ∑_ψ refWeight ℓ H ψ`. Since the weight is a product over
the connected components and an isolated vertex contributes the factor `1` (so it is uniform on
the `M` points), `refDist` is the product `μ^{ref} = ⊗_i μ^{ref}_i` of [WT26, (51)] (the uniform
root factor `1/|V_mid ∪ V_bd|` cancels in the normalization). For a forest that cannot be placed
(possible for long paths and small `ℓ`) the normalization is `0` and so is `refDist`.
`condDist ℓ H B F` is `μ^{ref}` conditioned on the boundary set `{u : ϕ(u) ∈ B} = F` (`bdSet`),
which is the product `⊗_i μ^{ref}_{i, F ∩ U_i}`; it is `0` if that event is impossible.

**Rooted trees** (for Lemma 4.4): `desc H a v` is the set of descendants of `v` (inclusive) when
the component is rooted at `a`, `IsParent H a u v` says `u` is the parent of `v`, and
`CrossesWeld H ϕ a v` says the edge from `v` to its parent is a weld. `freeGraph H ϕ u` is `H` with
the tree component of `u` removed (for Lemma 4.3).

**Facts used in the proofs.** A slot determines its point and color (`slot_inj`,
`classColor_of_slot`), and both sides of every permuted edge are slots when `ℓ + 2 ≤ n`
(`exists_slot`). `κ` is symmetric, its row sums are at most one (`sum_kappa_le_one`) and equal to
one at the points of `V_mid ∪ V_bd` off `V_bd` (`sum_kappa_eq_one`); a class has at most `2 |E_b|`
slots (`card_slot_le`), the classes at the weld have at least `N/4` edges
(`card_edgeSet_of_weldPts`), slots lie in `V_mid ∪ V_bd` (`mem_regionPts_of_slot`), and a non-weld
kernel step stays in one tree (`inT1_iff_of_kappa_ne_zero`). `compWeight ℓ H B F U` is the weight
of a union `U` of components; `condDist` is the normalized product of the weights of `U` and its
complement (`condDist_eq_compWeight`). The fixed data is local to the component
(`fixedData_congr`).
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! ### Points and regions -/

/-- **The points of the label register**: the point `x` is the structural index `x + 1`. -/
abbrev Pt (n : ℕ) : Type := Fin (labelMax n)

/-- The structural vertex at a point (`none` if the index `x + 1` is not a vertex). -/
def ptVert (x : Pt n) : Option (SVert n) := labelSV? (labelOfPt x)

/-- The points whose structural vertex has its column in `S`. -/
def colPts (n : ℕ) (S : Finset ℕ) : Finset (Pt n) :=
  Finset.univ.filter fun x => ∃ v, ptVert x = some v ∧ v.col ∈ S

/-- **`V_mid ∪ V_bd`** [WT26, Section 4.1]: the points of columns `n − ℓ − 1, …, n + ℓ + 1`. -/
def regionPts (n ℓ : ℕ) : Finset (Pt n) := colPts n (Finset.Icc (n - ℓ - 1) (n + ℓ + 1))

/-- **`V_bd`** [WT26, Section 4.1]: the points of columns `n − ℓ − 1, n − ℓ, n + ℓ, n + ℓ + 1`. -/
def bdPts (n ℓ : ℕ) : Finset (Pt n) := colPts n {n - ℓ - 1, n - ℓ, n + ℓ, n + ℓ + 1}

/-- **`V_weld`** [WT26, Section 4.1]: the points of columns `n` and `n + 1`. -/
def weldPts (n : ℕ) : Finset (Pt n) := colPts n {n, n + 1}

/-- **An admissible boundary set** [WT26, Section 4.1]: `V_bd ⊆ B ⊆ (V_mid ∪ V_bd) ∖ V_weld`. -/
def IsBdSet (n ℓ : ℕ) (B : Finset (Pt n)) : Prop :=
  bdPts n ℓ ⊆ B ∧ B ⊆ regionPts n ℓ \ weldPts n

/-! ### The kernel `κ` -/

/-- **The permuted template edge of color `α` at the point `x`** (`e_α(x)` of [WT26]): its class
`b`, whether `x` is its head, and its point in `E_b`; `none` if `x` is not a vertex, `α` is the
missing color at a root, or the edge is not permuted. -/
def slot (x : Pt n) (α : Color) : Option (Σ b : EdgeClass ℓ, Bool × Fin (regSize n ℓ (some b))) :=
  match ptVert x with
  | none => none
  | some v =>
    match edgeAt v α with
    | none => none
    | some (t, isHead) =>
      match edgeClassAt (ℓ := ℓ) t α with
      | none => none
      | some b =>
        if h : t ∈ edgeSet n ℓ b then some ⟨b, isHead, (edgeEquiv n ℓ b).symm ⟨t, h⟩⟩ else none

/-- **The kernel** `κ_α(x, y)` [WT26, (50)]: `1/|E_b|` if `x` and `y` are endpoints on opposite
sides (one a tail, the other a head) of edges of the same permuted class `b` of color `α`; `0`
otherwise. It is symmetric, and `∑_y κ_α(x, y) ≤ 1`. -/
def kappa (ℓ : ℕ) (α : Color) (x y : Pt n) : ℝ :=
  match slot (ℓ := ℓ) x α, slot (ℓ := ℓ) y α with
  | some s, some s' =>
    if s.1 = s'.1 ∧ s.2.1 ≠ s'.2.1 then ((edgeSet n ℓ s.1).card : ℝ)⁻¹ else 0
  | _, _ => 0

/-! #### Structural facts about `SVert` (private copies of the `Recording.lean` helpers) -/

/-- `treeSize n = 2 * 2^n - 1`, in a form usable by `omega`. -/
private theorem slot_treeSize_eq (n : ℕ) : treeSize n = 2 * 2 ^ n - 1 := by
  unfold treeSize; rw [pow_succ]; ring_nf

/-- The heap index in `T₁`. -/
private theorem slot_loc_of_InT1 {v : SVert n} (h : v.InT1) : v.loc = v := by
  simp [SVert.loc, h]

/-- The heap index in `T₂`. -/
private theorem slot_loc_of_not_InT1 {v : SVert n} (h : ¬ v.InT1) : v.loc = v - treeSize n := by
  simp [SVert.loc, h]

/-- The heap index is below `treeSize n`. -/
private theorem slot_loc_lt (v : SVert n) : v.loc < treeSize n := by
  have := v.2
  by_cases h : v.InT1
  · rw [slot_loc_of_InT1 h]; exact h
  · rw [slot_loc_of_not_InT1 h]; simp only [SVert.InT1] at h; omega

/-- A vertex is determined by its tree and its heap index. -/
private theorem slot_ext {v w : SVert n} (h1 : v.InT1 ↔ w.InT1) (h2 : v.loc = w.loc) : v = w := by
  have hv := v.2
  have hw := w.2
  apply Fin.ext
  by_cases hv1 : v.InT1
  · have hw1 := h1.1 hv1
    rw [slot_loc_of_InT1 hv1, slot_loc_of_InT1 hw1] at h2
    exact h2
  · have hw1 : ¬ w.InT1 := fun h => hv1 (h1.2 h)
    rw [slot_loc_of_not_InT1 hv1, slot_loc_of_not_InT1 hw1] at h2
    simp only [SVert.InT1] at hv1 hw1
    omega

/-- `atLoc` stays in the same tree and has the requested heap index. -/
private theorem slot_atLoc (v : SVert n) {u : ℕ} (hu : u < treeSize n) :
    ((v.atLoc u).InT1 ↔ v.InT1) ∧ (v.atLoc u).loc = u := by
  by_cases h : v.InT1
  · have e : v.atLoc u = ⟨u, by omega⟩ := by simp [SVert.atLoc, hu, h]
    have h' : (v.atLoc u).InT1 := by rw [e]; exact hu
    refine ⟨iff_of_true h' h, ?_⟩
    rw [slot_loc_of_InT1 h', e]
  · have e : v.atLoc u = ⟨treeSize n + u, by omega⟩ := by simp [SVert.atLoc, hu, h]
    have h' : ¬ (v.atLoc u).InT1 := by rw [e]; simp [SVert.InT1]
    refine ⟨iff_of_false h' h, ?_⟩
    rw [slot_loc_of_not_InT1 h', e]
    simp

/-- `swapSide` flips the tree. -/
private theorem slot_swapSide_InT1 (v : SVert n) : v.swapSide.InT1 ↔ ¬ v.InT1 := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    rw [e]; simp only [SVert.InT1] at h ⊢; omega
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    rw [e]; simp only [SVert.InT1] at h ⊢; omega

/-- `swapSide` keeps the heap index. -/
private theorem slot_swapSide_loc (v : SVert n) : v.swapSide.loc = v.loc := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    have h' : ¬ v.swapSide.InT1 := by rw [slot_swapSide_InT1]; exact not_not.2 h
    rw [slot_loc_of_not_InT1 h', slot_loc_of_InT1 h, e]
    simp
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    have h' : v.swapSide.InT1 := by rw [slot_swapSide_InT1]; exact h
    rw [slot_loc_of_InT1 h', slot_loc_of_not_InT1 h, e]

/-- `swapSide` is an involution. -/
private theorem slot_swapSide_swapSide (v : SVert n) : v.swapSide.swapSide = v :=
  slot_ext (by rw [slot_swapSide_InT1, slot_swapSide_InT1, not_not])
    (by rw [slot_swapSide_loc, slot_swapSide_loc])

/-- `swapSide` keeps the depth. -/
private theorem slot_swapSide_depth (v : SVert n) : v.swapSide.depth = v.depth := by
  simp only [SVert.depth, slot_swapSide_loc]

/-- `swapSide` keeps the parent color. -/
private theorem slot_swapSide_parentColor (v : SVert n) :
    v.swapSide.parentColor = v.parentColor := by
  simp only [SVert.parentColor, slot_swapSide_loc]

/-- A vertex is not a leaf iff both of its children are in range. -/
private theorem slot_not_leaf_iff (v : SVert n) : ¬ v.IsLeaf ↔ 2 * v.loc + 2 < treeSize n := by
  have hl := slot_loc_lt v
  have ht := slot_treeSize_eq n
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
private theorem slot_locColor_left (u : ℕ) : locColor (2 * u + 1) = locColor u + 1 := by
  rw [locColor.eq_2]
  have h1 : 2 * u / 2 = u := by omega
  have h2 : 2 * u % 2 = 0 := by omega
  rw [h1, h2]
  simp

/-- The recursion of `locColor` at a right child. -/
private theorem slot_locColor_right (u : ℕ) : locColor (2 * u + 2) = locColor u + 2 := by
  rw [locColor.eq_2]
  have h1 : (2 * u + 1) / 2 = u := by omega
  have h2 : (2 * u + 1) % 2 = 1 := by omega
  rw [h1, h2]
  simp

/-- Arithmetic of the three colors. -/
private theorem slot_color_facts (x : Color) :
    x + 1 ≠ x ∧ x + 2 ≠ x ∧ x + 1 ≠ x + 2 := by
  revert x; decide

/-- The children of a non-leaf: same tree, heap index `2 loc + 1 + [right]`. -/
private theorem slot_child {v : SVert n} (hl : ¬ v.IsLeaf) (r : Bool) :
    ((v.child r).InT1 ↔ v.InT1) ∧ (v.child r).loc = 2 * v.loc + 1 + (if r then 1 else 0) := by
  have h := (slot_not_leaf_iff v).1 hl
  exact slot_atLoc v (by split_ifs <;> omega)

/-- The parent of a vertex: same tree, heap index `(loc − 1) / 2`. -/
private theorem slot_parent?_some {u v : SVert n} (hp : u.parent? = some v) :
    u.loc ≠ 0 ∧ (v.InT1 ↔ u.InT1) ∧ v.loc = (u.loc - 1) / 2 := by
  unfold SVert.parent? at hp
  split_ifs at hp with h
  have e := Option.some.inj hp
  subst e
  have hl := slot_loc_lt u
  exact ⟨h, slot_atLoc u (by omega)⟩

/-- Characterization of the parent. -/
private theorem slot_parent?_of {u v : SVert n} (h0 : u.loc ≠ 0) (h1 : v.InT1 ↔ u.InT1)
    (h2 : v.loc = (u.loc - 1) / 2) : u.parent? = some v := by
  unfold SVert.parent?
  have hl := slot_loc_lt u
  have ha := slot_atLoc u (u := (u.loc - 1) / 2) (by omega)
  simp only [h0, ↓reduceIte, Option.some.injEq]
  exact slot_ext (ha.1.trans h1.symm) (ha.2.trans h2.symm)

/-- The parent `v` of `u` is not a leaf, and its child of the parent color of `u` is `u`. -/
private theorem slot_parent_some {u v : SVert n} (hp : u.parent? = some v) :
    ¬ v.IsLeaf ∧ v.child (decide (u.parentColor = v.parentColor + 2)) = u := by
  obtain ⟨h0, h1, h2⟩ := slot_parent?_some hp
  have hl := slot_loc_lt u
  have ht := slot_treeSize_eq n
  have hvl : ¬ v.IsLeaf := by
    rw [slot_not_leaf_iff]
    omega
  obtain ⟨-, -, c3⟩ := slot_color_facts v.parentColor
  refine ⟨hvl, ?_⟩
  rcases Nat.even_or_odd (u.loc - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hu : u.loc = 2 * v.loc + 1 := by omega
    have hc : u.parentColor = v.parentColor + 1 := by
      simp only [SVert.parentColor, hu, slot_locColor_left]
    rw [hc]
    have hch := slot_child hvl false
    simp only [c3, decide_false]
    exact slot_ext (hch.1.trans h1) (by rw [hch.2, hu]; simp)
  · have hu : u.loc = 2 * v.loc + 2 := by omega
    have hc : u.parentColor = v.parentColor + 2 := by
      simp only [SVert.parentColor, hu, slot_locColor_right]
    rw [hc]
    have hch := slot_child hvl true
    simp only [decide_true]
    exact slot_ext (hch.1.trans h1) (by rw [hch.2, hu]; simp)

/-- A non-root vertex has a parent. -/
private theorem slot_exists_parent {u : SVert n} (h : ¬ u.IsRoot) : ∃ p, u.parent? = some p := by
  unfold SVert.IsRoot at h
  unfold SVert.parent?
  simp [h]

/-- Every vertex has depth at most `n`. -/
private theorem slot_depth_le (v : SVert n) : v.depth ≤ n := by
  have h := slot_loc_lt v
  have h2 : v.loc + 1 < 2 ^ (n + 1) := by
    have := Nat.one_le_two_pow (n := n + 1)
    unfold treeSize at h
    omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) h2)

/-- The parent is one level up. -/
private theorem slot_depth_parent {u v : SVert n} (hp : u.parent? = some v) :
    v.depth + 1 = u.depth := by
  obtain ⟨h0, -, h2⟩ := slot_parent?_some hp
  unfold SVert.depth
  rw [h2]
  have e : (u.loc - 1) / 2 + 1 = (u.loc + 1) / 2 := by omega
  rw [e, Nat.log_div_base]
  have : 1 ≤ Nat.log 2 (u.loc + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

/-- `T₁` is columns `[0, n]`, `T₂` columns `[n + 1, 2n + 1]`. -/
private theorem slot_InT1_iff_col (v : SVert n) : v.InT1 ↔ v.col ≤ n := by
  have := slot_depth_le v
  by_cases h : v.InT1
  · simp only [h, SVert.col, ↓reduceIte, true_iff]
    exact this
  · simp only [h, SVert.col, ↓reduceIte, false_iff]
    omega

/-- Columns along a tree edge: the parent is one column closer to the root of its tree. -/
private theorem slot_col_parent {u v : SVert n} (hp : u.parent? = some v) :
    (v.InT1 ↔ u.InT1) ∧ (u.InT1 → v.col + 1 = u.col) ∧ (¬ u.InT1 → v.col = u.col + 1) := by
  obtain ⟨-, h1, -⟩ := slot_parent?_some hp
  have hd := slot_depth_parent hp
  have hdu := slot_depth_le u
  refine ⟨h1, fun hu => ?_, fun hu => ?_⟩
  · have hv := h1.2 hu
    simp only [SVert.col, hu, hv, ↓reduceIte]
    omega
  · have hv : ¬ v.InT1 := fun h => hu (h1.1 h)
    simp only [SVert.col, hu, hv, ↓reduceIte]
    omega

/-- The columns of the leaves: `n` in `T₁`, `n + 1` in `T₂`. -/
private theorem slot_col_leaf {v : SVert n} (hl : v.IsLeaf) :
    (v.InT1 → v.col = n) ∧ (¬ v.InT1 → v.col = n + 1) := by
  unfold SVert.IsLeaf at hl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [SVert.col, h, ↓reduceIte, hl]
  · simp only [SVert.col, h, ↓reduceIte, hl]
    omega

/-! #### Points and slots -/

/-- `ptVert x = some v` exactly when `v` is the structural index `x + 1`. -/
theorem ptVert_eq_some_iff_val {x : Pt n} {v : SVert n} :
    ptVert x = some v ↔ (x : ℕ) + 1 = v := by
  unfold ptVert labelSV?
  constructor
  · intro h
    split_ifs at h with h1
    simp only [Option.some.injEq, Fin.ext_iff] at h
    simpa [labelOfPt] using h
  · intro h
    have h1 : ((labelOfPt x : Label n) : ℕ) < 2 * treeSize n := by
      simp only [labelOfPt, Fin.val_succ, h]
      exact v.isLt
    rw [dite_eq_left h1]
    simp only [Option.some.injEq, Fin.ext_iff]
    simpa [labelOfPt] using h

/-- Distinct points have distinct structural vertices. -/
theorem ptVert_inj {x y : Pt n} {v : SVert n} (hx : ptVert x = some v) (hy : ptVert y = some v) :
    x = y := by
  rw [ptVert_eq_some_iff_val] at hx hy
  exact Fin.ext (by omega)

/-- **The data of a slot**: the structural vertex `v` of `x`, the template edge `e_α(v)` with
tail `t` and side `h`, its permuted class `b`, and its point `e` in `E_b`. -/
theorem slot_eq_some_iff_edgeAt {x : Pt n} {α : Color} {b : EdgeClass ℓ} {h : Bool}
    {e : Fin (regSize n ℓ (some b))} :
    slot (ℓ := ℓ) x α = some ⟨b, h, e⟩ ↔ ∃ v t, ptVert x = some v ∧ edgeAt v α = some (t, h) ∧
      edgeClassAt (ℓ := ℓ) t α = some b ∧
        ∃ ht : t ∈ edgeSet n ℓ b, e = (edgeEquiv n ℓ b).symm ⟨t, ht⟩ := by
  constructor
  · intro hs
    unfold slot at hs
    split at hs
    · simp at hs
    · rename_i v hv
      split at hs
      · simp at hs
      · rename_i t isHead he
        split at hs
        · simp at hs
        · rename_i b' hb
          split_ifs at hs with ht
          simp only [Option.some.injEq, Sigma.mk.injEq] at hs
          obtain ⟨hbb, hrest⟩ := hs
          subst hbb
          simp only [heq_eq_eq, Prod.mk.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          exact ⟨v, t, hv, he, hb, ht, rfl⟩
  · rintro ⟨v, t, hv, he, hb, ht, rfl⟩
    simp only [slot, hv, he, hb, ht, dite_true]

/-- The tail of the template edge of a slot is the edge of `E_b` at its point. -/
private theorem slot_tail_eq {t : SVert n} {b : EdgeClass ℓ} {e : Fin (regSize n ℓ (some b))}
    (ht : t ∈ edgeSet n ℓ b) (he : e = (edgeEquiv n ℓ b).symm ⟨t, ht⟩) :
    ((edgeEquiv n ℓ b) e).1 = t := by
  subst he
  simp

/-- The class of a slot of color `α` has color `α`. -/
theorem classColor_of_slot {x : Pt n} {α : Color} {b : EdgeClass ℓ} {h : Bool}
    {e : Fin (regSize n ℓ (some b))} (hx : slot (ℓ := ℓ) x α = some ⟨b, h, e⟩) :
    classColor b = α := by
  obtain ⟨_, _, _, _, hb, _⟩ := slot_eq_some_iff_edgeAt.1 hx
  exact classColor_of_edgeClassAt hb

/-- The endpoint of the template edge with tail `t` on side `h`. -/
private theorem slot_eq_of_edgeAt {v t : SVert n} {α : Color} {h : Bool}
    (he : edgeAt v α = some (t, h)) : v = if h then edgeHead t α else t := by
  rcases edgeAt_spec he with ⟨rfl, rfl⟩ | ⟨rfl, h1⟩
  · rfl
  · exact h1.symm

/-- **A slot determines the point and the color**: the class `b`, the side and the point of `E_b`
recover the template edge, its color and the endpoint. -/
theorem slot_inj {x y : Pt n} {α β : Color} {b : EdgeClass ℓ} {h : Bool}
    {e : Fin (regSize n ℓ (some b))} (hx : slot (ℓ := ℓ) x α = some ⟨b, h, e⟩)
    (hy : slot (ℓ := ℓ) y β = some ⟨b, h, e⟩) : x = y ∧ α = β := by
  have hαβ : α = β := (classColor_of_slot hx).symm.trans (classColor_of_slot hy)
  subst hαβ
  obtain ⟨v, t, hv, he, -, ht, hte⟩ := slot_eq_some_iff_edgeAt.1 hx
  obtain ⟨w, t', hw, he', -, ht', hte'⟩ := slot_eq_some_iff_edgeAt.1 hy
  have htt : t = t' := (slot_tail_eq ht hte).symm.trans (slot_tail_eq ht' hte')
  subst htt
  have hvw : v = w := (slot_eq_of_edgeAt he).trans (slot_eq_of_edgeAt he').symm
  subst hvw
  exact ⟨ptVert_inj hv hw, rfl⟩

/-! #### The kernel -/

/-- `κ` at two slots. -/
private theorem slot_kappa_of_some {α : Color} {x y : Pt n}
    {s s' : Σ b : EdgeClass ℓ, Bool × Fin (regSize n ℓ (some b))}
    (hx : slot (ℓ := ℓ) x α = some s) (hy : slot (ℓ := ℓ) y α = some s') :
    kappa ℓ α x y =
      if s.1 = s'.1 ∧ s.2.1 ≠ s'.2.1 then ((edgeSet n ℓ s.1).card : ℝ)⁻¹ else 0 := by
  unfold kappa
  rw [hx, hy]

/-- `κ` vanishes at a point without a slot. -/
theorem kappa_eq_zero_of_slot_eq_none {α : Color} {x : Pt n} (hx : slot (ℓ := ℓ) x α = none)
    (y : Pt n) : kappa ℓ α x y = 0 := by
  unfold kappa
  rw [hx]

/-- `κ` vanishes at a second argument without a slot. -/
private theorem slot_kappa_eq_zero_right {α : Color} {y : Pt n}
    (hy : slot (ℓ := ℓ) y α = none) (x : Pt n) : kappa ℓ α x y = 0 := by
  unfold kappa
  rw [hy]
  cases slot (ℓ := ℓ) x α <;> rfl

/-- `κ` is symmetric. -/
theorem kappa_symm (α : Color) (x y : Pt n) : kappa ℓ α x y = kappa ℓ α y x := by
  cases hx : slot (ℓ := ℓ) x α with
  | none => rw [kappa_eq_zero_of_slot_eq_none hx, slot_kappa_eq_zero_right hx]
  | some s =>
    cases hy : slot (ℓ := ℓ) y α with
    | none => rw [kappa_eq_zero_of_slot_eq_none hy, slot_kappa_eq_zero_right hy]
    | some s' =>
      rw [slot_kappa_of_some hx hy, slot_kappa_of_some hy hx]
      by_cases h1 : s.1 = s'.1 ∧ s.2.1 ≠ s'.2.1
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1.symm, Ne.symm h1.2⟩, h1.1]
      · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ⟨h2.1.symm, Ne.symm h2.2⟩]

/-- `κ` is nonnegative. -/
theorem kappa_nonneg (α : Color) (x y : Pt n) : 0 ≤ kappa ℓ α x y := by
  unfold kappa
  split <;> positivity

/-- `κ_α(x, y) ≤ 1/|E_b|` for the class `b` of the slot of `x`. -/
theorem kappa_le_inv {x : Pt n} {α : Color} {b : EdgeClass ℓ} {h : Bool}
    {e : Fin (regSize n ℓ (some b))} (hx : slot (ℓ := ℓ) x α = some ⟨b, h, e⟩) (y : Pt n) :
    kappa ℓ α x y ≤ ((edgeSet n ℓ b).card : ℝ)⁻¹ := by
  cases hy : slot (ℓ := ℓ) y α with
  | none =>
    rw [slot_kappa_eq_zero_right hy]
    positivity
  | some s' =>
    rw [slot_kappa_of_some hx hy]
    split_ifs
    · exact le_rfl
    · positivity

/-- `κ_α(x, y) ≠ 0` exactly when `x` and `y` are slots of the same class on opposite sides. -/
theorem kappa_ne_zero_iff {α : Color} {x y : Pt n} :
    kappa ℓ α x y ≠ 0 ↔ ∃ (b : EdgeClass ℓ) (h : Bool) (e e' : Fin (regSize n ℓ (some b))),
      slot (ℓ := ℓ) x α = some ⟨b, h, e⟩ ∧ slot (ℓ := ℓ) y α = some ⟨b, !h, e'⟩ := by
  constructor
  · intro hk
    cases hx : slot (ℓ := ℓ) x α with
    | none => exact absurd (kappa_eq_zero_of_slot_eq_none hx y) hk
    | some s =>
      cases hy : slot (ℓ := ℓ) y α with
      | none => exact absurd (slot_kappa_eq_zero_right hy x) hk
      | some s' =>
        rw [slot_kappa_of_some hx hy] at hk
        obtain ⟨b, h, e⟩ := s
        obtain ⟨b', h', e'⟩ := s'
        by_cases hc : b = b' ∧ h ≠ h'
        · obtain ⟨rfl, hne⟩ := hc
          have hh : h' = !h := by revert hne; cases h <;> cases h' <;> decide
          subst hh
          exact ⟨b, h, e, e', rfl, rfl⟩
        · exact absurd (ite_eq_right hc) hk
  · rintro ⟨b, h, e, e', hx, hy⟩
    rw [slot_kappa_of_some hx hy, ite_eq_left ⟨rfl, by cases h <;> simp⟩]
    exact inv_ne_zero (Nat.cast_pos.mpr e.pos).ne'

/-- `κ_α(x, ·)` at a slot `x` of class `b` on side `h`: `1/|E_b|` at the slots of class `b` on the
other side, `0` elsewhere. -/
theorem kappa_eq_ite_of_slot {α : Color} {x : Pt n} {b : EdgeClass ℓ} {h : Bool}
    {e : Fin (regSize n ℓ (some b))} (hx : slot (ℓ := ℓ) x α = some ⟨b, h, e⟩) (y : Pt n) :
    kappa ℓ α x y = if ∃ e' : Fin (regSize n ℓ (some b)), slot (ℓ := ℓ) y α = some ⟨b, !h, e'⟩
      then ((edgeSet n ℓ b).card : ℝ)⁻¹ else 0 := by
  by_cases hc : ∃ e' : Fin (regSize n ℓ (some b)), slot (ℓ := ℓ) y α = some ⟨b, !h, e'⟩
  · obtain ⟨e', he'⟩ := hc
    rw [ite_eq_left ⟨e', he'⟩, slot_kappa_of_some hx he', ite_eq_left ⟨rfl, by cases h <;> simp⟩]
  · rw [ite_eq_right hc]
    by_contra hk
    obtain ⟨b', h', e₁, e₂, hx', hy'⟩ := kappa_ne_zero_iff.1 hk
    rw [hx] at hx'
    simp only [Option.some.injEq, Sigma.mk.injEq] at hx'
    obtain ⟨rfl, hx'⟩ := hx'
    simp only [heq_eq_eq, Prod.mk.injEq] at hx'
    obtain ⟨rfl, rfl⟩ := hx'
    exact hc ⟨e₂, hy'⟩

/-- At most `|E_b|` points are slots of class `b` on a given side. -/
theorem card_filter_slot_side_le (α : Color) (b : EdgeClass ℓ) (h : Bool) :
    (Finset.univ.filter fun y : Pt n =>
      ∃ e : Fin (regSize n ℓ (some b)), slot (ℓ := ℓ) y α = some ⟨b, h, e⟩).card ≤
        (edgeSet n ℓ b).card := by
  calc _ ≤ (Finset.univ.biUnion fun e : Fin (regSize n ℓ (some b)) =>
        Finset.univ.filter fun y : Pt n => slot (ℓ := ℓ) y α = some ⟨b, h, e⟩).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simpa using hy
    _ ≤ ∑ e : Fin (regSize n ℓ (some b)), (Finset.univ.filter fun y : Pt n =>
          slot (ℓ := ℓ) y α = some ⟨b, h, e⟩).card := Finset.card_biUnion_le
    _ ≤ ∑ _e : Fin (regSize n ℓ (some b)), 1 := by
        apply Finset.sum_le_sum
        intro e _
        rw [Finset.card_le_one]
        intro y hy z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hz
        exact (slot_inj hy hz).1
    _ = (edgeSet n ℓ b).card := by simp

/-- The row sum of `κ` at a slot `x` of class `b` on side `h`. -/
private theorem slot_sum_kappa_eq {α : Color} {x : Pt n} {b : EdgeClass ℓ} {h : Bool}
    {e : Fin (regSize n ℓ (some b))} (hx : slot (ℓ := ℓ) x α = some ⟨b, h, e⟩) :
    ∑ y, kappa ℓ α x y = ((Finset.univ.filter fun y : Pt n =>
      ∃ e' : Fin (regSize n ℓ (some b)), slot (ℓ := ℓ) y α = some ⟨b, !h, e'⟩).card : ℝ) *
        ((edgeSet n ℓ b).card : ℝ)⁻¹ := by
  simp only [kappa_eq_ite_of_slot hx]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- **Row sums of `κ` are at most one.** -/
theorem sum_kappa_le_one (α : Color) (x : Pt n) : ∑ y, kappa ℓ α x y ≤ 1 := by
  cases hx : slot (ℓ := ℓ) x α with
  | none =>
    simp only [kappa_eq_zero_of_slot_eq_none hx, Finset.sum_const_zero]
    exact zero_le_one
  | some s =>
    obtain ⟨b, h, e⟩ := s
    rw [slot_sum_kappa_eq hx, ← div_eq_mul_inv, div_le_one (Nat.cast_pos.mpr e.pos)]
    exact_mod_cast card_filter_slot_side_le α b (!h)

/-- **A class has at most `2 |E_b|` slots** of a given color (a tail and a head per edge). -/
theorem card_slot_le (α : Color) (b : EdgeClass ℓ) :
    (Finset.univ.filter fun x : Pt n => ∃ (h : Bool) (e : Fin (regSize n ℓ (some b))),
      slot (ℓ := ℓ) x α = some ⟨b, h, e⟩).card ≤ 2 * (edgeSet n ℓ b).card := by
  calc _ ≤ ((Finset.univ.filter fun y : Pt n => ∃ e : Fin (regSize n ℓ (some b)),
          slot (ℓ := ℓ) y α = some ⟨b, false, e⟩) ∪
        (Finset.univ.filter fun y : Pt n => ∃ e : Fin (regSize n ℓ (some b)),
          slot (ℓ := ℓ) y α = some ⟨b, true, e⟩)).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
        obtain ⟨h, e, he⟩ := hy
        cases h
        · exact Or.inl ⟨e, he⟩
        · exact Or.inr ⟨e, he⟩
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (edgeSet n ℓ b).card + (edgeSet n ℓ b).card :=
        add_le_add (card_filter_slot_side_le α b false) (card_filter_slot_side_le α b true)
    _ = 2 * (edgeSet n ℓ b).card := (two_mul _).symm

/-! #### Where slots lie -/

/-- The parent of a child of a non-leaf is that vertex. -/
private theorem slot_child_parent? {v : SVert n} (hl : ¬ v.IsLeaf) (r : Bool) :
    (v.child r).parent? = some v := by
  obtain ⟨h1, hloc⟩ := slot_child hl r
  exact slot_parent?_of (by rw [hloc]; omega) h1.symm (by rw [hloc]; split_ifs <;> omega)

/-- The child of color `α ≠ χ(v)` has parent color `α`. -/
private theorem slot_child_parentColor {v : SVert n} (hl : ¬ v.IsLeaf) {α : Color}
    (hα : α ≠ v.parentColor) : (v.child (decide (α = v.parentColor + 2))).parentColor = α := by
  have hloc := (slot_child hl (decide (α = v.parentColor + 2))).2
  change locColor (v.child (decide (α = v.parentColor + 2))).loc = α
  rw [hloc]
  by_cases hr : α = v.parentColor + 2
  · simp only [hr, decide_true, ↓reduceIte, slot_locColor_right]
    rfl
  · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, slot_locColor_left]
    have key : ∀ a x : Color, a ≠ x → a ≠ x + 2 → x + 1 = a := by decide
    exact key α v.parentColor hα hr

/-- A child and its parent have different parent colors. -/
private theorem slot_parentColor_ne_of_parent? {u v : SVert n} (hp : u.parent? = some v) :
    u.parentColor ≠ v.parentColor := by
  obtain ⟨h0, -, h2⟩ := slot_parent?_some hp
  obtain ⟨c1, c2, -⟩ := slot_color_facts v.parentColor
  rcases Nat.even_or_odd (u.loc - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hu : u.loc = 2 * v.loc + 1 := by omega
    simp only [SVert.parentColor, hu, slot_locColor_left]
    exact c1
  · have hu : u.loc = 2 * v.loc + 2 := by omega
    simp only [SVert.parentColor, hu, slot_locColor_right]
    exact c2

/-- A vertex in a column strictly between `0` and `2n + 1` is not a root. -/
private theorem slot_not_isRoot_of_col {v : SVert n} (h1 : 1 ≤ v.col) (h2 : v.col ≤ 2 * n) :
    ¬ v.IsRoot := by
  intro hr
  have hd : v.depth = 0 := by
    unfold SVert.IsRoot at hr
    simp [SVert.depth, hr]
  by_cases h : v.InT1
  · simp only [SVert.col, h, ↓reduceIte, hd] at h1
    omega
  · simp only [SVert.col, h, ↓reduceIte, hd] at h2
    omega

/-- A non-root vertex of a middle column has a tree class. -/
private theorem slot_tailClass_exists {t : SVert n} (hr : ¬ t.IsRoot) (h1 : n - ℓ ≤ t.col)
    (h2 : t.col ≤ n + ℓ) : ∃ b, tailClass n ℓ t = some b ∧ t ∈ edgeSet n ℓ b := by
  refine ⟨.inl (⟨t.col - (n - ℓ), by omega⟩, t.parentColor), ?_, ?_⟩
  · unfold tailClass
    rw [dite_eq_left ⟨hr, h1, h2⟩]
  · simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hr, by omega, trivial⟩

/-- An edge with a tree class: the color is the parent color of the tail, which lies in a middle
column and is not a root. -/
private theorem slot_edgeClassAt_inl {t : SVert n} {α : Color} {k : Fin (2 * ℓ + 1)}
    {α' : Color} (h : edgeClassAt (ℓ := ℓ) t α = some (.inl (k, α'))) :
    α = t.parentColor ∧ α' = t.parentColor ∧ ¬ t.IsRoot ∧ n - ℓ ≤ t.col ∧ t.col ≤ n + ℓ ∧
      (k : ℕ) + (n - ℓ) = t.col := by
  unfold edgeClassAt at h
  split_ifs at h with hα
  · unfold tailClass at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨hk, rfl⟩ := h
    subst hk
    exact ⟨hα, rfl, hc.1, hc.2.1, hc.2.2, by rw [Fin.val_mk]; omega⟩
  · simp at h

/-- An edge with a weld class `(wld, α′)`: `α′ = α` is not the parent color of the tail. -/
private theorem slot_edgeClassAt_inr {t : SVert n} {α α' : Color}
    (h : edgeClassAt (ℓ := ℓ) t α = some (.inr α')) : α ≠ t.parentColor ∧ α' = α := by
  unfold edgeClassAt at h
  split_ifs at h with hα
  · unfold tailClass at h
    split_ifs at h
    simp at h
  · simp only [Option.some.injEq, Sum.inr.injEq] at h
    exact ⟨hα, h.symm⟩

/-- The structural vertex of a slot of a tree class `(k, α')`: the tail `t` (column
`n − ℓ + k`, a middle column) or its parent. -/
private theorem slot_tree_vert {x : Pt n} {α : Color} {k : Fin (2 * ℓ + 1)} {α' : Color}
    {h : Bool} {e : Fin (regSize n ℓ (some (.inl (k, α'))))}
    (hx : slot (ℓ := ℓ) x α = some ⟨.inl (k, α'), h, e⟩) {v : SVert n}
    (hv : ptVert x = some v) :
    ∃ t : SVert n, ¬ t.IsRoot ∧ (k : ℕ) + (n - ℓ) = t.col ∧ n - ℓ ≤ t.col ∧ t.col ≤ n + ℓ ∧
      α' = t.parentColor ∧ (v = t ∨ t.parent? = some v) := by
  obtain ⟨v', t, hv', he, hb, -, -⟩ := slot_eq_some_iff_edgeAt.1 hx
  obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
  obtain ⟨hα, hα', hr, h1, h2, hk⟩ := slot_edgeClassAt_inl hb
  refine ⟨t, hr, hk, h1, h2, hα', ?_⟩
  have hvt := slot_eq_of_edgeAt he
  cases h
  · simp only [Bool.false_eq_true, ↓reduceIte] at hvt
    exact Or.inl hvt
  · simp only [↓reduceIte] at hvt
    obtain ⟨p, hp⟩ := slot_exists_parent hr
    unfold edgeHead at hvt
    rw [ite_eq_left hα, hp] at hvt
    rw [hvt]
    exact Or.inr hp

/-- The structural vertex of a slot of a weld class is a leaf (column `n` or `n + 1`). -/
private theorem slot_weld_vert {x : Pt n} {α α' : Color} {h : Bool}
    {e : Fin (regSize n ℓ (some (.inr α')))}
    (hx : slot (ℓ := ℓ) x α = some ⟨.inr α', h, e⟩) {v : SVert n} (hv : ptVert x = some v) :
    v.IsLeaf ∧ (v.col = n ∨ v.col = n + 1) := by
  obtain ⟨v', t, hv', he, hb, ht, -⟩ := slot_eq_some_iff_edgeAt.1 hx
  obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
  have hmem : t.InT1 ∧ t.IsLeaf ∧ t.parentColor ≠ α' := by simpa [edgeSet] using ht
  obtain ⟨hα, -⟩ := slot_edgeClassAt_inr hb
  have hvt := slot_eq_of_edgeAt he
  cases h
  · simp only [Bool.false_eq_true, ↓reduceIte] at hvt
    subst hvt
    exact ⟨hmem.2.1, Or.inl ((slot_col_leaf hmem.2.1).1 hmem.1)⟩
  · simp only [↓reduceIte] at hvt
    unfold edgeHead at hvt
    rw [ite_eq_right hα] at hvt
    subst hvt
    have hl : t.swapSide.IsLeaf := by
      unfold SVert.IsLeaf
      rw [slot_swapSide_depth]
      exact hmem.2.1
    exact ⟨hl, Or.inr ((slot_col_leaf hl).2 (by rw [slot_swapSide_InT1, not_not]; exact hmem.1))⟩

/-- **Slots lie in `V_mid ∪ V_bd`.** -/
theorem mem_regionPts_of_slot {x : Pt n} {α : Color} (hs : slot (ℓ := ℓ) x α ≠ none) :
    x ∈ regionPts n ℓ := by
  obtain ⟨⟨b, h, e⟩, hs'⟩ := Option.ne_none_iff_exists'.1 hs
  obtain ⟨v, -, hv, -⟩ := slot_eq_some_iff_edgeAt.1 hs'
  simp only [regionPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  refine ⟨v, hv, ?_⟩
  rcases b with ⟨k, α'⟩ | α'
  · obtain ⟨t, -, -, h1, h2, -, hvt⟩ := slot_tree_vert hs' hv
    rcases hvt with rfl | hp
    · omega
    · obtain ⟨-, h3, h4⟩ := slot_col_parent hp
      by_cases hT : t.InT1
      · have := h3 hT
        omega
      · have := h4 hT
        omega
  · obtain ⟨-, hc⟩ := slot_weld_vert hs' hv
    omega

/-- **A non-weld kernel step stays in one tree**: if `κ_α(x, y) ≠ 0` and not both points are in
`V_weld`, the structural vertices of `x` and `y` lie in the same tree. -/
theorem inT1_iff_of_kappa_ne_zero {α : Color} {x y : Pt n} (hk : kappa ℓ α x y ≠ 0)
    (hw : ¬ (x ∈ weldPts n ∧ y ∈ weldPts n)) {v w : SVert n} (hv : ptVert x = some v)
    (hw' : ptVert y = some w) : (v.InT1 ↔ w.InT1) := by
  obtain ⟨b, h, e, e', hx, hy⟩ := kappa_ne_zero_iff.1 hk
  rcases b with ⟨k, α'⟩ | α'
  · have key : ∀ (z : Pt n) (h : Bool) (e : Fin (regSize n ℓ (some (.inl (k, α'))))) (u : SVert n),
        slot (ℓ := ℓ) z α = some ⟨.inl (k, α'), h, e⟩ → ptVert z = some u →
          (u.InT1 ↔ (k : ℕ) + (n - ℓ) ≤ n) := by
      intro z h e u hz hu
      obtain ⟨t, -, hk, -, -, -, hut⟩ := slot_tree_vert hz hu
      rw [hk, ← slot_InT1_iff_col]
      rcases hut with rfl | hp
      · exact Iff.rfl
      · exact (slot_col_parent hp).1
    rw [key x h e v hx hv, key y (!h) e' w hy hw']
  · refine absurd ⟨?_, ?_⟩ hw
    · obtain ⟨-, hc⟩ := slot_weld_vert hx hv
      simp only [weldPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨v, hv, hc⟩
    · obtain ⟨-, hc⟩ := slot_weld_vert hy hw'
      simp only [weldPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨w, hw', hc⟩

/-- **Classes at the weld are large**: every slot at a point of `V_weld` has a class with
`|E_b| ≥ N/4`. -/
theorem card_edgeSet_of_weldPts (hn : 16 ≤ n) (_hℓ2 : 2 ≤ ℓ) (_hℓn : ℓ ≤ n - 4) {x : Pt n}
    (hx : x ∈ weldPts n) {α : Color} {b : EdgeClass ℓ} {h : Bool}
    {e : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) x α = some ⟨b, h, e⟩) :
    2 ^ n ≤ 4 * (edgeSet n ℓ b).card := by
  simp only [weldPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hx
  obtain ⟨v, hv, hcol⟩ := hx
  rcases b with ⟨k, α'⟩ | α'
  · obtain ⟨t, -, hk, -, -, hα', hvt⟩ := slot_tree_vert hs hv
    have hdv := slot_depth_le v
    have hleaf : v.IsLeaf := by
      unfold SVert.IsLeaf
      by_cases hT : v.InT1
      · simp only [SVert.col, hT, ↓reduceIte] at hcol
        omega
      · simp only [SVert.col, hT, ↓reduceIte] at hcol
        omega
    obtain rfl : v = t := by
      rcases hvt with h1 | h1
      · exact h1
      · exact absurd hleaf (slot_parent_some h1).1
    have hsub : (Finset.univ.filter fun w : SVert n =>
        decide w.InT1 = decide v.InT1 ∧ w.depth = n ∧ w.parentColor = α') ⊆
          edgeSet n ℓ (.inl (k, α')) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_decide] at hw
      obtain ⟨hw1, hw2, hw3⟩ := hw
      simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hwc : w.col = v.col := by
        unfold SVert.IsLeaf at hleaf
        by_cases hT : v.InT1
        · simp only [SVert.col, hT, hw1.2 hT, ↓reduceIte, hw2, hleaf]
        · have hT' : ¬ w.InT1 := fun h => hT (hw1.1 h)
          simp only [SVert.col, hT, hT', ↓reduceIte, hw2, hleaf]
      refine ⟨fun hr => ?_, by omega, hw3⟩
      have : w.depth = 0 := by
        unfold SVert.IsRoot at hr
        simp [SVert.depth, hr]
      omega
    have h1 := Finset.card_le_card hsub
    rw [SVert.card_parentColor_depth _ n (by omega) le_rfl] at h1
    have h16 : 2 ^ 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    split_ifs at h1 <;> omega
  · have := card_edgeSet_weld (ℓ := ℓ) (n := n) (by omega) α'
    omega

/-- Every structural vertex other than the entrance has a point (for `n ≥ 2`). -/
theorem exists_ptVert_of_val_ne_zero (hn : 2 ≤ n) {v : SVert n} (hv : (v : ℕ) ≠ 0) :
    ∃ x : Pt n, ptVert x = some v := by
  have h1 : 2 ^ (n + 2) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
  have h3 := slot_treeSize_eq n
  have h4 := v.isLt
  have h5 : labelMax n = 2 ^ (2 * n) := rfl
  refine ⟨⟨v - 1, by omega⟩, ?_⟩
  rw [ptVert_eq_some_iff_val]
  simp only
  omega

/-- The structural index of a non-root vertex is not `0`. -/
private theorem slot_val_ne_zero_of_not_isRoot {v : SVert n} (hr : ¬ v.IsRoot) :
    (v : ℕ) ≠ 0 := by
  intro h0
  have hT : v.InT1 := by
    unfold SVert.InT1
    have := one_le_treeSize n
    omega
  exact hr (by unfold SVert.IsRoot; rw [slot_loc_of_InT1 hT, h0])

/-- **Every side of every permuted edge is a slot**, when no permuted edge touches the entrance
(`ℓ + 2 ≤ n`): the tail (`h = false`) and the head (`h = true`) of the edge `e` of class `b` are
points. -/
theorem exists_slot (hℓ : ℓ + 2 ≤ n) (b : EdgeClass ℓ) (h : Bool)
    (e : Fin (regSize n ℓ (some b))) :
    ∃ x : Pt n, slot (ℓ := ℓ) x (classColor b) = some ⟨b, h, e⟩ := by
  generalize hte : (edgeEquiv n ℓ b) e = s
  obtain ⟨t, ht⟩ := s
  have he : e = (edgeEquiv n ℓ b).symm ⟨t, ht⟩ := by rw [← hte, Equiv.symm_apply_apply]
  suffices hv : ∃ v : SVert n, (v : ℕ) ≠ 0 ∧ edgeAt v (classColor b) = some (t, h) ∧
      edgeClassAt (ℓ := ℓ) t (classColor b) = some b by
    obtain ⟨v, hv0, hev, hb⟩ := hv
    obtain ⟨x, hx⟩ := exists_ptVert_of_val_ne_zero (by omega) hv0
    exact ⟨x, slot_eq_some_iff_edgeAt.2 ⟨v, t, hx, hev, hb, ht, he⟩⟩
  rcases b with ⟨k, α⟩ | α
  · have hmem : ¬ t.IsRoot ∧ t.col = n - ℓ + k ∧ t.parentColor = α := by
      simpa [edgeSet] using ht
    obtain ⟨hr, hc, hχ⟩ := hmem
    change ∃ v : SVert n, (v : ℕ) ≠ 0 ∧ edgeAt v α = some (t, h) ∧
      edgeClassAt (ℓ := ℓ) t α = some (.inl (k, α))
    have hb : edgeClassAt (ℓ := ℓ) t α = some (.inl (k, α)) := by
      have hk := k.isLt
      unfold edgeClassAt tailClass
      rw [ite_eq_left hχ.symm, dite_eq_left ⟨hr, by omega, by omega⟩]
      simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
      exact ⟨by omega, by rw [hχ]⟩
    cases h
    · refine ⟨t, slot_val_ne_zero_of_not_isRoot hr, ?_, hb⟩
      unfold edgeAt
      rw [ite_eq_left hχ.symm, ite_eq_right hr]
    · obtain ⟨p, hp⟩ := slot_exists_parent hr
      obtain ⟨hpl, hpc⟩ := slot_parent_some hp
      refine ⟨p, fun h0 => ?_, ?_, hb⟩
      · have hT : p.InT1 := by
          unfold SVert.InT1
          have := one_le_treeSize n
          omega
        have hpd : p.col = 0 := by
          have hl0 : p.loc = 0 := by rw [slot_loc_of_InT1 hT, h0]
          simp [SVert.col, hT, SVert.depth, hl0]
        obtain ⟨h1, h2, -⟩ := slot_col_parent hp
        have := h2 (h1.1 hT)
        omega
      · unfold edgeAt
        rw [ite_eq_right (hχ ▸ slot_parentColor_ne_of_parent? hp), ite_eq_right hpl, ← hχ, hpc]
  · have hmem : t.InT1 ∧ t.IsLeaf ∧ t.parentColor ≠ α := by simpa [edgeSet] using ht
    obtain ⟨hT, hl, hχ⟩ := hmem
    change ∃ v : SVert n, (v : ℕ) ≠ 0 ∧ edgeAt v α = some (t, h) ∧
      edgeClassAt (ℓ := ℓ) t α = some (.inr α)
    have hb : edgeClassAt (ℓ := ℓ) t α = some (.inr α) := by
      unfold edgeClassAt
      rw [ite_eq_right (Ne.symm hχ)]
    cases h
    · refine ⟨t, slot_val_ne_zero_of_not_isRoot fun hr => ?_, ?_, hb⟩
      · unfold SVert.IsLeaf at hl
        unfold SVert.IsRoot at hr
        have : t.depth = 0 := by simp [SVert.depth, hr]
        omega
      · unfold edgeAt
        rw [ite_eq_right (Ne.symm hχ), ite_eq_left hl, ite_eq_left hT]
    · have hT' : ¬ t.swapSide.InT1 := by rw [slot_swapSide_InT1, not_not]; exact hT
      have hl' : t.swapSide.IsLeaf := by
        unfold SVert.IsLeaf
        rw [slot_swapSide_depth]
        exact hl
      refine ⟨t.swapSide, fun h0 => hT' ?_, ?_, hb⟩
      · unfold SVert.InT1
        have := one_le_treeSize n
        omega
      · unfold edgeAt
        rw [slot_swapSide_parentColor, ite_eq_right (Ne.symm hχ), ite_eq_left hl',
          ite_eq_right hT', slot_swapSide_swapSide]

/-- Every color gives a slot at a point strictly inside the middle columns. -/
private theorem slot_exists_of_col (hℓ : ℓ ≤ n) {x : Pt n} {v : SVert n}
    (hv : ptVert x = some v) (h1 : n - ℓ + 1 ≤ v.col) (h2 : v.col + 1 ≤ n + ℓ) (α : Color) :
    ∃ (b : EdgeClass ℓ) (h : Bool) (e : Fin (regSize n ℓ (some b))),
      slot (ℓ := ℓ) x α = some ⟨b, h, e⟩ := by
  have hr : ¬ v.IsRoot := slot_not_isRoot_of_col (by omega) (by omega)
  suffices hs : ∃ (t : SVert n) (h : Bool) (b : EdgeClass ℓ), edgeAt v α = some (t, h) ∧
      edgeClassAt (ℓ := ℓ) t α = some b ∧ t ∈ edgeSet n ℓ b by
    obtain ⟨t, h, b, he, hb, ht⟩ := hs
    exact ⟨b, h, _, slot_eq_some_iff_edgeAt.2 ⟨v, t, hv, he, hb, ht, rfl⟩⟩
  by_cases hα : α = v.parentColor
  · obtain ⟨b, hb, ht⟩ := slot_tailClass_exists (ℓ := ℓ) hr (by omega) (by omega)
    refine ⟨v, false, b, ?_, ?_, ht⟩
    · unfold edgeAt
      rw [ite_eq_left hα, ite_eq_right hr]
    · unfold edgeClassAt
      rw [ite_eq_left hα]
      exact hb
  · by_cases hl : v.IsLeaf
    · by_cases hT : v.InT1
      · refine ⟨v, false, .inr α, ?_, ?_, ?_⟩
        · unfold edgeAt
          rw [ite_eq_right hα, ite_eq_left hl, ite_eq_left hT]
        · unfold edgeClassAt
          rw [ite_eq_right hα]
        · simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hT, hl, Ne.symm hα⟩
      · refine ⟨v.swapSide, true, .inr α, ?_, ?_, ?_⟩
        · unfold edgeAt
          rw [ite_eq_right hα, ite_eq_left hl, ite_eq_right hT]
        · unfold edgeClassAt
          rw [slot_swapSide_parentColor, ite_eq_right hα]
        · simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by rw [slot_swapSide_InT1]; exact hT, ?_, ?_⟩
          · unfold SVert.IsLeaf
            rw [slot_swapSide_depth]
            exact hl
          · rw [slot_swapSide_parentColor]
            exact Ne.symm hα
    · have hcp := slot_child_parent? hl (decide (α = v.parentColor + 2))
      have hχ := slot_child_parentColor hl hα
      obtain ⟨hTT, hc1, hc2⟩ := slot_col_parent hcp
      have hcr : ¬ (v.child (decide (α = v.parentColor + 2))).IsRoot := by
        intro hr'
        unfold SVert.IsRoot at hr'
        rw [(slot_child hl _).2] at hr'
        omega
      have hcol : n - ℓ ≤ (v.child (decide (α = v.parentColor + 2))).col ∧
          (v.child (decide (α = v.parentColor + 2))).col ≤ n + ℓ := by
        by_cases hT : (v.child (decide (α = v.parentColor + 2))).InT1
        · have := hc1 hT
          have := (slot_InT1_iff_col _).1 hT
          omega
        · have := hc2 hT
          omega
      obtain ⟨b, hb, ht⟩ := slot_tailClass_exists (ℓ := ℓ) hcr hcol.1 hcol.2
      refine ⟨v.child (decide (α = v.parentColor + 2)), true, b, ?_, ?_, ht⟩
      · unfold edgeAt
        rw [ite_eq_right hα, ite_eq_right hl]
      · unfold edgeClassAt
        rw [ite_eq_left hχ.symm]
        exact hb

/-- **Row sums of `κ` are one away from the boundary**: at a point of `V_mid ∪ V_bd` outside `V_bd`
every edge is permuted. -/
theorem sum_kappa_eq_one (hn : 16 ≤ n) (_hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (α : Color) {x : Pt n}
    (hx : x ∈ regionPts n ℓ) (hx' : x ∉ bdPts n ℓ) : ∑ y, kappa ℓ α x y = 1 := by
  simp only [regionPts, bdPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, not_exists, not_and] at hx hx'
  obtain ⟨v, hv, hc1, hc2⟩ := hx
  have hc := hx' v hv
  obtain ⟨b, h, e, hs⟩ := slot_exists_of_col (ℓ := ℓ) (by omega) hv (by omega) (by omega) α
  have hα := classColor_of_slot hs
  rw [slot_sum_kappa_eq hs]
  have hcard : (Finset.univ.filter fun y : Pt n =>
      ∃ e' : Fin (regSize n ℓ (some b)), slot (ℓ := ℓ) y α = some ⟨b, !h, e'⟩).card =
        (edgeSet n ℓ b).card := by
    refine le_antisymm (card_filter_slot_side_le α b (!h)) ?_
    have hex : ∀ e' : Fin (regSize n ℓ (some b)),
        ∃ y : Pt n, slot (ℓ := ℓ) y α = some ⟨b, !h, e'⟩ := by
      intro e'
      rw [← hα]
      exact exists_slot (by omega) b (!h) e'
    calc (edgeSet n ℓ b).card = (Finset.univ : Finset (Fin (regSize n ℓ (some b)))).card := by
          simp
      _ ≤ _ := by
          refine Finset.card_le_card_of_injOn (fun e' => (hex e').choose) ?_ ?_
          · intro e' _
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
            exact ⟨e', (hex e').choose_spec⟩
          · intro e₁ _ e₂ _ h12
            have h1 := (hex e₁).choose_spec
            have h2 := (hex e₂).choose_spec
            simp only at h12
            rw [h12, h2] at h1
            simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq,
              true_and] at h1
            exact h1.symm
  rw [hcard]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fin.pos e).ne')

/-! ### Abstract forests -/

/-- **An abstract colored forest with partial labels** [WT26, Section 4.1] on the abstract
vertices `Fin m`. The edges are given by the neighbor along each color, so the coloring is proper;
there are no parallel edges and no cycles. Labels are label-register values (`y` is the label
`y + 1`) and injective. Every vertex has a label or an edge (no unrecorded isolated
components). -/
structure AbsForest (n m : ℕ) where
  /-- `nb u α`: the neighbor of `u` along its edge of color `α`. -/
  nb : Fin m → Color → Option (Fin m)
  nb_symm : ∀ u v α, nb u α = some v → nb v α = some u
  nb_irrefl : ∀ u α, nb u α ≠ some u
  nb_simple : ∀ u v α β, nb u α = some v → nb u β = some v → α = β
  acyclic : (SimpleGraph.fromRel fun u v => ∃ α, nb u α = some v).IsAcyclic
  /-- `λ_H(u)`, as a label-register value. -/
  lab : Fin m → Option (Pt n)
  lab_inj : ∀ u v y, lab u = some y → lab v = some y → u = v
  recorded : ∀ u, lab u ≠ none ∨ ∃ α, nb u α ≠ none

namespace AbsForest

variable {m : ℕ} (H : AbsForest n m)

/-- The underlying simple graph. -/
def graph : SimpleGraph (Fin m) := SimpleGraph.fromRel fun u v => ∃ α, H.nb u α = some v

/-- The edges `(u, α, v)` with `u < v`, each edge once. -/
def edges : Finset (Fin m × Color × Fin m) :=
  Finset.univ.filter fun p => H.nb p.1 p.2.1 = some p.2.2 ∧ p.1 < p.2.2

/-- `|E(H)|`. -/
def numEdges : ℕ := H.edges.card

/-- `|Dom(λ_H)|`. -/
def numLabels : ℕ := (Finset.univ.filter fun u => H.lab u ≠ none).card

/-- **The number of records** `|E(H)| + |Dom(λ_H)|`. -/
def records : ℕ := H.numEdges + H.numLabels

/-- The vertex set of the connected component of `u`. -/
def comp (u : Fin m) : Finset (Fin m) := Finset.univ.filter (H.graph.Reachable u)

end AbsForest

/-! ### Placements -/

variable {m : ℕ}

/-- The label records `L(ϕ(u)) = λ_H(u)` of an assignment. -/
def labRecs (H : AbsForest n m) (ϕ : Fin m → Pt n) : Finset (Pt n × Pt n) :=
  Finset.univ.filter fun p => ∃ u, ϕ u = p.1 ∧ H.lab u = some p.2

/-- The edge records of class `b` of an assignment: `C_b(e) = f` for an abstract edge of color `α`
from the tail side `ϕ(u)` (`e = e_α(ϕ(u))`) to the head side `ϕ(v)` (`f = e_α(ϕ(v))`). -/
def edgeRecs (H : AbsForest n m) (ϕ : Fin m → Pt n) (b : EdgeClass ℓ) :
    Finset (Fin (regSize n ℓ (some b)) × Fin (regSize n ℓ (some b))) :=
  Finset.univ.filter fun p => ∃ u v α, H.nb u α = some v ∧
    slot (ℓ := ℓ) (ϕ u) α = some ⟨b, false, p.1⟩ ∧ slot (ℓ := ℓ) (ϕ v) α = some ⟨b, true, p.2⟩

/-- **`I = I_ϕ`** [WT26, Section 4.1]: the database of an assignment. -/
def IsDbOf (H : AbsForest n m) (ϕ : Fin m → Pt n) (I : DbReg (regSize n ℓ)) : Prop :=
  (I none).edges = labRecs H ϕ ∧ ∀ b, (I (some b)).edges = edgeRecs H ϕ b

/-- `|I_ϕ⟩`; zero if the records of `ϕ` do not form a database. -/
def dbVec (ℓ : ℕ) (H : AbsForest n m) (ϕ : Fin m → Pt n) : EuclideanSpace ℂ (DbReg (regSize n ℓ)) :=
  ∑ I, if IsDbOf H ϕ I then EuclideanSpace.single I 1 else 0

/-- **The tree graph** of an assignment: the edges of `H` that are not welds (a weld is an edge with
both endpoints placed in `V_weld`). -/
def treeGraph (H : AbsForest n m) (ϕ : Fin m → Pt n) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun u v => ∃ α, H.nb u α = some v ∧ ¬ (ϕ u ∈ weldPts n ∧ ϕ v ∈ weldPts n)

/-- **The tree component** `C^tree_u` [WT26, Section 4.1]. -/
def treeComp (H : AbsForest n m) (ϕ : Fin m → Pt n) (u : Fin m) : Finset (Fin m) :=
  Finset.univ.filter ((treeGraph H ϕ).Reachable u)

/-- **The fixed set** `S^fix_u` [WT26, Section 4.1]: the tree component of `u` and the vertices
immediately across its welds. -/
def fixSet (H : AbsForest n m) (ϕ : Fin m → Pt n) (u : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun v => v ∈ treeComp H ϕ u ∨ ∃ w ∈ treeComp H ϕ u, H.graph.Adj w v

/-- Values of fixed data: a set of abstract vertices and a partial assignment. -/
abbrev FixedData (n m : ℕ) : Type := Finset (Fin m) × (Fin m → Option (Pt n))

/-- **The fixed data** `W^fix_u(ϕ) = (C^tree_u, ϕ|_{C^tree_u}, (v, ϕ(v))_{v ∈ S^fix_u ∖ C^tree_u})`
[WT26, Section 4.1], as the tree component and the restriction of `ϕ` to the fixed set. -/
def fixedData (H : AbsForest n m) (ϕ : Fin m → Pt n) (u : Fin m) : FixedData n m :=
  (treeComp H ϕ u, fun v => if v ∈ fixSet H ϕ u then some (ϕ v) else none)

/-! ### Reference distributions -/

/-- The weight `∏_{uv ∈ E(H)} κ_{χ(uv)}(ϕ(u), ϕ(v))` of [WT26, (51)]. -/
def refWeight (ℓ : ℕ) (H : AbsForest n m) (ϕ : Fin m → Pt n) : ℝ :=
  ∏ p ∈ H.edges, kappa ℓ p.2.1 (ϕ p.1) (ϕ p.2.2)

/-- **The reference distribution** `μ^{ref}` [WT26, (51)]: the normalized weight, the product of
the component distributions (an isolated vertex is uniform on the `M` points); `0` for a forest
that cannot be placed. -/
def refDist (ℓ : ℕ) (H : AbsForest n m) (ϕ : Fin m → Pt n) : ℝ :=
  refWeight ℓ H ϕ / ∑ ψ, refWeight ℓ H ψ

/-- **The boundary set** `F^bd = {u : ϕ(u) ∈ B}` of an assignment. -/
def bdSet (B : Finset (Pt n)) (ϕ : Fin m → Pt n) : Finset (Fin m) :=
  Finset.univ.filter fun u => ϕ u ∈ B

/-- **The conditional reference distribution** `μ = ⊗_i μ^{ref}_{i, F^bd_i}` [WT26, Section 4.1]:
`μ^{ref}` conditioned on `F^bd = F`; `0` if that event is impossible. -/
def condDist (ℓ : ℕ) (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (ϕ : Fin m → Pt n) : ℝ :=
  (if bdSet B ϕ = F then refWeight ℓ H ϕ else 0) /
    ∑ ψ, if bdSet B ψ = F then refWeight ℓ H ψ else 0

/-- **The weight of a set `U` of abstract vertices** (proof-only): the boundary pattern on `U` and
the kernel factors of the edges starting in `U`. For a union `U` of connected components it depends
only on the assignment on `U`, and `condDist` is the normalized product of the weights of `U` and
its complement (`condDist_eq_compWeight`). -/
def compWeight (ℓ : ℕ) (H : AbsForest n m) (B : Finset (Pt n)) (F U : Finset (Fin m))
    (ϕ : Fin m → Pt n) : ℝ :=
  (if bdSet B ϕ ∩ U = F ∩ U then 1 else 0) *
    ∏ p ∈ H.edges.filter (fun p => p.1 ∈ U), kappa ℓ p.2.1 (ϕ p.1) (ϕ p.2.2)

/-- A neighbor along a color is adjacent in the graph of the forest. -/
private theorem basic_adj_of_nb (H : AbsForest n m) {u v : Fin m} {α : Color}
    (h : H.nb u α = some v) : H.graph.Adj u v :=
  ⟨fun huv => H.nb_irrefl u α (huv ▸ h), Or.inl ⟨α, h⟩⟩

theorem compWeight_nonneg (H : AbsForest n m) (B : Finset (Pt n)) (F U : Finset (Fin m))
    (ϕ : Fin m → Pt n) : 0 ≤ compWeight ℓ H B F U ϕ := by
  unfold compWeight
  refine mul_nonneg ?_ (Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _)
  split_ifs <;> norm_num

/-- The weight of a union of components depends only on the assignment there. -/
theorem compWeight_congr {H : AbsForest n m} {B : Finset (Pt n)} {F U : Finset (Fin m)}
    (hU : ∀ u v, u ∈ U → H.graph.Adj u v → v ∈ U) {ϕ ψ : Fin m → Pt n}
    (h : ∀ v ∈ U, ϕ v = ψ v) : compWeight ℓ H B F U ϕ = compWeight ℓ H B F U ψ := by
  have hb : bdSet B ϕ ∩ U = bdSet B ψ ∩ U := by
    ext v
    simp only [bdSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_left fun hv => by rw [h v hv]
  unfold compWeight
  rw [hb]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [h _ hp.2, h _ (hU _ _ hp.2 (basic_adj_of_nb H hp.1.1))]

/-- **`condDist` is a product over a union of components and its complement.** -/
theorem condDist_eq_compWeight {H : AbsForest n m} {B : Finset (Pt n)} {F U : Finset (Fin m)}
    (_hU : ∀ u v, u ∈ U → H.graph.Adj u v → v ∈ U) (ϕ : Fin m → Pt n) :
    condDist ℓ H B F ϕ = compWeight ℓ H B F U ϕ * compWeight ℓ H B F Uᶜ ϕ /
      ∑ ψ, (if bdSet B ψ = F then refWeight ℓ H ψ else 0) := by
  have hsplit : bdSet B ϕ = F ↔ (bdSet B ϕ ∩ U = F ∩ U ∧ bdSet B ϕ ∩ Uᶜ = F ∩ Uᶜ) := by
    refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
    ext v
    by_cases hv : v ∈ U
    · simpa [hv] using Finset.ext_iff.mp h1 v
    · simpa [hv] using Finset.ext_iff.mp h2 v
  have hprod : (∏ p ∈ H.edges.filter (fun p => p.1 ∈ U), kappa ℓ p.2.1 (ϕ p.1) (ϕ p.2.2)) *
      ∏ p ∈ H.edges.filter (fun p => p.1 ∈ Uᶜ), kappa ℓ p.2.1 (ϕ p.1) (ϕ p.2.2) =
      refWeight ℓ H ϕ := by
    simp only [Finset.mem_compl]
    exact Finset.prod_filter_mul_prod_filter_not H.edges (fun p => p.1 ∈ U) _
  unfold condDist compWeight
  congr 1
  rw [← hprod]
  by_cases h1 : bdSet B ϕ ∩ U = F ∩ U <;> by_cases h2 : bdSet B ϕ ∩ Uᶜ = F ∩ Uᶜ <;>
    simp only [h1, h2, hsplit, and_self, and_true, and_false, ↓reduceIte, one_mul, zero_mul,
      mul_zero]

/-! ### Rooted components -/

/-- **The descendants** `U^desc_v` of `v` (inclusive) when the component of `a` is rooted at `a`:
the vertices `w` such that `v` lies on the path from `a` to `w`. -/
def desc (H : AbsForest n m) (a v : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun w =>
    H.graph.Reachable a w ∧ H.graph.dist a w = H.graph.dist a v + H.graph.dist v w

/-- `u = par(v)` when the component of `a` is rooted at `a`. -/
def IsParent (H : AbsForest n m) (a u v : Fin m) : Prop :=
  H.graph.Adj u v ∧ H.graph.dist a u + 1 = H.graph.dist a v

/-- The edge `(par(v), v)` (rooted at `a`) is a weld under `ϕ`. -/
def CrossesWeld (H : AbsForest n m) (ϕ : Fin m → Pt n) (a v : Fin m) : Prop :=
  ∃ u, IsParent H a u v ∧ ϕ u ∈ weldPts n ∧ ϕ v ∈ weldPts n

/-- `H ∖ C^tree_u`: the edges of `H` with no endpoint in the tree component of `u`. -/
def freeGraph (H : AbsForest n m) (ϕ : Fin m → Pt n) (u : Fin m) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun v w => H.graph.Adj v w ∧ v ∉ treeComp H ϕ u ∧ w ∉ treeComp H ϕ u

/-- Transfer of reachability: if a set `S` containing `u` is closed under `G`-adjacency and every
`G`-edge leaving a vertex of `S` is a `G'`-edge, then `G`-reachability from `u` implies
`G'`-reachability. -/
private theorem basic_reachable_transfer {V : Type*} {G G' : SimpleGraph V} {S : Set V}
    (hS : ∀ a b, a ∈ S → G.Adj a b → b ∈ S ∧ G'.Adj a b) {u v : V} (hu : u ∈ S)
    (huv : G.Reachable u v) : G'.Reachable u v := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih =>
    obtain ⟨hb, h'⟩ := hS _ _ hu h
    exact h'.reachable.trans (ih hb)

/-- The tree graph is a subgraph of the forest. -/
private theorem basic_treeGraph_le_graph (H : AbsForest n m) (ϕ : Fin m → Pt n) :
    treeGraph H ϕ ≤ H.graph := by
  intro u v ⟨hne, h⟩
  refine ⟨hne, ?_⟩
  rcases h with ⟨α, hα, _⟩ | ⟨α, hα, _⟩
  · exact Or.inl ⟨α, hα⟩
  · exact Or.inr ⟨α, hα⟩

theorem mem_comp_self (H : AbsForest n m) (u : Fin m) : u ∈ H.comp u := by
  simp [AbsForest.comp]

theorem comp_eq_of_mem {H : AbsForest n m} {u v : Fin m} (hv : v ∈ H.comp u) :
    H.comp v = H.comp u := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  ext w
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => hv.trans h, fun h => hv.symm.trans h⟩

theorem mem_comp_of_adj {H : AbsForest n m} {u v w : Fin m} (hv : v ∈ H.comp u)
    (hvw : H.graph.Adj v w) : w ∈ H.comp u := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.trans hvw.reachable

theorem mem_treeComp_self (H : AbsForest n m) (ϕ : Fin m → Pt n) (u : Fin m) :
    u ∈ treeComp H ϕ u := by
  simp [treeComp]

theorem treeComp_subset_fixSet (H : AbsForest n m) (ϕ : Fin m → Pt n) (u : Fin m) :
    treeComp H ϕ u ⊆ fixSet H ϕ u := by
  intro v hv
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inl hv

private theorem basic_treeComp_subset_comp (H : AbsForest n m) (ϕ : Fin m → Pt n) (u : Fin m) :
    treeComp H ϕ u ⊆ H.comp u := by
  intro v hv
  simp only [treeComp, AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.mono (basic_treeGraph_le_graph H ϕ)

theorem fixSet_subset_comp (H : AbsForest n m) (ϕ : Fin m → Pt n) (u : Fin m) :
    fixSet H ϕ u ⊆ H.comp u := by
  intro v hv
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hv with hv | ⟨w, hw, hwv⟩
  · exact basic_treeComp_subset_comp H ϕ u hv
  · exact mem_comp_of_adj (basic_treeComp_subset_comp H ϕ u hw) hwv

theorem treeComp_eq_of_mem {H : AbsForest n m} {ϕ : Fin m → Pt n} {u v : Fin m}
    (hv : v ∈ treeComp H ϕ u) : treeComp H ϕ v = treeComp H ϕ u := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  ext w
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => hv.trans h, fun h => hv.symm.trans h⟩

theorem fixedData_eq_of_mem {H : AbsForest n m} {ϕ : Fin m → Pt n} {u v : Fin m}
    (hv : v ∈ treeComp H ϕ u) : fixedData H ϕ v = fixedData H ϕ u := by
  have h := treeComp_eq_of_mem hv
  have hS : fixSet H ϕ v = fixSet H ϕ u := by
    simp only [fixSet, h]
  simp only [fixedData, h, hS]

/-- **The tree component is determined by the assignment on the fixed set**: if `ϕ` agrees with
`ϕ₀` on `S^fix_u(ϕ₀)`, then `C^tree_u(ϕ) = C^tree_u(ϕ₀)`. -/
theorem treeComp_eq_of_eqOn_fixSet {H : AbsForest n m} {ϕ₀ ϕ : Fin m → Pt n} {u : Fin m}
    (h : ∀ v ∈ fixSet H ϕ₀ u, ϕ v = ϕ₀ v) : treeComp H ϕ u = treeComp H ϕ₀ u := by
  -- an edge of either tree graph at a vertex of `C^tree_u(ϕ₀)` stays in `S^fix_u(ϕ₀)`, where the
  -- two assignments agree, so it is an edge of both tree graphs
  have key : ∀ a b, a ∈ treeComp H ϕ₀ u → H.graph.Adj a b →
      ((treeGraph H ϕ).Adj a b ↔ (treeGraph H ϕ₀).Adj a b) := by
    intro a b ha hab
    have hb : b ∈ fixSet H ϕ₀ u := by
      simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨a, ha, hab⟩
    have ha' := h a (treeComp_subset_fixSet H ϕ₀ u ha)
    have hb' := h b hb
    simp only [treeGraph, SimpleGraph.fromRel_adj, ha', hb']
  have hT : ∀ a b, a ∈ treeComp H ϕ₀ u → (treeGraph H ϕ₀).Adj a b → b ∈ treeComp H ϕ₀ u := by
    intro a b ha hab
    simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.trans hab.reachable
  ext v
  constructor
  · intro hv
    simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine basic_reachable_transfer (S := ↑(treeComp H ϕ₀ u)) ?_
      (mem_treeComp_self H ϕ₀ u) hv
    intro a b ha hab
    have hab' := (key a b ha (basic_treeGraph_le_graph H ϕ hab)).1 hab
    exact ⟨hT a b ha hab', hab'⟩
  · intro hv
    simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine basic_reachable_transfer (S := ↑(treeComp H ϕ₀ u)) ?_
      (mem_treeComp_self H ϕ₀ u) hv
    intro a b ha hab
    exact ⟨hT a b ha hab, (key a b ha (basic_treeGraph_le_graph H ϕ₀ hab)).2 hab⟩

/-- If `ϕ` agrees with `ϕ₀` on `S^fix_u(ϕ₀)`, the fixed sets agree. -/
theorem fixSet_eq_of_eqOn_fixSet {H : AbsForest n m} {ϕ₀ ϕ : Fin m → Pt n} {u : Fin m}
    (h : ∀ v ∈ fixSet H ϕ₀ u, ϕ v = ϕ₀ v) : fixSet H ϕ u = fixSet H ϕ₀ u := by
  simp only [fixSet, treeComp_eq_of_eqOn_fixSet h]

/-- **The fixed data is determined by the assignment on the fixed set.** -/
theorem fixedData_eq_of_eqOn_fixSet {H : AbsForest n m} {ϕ₀ ϕ : Fin m → Pt n} {u : Fin m}
    (h : ∀ v ∈ fixSet H ϕ₀ u, ϕ v = ϕ₀ v) : fixedData H ϕ u = fixedData H ϕ₀ u := by
  simp only [fixedData, treeComp_eq_of_eqOn_fixSet h, fixSet_eq_of_eqOn_fixSet h, Prod.mk.injEq,
    true_and]
  funext v
  split_ifs with hv
  · rw [h v hv]
  · rfl

/-- **The fixed data is local**: it depends only on the assignment on the component. -/
theorem fixedData_congr {H : AbsForest n m} {ϕ ψ : Fin m → Pt n} {u : Fin m}
    (h : ∀ v ∈ H.comp u, ϕ v = ψ v) : fixedData H ϕ u = fixedData H ψ u :=
  fixedData_eq_of_eqOn_fixSet fun v hv => h v (fixSet_subset_comp H ψ u hv)

/-- The tree component depends only on the assignment on the component. -/
theorem treeComp_congr {H : AbsForest n m} {ϕ ψ : Fin m → Pt n} {u : Fin m}
    (h : ∀ v ∈ H.comp u, ϕ v = ψ v) : treeComp H ϕ u = treeComp H ψ u :=
  congrArg Prod.fst (fixedData_congr h)

/-- **Abstract vertices are indexed by `Fin m` with `m ≤ 2 t`**: every vertex has a label or an
edge, so `m ≤ 2 (|E(H)| + |Dom(λ_H)|)`. -/
theorem AbsForest.card_le_two_mul_records (H : AbsForest n m) : m ≤ 2 * H.records := by
  set L := Finset.univ.filter fun u => H.lab u ≠ none with hL
  -- every vertex is labeled or an endpoint of an edge
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ L ∪ H.edges.biUnion (fun p => {p.1, p.2.2}) := by
    intro u _
    rcases H.recorded u with hl | ⟨α, hα⟩
    · exact Finset.mem_union_left _ (by simp [hL, hl])
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hα
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      rcases lt_or_gt_of_ne (show u ≠ v from fun h => H.nb_irrefl u α (h ▸ hv)) with h | h
      · exact ⟨(u, α, v), by simp [AbsForest.edges, hv, h], by simp⟩
      · exact ⟨(v, α, u), by simp [AbsForest.edges, H.nb_symm _ _ _ hv, h], by simp⟩
  have h1 : m ≤ L.card + ∑ p ∈ H.edges, ({p.1, p.2.2} : Finset (Fin m)).card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ ≤ (L ∪ H.edges.biUnion (fun p => {p.1, p.2.2})).card := Finset.card_le_card hsub
      _ ≤ L.card + (H.edges.biUnion (fun p => {p.1, p.2.2})).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _
  have h2 : ∑ p ∈ H.edges, ({p.1, p.2.2} : Finset (Fin m)).card ≤ H.edges.card * 2 := by
    have := Finset.sum_le_card_nsmul H.edges (fun p => ({p.1, p.2.2} : Finset (Fin m)).card) 2
      fun p _ => Finset.card_le_two
    simpa only [smul_eq_mul] using this
  simp only [AbsForest.records, AbsForest.numEdges, AbsForest.numLabels, ← hL]
  omega

end QuantumQueryProblems.WeldedTrees.Good
