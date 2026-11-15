import QuantumQueryProblems.WeldedTrees.Graph

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees: the permuted classes and the oracle

[WT26, Section 3.1, (23)–(26)]. The middle columns are `B_mid = [n − ℓ, n + ℓ]`.

**Edge classes.** A tree edge is directed from the child (its tail) to the parent (its head), and
is indexed here by its tail. The tree class `(tr, c, α)` (`EdgeClass.inl (k, α)`, `c = n − ℓ + k`)
holds the tree edges whose tail has column `c` and parent color `α`, that is, the vertices of
`C_{c,α}` [WT26, (20)–(21)]; on the `T₂` side the tail of a tree edge in column `c` has its parent
in column `c + 1`. A weld edge is directed from column `n` to column `n + 1` and is indexed by its
tail, a leaf `u` of `T₁`: the weld class `(wld, α)` holds the leaves of `T₁` whose parent color is
not `α` [WT26, (22)].

**The template weld.** The weld edge of color `α` indexed by `u` has head `swapSide u`, the leaf
of `T₂` with the same heap index (and the same parent color). An edge permutation `σ_b` of a weld
class sends the weld edge at `u` to the one at `σ_b u`, so the permuted weld of color `α` is the
bijection `u ↦ swapSide (σ_b u)` from the `T₁` leaves of parent color `≠ α` to the `T₂` leaves of
parent color `≠ α`. For the uniform `σ_b` this bijection is uniform whatever the template, so the
distributions on graphs agree with [WT26] for this coloring; the template only fixes the
identification of the class with a set of edges. (The template itself is not a single cycle: each
leaf is joined to its partner by two edges. A single-cycle member of the family is the
nonemptiness obligation `probOf_isSingleCycle_pos`.)

**The neighbor function** `Nb_σ(v, α)` [WT26, (25)] (`nbSV`): for the parent edge (`α = χ(v)`),
the parent of `σ_b(v)` in a permuted class `b`, and the parent otherwise; for a child edge, the
child `u` of color `α` (left for `χ(v) + 1`, right for `χ(v) + 2`), replaced by `σ_b⁻¹(u)` in a
permuted class; for a weld edge, `swapSide (σ_b u)` from `T₁` and `σ_b⁻¹ (swapSide v)` from
`T₂`; and `v` itself for the missing color `0` at the roots. On labels (`nbIdx`), a structural
index `v ∈ [0, M]` that is not a vertex (`v ≥ 2^{n+2} − 2`) is its own neighbor.

**The oracle** [WT26, (26)]: `F_σ(l, α) = σ_label(Nb_σ(σ_label⁻¹(l), α))` (`nbLabel`), and the
query `|l, α, a⟩ ↦ |l, α, a ⊕ F_σ(l, α)⟩` for `l ∈ [0, M]`, the identity for addresses `l > M`.
As a word-XOR input this is `oracleOf F_σ`: the word of `F_σ(l, α)` at an address `l ≤ M`, and
the zero word above `M` (so an invalid vertex or a missing color answers with the queried label,
while an address above `M` answers with zero; these are different cases).

## Main definitions

* `EdgeClass ℓ`, `edgeSet n ℓ b`, `Edges n ℓ b`: the permuted classes `B_edge` and `E_b`.
* `EdgePerm n ℓ = ∏_b Sym(E_b)`, `LabelPerm n = S_M^{(0)}`, `WTInput n ℓ = S_M^{(0)} × S_edge`.
* `tailClass n ℓ v`: the class of the edge with tail `v`, if it is permuted.
* `nbSV σ_edge v α`: the neighbor function `Nb_σ` on structural vertices.
* `svLabel`, `labelSV?`, `nbIdx`: structural indices as labels.
* `nbLabel σ`: the oracle function `F_σ`; `oracleOf F`, `oracleInput σ`: the word-XOR input.
* `exitLabel σ = σ_label(2^{n+1} − 1)`; the entrance label is `0`.

## Main statements

* `nbSV_nbSV`, `nbLabel_nbLabel`: the neighbor functions are involutions for each color.
* `card_edgeSet_ge` [WT26, Observation 3.3]: `|E_b| ≥ N_ℓ/4`; `card_edgeSet_weld`: the weld
  classes have at least `N/2` edges.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

/-- **The permuted edge classes** `B_edge` [WT26, Section 3.1]: a tree class `(tr, c, α)` for each
middle column `c = n − ℓ + k ∈ [n − ℓ, n + ℓ]` (`k : Fin (2ℓ + 1)`) and color `α`, and a weld
class `(wld, α)` for each color. -/
abbrev EdgeClass (ℓ : ℕ) : Type := (Fin (2 * ℓ + 1) × Color) ⊕ Color

/-- **The edges of a class** `E_b`, each indexed by its tail: for `(tr, c, α)` the non-root
vertices of column `c` and parent color `α` (`C_{c,α}`); for `(wld, α)` the leaves of `T₁` of
parent color other than `α`. -/
def edgeSet (n ℓ : ℕ) : EdgeClass ℓ → Finset (SVert n)
  | .inl (k, α) => Finset.univ.filter fun v => ¬ v.IsRoot ∧ v.col = n - ℓ + k ∧ v.parentColor = α
  | .inr α => Finset.univ.filter fun v => v.InT1 ∧ v.IsLeaf ∧ v.parentColor ≠ α

/-- The edges of a class, as a type. -/
abbrev Edges (n ℓ : ℕ) (b : EdgeClass ℓ) : Type := {v : SVert n // v ∈ edgeSet n ℓ b}

/-- **Edge permutations** `S_edge = ∏_{b ∈ B_edge} Sym(E_b)` [WT26, Section 3.1]: every
permutation of each permuted class; the other tree edges stay fixed. -/
abbrev EdgePerm (n ℓ : ℕ) : Type := (b : EdgeClass ℓ) → Equiv.Perm (Edges n ℓ b)

/-- **Label permutations** `S_M^{(0)}` [WT26, Section 3.1]: the permutations of `[0, M]` fixing the
entrance label `0`. -/
abbrev LabelPerm (n : ℕ) : Type := {π : Equiv.Perm (Label n) // π 0 = 0}

instance (n : ℕ) : Nonempty (LabelPerm n) := ⟨⟨1, rfl⟩⟩

/-- **An input** `σ = (σ_label, σ_edge) ∈ S_M^{(0)} × S_edge`. -/
abbrev WTInput (n ℓ : ℕ) : Type := LabelPerm n × EdgePerm n ℓ

variable {n ℓ : ℕ}

/-- **The class of the edge with tail `v`** [WT26, `b_edge`]: the tree class of column `col(v)` and
color `χ(v)` if `v` is not a root and `col(v)` is a middle column; `none` otherwise (weld edges
are handled separately). -/
def tailClass (n ℓ : ℕ) (v : SVert n) : Option (EdgeClass ℓ) :=
  if h : ¬ v.IsRoot ∧ n - ℓ ≤ v.col ∧ v.col ≤ n + ℓ then
    some (.inl (⟨v.col - (n - ℓ), by omega⟩, v.parentColor))
  else none

/-- `σ_b` applied to the edge with tail `v` (and `v` itself if it is not in `E_b`). -/
def permApply (σe : EdgePerm n ℓ) (b : EdgeClass ℓ) (v : SVert n) : SVert n :=
  if h : v ∈ edgeSet n ℓ b then (σe b ⟨v, h⟩).1 else v

/-- `σ_b⁻¹` applied to the edge with tail `v` (and `v` itself if it is not in `E_b`). -/
def permApplyInv (σe : EdgePerm n ℓ) (b : EdgeClass ℓ) (v : SVert n) : SVert n :=
  if h : v ∈ edgeSet n ℓ b then ((σe b).symm ⟨v, h⟩).1 else v

/-- **The neighbor function** `Nb_{σ_edge}(v, α)` [WT26, (25)] on structural vertices. -/
def nbSV (σe : EdgePerm n ℓ) (v : SVert n) (α : Color) : SVert n :=
  if α = v.parentColor then
    -- the parent edge; at the roots `0` is the missing color
    match v.parent? with
    | none => v
    | some p =>
      match tailClass n ℓ v with
      | none => p
      | some b => ((permApply σe b v).parent?).getD v
  else if v.IsLeaf then
    -- a weld edge
    if v.InT1 then (permApply σe (.inr α) v).swapSide
    else permApplyInv σe (.inr α) v.swapSide
  else
    -- the child edge of color `α`: left for `χ(v) + 1`, right for `χ(v) + 2`
    let u := v.child (decide (α = v.parentColor + 2))
    match tailClass n ℓ u with
    | none => u
    | some b => permApplyInv σe b u

/-- A structural vertex as a label: its structural index, which is at most `M` for `n ≥ 2` (the
reduction modulo `M + 1` only keeps the definition total for `n ≤ 1`). -/
def svLabel (v : SVert n) : Label n := ⟨(v : ℕ) % (labelMax n + 1), Nat.mod_lt _ (by omega)⟩

/-- The structural vertex with a given index, if the index is below `2^{n+2} − 2`. -/
def labelSV? (l : Label n) : Option (SVert n) :=
  if h : (l : ℕ) < 2 * treeSize n then some ⟨l, h⟩ else none

/-- **The neighbor function on structural indices** `[0, M]` [WT26, (25)]: an index that is not a
vertex is its own neighbor. -/
def nbIdx (σe : EdgePerm n ℓ) (v : Label n) (α : Color) : Label n :=
  match labelSV? v with
  | some s => svLabel (nbSV σe s α)
  | none => v

/-- **The oracle function** `F_σ(l, α) = σ_label(Nb_σ(σ_label⁻¹(l), α))` [WT26, (26)]. -/
def nbLabel (σ : WTInput n ℓ) (l : Label n) (α : Color) : Label n :=
  σ.1.1 (nbIdx σ.2 (σ.1.1.symm l) α)

/-- **The word-XOR input of a neighbor function** `F` on labels: at an address `l ≤ M` the word of
`F(l, α)`, and the zero word at the addresses `l > M`, where the oracle is the identity. -/
def oracleOf (F : Label n → Color → Label n) : Query n → Word n
  | (w, α) =>
    match wordLabel? w with
    | some l => labelWord (F l α)
    | none => hotZero

/-- **The welded trees oracle** `O_σ^{(wt)}` [WT26, (26)], as a word-XOR input. -/
def oracleInput (σ : WTInput n ℓ) : Query n → Word n := oracleOf (nbLabel σ)

/-- **The exit label** `σ_label(r(T₂))`; the entrance label is `σ_label(0) = 0`. -/
def exitLabel (σ : WTInput n ℓ) : Label n := σ.1.1 (svLabel SVert.exit)

/-! ### Structural API of `SVert` -/

/-- `treeSize n = 2 * 2^n - 1`, in a form usable by `omega`. -/
private theorem nb_treeSize_eq (n : ℕ) : treeSize n = 2 * 2 ^ n - 1 := by
  unfold treeSize; rw [pow_succ]; ring_nf

/-- The heap index in `T₁`. -/
private theorem nb_loc_of_InT1 {v : SVert n} (h : v.InT1) : v.loc = v := by
  simp [SVert.loc, h]

/-- The heap index in `T₂`. -/
private theorem nb_loc_of_not_InT1 {v : SVert n} (h : ¬ v.InT1) : v.loc = v - treeSize n := by
  simp [SVert.loc, h]

/-- The heap index is below `treeSize n`. -/
private theorem nb_loc_lt (v : SVert n) : v.loc < treeSize n := by
  have := v.2
  by_cases h : v.InT1
  · rw [nb_loc_of_InT1 h]; exact h
  · rw [nb_loc_of_not_InT1 h]; simp only [SVert.InT1] at h; omega

/-- A vertex is determined by its tree and its heap index. -/
private theorem nb_ext {v w : SVert n} (h1 : v.InT1 ↔ w.InT1) (h2 : v.loc = w.loc) : v = w := by
  have hv := v.2
  have hw := w.2
  apply Fin.ext
  by_cases hv1 : v.InT1
  · have hw1 := h1.1 hv1
    rw [nb_loc_of_InT1 hv1, nb_loc_of_InT1 hw1] at h2
    exact h2
  · have hw1 : ¬ w.InT1 := fun h => hv1 (h1.2 h)
    rw [nb_loc_of_not_InT1 hv1, nb_loc_of_not_InT1 hw1] at h2
    simp only [SVert.InT1] at hv1 hw1
    omega

/-- `atLoc` stays in the same tree and has the requested heap index. -/
private theorem nb_atLoc (v : SVert n) {u : ℕ} (hu : u < treeSize n) :
    ((v.atLoc u).InT1 ↔ v.InT1) ∧ (v.atLoc u).loc = u := by
  by_cases h : v.InT1
  · have e : v.atLoc u = ⟨u, by omega⟩ := by simp [SVert.atLoc, hu, h]
    have h' : (v.atLoc u).InT1 := by rw [e]; exact hu
    refine ⟨iff_of_true h' h, ?_⟩
    rw [nb_loc_of_InT1 h', e]
  · have e : v.atLoc u = ⟨treeSize n + u, by omega⟩ := by simp [SVert.atLoc, hu, h]
    have h' : ¬ (v.atLoc u).InT1 := by rw [e]; simp [SVert.InT1]
    refine ⟨iff_of_false h' h, ?_⟩
    rw [nb_loc_of_not_InT1 h', e]
    simp

/-- `swapSide` flips the tree. -/
private theorem nb_swapSide_InT1 (v : SVert n) : v.swapSide.InT1 ↔ ¬ v.InT1 := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    rw [e]; simp only [SVert.InT1] at h ⊢; omega
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    rw [e]; simp only [SVert.InT1] at h ⊢; omega

/-- `swapSide` keeps the heap index. -/
private theorem nb_swapSide_loc (v : SVert n) : v.swapSide.loc = v.loc := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    have h' : ¬ v.swapSide.InT1 := by rw [nb_swapSide_InT1]; exact not_not.2 h
    rw [nb_loc_of_not_InT1 h', nb_loc_of_InT1 h, e]
    simp
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    have h' : v.swapSide.InT1 := by rw [nb_swapSide_InT1]; exact h
    rw [nb_loc_of_InT1 h', nb_loc_of_not_InT1 h, e]

/-- `swapSide` is an involution. -/
private theorem nb_swapSide_swapSide (v : SVert n) : v.swapSide.swapSide = v :=
  nb_ext (by rw [nb_swapSide_InT1, nb_swapSide_InT1, not_not])
    (by rw [nb_swapSide_loc, nb_swapSide_loc])

/-- `swapSide` keeps leaves. -/
private theorem nb_swapSide_IsLeaf (v : SVert n) : v.swapSide.IsLeaf ↔ v.IsLeaf := by
  simp only [SVert.IsLeaf, SVert.depth, nb_swapSide_loc]

/-- `swapSide` keeps the parent color. -/
private theorem nb_swapSide_parentColor (v : SVert n) :
    v.swapSide.parentColor = v.parentColor := by
  simp only [SVert.parentColor, nb_swapSide_loc]

/-- A vertex is not a leaf iff both of its children are in range. -/
private theorem nb_not_leaf_iff (v : SVert n) : ¬ v.IsLeaf ↔ 2 * v.loc + 2 < treeSize n := by
  have hl := nb_loc_lt v
  have ht := nb_treeSize_eq n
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
private theorem nb_locColor_left (u : ℕ) : locColor (2 * u + 1) = locColor u + 1 := by
  rw [locColor.eq_2]
  have h1 : 2 * u / 2 = u := by omega
  have h2 : 2 * u % 2 = 0 := by omega
  rw [h1, h2]
  simp

/-- The recursion of `locColor` at a right child. -/
private theorem nb_locColor_right (u : ℕ) : locColor (2 * u + 2) = locColor u + 2 := by
  rw [locColor.eq_2]
  have h1 : (2 * u + 1) / 2 = u := by omega
  have h2 : (2 * u + 1) % 2 = 1 := by omega
  rw [h1, h2]
  simp

/-- Arithmetic of the three colors. -/
private theorem nb_color_facts (x : Color) :
    x + 1 ≠ x ∧ x + 2 ≠ x ∧ x + 1 ≠ x + 2 ∧ ∀ a : Color, a ≠ x → a ≠ x + 2 → a = x + 1 := by
  revert x; decide

/-- The children of a non-leaf: same tree, heap index `2 loc + 1 + [right]`. -/
private theorem nb_child {v : SVert n} (hl : ¬ v.IsLeaf) (r : Bool) :
    ((v.child r).InT1 ↔ v.InT1) ∧ (v.child r).loc = 2 * v.loc + 1 + (if r then 1 else 0) := by
  have h := (nb_not_leaf_iff v).1 hl
  exact nb_atLoc v (by split_ifs <;> omega)

/-- The parent of a vertex: same tree, heap index `(loc − 1) / 2`. -/
private theorem nb_parent?_some {u v : SVert n} (hp : u.parent? = some v) :
    u.loc ≠ 0 ∧ (v.InT1 ↔ u.InT1) ∧ v.loc = (u.loc - 1) / 2 := by
  unfold SVert.parent? at hp
  split_ifs at hp with h
  have e := Option.some.inj hp
  subst e
  have hl := nb_loc_lt u
  exact ⟨h, nb_atLoc u (by omega)⟩

/-- Characterization of the parent. -/
private theorem nb_parent?_of {u v : SVert n} (h0 : u.loc ≠ 0) (h1 : v.InT1 ↔ u.InT1)
    (h2 : v.loc = (u.loc - 1) / 2) : u.parent? = some v := by
  unfold SVert.parent?
  have hl := nb_loc_lt u
  have ha := nb_atLoc u (u := (u.loc - 1) / 2) (by omega)
  simp only [h0, ↓reduceIte, Option.some.injEq]
  exact nb_ext (ha.1.trans h1.symm) (ha.2.trans h2.symm)

/-- The parent of `u` is not a leaf, has a different parent color, and its child of the parent
color of `u` is `u`. -/
private theorem nb_parent_some {u v : SVert n} (hp : u.parent? = some v) :
    ¬ v.IsLeaf ∧ u.parentColor ≠ v.parentColor ∧
      v.child (decide (u.parentColor = v.parentColor + 2)) = u := by
  obtain ⟨h0, h1, h2⟩ := nb_parent?_some hp
  have hl := nb_loc_lt u
  have ht := nb_treeSize_eq n
  have hvl : ¬ v.IsLeaf := by
    rw [nb_not_leaf_iff]
    omega
  obtain ⟨c1, c2, c3, -⟩ := nb_color_facts v.parentColor
  refine ⟨hvl, ?_⟩
  rcases Nat.even_or_odd (u.loc - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hu : u.loc = 2 * v.loc + 1 := by omega
    have hc : u.parentColor = v.parentColor + 1 := by
      simp only [SVert.parentColor, hu, nb_locColor_left]
    rw [hc]
    refine ⟨c1, ?_⟩
    have hch := nb_child hvl false
    simp only [c3, decide_false]
    exact nb_ext (hch.1.trans h1) (by rw [hch.2, hu]; simp)
  · have hu : u.loc = 2 * v.loc + 2 := by omega
    have hc : u.parentColor = v.parentColor + 2 := by
      simp only [SVert.parentColor, hu, nb_locColor_right]
    rw [hc]
    refine ⟨c2, ?_⟩
    have hch := nb_child hvl true
    simp only [decide_true]
    exact nb_ext (hch.1.trans h1) (by rw [hch.2, hu]; simp)

/-- A non-leaf has a child of each color other than its parent color. -/
private theorem nb_exists_child {v : SVert n} (hl : ¬ v.IsLeaf) {α : Color}
    (hα : α ≠ v.parentColor) : ∃ u : SVert n, u.parent? = some v ∧ u.parentColor = α := by
  obtain ⟨-, -, -, c4⟩ := nb_color_facts v.parentColor
  by_cases h2 : α = v.parentColor + 2
  · obtain ⟨h1, hloc⟩ := nb_child hl true
    refine ⟨v.child true, nb_parent?_of (by simp [hloc]) h1.symm (by simp [hloc]; omega), ?_⟩
    simp only [SVert.parentColor] at h2 ⊢
    rw [hloc]
    simp only [↓reduceIte]
    rw [nb_locColor_right, h2]
  · obtain ⟨h1, hloc⟩ := nb_child hl false
    refine ⟨v.child false, nb_parent?_of (by simp [hloc]) h1.symm (by simp [hloc]), ?_⟩
    have := c4 α hα h2
    simp only [SVert.parentColor] at this ⊢
    rw [hloc]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [nb_locColor_left, this]

/-- A non-root vertex has a parent. -/
private theorem nb_exists_parent {u : SVert n} (h : ¬ u.IsRoot) : ∃ p, u.parent? = some p := by
  unfold SVert.IsRoot at h
  unfold SVert.parent?
  simp [h]

/-! ### Edge classes and edge permutations -/

/-- A tree class determined by a tail: its members share the class, the parent color and are not
roots. -/
private theorem nb_tailClass_some {v : SVert n} {b : EdgeClass ℓ}
    (h : tailClass n ℓ v = some b) :
    v ∈ edgeSet n ℓ b ∧ ∀ w ∈ edgeSet n ℓ b,
      tailClass n ℓ w = some b ∧ w.parentColor = v.parentColor ∧ ¬ w.IsRoot := by
  unfold tailClass at h
  split_ifs at h with hc
  obtain ⟨hr, h1, h2⟩ := hc
  cases h
  refine ⟨?_, ?_⟩
  · simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hr, by omega, trivial⟩
  · intro w hw
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hwr, hwc, hwχ⟩ := hw
    have hcol : w.col = v.col := by omega
    refine ⟨?_, hwχ, hwr⟩
    unfold tailClass
    simp [hwr, hcol, h1, h2, hwχ]

/-- Membership in a weld class. -/
private theorem nb_mem_weld {v : SVert n} {α : Color} :
    v ∈ edgeSet n ℓ (.inr α) ↔ v.InT1 ∧ v.IsLeaf ∧ v.parentColor ≠ α := by
  simp [edgeSet]

/-- `σ_b` keeps the class. -/
private theorem nb_permApply_mem (σe : EdgePerm n ℓ) {b : EdgeClass ℓ} {v : SVert n}
    (h : v ∈ edgeSet n ℓ b) : permApply σe b v ∈ edgeSet n ℓ b := by
  simp [permApply, h]

/-- `σ_b⁻¹` keeps the class. -/
private theorem nb_permApplyInv_mem (σe : EdgePerm n ℓ) {b : EdgeClass ℓ} {v : SVert n}
    (h : v ∈ edgeSet n ℓ b) : permApplyInv σe b v ∈ edgeSet n ℓ b := by
  simp [permApplyInv, h]

/-- `σ_b⁻¹ ∘ σ_b = id` on the class. -/
private theorem nb_permApplyInv_permApply (σe : EdgePerm n ℓ) {b : EdgeClass ℓ} {v : SVert n}
    (h : v ∈ edgeSet n ℓ b) : permApplyInv σe b (permApply σe b v) = v := by
  simp [permApplyInv, permApply, h]

/-- `σ_b ∘ σ_b⁻¹ = id` on the class. -/
private theorem nb_permApply_permApplyInv (σe : EdgePerm n ℓ) {b : EdgeClass ℓ} {v : SVert n}
    (h : v ∈ edgeSet n ℓ b) : permApply σe b (permApplyInv σe b v) = v := by
  simp [permApplyInv, permApply, h]

/-! ### Unfolding `nbSV` -/

/-- The missing color at a root. -/
private theorem nb_nbSV_root (σe : EdgePerm n ℓ) {v : SVert n} (hp : v.parent? = none) :
    nbSV σe v v.parentColor = v := by
  simp [nbSV, hp]

/-- The parent edge, not permuted. -/
private theorem nb_nbSV_parent_none (σe : EdgePerm n ℓ) {u v : SVert n}
    (hp : u.parent? = some v) (ht : tailClass n ℓ u = none) : nbSV σe u u.parentColor = v := by
  simp [nbSV, hp, ht]

/-- The parent edge, permuted. -/
private theorem nb_nbSV_parent_some (σe : EdgePerm n ℓ) {u q : SVert n} {b : EdgeClass ℓ}
    (ht : tailClass n ℓ u = some b) (hq : (permApply σe b u).parent? = some q) :
    nbSV σe u u.parentColor = q := by
  have hr : ¬ u.IsRoot := ((nb_tailClass_some ht).2 u (nb_tailClass_some ht).1).2.2
  obtain ⟨p, hp⟩ := nb_exists_parent hr
  simp [nbSV, hp, ht, hq]

/-- A child edge, not permuted. -/
private theorem nb_nbSV_child_none (σe : EdgePerm n ℓ) {u v : SVert n}
    (hp : u.parent? = some v) (ht : tailClass n ℓ u = none) : nbSV σe v u.parentColor = u := by
  obtain ⟨hl, hne, hch⟩ := nb_parent_some hp
  simp [nbSV, hne, hl, hch, ht]

/-- A child edge, permuted. -/
private theorem nb_nbSV_child_some (σe : EdgePerm n ℓ) {u v : SVert n} {b : EdgeClass ℓ}
    (hp : u.parent? = some v) (ht : tailClass n ℓ u = some b) :
    nbSV σe v u.parentColor = permApplyInv σe b u := by
  obtain ⟨hl, hne, hch⟩ := nb_parent_some hp
  simp [nbSV, hne, hl, hch, ht]

/-- A weld edge from `T₁`. -/
private theorem nb_nbSV_weld_T1 (σe : EdgePerm n ℓ) {v : SVert n} {α : Color}
    (hα : α ≠ v.parentColor) (hl : v.IsLeaf) (h1 : v.InT1) :
    nbSV σe v α = (permApply σe (.inr α) v).swapSide := by
  simp [nbSV, hα, hl, h1]

/-- A weld edge from `T₂`. -/
private theorem nb_nbSV_weld_T2 (σe : EdgePerm n ℓ) {v : SVert n} {α : Color}
    (hα : α ≠ v.parentColor) (hl : v.IsLeaf) (h1 : ¬ v.InT1) :
    nbSV σe v α = permApplyInv σe (.inr α) v.swapSide := by
  simp [nbSV, hα, hl, h1]

/-! ### The involutions -/

/-- For each color, `Nb_σ(·, α)` is an involution [WT26, after (25)]. -/
private theorem nb_nbSV_nbSV (σe : EdgePerm n ℓ) (v : SVert n) (α : Color) :
    nbSV σe (nbSV σe v α) α = v := by
  by_cases hα : α = v.parentColor
  · subst hα
    cases ht : tailClass n ℓ v with
    | none =>
      cases hp : v.parent? with
      | none => rw [nb_nbSV_root σe hp, nb_nbSV_root σe hp]
      | some p => rw [nb_nbSV_parent_none σe hp ht, nb_nbSV_child_none σe hp ht]
    | some b =>
      obtain ⟨hv, hall⟩ := nb_tailClass_some ht
      obtain ⟨htw, hχw, hrw⟩ := hall _ (nb_permApply_mem σe hv)
      obtain ⟨q, hq⟩ := nb_exists_parent hrw
      rw [nb_nbSV_parent_some σe ht hq, ← hχw, nb_nbSV_child_some σe hq htw,
        nb_permApplyInv_permApply σe hv]
  · by_cases hl : v.IsLeaf
    · by_cases h1 : v.InT1
      · have hv : v ∈ edgeSet n ℓ (.inr α) := nb_mem_weld.2 ⟨h1, hl, Ne.symm hα⟩
        obtain ⟨hw1, hwl, hwα⟩ := nb_mem_weld.1 (nb_permApply_mem σe hv)
        rw [nb_nbSV_weld_T1 σe hα hl h1]
        rw [nb_nbSV_weld_T2 σe (by rw [nb_swapSide_parentColor]; exact Ne.symm hwα)
          ((nb_swapSide_IsLeaf _).2 hwl) (by rw [nb_swapSide_InT1, not_not]; exact hw1),
          nb_swapSide_swapSide, nb_permApplyInv_permApply σe hv]
      · have hv : v.swapSide ∈ edgeSet n ℓ (.inr α) :=
          nb_mem_weld.2 ⟨(nb_swapSide_InT1 v).2 h1, (nb_swapSide_IsLeaf v).2 hl,
            by rw [nb_swapSide_parentColor]; exact Ne.symm hα⟩
        obtain ⟨hw1, hwl, hwα⟩ := nb_mem_weld.1 (nb_permApplyInv_mem σe hv)
        rw [nb_nbSV_weld_T2 σe hα hl h1, nb_nbSV_weld_T1 σe (Ne.symm hwα) hwl hw1,
          nb_permApply_permApplyInv σe hv, nb_swapSide_swapSide]
    · obtain ⟨u, hu, huα⟩ := nb_exists_child hl hα
      subst huα
      cases ht : tailClass n ℓ u with
      | none => rw [nb_nbSV_child_none σe hu ht, nb_nbSV_parent_none σe hu ht]
      | some b =>
        obtain ⟨hmem, hall⟩ := nb_tailClass_some ht
        obtain ⟨htw, hχw, -⟩ := hall _ (nb_permApplyInv_mem σe hmem)
        rw [nb_nbSV_child_some σe hu ht, ← hχw]
        exact nb_nbSV_parent_some σe htw (by rw [nb_permApply_permApplyInv σe hmem]; exact hu)

/-- For `n ≥ 2` every structural index is a label, and it is read back. -/
private theorem nb_labelSV?_svLabel (hn : 2 ≤ n) (s : SVert n) : labelSV? (svLabel s) = some s := by
  have hs := s.2
  have hle : 2 ^ (n + 2) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hlt : (s : ℕ) < labelMax n + 1 := by
    unfold labelMax
    unfold treeSize at hs
    omega
  have hval : ((svLabel s : Label n) : ℕ) = s := by
    simp [svLabel, Nat.mod_eq_of_lt hlt]
  unfold labelSV?
  rw [hval]
  simp

/-- A label read as a vertex is the label of that vertex. -/
private theorem nb_svLabel_of_labelSV? {l : Label n} {s : SVert n} (h : labelSV? l = some s) :
    svLabel s = l := by
  unfold labelSV? at h
  split_ifs at h with hl
  cases h
  apply Fin.ext
  simp [svLabel, Nat.mod_eq_of_lt l.2]

/-- `nbIdx σe (·) α` is an involution for `n ≥ 2`. -/
private theorem nb_nbIdx_nbIdx (hn : 2 ≤ n) (σe : EdgePerm n ℓ) (l : Label n) (α : Color) :
    nbIdx σe (nbIdx σe l α) α = l := by
  cases h : labelSV? l with
  | none => simp [nbIdx, h]
  | some s =>
    have e1 : nbIdx σe l α = svLabel (nbSV σe s α) := by simp [nbIdx, h]
    rw [e1]
    simp [nbIdx, nb_labelSV?_svLabel hn, nb_nbSV_nbSV, nb_svLabel_of_labelSV? h]

/-- For each color, `F_σ(·, α)` is an involution. -/
private theorem nb_nbLabel_nbLabel (hn : 2 ≤ n) (σ : WTInput n ℓ) (l : Label n) (α : Color) :
    nbLabel σ (nbLabel σ l α) α = l := by
  simp [nbLabel, nb_nbIdx_nbIdx hn]

/-- `2^c` modulo `3`: `1` for even `c` and `2` for odd `c`. -/
private lemma ec_two_pow_mod_three (c : ℕ) : 2 ^ c % 3 = if Even c then 1 else 2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : Even c <;> simp [h, Nat.even_add_one]

/-- A vertex of positive depth is not a root. -/
private lemma ec_not_isRoot {v : SVert n} (h : 1 ≤ v.depth) : ¬ v.IsRoot := by
  intro hr
  unfold SVert.IsRoot at hr
  unfold SVert.depth at h
  rw [hr, zero_add, Nat.log_one_right] at h
  omega

/-- The vertices of one side at depth `d ≥ 4` with a given parent color are at least a quarter of
the `2^d` vertices of that depth. -/
private lemma ec_card_depth_ge (side : Bool) (d : ℕ) (hd : 4 ≤ d) (hdn : d ≤ n) (α : Color) :
    2 ^ d ≤ 4 * (Finset.univ.filter fun v : SVert n =>
        decide v.InT1 = side ∧ v.depth = d ∧ v.parentColor = α).card := by
  rw [SVert.card_parentColor_depth side d (by omega) hdn α]
  have h16 : 2 ^ 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hm := ec_two_pow_mod_three d
  split_ifs at hm ⊢ <;> omega

/-- The `T₁` leaves of two distinct parent colors other than `α` lie in the weld class `α`. -/
private lemma ec_card_add_le (α β γ : Color) (hβ : β ≠ α) (hγ : γ ≠ α) (hβγ : β ≠ γ) :
    (Finset.univ.filter fun v : SVert n =>
        decide v.InT1 = true ∧ v.depth = n ∧ v.parentColor = β).card +
      (Finset.univ.filter fun v : SVert n =>
        decide v.InT1 = true ∧ v.depth = n ∧ v.parentColor = γ).card ≤
      (edgeSet n ℓ (.inr α)).card := by
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq] at hv
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, h3 ▸ hβ⟩
    · exact ⟨h1, h2, h3 ▸ hγ⟩
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hβγ (h1.2.2.symm.trans h2.2.2)

/-- **The weld classes have order `N`**: `|E_{wld,α}| ≥ N/2`. -/
private theorem ec_card_edgeSet_weld (hn : 1 ≤ n) (α : Color) :
    2 ^ n ≤ 2 * (edgeSet n ℓ (.inr α)).card := by
  have hm := ec_two_pow_mod_three n
  have h2 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hf := SVert.card_parentColor_depth (n := n) true n hn le_rfl
  have h10 : (1 : Color) ≠ 0 := by decide
  have h20 : (2 : Color) ≠ 0 := by decide
  obtain rfl | rfl | rfl : α = 0 ∨ α = 1 ∨ α = 2 := by revert α; decide
  · have h := ec_card_add_le (n := n) (ℓ := ℓ) 0 1 2 (by decide) (by decide) (by decide)
    rw [hf, hf] at h
    simp only [h10, h20, ↓reduceIte] at h
    split_ifs at h hm <;> omega
  · have h := ec_card_add_le (n := n) (ℓ := ℓ) 1 0 2 (by decide) (by decide) (by decide)
    rw [hf, hf] at h
    simp only [h20, ↓reduceIte] at h
    split_ifs at h hm <;> omega
  · have h := ec_card_add_le (n := n) (ℓ := ℓ) 2 0 1 (by decide) (by decide) (by decide)
    rw [hf, hf] at h
    simp only [h10, ↓reduceIte] at h
    split_ifs at h hm <;> omega

/-- **The permuted classes are large** [WT26, Observation 3.3]: `|E_b| ≥ N_ℓ/4`. -/
private theorem ec_card_edgeSet_ge (hn : 16 ≤ n) (_hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (b : EdgeClass ℓ) :
    2 ^ (n - ℓ) ≤ 4 * (edgeSet n ℓ b).card := by
  rcases b with ⟨k, α⟩ | α
  · have hk := k.isLt
    by_cases hc : n - ℓ + (k : ℕ) ≤ n
    · have hsub : (Finset.univ.filter fun v : SVert n =>
          decide v.InT1 = true ∧ v.depth = n - ℓ + (k : ℕ) ∧ v.parentColor = α) ⊆
          edgeSet n ℓ (.inl (k, α)) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hv
        obtain ⟨h1, h2, h3⟩ := hv
        simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨ec_not_isRoot (by omega), ?_, h3⟩
        simp [SVert.col, h1, h2]
      have h1 := Finset.card_le_card hsub
      have h2 := ec_card_depth_ge (n := n) true (n - ℓ + (k : ℕ)) (by omega) hc α
      have h3 : 2 ^ (n - ℓ) ≤ 2 ^ (n - ℓ + (k : ℕ)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hsub : (Finset.univ.filter fun v : SVert n =>
          decide v.InT1 = false ∧ v.depth = 2 * n + 1 - (n - ℓ + (k : ℕ)) ∧
            v.parentColor = α) ⊆ edgeSet n ℓ (.inl (k, α)) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not] at hv
        obtain ⟨h1, h2, h3⟩ := hv
        simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨ec_not_isRoot (by omega), ?_, h3⟩
        simp only [SVert.col, h1, h2, ↓reduceIte]
        omega
      have h1 := Finset.card_le_card hsub
      have h2 := ec_card_depth_ge (n := n) false (2 * n + 1 - (n - ℓ + (k : ℕ))) (by omega)
        (by omega) α
      have h3 : 2 ^ (n - ℓ) ≤ 2 ^ (2 * n + 1 - (n - ℓ + (k : ℕ))) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · have h1 := ec_card_edgeSet_weld (ℓ := ℓ) (by omega : 1 ≤ n) α
    have h2 : 2 ^ (n - ℓ) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- For each color, `Nb_σ(·, α)` is an involution [WT26, after (25)]. -/
theorem nbSV_nbSV (σe : EdgePerm n ℓ) (v : SVert n) (α : Color) :
    nbSV σe (nbSV σe v α) α = v := by
  exact nb_nbSV_nbSV σe v α

/-- For each color, `F_σ(·, α)` is an involution. -/
theorem nbLabel_nbLabel (hn : 2 ≤ n) (σ : WTInput n ℓ) (l : Label n) (α : Color) :
    nbLabel σ (nbLabel σ l α) α = l := by
  exact nb_nbLabel_nbLabel hn σ l α

/-- **The permuted classes are large** [WT26, Observation 3.3]: `|E_b| ≥ N_ℓ/4`. -/
theorem card_edgeSet_ge (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (b : EdgeClass ℓ) :
    2 ^ (n - ℓ) ≤ 4 * (edgeSet n ℓ b).card := by
  exact ec_card_edgeSet_ge hn hℓ2 hℓn b

/-- **The weld classes have order `N`**: `|E_{wld,α}| ≥ N/2`. -/
theorem card_edgeSet_weld (hn : 1 ≤ n) (α : Color) :
    2 ^ n ≤ 2 * (edgeSet n ℓ (.inr α)).card := by
  exact ec_card_edgeSet_weld hn α

end QuantumQueryProblems.WeldedTrees
