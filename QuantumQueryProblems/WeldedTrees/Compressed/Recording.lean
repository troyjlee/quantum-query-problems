import QuantumQueryProblems.WeldedTrees.Compressed.Bridge
import QuantumQueryProblems.WeldedTrees.Verifier
import QuantumQueryProblems.WeldedTrees.PermOracle.AssignmentTest

/-!
# The recording bridge (WT3)

[WT26, Section 3.3, Algorithm 3.10 and Theorem 3.12]: verifying a path with the standard oracle
(Algorithm 3.9, `Verifier.lean`) succeeds with probability `O(p_cross + q/N_ℓ)`, where `p_cross`
is the probability that the edge databases after the exact compressed run record a crossing of the
permuted middle.

**The recorded graph** `Ĝ(I) = (V̂(I), Ê(I))` [WT26, before Algorithm 3.10]:
`Ê(I) = {{tail(e), head(f)} : C_b(e) = f}`. The points of the register of class `b` are the edges
of `E_b`, indexed by their tails (`edgeEquiv`); the head of the edge at `f` is its template head,
the parent of the tail for a tree class and the partner leaf `swapSide` for a weld class
(`edgeHead` with the class color). `recGraph D` is the simple graph on the structural vertices with
the edges `Ê(D)`; `V̂(I)` is the set of its non-isolated vertices, and a path from a column to a
different column only visits those, so `V̂` needs no separate definition. Only the edge
databases `C` are read.

**Crossings** [WT26, before Algorithm 3.10]: `Ĝ(I)` contains a crossing if it contains a path from
a vertex of column `n − ℓ − 1` to a vertex of column `n + ℓ + 1` (`HasCrossing`). The permuted
edges are exactly the edges between these two columns: a tree edge with tail in a middle column
`c ∈ [n − ℓ, n + ℓ]` joins `c` to `c ∓ 1`, and the weld joins columns `n` and `n + 1`.
`crossProj` is the diagonal projector `Π_Cross` on the database register.

**Algorithm 3.10** runs the algorithm with `q` queries to `cpWT^` from the empty databases
(`exactRun`) and measures `{Π_Cross, 1 − Π_Cross}`; it makes no further queries.
`crossProb ℓ A q = ‖Π_Cross |ψ^{cpWT^}_{A,q}⟩‖²` is its success probability `p_cross`.

**Theorem 3.12** compares `p_cross` with the success probability `p_wt` of Algorithm 3.9 under
`D_prod`, the average over `σ ∼ D_prod` of the probability that the output of `A` with `q` queries
to `O_σ^{(wt)}` satisfies `VerAccept (F_σ) q`. Proof (the paper's route, with explicit constants):
with `I_P` of (41), `|ψ^{cpWT^}⟩ = I_P |ψ^{O^{(wt)}}⟩` (`exactRun_eq`), whose databases satisfy
`|L| ≤ 2q`, `|C| ≤ q` (`exactRun_supportedOn`).
* Short outputs (`m ≤ 2q + 1`): keep `σ_label` uncompressed, as a control, so that the structural
  vertices `v_i = σ_label⁻¹(z_i)` and the structural checks are classical; item 3 of Algorithm 3.9
  holds exactly when the checks pass and `σ_b ⪰ f_{ω,b}` for the at most `m ≤ 2q + 1` edge
  assignments `f_ω`. Lemma 3.11 for the edge registers (level `≤ q`, `m ≤ 2q + 1` tests, one value
  each, classes of size `≥ N_ℓ/4 ≥ 4(3q + 5)` by Observation 3.3 and `N_ℓ ≥ 80(q + 1)`) bounds the
  square root of the short contribution by `‖Π_Cross I_P ψ‖ + 10 ((2q + 1)/(N_ℓ/4))^{1/2}`: an
  entrance–exit path visits column `n − ℓ − 1` and later column `n + ℓ + 1`, and every step in
  between is a permuted edge whose assignment is recorded.
* Long outputs (`m > 2q + 1`, `longAccept_le`): the `2q + 1` inverse-label tests
  `σ_label⁻¹(z_i) ∈ V_n ∖ {0}` at distinct nonzero labels. Their database version needs
  `|L| ≥ 2q + 1` and so annihilates `I_P ψ`; Lemma 3.11 (label level `≤ 2q`, `2q + 1` tests with
  `|V_n ∖ {0}| = 2^{n+2} − 3` values each, `M ≥ 4(4q + 5)`) bounds the long contribution by
  `100 (2q + 1)(2^{n+2} − 3)/M ≤ 400 (2q + 1)/N`.
Then `p_wt ≤ (√p_cross + 10 (4(2q + 1)/N_ℓ)^{1/2})² + 400 (2q + 1)/N
≤ 2 p_cross + 1200 (2q + 1)/N_ℓ`.

The long-output bound is exported separately (`longAccept_le`) for label-only outputs, where it
is applied with `D_prod` and transferred to `D_sing` by Lemma 4.13.

## Main definitions

* `RecEdge D`, `recGraph D`: the recorded edges `Ê(I)` and the recorded graph `Ĝ(I)`.
* `HasCrossing D`, `crossProj`: crossings of the permuted middle and `Π_Cross`.
* `crossProb ℓ A q`: the success probability `p_cross` of Algorithm 3.10.
* `EdgeAsg`, `stepAsg`, `shortAsg`, `ShortStruct` (proof of Theorem 3.12): the single-value edge
  assignments that make the steps of a short output edges of `G_σ`, and the short-output sectors.
* `labelCtrl`: the purified run with the label register moved into the control.

## Main statements

* `theorem_3_12` (**[WT26, Theorem 3.12]**): for `16 ≤ n`, `2 ≤ ℓ ≤ n − 4` and
  `N_ℓ = 2^{n−ℓ} ≥ 80(q + 1)`, `p_wt ≤ 2 p_cross + 1200 (2q + 1)/N_ℓ`.
* `longAccept_le`: for `n ≥ 2` and `M ≥ 4(4q + 5)`, the relaxed long-output test passes with
  probability at most `400 (2q + 1)/N` under `D_prod`.
* Steps of the proof: `avgWordSuccessProb_Dprod` (the average over `D_prod` as a squared norm of
  the purified run), `holdsP_of_shortAccept` and `hasCrossing_of_holdsD` (an accepted short output
  passes its edge assignments; recorded assignments give a crossing), `norm_cross_labelCtrl`
  (`Π_Cross` does not see the label compression), `short_le` (the short branch) and
  `avgLongAccept_le` (the long branch).
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Compressed

open QuantumQueryComplexity QuantumOracle BasisLookup PermOracle

variable {n ℓ : ℕ}

/-- **The recorded edges** `Ê(I)` [WT26, before Algorithm 3.10]: `u = tail(e)` and
`v = head(f)` for a record `C_b(e) = f` of an edge class `b`; the tail of the point `e` is its
structural vertex, the head of the point `f` the template head of the edge with tail `f`. -/
def RecEdge (D : DbReg (regSize n ℓ)) (u v : SVert n) : Prop :=
  ∃ (b : EdgeClass ℓ) (e f : Fin (regSize n ℓ (some b))), (D (some b)).lookup e = some f ∧
    u = (edgeEquiv n ℓ b e).1 ∧ v = edgeHead (edgeEquiv n ℓ b f).1 (classColor b)

/-- **The recorded graph** `Ĝ(I)` [WT26, before Algorithm 3.10]: the structural vertices with the
recorded edges. -/
def recGraph (D : DbReg (regSize n ℓ)) : SimpleGraph (SVert n) :=
  SimpleGraph.fromRel (RecEdge D)

/-- **`Ĝ(I)` contains a crossing** [WT26, before Algorithm 3.10]: a path in the recorded graph from
a vertex of column `n − ℓ − 1` to a vertex of column `n + ℓ + 1`. -/
def HasCrossing (D : DbReg (regSize n ℓ)) : Prop :=
  ∃ u v : SVert n, u.col = n - ℓ - 1 ∧ v.col = n + ℓ + 1 ∧ (recGraph D).Reachable u v

/-- **`Π_Cross`** [WT26, before Algorithm 3.10]: the projector onto the databases whose recorded
graph contains a crossing. -/
def crossProj (n ℓ : ℕ) (W : Type) [Fintype W] [DecidableEq W] :
    EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
  diagProj fun p => HasCrossing p.2

variable {W : Type} [Fintype W] [DecidableEq W] {O : Type}

/-- **The success probability `p_cross` of [WT26, Algorithm 3.10]**: run `A` with `q` queries to
`cpWT^` from the empty databases and measure `Π_Cross`. -/
def crossProb (ℓ : ℕ) (A : QAlg (Query n) (Word n) O W) (q : ℕ) : ℝ :=
  ‖crossProj n ℓ W (exactRun (ℓ := ℓ) A q)‖ ^ 2

/-! ### Single-value edge assignment tests -/

/-- **A single-value edge assignment** `π_b^{±1}(pt) = val` on the register of the edge class
`b = cls` (forward for `inv = false`, inverse for `inv = true`). -/
structure EdgeAsg (n ℓ : ℕ) where
  /-- The edge class. -/
  cls : EdgeClass ℓ
  /-- The direction. -/
  inv : Bool
  /-- The tested point. -/
  pt : Fin (regSize n ℓ (some cls))
  /-- The required value. -/
  val : Fin (regSize n ℓ (some cls))

/-- The assignment holds for the permutation registers `π`. -/
def EdgeAsg.HoldsP (a : EdgeAsg n ℓ) (π : PermReg (regSize n ℓ)) : Prop :=
  Query.permutationAnswer a.inv (π (some a.cls)) a.pt = a.val

/-- The assignment is recorded in the databases `D`. -/
def EdgeAsg.HoldsD (a : EdgeAsg n ℓ) (D : DbReg (regSize n ℓ)) : Prop :=
  (if a.inv then (D (some a.cls)).inverse else D (some a.cls)).lookup a.pt = some a.val

/-- The point of `E_b` with tail `v`, if `v ∈ E_b`. -/
def edgePt? (b : EdgeClass ℓ) (v : SVert n) : Option (Fin (regSize n ℓ (some b))) :=
  if h : v ∈ edgeSet n ℓ b then some ((edgeEquiv n ℓ b).symm ⟨v, h⟩) else none

/-- The assignment `π_b^{±1}(e(u)) = e(v)`, if `u, v ∈ E_b`. -/
def mkAsg (b : EdgeClass ℓ) (inv : Bool) (u v : SVert n) : Option (EdgeAsg n ℓ) :=
  (edgePt? b u).bind fun e => (edgePt? b v).map fun f => ⟨b, inv, e, f⟩

/-- **The edge assignment of a step** `a →_α t` along a permuted edge (mirroring `nbSV`): the
assignment of `σ_edge` that makes `Nb_σ(a, α) = t`; `none` along unpermuted edges and in
degenerate cases.
* parent edge of `a` in class `b`: `σ_b(a) = u`, `u` the child of `t` of parent color `α`;
* weld edge from a `T₁` leaf: `σ_{wld,α}(a) = swapSide t`;
* weld edge from a `T₂` leaf: `σ_{wld,α}⁻¹(swapSide a) = t`;
* child edge to `u` in class `b`: `σ_b⁻¹(u) = t`. -/
def stepAsg (a : SVert n) (α : Color) (t : SVert n) : Option (EdgeAsg n ℓ) :=
  if α = a.parentColor then
    match a.parent? with
    | none => none
    | some _ =>
      match tailClass n ℓ a with
      | none => none
      | some b => mkAsg b false a (t.child (decide (α = t.parentColor + 2)))
  else if a.IsLeaf then
    if a.InT1 then mkAsg (.inr α) false a t.swapSide
    else mkAsg (.inr α) true a.swapSide t
  else
    match tailClass n ℓ (a.child (decide (α = a.parentColor + 2))) with
    | none => none
    | some b => mkAsg b true (a.child (decide (α = a.parentColor + 2))) t

/-- The structural vertex `σ_label⁻¹(z)` of the label `z`, for the label permutation `π_L` held
by the label register (`σ_label = labelPermOf π_L`); `none` if it is not a vertex. -/
def labelVert? (πL : Equiv.Perm (Fin (labelMax n))) (z : Label n) : Option (SVert n) :=
  labelSV? ((labelPermOf πL).1.symm z)

/-- The edge assignment of the step `z →_α z'` of an output, given `π_L`. -/
def labelStepAsg (πL : Equiv.Perm (Fin (labelMax n))) (z : Label n) (s : Color × Label n) :
    Option (EdgeAsg n ℓ) :=
  match labelVert? πL z, labelVert? πL s.2 with
  | some a, some t => stepAsg a s.1 t
  | _, _ => none

/-- **The edge assignments of a color-annotated output** `p`, given `π_L`: one for each step
`(z_{i−1}, α_i, z_i)` along a permuted edge (the steps are those of `ShortTest`). -/
def shortAsg (πL : Equiv.Perm (Fin (labelMax n))) (p : List (Color × Label n)) :
    List (EdgeAsg n ℓ) :=
  ((pathLabels p).zip p).filterMap fun s => labelStepAsg πL s.1 s.2

/-- **The short-output sectors**: the output `p` has at most `2q + 1` steps and is accepted by
Algorithm 3.9 for some register state with label register `π_L`. -/
def ShortStruct (ℓ q : ℕ) (πL : Equiv.Perm (Fin (labelMax n))) (p : List (Color × Label n)) :
    Prop :=
  p.length ≤ 2 * q + 1 ∧
    ∃ π : PermReg (regSize n ℓ), π none = πL ∧ VerAccept (nbLabel (toInput π)) q p

/-! ### The short branch: edge assignments and crossings -/

/-- `treeSize n = 2 * 2^n - 1`, in a form usable by `omega`. -/
private theorem wg_treeSize_eq (n : ℕ) : treeSize n = 2 * 2 ^ n - 1 := by
  unfold treeSize; rw [pow_succ]; ring_nf

/-- The heap index in `T₁`. -/
private theorem wg_loc_of_InT1 {v : SVert n} (h : v.InT1) : v.loc = v := by
  simp [SVert.loc, h]

/-- The heap index in `T₂`. -/
private theorem wg_loc_of_not_InT1 {v : SVert n} (h : ¬ v.InT1) : v.loc = v - treeSize n := by
  simp [SVert.loc, h]

/-- The heap index is below `treeSize n`. -/
private theorem wg_loc_lt (v : SVert n) : v.loc < treeSize n := by
  have := v.2
  by_cases h : v.InT1
  · rw [wg_loc_of_InT1 h]; exact h
  · rw [wg_loc_of_not_InT1 h]; simp only [SVert.InT1] at h; omega

/-- A vertex is determined by its tree and its heap index. -/
private theorem wg_ext {v w : SVert n} (h1 : v.InT1 ↔ w.InT1) (h2 : v.loc = w.loc) : v = w := by
  have hv := v.2
  have hw := w.2
  apply Fin.ext
  by_cases hv1 : v.InT1
  · have hw1 := h1.1 hv1
    rw [wg_loc_of_InT1 hv1, wg_loc_of_InT1 hw1] at h2
    exact h2
  · have hw1 : ¬ w.InT1 := fun h => hv1 (h1.2 h)
    rw [wg_loc_of_not_InT1 hv1, wg_loc_of_not_InT1 hw1] at h2
    simp only [SVert.InT1] at hv1 hw1
    omega

/-- `atLoc` stays in the same tree and has the requested heap index. -/
private theorem wg_atLoc (v : SVert n) {u : ℕ} (hu : u < treeSize n) :
    ((v.atLoc u).InT1 ↔ v.InT1) ∧ (v.atLoc u).loc = u := by
  by_cases h : v.InT1
  · have e : v.atLoc u = ⟨u, by omega⟩ := by simp [SVert.atLoc, hu, h]
    have h' : (v.atLoc u).InT1 := by rw [e]; exact hu
    refine ⟨iff_of_true h' h, ?_⟩
    rw [wg_loc_of_InT1 h', e]
  · have e : v.atLoc u = ⟨treeSize n + u, by omega⟩ := by simp [SVert.atLoc, hu, h]
    have h' : ¬ (v.atLoc u).InT1 := by rw [e]; simp [SVert.InT1]
    refine ⟨iff_of_false h' h, ?_⟩
    rw [wg_loc_of_not_InT1 h', e]
    simp

/-- `swapSide` flips the tree. -/
private theorem wg_swapSide_InT1 (v : SVert n) : v.swapSide.InT1 ↔ ¬ v.InT1 := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    rw [e]; simp only [SVert.InT1] at h ⊢; omega
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    rw [e]; simp only [SVert.InT1] at h ⊢; omega

/-- `swapSide` keeps the heap index. -/
private theorem wg_swapSide_loc (v : SVert n) : v.swapSide.loc = v.loc := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    have h' : ¬ v.swapSide.InT1 := by rw [wg_swapSide_InT1]; exact not_not.2 h
    rw [wg_loc_of_not_InT1 h', wg_loc_of_InT1 h, e]
    simp
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    have h' : v.swapSide.InT1 := by rw [wg_swapSide_InT1]; exact h
    rw [wg_loc_of_InT1 h', wg_loc_of_not_InT1 h, e]

/-- `swapSide` is an involution. -/
private theorem wg_swapSide_swapSide (v : SVert n) : v.swapSide.swapSide = v :=
  wg_ext (by rw [wg_swapSide_InT1, wg_swapSide_InT1, not_not])
    (by rw [wg_swapSide_loc, wg_swapSide_loc])

/-- `swapSide` keeps leaves. -/
private theorem wg_swapSide_IsLeaf (v : SVert n) : v.swapSide.IsLeaf ↔ v.IsLeaf := by
  simp only [SVert.IsLeaf, SVert.depth, wg_swapSide_loc]

/-- `swapSide` keeps the parent color. -/
private theorem wg_swapSide_parentColor (v : SVert n) :
    v.swapSide.parentColor = v.parentColor := by
  simp only [SVert.parentColor, wg_swapSide_loc]

/-- A vertex is not a leaf iff both of its children are in range. -/
private theorem wg_not_leaf_iff (v : SVert n) : ¬ v.IsLeaf ↔ 2 * v.loc + 2 < treeSize n := by
  have hl := wg_loc_lt v
  have ht := wg_treeSize_eq n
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
private theorem wg_locColor_left (u : ℕ) : locColor (2 * u + 1) = locColor u + 1 := by
  rw [locColor.eq_2]
  have h1 : 2 * u / 2 = u := by omega
  have h2 : 2 * u % 2 = 0 := by omega
  rw [h1, h2]
  simp

/-- The recursion of `locColor` at a right child. -/
private theorem wg_locColor_right (u : ℕ) : locColor (2 * u + 2) = locColor u + 2 := by
  rw [locColor.eq_2]
  have h1 : (2 * u + 1) / 2 = u := by omega
  have h2 : (2 * u + 1) % 2 = 1 := by omega
  rw [h1, h2]
  simp

/-- Arithmetic of the three colors. -/
private theorem wg_color_facts (x : Color) :
    x + 1 ≠ x ∧ x + 2 ≠ x ∧ x + 1 ≠ x + 2 := by
  revert x; decide

/-- The children of a non-leaf: same tree, heap index `2 loc + 1 + [right]`. -/
private theorem wg_child {v : SVert n} (hl : ¬ v.IsLeaf) (r : Bool) :
    ((v.child r).InT1 ↔ v.InT1) ∧ (v.child r).loc = 2 * v.loc + 1 + (if r then 1 else 0) := by
  have h := (wg_not_leaf_iff v).1 hl
  exact wg_atLoc v (by split_ifs <;> omega)

/-- The parent of a vertex: same tree, heap index `(loc − 1) / 2`. -/
private theorem wg_parent?_some {u v : SVert n} (hp : u.parent? = some v) :
    u.loc ≠ 0 ∧ (v.InT1 ↔ u.InT1) ∧ v.loc = (u.loc - 1) / 2 := by
  unfold SVert.parent? at hp
  split_ifs at hp with h
  have e := Option.some.inj hp
  subst e
  have hl := wg_loc_lt u
  exact ⟨h, wg_atLoc u (by omega)⟩

/-- Characterization of the parent. -/
private theorem wg_parent?_of {u v : SVert n} (h0 : u.loc ≠ 0) (h1 : v.InT1 ↔ u.InT1)
    (h2 : v.loc = (u.loc - 1) / 2) : u.parent? = some v := by
  unfold SVert.parent?
  have hl := wg_loc_lt u
  have ha := wg_atLoc u (u := (u.loc - 1) / 2) (by omega)
  simp only [h0, ↓reduceIte, Option.some.injEq]
  exact wg_ext (ha.1.trans h1.symm) (ha.2.trans h2.symm)

/-- **The child lemma**: the parent `v` of `u` is not a leaf, and its child of the parent color
of `u` is `u`. -/
private theorem wg_parent_some {u v : SVert n} (hp : u.parent? = some v) :
    ¬ v.IsLeaf ∧ v.child (decide (u.parentColor = v.parentColor + 2)) = u := by
  obtain ⟨h0, h1, h2⟩ := wg_parent?_some hp
  have hl := wg_loc_lt u
  have ht := wg_treeSize_eq n
  have hvl : ¬ v.IsLeaf := by
    rw [wg_not_leaf_iff]
    omega
  obtain ⟨-, -, c3⟩ := wg_color_facts v.parentColor
  refine ⟨hvl, ?_⟩
  rcases Nat.even_or_odd (u.loc - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hu : u.loc = 2 * v.loc + 1 := by omega
    have hc : u.parentColor = v.parentColor + 1 := by
      simp only [SVert.parentColor, hu, wg_locColor_left]
    rw [hc]
    have hch := wg_child hvl false
    simp only [c3, decide_false]
    exact wg_ext (hch.1.trans h1) (by rw [hch.2, hu]; simp)
  · have hu : u.loc = 2 * v.loc + 2 := by omega
    have hc : u.parentColor = v.parentColor + 2 := by
      simp only [SVert.parentColor, hu, wg_locColor_right]
    rw [hc]
    have hch := wg_child hvl true
    simp only [decide_true]
    exact wg_ext (hch.1.trans h1) (by rw [hch.2, hu]; simp)

/-- The parent of a child of a non-leaf is that vertex. -/
private theorem wg_child_parent? {v : SVert n} (hl : ¬ v.IsLeaf) (r : Bool) :
    (v.child r).parent? = some v := by
  obtain ⟨h1, hloc⟩ := wg_child hl r
  exact wg_parent?_of (by rw [hloc]; omega) h1.symm (by rw [hloc]; split_ifs <;> omega)

/-- A non-root vertex has a parent. -/
private theorem wg_exists_parent {u : SVert n} (h : ¬ u.IsRoot) : ∃ p, u.parent? = some p := by
  unfold SVert.IsRoot at h
  unfold SVert.parent?
  simp [h]

/-- A vertex with a parent is not a root. -/
private theorem wg_not_isRoot_of_parent? {u v : SVert n} (hp : u.parent? = some v) :
    ¬ u.IsRoot :=
  (wg_parent?_some hp).1

/-- A vertex without a parent is a root. -/
private theorem wg_isRoot_of_parent?_none {u : SVert n} (hp : u.parent? = none) : u.IsRoot := by
  by_contra h
  obtain ⟨p, hp'⟩ := wg_exists_parent h
  rw [hp] at hp'
  cases hp'

/-- Every vertex has depth at most `n`. -/
private theorem wg_depth_le (v : SVert n) : v.depth ≤ n := by
  have h := wg_loc_lt v
  have h2 : v.loc + 1 < 2 ^ (n + 1) := by
    have := Nat.one_le_two_pow (n := n + 1)
    unfold treeSize at h
    omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) h2)

/-- The parent is one level up. -/
private theorem wg_depth_parent {u v : SVert n} (hp : u.parent? = some v) :
    v.depth + 1 = u.depth := by
  obtain ⟨h0, -, h2⟩ := wg_parent?_some hp
  unfold SVert.depth
  rw [h2]
  have e : (u.loc - 1) / 2 + 1 = (u.loc + 1) / 2 := by omega
  rw [e, Nat.log_div_base]
  have : 1 ≤ Nat.log 2 (u.loc + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

/-- The trees are determined by the columns: `T₁` is columns `[0, n]`, `T₂` columns
`[n + 1, 2n + 1]`. -/
private theorem wg_InT1_iff_col (v : SVert n) : v.InT1 ↔ v.col ≤ n := by
  have := wg_depth_le v
  by_cases h : v.InT1
  · simp only [h, SVert.col, ↓reduceIte, true_iff]
    exact this
  · simp only [h, SVert.col, ↓reduceIte, false_iff]
    omega

/-- **Columns along a tree edge**: the parent is one column closer to the root of its tree. -/
private theorem wg_col_parent {u v : SVert n} (hp : u.parent? = some v) :
    (v.InT1 ↔ u.InT1) ∧ (u.InT1 → v.col + 1 = u.col) ∧ (¬ u.InT1 → v.col = u.col + 1) := by
  obtain ⟨-, h1, -⟩ := wg_parent?_some hp
  have hd := wg_depth_parent hp
  have hdu := wg_depth_le u
  refine ⟨h1, fun hu => ?_, fun hu => ?_⟩
  · have hv := h1.2 hu
    simp only [SVert.col, hu, hv, ↓reduceIte]
    omega
  · have hv : ¬ v.InT1 := fun h => hu (h1.1 h)
    simp only [SVert.col, hu, hv, ↓reduceIte]
    omega

/-- The columns of the leaves: `n` in `T₁`, `n + 1` in `T₂`. -/
private theorem wg_col_leaf {v : SVert n} (hl : v.IsLeaf) :
    (v.InT1 → v.col = n) ∧ (¬ v.InT1 → v.col = n + 1) := by
  unfold SVert.IsLeaf at hl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [SVert.col, h, ↓reduceIte, hl]
  · simp only [SVert.col, h, ↓reduceIte, hl]
    omega

/-- The roots are the entrance and the exit. -/
private theorem wg_eq_of_isRoot {v : SVert n} (h : v.IsRoot) :
    v = SVert.entrance ∨ v = SVert.exit := by
  unfold SVert.IsRoot at h
  have hv := v.2
  by_cases h1 : v.InT1
  · rw [wg_loc_of_InT1 h1] at h
    left
    exact Fin.ext h
  · rw [wg_loc_of_not_InT1 h1] at h
    simp only [SVert.InT1] at h1
    right
    apply Fin.ext
    simp only [SVert.exit]
    omega

/-- The entrance is in column `0`. -/
private theorem wg_col_entrance : (SVert.entrance : SVert n).col = 0 := by
  have := one_le_treeSize n
  have h1 : (SVert.entrance : SVert n).InT1 := by
    simp only [SVert.InT1, SVert.entrance]
    omega
  have h2 : (SVert.entrance : SVert n).loc = 0 := by rw [wg_loc_of_InT1 h1]; rfl
  unfold SVert.col SVert.depth
  simp only [h1, ↓reduceIte, h2]
  simp

/-- The exit is in column `2n + 1`. -/
private theorem wg_col_exit : (SVert.exit : SVert n).col = 2 * n + 1 := by
  have h1 : ¬ (SVert.exit : SVert n).InT1 := by
    simp [SVert.InT1, SVert.exit]
  have h2 : (SVert.exit : SVert n).loc = 0 := by
    rw [wg_loc_of_not_InT1 h1]
    simp [SVert.exit]
  unfold SVert.col SVert.depth
  simp only [h1, ↓reduceIte, h2]
  simp

/-- A tree class determined by a tail: its members are non-root vertices of the column and the
parent color of the tail, and the class color is that parent color. -/
private theorem wg_tailClass_some {v : SVert n} {b : EdgeClass ℓ}
    (h : tailClass n ℓ v = some b) :
    v ∈ edgeSet n ℓ b ∧ classColor b = v.parentColor ∧ ∀ w ∈ edgeSet n ℓ b,
      w.col = v.col ∧ w.parentColor = v.parentColor ∧ ¬ w.IsRoot := by
  unfold tailClass at h
  split_ifs at h with hc
  obtain ⟨hr, h1, h2⟩ := hc
  cases h
  refine ⟨?_, rfl, ?_⟩
  · simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hr, by omega, trivial⟩
  · intro w hw
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hwr, hwc, hwχ⟩ := hw
    exact ⟨by omega, hwχ, hwr⟩

/-- A non-root vertex without a tree class lies outside the middle columns. -/
private theorem wg_tailClass_none {v : SVert n} (h : tailClass n ℓ v = none)
    (hr : ¬ v.IsRoot) : v.col < n - ℓ ∨ n + ℓ < v.col := by
  unfold tailClass at h
  split_ifs at h with hc
  simp only [not_and, not_le] at hc
  by_cases h1 : n - ℓ ≤ v.col
  · exact Or.inr (hc hr h1)
  · exact Or.inl (by omega)

/-- Membership in a weld class. -/
private theorem wg_mem_weld {v : SVert n} {α : Color} :
    v ∈ edgeSet n ℓ (.inr α) ↔ v.InT1 ∧ v.IsLeaf ∧ v.parentColor ≠ α := by
  simp [edgeSet]

/-- `σ_b` keeps the class. -/
private theorem wg_permApply_mem (σe : EdgePerm n ℓ) {b : EdgeClass ℓ} {v : SVert n}
    (h : v ∈ edgeSet n ℓ b) : permApply σe b v ∈ edgeSet n ℓ b := by
  simp [permApply, h]

/-- `σ_b⁻¹` keeps the class. -/
private theorem wg_permApplyInv_mem (σe : EdgePerm n ℓ) {b : EdgeClass ℓ} {v : SVert n}
    (h : v ∈ edgeSet n ℓ b) : permApplyInv σe b v ∈ edgeSet n ℓ b := by
  simp [permApplyInv, h]

/-- The members of a tree class lie in the tree of the tail (the column fixes the tree). -/
private theorem wg_InT1_of_tailClass {v w : SVert n} {b : EdgeClass ℓ}
    (h : tailClass n ℓ v = some b) (hw : w ∈ edgeSet n ℓ b) : w.InT1 ↔ v.InT1 := by
  rw [wg_InT1_iff_col, wg_InT1_iff_col, ((wg_tailClass_some h).2.2 w hw).1]

/-- **Columns along a step** (C1): `Nb_σ(v, α)` is `v` itself only at a root (for the missing
color), and otherwise it lies in an adjacent column. -/
theorem col_nbSV (σe : EdgePerm n ℓ) (v : SVert n) (α : Color) :
    (nbSV σe v α = v ∧ v.IsRoot) ∨ (nbSV σe v α).col + 1 = v.col ∨
      (nbSV σe v α).col = v.col + 1 := by
  by_cases hα : α = v.parentColor
  · cases hp : v.parent? with
    | none =>
      left
      exact ⟨by simp [nbSV, hα, hp], wg_isRoot_of_parent?_none hp⟩
    | some p =>
      cases ht : tailClass n ℓ v with
      | none =>
        have e : nbSV σe v α = p := by simp [nbSV, hα, hp, ht]
        rw [e]
        obtain ⟨-, h2, h3⟩ := wg_col_parent hp
        by_cases h1 : v.InT1
        · exact Or.inr (Or.inl (h2 h1))
        · exact Or.inr (Or.inr (h3 h1))
      | some b =>
        obtain ⟨hv, -, hall⟩ := wg_tailClass_some ht
        have hw := wg_permApply_mem σe hv
        obtain ⟨hwc, -, hwr⟩ := hall _ hw
        obtain ⟨q, hq⟩ := wg_exists_parent hwr
        have e : nbSV σe v α = q := by simp [nbSV, hα, hp, ht, hq]
        rw [e]
        have hT := wg_InT1_of_tailClass ht hw
        obtain ⟨-, h2, h3⟩ := wg_col_parent hq
        by_cases h1 : v.InT1
        · exact Or.inr (Or.inl ((h2 (hT.2 h1)).trans hwc))
        · exact Or.inr (Or.inr ((h3 (fun h => h1 (hT.1 h))).trans (by rw [hwc])))
  · right
    by_cases hl : v.IsLeaf
    · by_cases h1 : v.InT1
      · have hv : v ∈ edgeSet n ℓ (.inr α) := wg_mem_weld.2 ⟨h1, hl, Ne.symm hα⟩
        obtain ⟨hw1, hwl, -⟩ := wg_mem_weld.1 (wg_permApply_mem σe hv)
        have e : nbSV σe v α = (permApply σe (.inr α) v).swapSide := by
          simp [nbSV, hα, hl, h1]
        rw [e, (wg_col_leaf ((wg_swapSide_IsLeaf _).2 hwl)).2
          (by rw [wg_swapSide_InT1, not_not]; exact hw1), (wg_col_leaf hl).1 h1]
        exact Or.inr rfl
      · have hv : v.swapSide ∈ edgeSet n ℓ (.inr α) :=
          wg_mem_weld.2 ⟨(wg_swapSide_InT1 v).2 h1, (wg_swapSide_IsLeaf v).2 hl,
            by rw [wg_swapSide_parentColor]; exact Ne.symm hα⟩
        obtain ⟨hw1, hwl, -⟩ := wg_mem_weld.1 (wg_permApplyInv_mem σe hv)
        have e : nbSV σe v α = permApplyInv σe (.inr α) v.swapSide := by
          simp [nbSV, hα, hl, h1]
        rw [e, (wg_col_leaf hwl).1 hw1, (wg_col_leaf hl).2 h1]
        exact Or.inl rfl
    · have hu := wg_child_parent? hl (decide (α = v.parentColor + 2))
      obtain ⟨hT, h2, h3⟩ := wg_col_parent hu
      cases ht : tailClass n ℓ (v.child (decide (α = v.parentColor + 2))) with
      | none =>
        have e : nbSV σe v α = v.child (decide (α = v.parentColor + 2)) := by
          simp [nbSV, hα, hl, ht]
        rw [e]
        by_cases h1 : v.InT1
        · exact Or.inr (h2 (hT.1 h1)).symm
        · exact Or.inl (h3 (fun h => h1 (hT.2 h))).symm
      | some b =>
        obtain ⟨hmem, -, hall⟩ := wg_tailClass_some ht
        have hw := wg_permApplyInv_mem σe hmem
        have hwc := (hall _ hw).1
        have hT' := wg_InT1_of_tailClass ht hw
        have e : nbSV σe v α = permApplyInv σe b (v.child (decide (α = v.parentColor + 2))) := by
          simp [nbSV, hα, hl, ht]
        rw [e, hwc]
        by_cases h1 : v.InT1
        · exact Or.inr (h2 (hT.1 h1)).symm
        · exact Or.inl (h3 (fun h => h1 (hT.2 h))).symm

/-- A non-root vertex moves under every color. -/
theorem nbSV_ne_of_not_isRoot (σe : EdgePerm n ℓ) {v : SVert n} (hr : ¬ v.IsRoot) (α : Color) :
    nbSV σe v α ≠ v := by
  intro h
  rcases col_nbSV σe v α with ⟨-, h'⟩ | h' | h'
  · exact hr h'
  · rw [h] at h'; omega
  · rw [h] at h'; omega

/-- A step goes up at most one column. -/
theorem col_nbSV_le (σe : EdgePerm n ℓ) (v : SVert n) (α : Color) :
    (nbSV σe v α).col ≤ v.col + 1 := by
  rcases col_nbSV σe v α with ⟨h, -⟩ | h | h
  · rw [h]; omega
  · omega
  · omega

/-- The point of a member of `E_b`. -/
private theorem wg_edgePt?_of_mem {b : EdgeClass ℓ} {v : SVert n} (h : v ∈ edgeSet n ℓ b) :
    edgePt? b v = some ((edgeEquiv n ℓ b).symm ⟨v, h⟩) := by
  simp [edgePt?, h]

/-- `mkAsg` on members of `E_b`. -/
private theorem wg_mkAsg_of_mem {b : EdgeClass ℓ} {inv : Bool} {u v : SVert n}
    (hu : u ∈ edgeSet n ℓ b) (hv : v ∈ edgeSet n ℓ b) :
    mkAsg b inv u v =
      some ⟨b, inv, (edgeEquiv n ℓ b).symm ⟨u, hu⟩, (edgeEquiv n ℓ b).symm ⟨v, hv⟩⟩ := by
  simp [mkAsg, wg_edgePt?_of_mem hu, wg_edgePt?_of_mem hv]

/-- Inversion of `mkAsg`. -/
private theorem wg_mkAsg_eq_some {b : EdgeClass ℓ} {inv : Bool} {u v : SVert n}
    {a : EdgeAsg n ℓ} (h : mkAsg b inv u v = some a) :
    ∃ (hu : u ∈ edgeSet n ℓ b) (hv : v ∈ edgeSet n ℓ b),
      a = ⟨b, inv, (edgeEquiv n ℓ b).symm ⟨u, hu⟩, (edgeEquiv n ℓ b).symm ⟨v, hv⟩⟩ := by
  by_cases hu : u ∈ edgeSet n ℓ b
  · by_cases hv : v ∈ edgeSet n ℓ b
    · rw [wg_mkAsg_of_mem hu hv] at h
      exact ⟨hu, hv, (Option.some.inj h).symm⟩
    · simp [mkAsg, edgePt?, hv] at h
  · simp [mkAsg, edgePt?, hu] at h

/-- A forward assignment holds when `σ_b(u) = v` for `σ = toInput π`. -/
private theorem wg_holdsP_fwd (π : PermReg (regSize n ℓ)) {b : EdgeClass ℓ} {u v : SVert n}
    (hu : u ∈ edgeSet n ℓ b) (hv : v ∈ edgeSet n ℓ b) (h : permApply (toInput π).2 b u = v) :
    (⟨b, false, (edgeEquiv n ℓ b).symm ⟨u, hu⟩, (edgeEquiv n ℓ b).symm ⟨v, hv⟩⟩ :
      EdgeAsg n ℓ).HoldsP π := by
  unfold EdgeAsg.HoldsP Query.permutationAnswer
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Equiv.eq_symm_apply]
  have h' : ((toInput π).2 b) ⟨u, hu⟩ = ⟨v, hv⟩ :=
    Subtype.ext (by simpa [permApply, hu] using h)
  rw [← h']
  simp [toInput, Equiv.permCongr_apply]

/-- An inverse assignment holds when `σ_b⁻¹(u) = v` for `σ = toInput π`. -/
private theorem wg_holdsP_inv (π : PermReg (regSize n ℓ)) {b : EdgeClass ℓ} {u v : SVert n}
    (hu : u ∈ edgeSet n ℓ b) (hv : v ∈ edgeSet n ℓ b) (h : permApplyInv (toInput π).2 b u = v) :
    (⟨b, true, (edgeEquiv n ℓ b).symm ⟨u, hu⟩, (edgeEquiv n ℓ b).symm ⟨v, hv⟩⟩ :
      EdgeAsg n ℓ).HoldsP π := by
  unfold EdgeAsg.HoldsP Query.permutationAnswer
  simp only [↓reduceIte]
  rw [Equiv.symm_apply_eq]
  have h' : ((toInput π).2 b).symm ⟨u, hu⟩ = ⟨v, hv⟩ :=
    Subtype.ext (by simpa [permApplyInv, hu] using h)
  rw [Equiv.symm_apply_eq] at h'
  rw [h']
  simp [toInput, Equiv.permCongr_apply]

/-- A recorded forward assignment `D_b(e(u)) = e(v)` is the recorded edge from `u` to the head
of `v`. -/
private theorem wg_recEdge_fwd {D : DbReg (regSize n ℓ)} {b : EdgeClass ℓ} {u v : SVert n}
    (hu : u ∈ edgeSet n ℓ b) (hv : v ∈ edgeSet n ℓ b)
    (h : (⟨b, false, (edgeEquiv n ℓ b).symm ⟨u, hu⟩, (edgeEquiv n ℓ b).symm ⟨v, hv⟩⟩ :
      EdgeAsg n ℓ).HoldsD D) :
    RecEdge D u (edgeHead v (classColor b)) := by
  refine ⟨b, (edgeEquiv n ℓ b).symm ⟨u, hu⟩, (edgeEquiv n ℓ b).symm ⟨v, hv⟩, ?_, by simp,
    by simp⟩
  simpa [EdgeAsg.HoldsD] using h

/-- A recorded inverse assignment `D_b⁻¹(e(u)) = e(v)` is the recorded edge from `v` to the head
of `u`. -/
private theorem wg_recEdge_inv {D : DbReg (regSize n ℓ)} {b : EdgeClass ℓ} {u v : SVert n}
    (hu : u ∈ edgeSet n ℓ b) (hv : v ∈ edgeSet n ℓ b)
    (h : (⟨b, true, (edgeEquiv n ℓ b).symm ⟨u, hu⟩, (edgeEquiv n ℓ b).symm ⟨v, hv⟩⟩ :
      EdgeAsg n ℓ).HoldsD D) :
    RecEdge D v (edgeHead u (classColor b)) := by
  refine ⟨b, (edgeEquiv n ℓ b).symm ⟨v, hv⟩, (edgeEquiv n ℓ b).symm ⟨u, hu⟩, ?_, by simp,
    by simp⟩
  simpa [EdgeAsg.HoldsD] using h

/-- The head of a tree edge is the parent of its tail. -/
private theorem wg_edgeHead_tree (t : SVert n) :
    edgeHead t t.parentColor = (t.parent?).getD t := by
  simp [edgeHead]

/-- The head of a weld edge is the partner leaf. -/
private theorem wg_edgeHead_weld {t : SVert n} {α : Color} (h : t.parentColor ≠ α) :
    edgeHead t α = t.swapSide := by
  simp [edgeHead, Ne.symm h]

/-- **The P-side of a step**: if `σ = toInput π` realizes the step `Nb_σ(a, α) = t`, then the
edge assignment of the step holds for `π`. -/
theorem stepAsg_holdsP (π : PermReg (regSize n ℓ)) {a t : SVert n} {α : Color}
    {asg : EdgeAsg n ℓ} (ht : nbSV (toInput π).2 a α = t) (hs : stepAsg a α t = some asg) :
    asg.HoldsP π := by
  by_cases hα : α = a.parentColor
  · subst hα
    cases hp : a.parent? with
    | none => simp [stepAsg, hp] at hs
    | some p =>
      cases htc : tailClass n ℓ a with
      | none => simp [stepAsg, hp, htc] at hs
      | some b =>
        obtain ⟨hv, -, hall⟩ := wg_tailClass_some htc
        have hw := wg_permApply_mem (toInput π).2 hv
        obtain ⟨-, hwχ, hwr⟩ := hall _ hw
        obtain ⟨q, hq⟩ := wg_exists_parent hwr
        have e : nbSV (toInput π).2 a a.parentColor = q := by simp [nbSV, hp, htc, hq]
        rw [e] at ht
        subst ht
        have hch := (wg_parent_some hq).2
        rw [hwχ] at hch
        have hs' : mkAsg b false a (permApply (toInput π).2 b a) = some asg := by
          simpa [stepAsg, hp, htc, hch] using hs
        obtain ⟨hu, hw', rfl⟩ := wg_mkAsg_eq_some hs'
        exact wg_holdsP_fwd π hu hw' rfl
  · by_cases hl : a.IsLeaf
    · by_cases h1 : a.InT1
      · have hs' : mkAsg (.inr α) false a t.swapSide = some asg := by
          simpa [stepAsg, hα, hl, h1] using hs
        obtain ⟨hu, hv, rfl⟩ := wg_mkAsg_eq_some hs'
        apply wg_holdsP_fwd π hu hv
        have e : nbSV (toInput π).2 a α = (permApply (toInput π).2 (.inr α) a).swapSide := by
          simp [nbSV, hα, hl, h1]
        rw [← ht, e, wg_swapSide_swapSide]
      · have hs' : mkAsg (.inr α) true a.swapSide t = some asg := by
          simpa [stepAsg, hα, hl, h1] using hs
        obtain ⟨hu, hv, rfl⟩ := wg_mkAsg_eq_some hs'
        apply wg_holdsP_inv π hu hv
        rw [← ht]
        simp [nbSV, hα, hl, h1]
    · obtain ⟨u, hu⟩ : ∃ u, u = a.child (decide (α = a.parentColor + 2)) := ⟨_, rfl⟩
      cases htc : tailClass n ℓ u with
      | none => simp [stepAsg, hα, hl, ← hu, htc] at hs
      | some b =>
        have hs' : mkAsg b true u t = some asg := by
          simpa [stepAsg, hα, hl, ← hu, htc] using hs
        obtain ⟨hu', hv, rfl⟩ := wg_mkAsg_eq_some hs'
        apply wg_holdsP_inv π hu' hv
        rw [← ht]
        simp [nbSV, hα, hl, ← hu, htc]

/-- **The D-side of a step** (C2 and C3): a step `Nb_σ(a, α) = t ≠ a` between columns in
`[n − ℓ − 1, n + ℓ + 1]` is along a permuted edge, so it has an edge assignment, and a recorded
assignment is a recorded edge between `a` and `t`. -/
theorem exists_stepAsg_recEdge (σe : EdgePerm n ℓ) {a t : SVert n} {α : Color}
    (ht : nbSV σe a α = t) (hat : a ≠ t)
    (ha1 : n - ℓ - 1 ≤ a.col) (ha2 : a.col ≤ n + ℓ + 1)
    (ht1 : n - ℓ - 1 ≤ t.col) (ht2 : t.col ≤ n + ℓ + 1) :
    ∃ asg, stepAsg a α t = some asg ∧
      ∀ D : DbReg (regSize n ℓ), asg.HoldsD D → RecEdge D a t ∨ RecEdge D t a := by
  by_cases hα : α = a.parentColor
  · subst hα
    cases hp : a.parent? with
    | none =>
      exfalso
      apply hat
      rw [← ht]
      simp [nbSV, hp]
    | some p =>
      cases htc : tailClass n ℓ a with
      | none =>
        exfalso
        have e : nbSV σe a a.parentColor = p := by simp [nbSV, hp, htc]
        rw [e] at ht
        subst ht
        have hcol := wg_tailClass_none htc (wg_not_isRoot_of_parent? hp)
        obtain ⟨-, h2, h3⟩ := wg_col_parent hp
        have hT := wg_InT1_iff_col a
        by_cases h1 : a.InT1
        · have := h2 h1
          have := hT.1 h1
          omega
        · have := h3 h1
          have : ¬ a.col ≤ n := fun h => h1 (hT.2 h)
          omega
      | some b =>
        obtain ⟨hv, hcc, hall⟩ := wg_tailClass_some htc
        have hw := wg_permApply_mem σe hv
        obtain ⟨-, hwχ, hwr⟩ := hall _ hw
        obtain ⟨q, hq⟩ := wg_exists_parent hwr
        have e : nbSV σe a a.parentColor = q := by simp [nbSV, hp, htc, hq]
        rw [e] at ht
        subst ht
        have hch := (wg_parent_some hq).2
        rw [hwχ] at hch
        refine ⟨⟨b, false, (edgeEquiv n ℓ b).symm ⟨a, hv⟩, (edgeEquiv n ℓ b).symm ⟨_, hw⟩⟩, ?_,
          fun D hD => Or.inl ?_⟩
        · rw [← wg_mkAsg_of_mem hv hw]
          simp [stepAsg, hp, htc, hch]
        · have := wg_recEdge_fwd hv hw hD
          rwa [hcc, ← hwχ, wg_edgeHead_tree, hq, Option.getD_some] at this
  · by_cases hl : a.IsLeaf
    · by_cases h1 : a.InT1
      · have hv : a ∈ edgeSet n ℓ (.inr α) := wg_mem_weld.2 ⟨h1, hl, Ne.symm hα⟩
        have e : nbSV σe a α = (permApply σe (.inr α) a).swapSide := by
          simp [nbSV, hα, hl, h1]
        have hw := wg_permApply_mem σe hv
        have hts : t.swapSide = permApply σe (.inr α) a := by
          rw [← ht, e, wg_swapSide_swapSide]
        rw [← hts] at hw
        refine ⟨⟨.inr α, false, (edgeEquiv n ℓ _).symm ⟨a, hv⟩,
          (edgeEquiv n ℓ _).symm ⟨_, hw⟩⟩, ?_, fun D hD => Or.inl ?_⟩
        · rw [← wg_mkAsg_of_mem hv hw]
          simp [stepAsg, hα, hl, h1]
        · have := wg_recEdge_fwd hv hw hD
          rwa [show classColor (.inr α : EdgeClass ℓ) = α from rfl,
            wg_edgeHead_weld (wg_mem_weld.1 hw).2.2, wg_swapSide_swapSide] at this
      · have hv : a.swapSide ∈ edgeSet n ℓ (.inr α) :=
          wg_mem_weld.2 ⟨(wg_swapSide_InT1 a).2 h1, (wg_swapSide_IsLeaf a).2 hl,
            by rw [wg_swapSide_parentColor]; exact Ne.symm hα⟩
        have e : nbSV σe a α = permApplyInv σe (.inr α) a.swapSide := by
          simp [nbSV, hα, hl, h1]
        have hw : t ∈ edgeSet n ℓ (.inr α) := by
          rw [← ht, e]
          exact wg_permApplyInv_mem σe hv
        refine ⟨⟨.inr α, true, (edgeEquiv n ℓ _).symm ⟨_, hv⟩,
          (edgeEquiv n ℓ _).symm ⟨t, hw⟩⟩, ?_, fun D hD => Or.inr ?_⟩
        · rw [← wg_mkAsg_of_mem hv hw]
          simp [stepAsg, hα, hl, h1]
        · have := wg_recEdge_inv hv hw hD
          rwa [show classColor (.inr α : EdgeClass ℓ) = α from rfl,
            wg_edgeHead_weld (wg_mem_weld.1 hv).2.2, wg_swapSide_swapSide] at this
    · obtain ⟨u, hu⟩ : ∃ u, u = a.child (decide (α = a.parentColor + 2)) := ⟨_, rfl⟩
      have hup : u.parent? = some a := by
        rw [hu]
        exact wg_child_parent? hl _
      cases htc : tailClass n ℓ u with
      | none =>
        exfalso
        have e : nbSV σe a α = u := by simp [nbSV, hα, hl, ← hu, htc]
        rw [e] at ht
        subst ht
        have hcol := wg_tailClass_none htc (wg_not_isRoot_of_parent? hup)
        obtain ⟨-, h2, h3⟩ := wg_col_parent hup
        have hT := wg_InT1_iff_col u
        by_cases h1 : u.InT1
        · have := h2 h1
          have := hT.1 h1
          omega
        · have := h3 h1
          have : ¬ u.col ≤ n := fun h => h1 (hT.2 h)
          omega
      | some b =>
        obtain ⟨hv, hcc, -⟩ := wg_tailClass_some htc
        have e : nbSV σe a α = permApplyInv σe b u := by simp [nbSV, hα, hl, ← hu, htc]
        have hw : t ∈ edgeSet n ℓ b := by
          rw [← ht, e]
          exact wg_permApplyInv_mem σe hv
        refine ⟨⟨b, true, (edgeEquiv n ℓ b).symm ⟨u, hv⟩, (edgeEquiv n ℓ b).symm ⟨t, hw⟩⟩, ?_,
          fun D hD => Or.inr ?_⟩
        · rw [← wg_mkAsg_of_mem hv hw]
          simp [stepAsg, hα, hl, ← hu, htc]
        · have := wg_recEdge_inv hv hw hD
          rwa [hcc, wg_edgeHead_tree, hup, Option.getD_some] at this

/-- For `n ≥ 2` every structural index is a label, and it is read back. -/
private theorem wg_labelSV?_svLabel (hn : 2 ≤ n) (s : SVert n) :
    labelSV? (svLabel s) = some s := by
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

/-- The entrance label `0` is the label of the entrance, for every `π_L`. -/
theorem labelVert?_zero (πL : Equiv.Perm (Fin (labelMax n))) :
    labelVert? πL 0 = some SVert.entrance := by
  have := one_le_treeSize n
  unfold labelVert?
  rw [labelPermOf_symm_zero]
  have h2 : 0 < 2 * treeSize n := by omega
  simp [labelSV?, SVert.entrance, h2]

/-- Two labels of the same vertex are equal. -/
theorem eq_of_labelVert? {πL : Equiv.Perm (Fin (labelMax n))} {z z' : Label n} {a : SVert n}
    (h : labelVert? πL z = some a) (h' : labelVert? πL z' = some a) : z = z' := by
  unfold labelVert? at h h'
  exact (labelPermOf πL).1.symm.injective
    ((svLabel_of_labelSV? h).symm.trans (svLabel_of_labelSV? h'))

/-- **The oracle on vertex labels**: for `n ≥ 2`, the answer `F_σ(z, α)` at the label `z` of the
vertex `a` is the label of `Nb_σ(a, α)`. -/
theorem labelVert?_nbLabel (hn : 2 ≤ n) (π : PermReg (regSize n ℓ)) {z : Label n}
    {a : SVert n} (α : Color) (h : labelVert? (π none) z = some a) :
    labelVert? (π none) (nbLabel (toInput π) z α) = some (nbSV (toInput π).2 a α) := by
  unfold labelVert? at h ⊢
  have e1 : (labelPermOf (π none)).1.symm (nbLabel (toInput π) z α) =
      nbIdx (toInput π).2 ((labelPermOf (π none)).1.symm z) α :=
    Equiv.symm_apply_apply _ _
  have e2 : nbIdx (toInput π).2 ((labelPermOf (π none)).1.symm z) α =
      svLabel (nbSV (toInput π).2 a α) := by
    simp [nbIdx, h]
  rw [e1, e2]
  exact wg_labelSV?_svLabel hn _

/-- The labels and colors of an output as sequences: `z₀ = 0`, `z_m = endLabel p`, the steps
`(z_k, (α_{k+1}, z_{k+1}))` are those of `ShortTest`, and distinct labels have distinct indices. -/
private theorem wg_path_seq (p : List (Color × Label n)) (hnd : (0 :: p.map Prod.snd).Nodup) :
    ∃ (z : ℕ → Label n) (α : ℕ → Color), z 0 = 0 ∧ z p.length = endLabel p ∧
      (∀ k < p.length, (z k, (α k, z (k + 1))) ∈ (pathLabels p).zip p) ∧
      ∀ i j, i ≤ p.length → j ≤ p.length → z i = z j → i = j := by
  have hl : (pathLabels p).length = p.length + 1 := by simp [pathLabels]
  refine ⟨fun k => (pathLabels p).getD k 0, fun k => (p.getD k (0, 0)).1, by simp [pathLabels],
    ?_, ?_, ?_⟩
  · simp only [endLabel]
    rw [List.getLast_eq_getElem, List.getD_eq_getElem _ _ (by omega)]
    simp [pathLabels]
  · intro k hk
    have hlen : k < ((pathLabels p).zip p).length := by simp [pathLabels]; omega
    have := List.getElem_mem hlen
    rw [List.getElem_zip] at this
    convert this using 1
    simp only [List.getD_eq_getElem _ _ (show k < (pathLabels p).length by omega),
      List.getD_eq_getElem _ _ (show k + 1 < (pathLabels p).length by omega),
      List.getD_eq_getElem _ _ hk]
    simp [pathLabels]
  · intro i j hi hj h
    simp only at h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact (List.Nodup.getElem_inj_iff hnd).1 h

/-- **The discrete intermediate value argument**: a sequence of columns going from at most `lo`
to at least `hi > lo`, up at most one column per step, has a window `[i, j]` from `lo` to `hi`
staying in `[lo, hi]`. -/
theorem exists_col_window (c : ℕ → ℕ) {m lo hi : ℕ} (hlh : lo < hi) (h0 : c 0 ≤ lo)
    (hm : hi ≤ c m) (hstep : ∀ k < m, c (k + 1) ≤ c k + 1) :
    ∃ i j, i < j ∧ j ≤ m ∧ c i = lo ∧ c j = hi ∧ ∀ k, i ≤ k → k ≤ j → lo ≤ c k ∧ c k ≤ hi := by
  have key : ∀ k ≤ m, (∃ i j, i < j ∧ j ≤ k ∧ c i = lo ∧ c j = hi ∧
        ∀ t, i ≤ t → t ≤ j → lo ≤ c t ∧ c t ≤ hi) ∨ c k < lo ∨
      (∃ i ≤ k, c i = lo ∧ ∀ t, i ≤ t → t ≤ k → lo ≤ c t ∧ c t < hi) := by
    intro k
    induction k with
    | zero =>
      intro _
      rcases Nat.lt_or_ge (c 0) lo with h | h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨0, le_rfl, by omega, fun t h1 h2 => ?_⟩)
        have : t = 0 := by omega
        subst this
        omega
    | succ k ih =>
      intro hk
      have hs := hstep k (by omega)
      rcases ih (by omega) with ⟨i, j, hij, hjk, hci, hcj, hw⟩ | hlt | ⟨i, hik, hci, hw⟩
      · exact Or.inl ⟨i, j, hij, by omega, hci, hcj, hw⟩
      · rcases Nat.lt_or_ge (c (k + 1)) lo with h | h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨k + 1, le_rfl, by omega, fun t h1 h2 => ?_⟩)
          have : t = k + 1 := by omega
          subst this
          omega
      · have hck := hw k hik le_rfl
        rcases Nat.lt_or_ge (c (k + 1)) lo with h | h
        · exact Or.inr (Or.inl h)
        · rcases Nat.lt_or_ge (c (k + 1)) hi with h' | h'
          · refine Or.inr (Or.inr ⟨i, by omega, hci, fun t h1 h2 => ?_⟩)
            rcases Nat.lt_or_ge t (k + 1) with h3 | h3
            · exact hw t h1 (by omega)
            · have : t = k + 1 := by omega
              subst this
              exact ⟨h, h'⟩
          · refine Or.inl ⟨i, k + 1, by omega, le_rfl, hci, by omega, fun t h1 h2 => ?_⟩
            rcases Nat.lt_or_ge t (k + 1) with h3 | h3
            · have := hw t h1 (by omega)
              omega
            · have : t = k + 1 := by omega
              subst this
              omega
  rcases key m le_rfl with ⟨i, j, hij, hjm, hci, hcj, hw⟩ | hlt | ⟨i, him, -, hw⟩
  · exact ⟨i, j, hij, hjm, hci, hcj, hw⟩
  · omega
  · have := hw m him le_rfl
    omega

/-- A chain of adjacencies gives reachability. -/
private theorem wg_reachable_of_chain {V : Type*} {G : SimpleGraph V} (v : ℕ → V) {i j : ℕ}
    (hij : i ≤ j) (h : ∀ k, i ≤ k → k < j → G.Adj (v k) (v (k + 1))) :
    G.Reachable (v i) (v j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    exact (ih (fun k h1 h2 => h k h1 (by omega))).trans
      (h (i + d) (by omega) (by omega)).reachable

/-- **The window of an accepted short output**: along the vertex sequence `v` of the output,
there are indices `i < j` with `v_i` in column `n − ℓ − 1` and `v_j` in column `n + ℓ + 1` such
that every step from `i` to `j` has an edge assignment in `shortAsg`, whose record is an edge of
the recorded graph. -/
theorem exists_crossing_window (hn : 2 ≤ n) (hℓn : ℓ + 1 ≤ n) {q : ℕ}
    {πL : Equiv.Perm (Fin (labelMax n))} {p : List (Color × Label n)}
    (hS : ShortStruct ℓ q πL p) :
    ∃ (v : ℕ → SVert n) (i j : ℕ), i < j ∧ (v i).col = n - ℓ - 1 ∧ (v j).col = n + ℓ + 1 ∧
      ∀ k, i ≤ k → k < j → ∃ asg ∈ shortAsg (ℓ := ℓ) πL p,
        ∀ D : DbReg (regSize n ℓ), asg.HoldsD D → (recGraph D).Adj (v k) (v (k + 1)) := by
  obtain ⟨hlen, π, hπ, hacc⟩ := hS
  subst hπ
  obtain ⟨⟨hne, hnd⟩, hshort, -⟩ := hacc
  obtain ⟨hTa, hTb⟩ := hshort hlen
  obtain ⟨z, α, hz0, hzend, hzs, hzinj⟩ := wg_path_seq p hnd
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → SVert n,
      ∀ k, v k = (labelVert? (π none) (z k)).getD SVert.entrance := ⟨_, fun _ => rfl⟩
  have hF : ∀ k < p.length, nbLabel (toInput π) (z k) (α k) = z (k + 1) :=
    fun k hk => by
      have h := hTa _ (hzs k hk)
      dsimp only at h
      exact h
  have hv : ∀ k ≤ p.length, labelVert? (π none) (z k) = some (v k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hvdef, hz0, labelVert?_zero]
      rfl
    | succ k ih =>
      intro hk
      have h1 := labelVert?_nbLabel hn π (α k) (ih (by omega))
      rw [hF k (by omega)] at h1
      rw [hvdef, h1]
      rfl
  have hvs : ∀ k < p.length, nbSV (toInput π).2 (v k) (α k) = v (k + 1) := by
    intro k hk
    have h1 := labelVert?_nbLabel hn π (α k) (hv k (by omega))
    rw [hF k hk, hv (k + 1) hk] at h1
    exact (Option.some.inj h1).symm
  have hvinj : ∀ i j, i ≤ p.length → j ≤ p.length → v i = v j → i = j := by
    intro i j hi hj h
    apply hzinj i j hi hj
    have h1 := hv i hi
    rw [h] at h1
    exact eq_of_labelVert? h1 (hv j hj)
  have hm1 : 0 < p.length := List.length_pos_of_ne_nil fun h => hne (by simp [h])
  have hv0 : v 0 = SVert.entrance := by
    have h1 := hv 0 (Nat.zero_le _)
    rw [hz0, labelVert?_zero] at h1
    exact (Option.some.inj h1).symm
  -- the last vertex is a root: a non-root vertex moves under all three colors
  have hroot : (v p.length).IsRoot := by
    by_contra hr
    have hall : ∀ β, nbLabel (toInput π) (endLabel p) β ≠ endLabel p := by
      intro β hβ
      rw [← hzend] at hβ
      have h1 := labelVert?_nbLabel hn π β (hv p.length le_rfl)
      rw [hβ, hv p.length le_rfl] at h1
      exact nbSV_ne_of_not_isRoot _ hr β (Option.some.inj h1).symm
    rw [Finset.filter_true_of_mem (fun β _ => hall β)] at hTb
    simp at hTb
  -- and it is not the entrance, so it is the exit
  have hvm : v p.length = SVert.exit := by
    rcases wg_eq_of_isRoot hroot with h | h
    · exfalso
      have := hvinj p.length 0 le_rfl (Nat.zero_le _) (h.trans hv0.symm)
      omega
    · exact h
  obtain ⟨i, j, hij, hjm, hci, hcj, hw⟩ := exists_col_window (fun k => (v k).col)
    (m := p.length) (lo := n - ℓ - 1) (hi := n + ℓ + 1) (by omega)
    (by simp only [hv0, wg_col_entrance]; omega) (by simp only [hvm, wg_col_exit]; omega)
    (fun k hk => by rw [← hvs k hk]; exact col_nbSV_le _ _ _)
  refine ⟨v, i, j, hij, hci, hcj, fun k hik hkj => ?_⟩
  have hk1 := hw k hik (by omega)
  have hk2 := hw (k + 1) (by omega) (by omega)
  have hne' : v k ≠ v (k + 1) := fun h => by
    have := hvinj k (k + 1) (by omega) (by omega) h
    omega
  obtain ⟨asg, hs, hrec⟩ := exists_stepAsg_recEdge (toInput π).2 (hvs k (by omega)) hne'
    hk1.1 hk1.2 hk2.1 hk2.2
  refine ⟨asg, ?_, fun D hD => (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne', hrec D hD⟩⟩
  rw [shortAsg, List.mem_filterMap]
  refine ⟨_, hzs k (by omega), ?_⟩
  simp only [labelStepAsg, hv k (by omega), hv (k + 1) (by omega)]
  exact hs

/-- An accepted short output passes all its edge assignments. -/
theorem holdsP_of_shortAccept (hn : 2 ≤ n) (q : ℕ) (π : PermReg (regSize n ℓ))
    {p : List (Color × Label n)} (hp : p.length ≤ 2 * q + 1)
    (hacc : VerAccept (nbLabel (toInput π)) q p) :
    ∀ a ∈ shortAsg (ℓ := ℓ) (π none) p, a.HoldsP π := by
  intro a ha
  obtain ⟨⟨z, β, z'⟩, hs, hsa⟩ := List.mem_filterMap.1 ha
  have hF := (hacc.2.1 hp).1 _ hs
  dsimp only at hF hsa
  cases h1 : labelVert? (π none) z with
  | none => simp [labelStepAsg, h1] at hsa
  | some x =>
    cases h2 : labelVert? (π none) z' with
    | none => simp [labelStepAsg, h1, h2] at hsa
    | some y =>
      simp only [labelStepAsg, h1, h2] at hsa
      have h3 := labelVert?_nbLabel hn π β h1
      rw [hF, h2] at h3
      exact stepAsg_holdsP π (Option.some.inj h3).symm hsa

/-- **Recorded assignments of an accepted short output give a crossing.** -/
theorem hasCrossing_of_holdsD (hn : 2 ≤ n) (hℓn : ℓ + 1 ≤ n) (q : ℕ)
    (πL : Equiv.Perm (Fin (labelMax n))) {p : List (Color × Label n)}
    (hS : ShortStruct ℓ q πL p) (D : DbReg (regSize n ℓ))
    (hD : ∀ a ∈ shortAsg (ℓ := ℓ) πL p, a.HoldsD D) : HasCrossing D := by
  obtain ⟨v, i, j, hij, hi, hj, hstep⟩ := exists_crossing_window hn hℓn hS
  refine ⟨v i, v j, hi, hj, wg_reachable_of_chain v hij.le fun k h1 h2 => ?_⟩
  obtain ⟨asg, hmem, hadj⟩ := hstep k h1 h2
  exact hadj D (hD asg hmem)

/-- An accepted short output has an edge assignment (it crosses the permuted middle). -/
theorem shortAsg_ne_nil (hn : 2 ≤ n) (hℓn : ℓ + 1 ≤ n) (q : ℕ)
    (πL : Equiv.Perm (Fin (labelMax n))) {p : List (Color × Label n)}
    (hS : ShortStruct ℓ q πL p) : shortAsg (ℓ := ℓ) πL p ≠ [] := by
  obtain ⟨v, i, j, hij, -, -, hstep⟩ := exists_crossing_window hn hℓn hS
  obtain ⟨asg, hmem, -⟩ := hstep i le_rfl hij
  exact List.ne_nil_of_mem hmem

/-- At most one edge assignment per step. -/
theorem length_shortAsg_le (πL : Equiv.Perm (Fin (labelMax n))) (p : List (Color × Label n)) :
    (shortAsg (ℓ := ℓ) πL p).length ≤ p.length := by
  unfold shortAsg
  exact (List.length_filterMap_le _ _).trans (by rw [List.length_zip]; exact min_le_right _ _)

/-! ### Purification, the label split and the two branches -/

/-- Every amplitude of the uniform permutation state has squared modulus `1/|PermReg s|`. -/
theorem normSq_uniformP {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ → ℕ) (π : PermReg s) :
    Complex.normSq (uniformP s π) = 1 / (Fintype.card (PermReg s) : ℝ) := by
  have hamp (j : κ) : ((s j).factorial : ℝ) *
      ConsistentState.amplitude (Database.empty : Database (s j)) ^ 2 = 1 := by
    simpa using ConsistentState.factorial_mul_amplitude_sq (Database.empty : Database (s j))
  change Complex.normSq (∏ j, ConsistentState.vector Database.empty (π j)) = _
  simp only [map_prod, ConsistentState.vector_empty_apply, Complex.normSq_ofReal, Fintype.card_pi,
    Fintype.card_perm, Fintype.card_fin, Nat.cast_prod]
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun j _ => by positivity), ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by rw [← hamp j]; ring

/-- **Purification**: the average over `D_prod` of a success probability is the
squared norm of the projection of the purified standard run onto the successful
(basis state, register state) pairs. -/
theorem avgWordSuccessProb_Dprod (A : QAlg (Query n) (Word n) O W) (q : ℕ)
    (G : WTInput n ℓ → O → Prop) [∀ σ, DecidablePred (G σ)] :
    avgWordSuccessProb (Dprod n ℓ) A q oracleInput G =
      ‖diagProj (fun p : QB n W × PermReg (regSize n ℓ) => G (toInput p.2) (A.readout p.1))
        (stdRun A q)‖ ^ 2 := by
  have hcard : Fintype.card (WTInput n ℓ) = Fintype.card (PermReg (regSize n ℓ)) :=
    (Fintype.card_of_bijective toInput_bijective).symm
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  unfold avgWordSuccessProb Dprod wordSuccessProb
  simp only [FinDist.uniform_mass, goodProb_eq_sum_ite]
  rw [← toInput_bijective.sum_comp]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diagProj_apply, stdRun_apply]
  by_cases h : G (toInput π) (A.readout x)
  · simp only [h, ite_true]
    rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_uniformP, hcard]
  · simp only [h, ite_false, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]

/-- **`I_P` commutes with relabeling the workspace.** -/
theorem prodIso_linearLift_workspace {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ → ℕ)
    {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (ψ : EuclideanSpace ℂ (X × PermReg s)) :
    prodIso s Y (Query.linearLift (Equiv.prodCongr e (Equiv.refl (PermReg s))) ψ) =
      Query.linearLift (Equiv.prodCongr e (Equiv.refl (DbReg s))) (prodIso s X ψ) := by
  ext p
  rfl

/-- The uniform state `⨂_j |T_⊥⟩` of the permutation registers is a unit vector. -/
theorem norm_uniformP {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ → ℕ) :
    ‖uniformP s‖ = 1 := by
  have h : ‖uniformP s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformP, norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun j σ => ‖ConsistentState.vector (N := s j) Database.empty σ‖ ^ 2)]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← EuclideanSpace.norm_sq_eq, ConsistentState.vector_norm, one_pow]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- The state after `t` word-XOR queries has squared norm `1`. -/
theorem sum_norm_sq_wordState {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : QAlg ι (Hot κ) O W) (x : ι → Hot κ) (t : ℕ) :
    ∑ b, ‖wordState A x t b‖ ^ 2 = 1 := by
  have h : IsQState (wordState A x t) := by
    induction t with
    | zero => exact IsQState.mulVec (A.step_unitary 0) A.init_isQState
    | succ t ih =>
      exact IsQState.mulVec (A.step_unitary (t + 1))
        (IsQState.mulVec (wordOracleMat_mem_unitaryGroup x) ih)
  simpa only [IsQState, qNormSq, Complex.sq_norm] using h

/-- **The purified run is a unit vector.** -/
theorem norm_stdRun (A : QAlg (Query n) (Word n) O W) (q : ℕ) :
    ‖stdRun (ℓ := ℓ) A q‖ = 1 := by
  have h : ‖stdRun (ℓ := ℓ) A q‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [stdRun_apply, norm_mul, mul_pow, ← Finset.mul_sum, sum_norm_sq_wordState, mul_one]
    rw [← EuclideanSpace.norm_sq_eq, norm_uniformP, one_pow]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- The register sizes of the edge registers (all registers but the label register). -/
abbrev eSize (n ℓ : ℕ) : {j : Reg ℓ // j ≠ none} → ℕ := fun j => regSize n ℓ j.1

/-- **The label register moved into the control**: `|x⟩|π⟩ ↦ |(x, π_L), ()⟩|π_edge⟩`. -/
def labelCtrl (n ℓ : ℕ) (W : Type) [Fintype W] [DecidableEq W] :
    QB n W × PermReg (regSize n ℓ) ≃
      ((QB n W × Equiv.Perm (Fin (labelMax n))) × Unit) × PermReg (eSize n ℓ) :=
  (splitPW (regSize n ℓ) (QB n W) none).trans ((restInP (regSize n ℓ) (QB n W) none).trans
    (Equiv.prodCongr (Equiv.prodPUnit _).symm (Equiv.refl _)))

/-- The databases of the edge registers, completed by an empty label database. -/
def withEmptyLabel (D : DbReg (eSize n ℓ)) : DbReg (regSize n ℓ) :=
  (Equiv.piSplitAt none fun j => Database (regSize n ℓ j)).symm (Database.empty, D)

/-- The recorded edges read only the edge databases. -/
theorem recEdge_eq_of_edges_eq {D E : DbReg (regSize n ℓ)} (h : ∀ b, D (some b) = E (some b)) :
    RecEdge D = RecEdge E := by
  funext u v
  simp only [RecEdge, h]

/-- **`HasCrossing` reads only the edge databases.** -/
theorem hasCrossing_iff_of_edges_eq {D E : DbReg (regSize n ℓ)}
    (h : ∀ b, D (some b) = E (some b)) : HasCrossing D ↔ HasCrossing E := by
  simp only [HasCrossing, recGraph, recEdge_eq_of_edges_eq h]

/-- A crossing of the databases split at the label register is a crossing of the edge databases
completed by an empty label database. -/
theorem hasCrossing_splitW_symm {X : Type*}
    (y : (X × RestD (regSize n ℓ) none) × Database (regSize n ℓ none)) :
    HasCrossing ((splitW (regSize n ℓ) X none).symm y).2 ↔ HasCrossing (withEmptyLabel y.1.2) :=
  hasCrossing_iff_of_edges_eq fun b => by
    change (Equiv.piSplitAt none fun j => Database (regSize n ℓ j)).symm (y.2, y.1.2) (some b) =
      (Equiv.piSplitAt none fun j => Database (regSize n ℓ j)).symm (Database.empty, y.1.2)
        (some b)
    rw [piSplitAt_symm_apply_ne (Option.some_ne_none b),
      piSplitAt_symm_apply_ne (Option.some_ne_none b)]

/-- `⨂_{i ≠ j} I_{s_i}` unfolded: reorder, apply `I_P` of the other registers, reorder back. -/
private theorem restIso_eq_linearLift_prodIso {κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : κ → ℕ) (X : Type*) [Fintype X] (j : κ)
    (χ : EuclideanSpace ℂ ((X × RestP s j) × Equiv.Perm (Fin (s j)))) :
    restIso s X j χ = Query.linearLift (restOutD s X j)
      (prodIso (fun i : {i // i ≠ j} => s i) (X × Equiv.Perm (Fin (s j)))
        (Query.linearLift (restInP s X j) χ)) :=
  rfl

/-- **`Π_Cross` with the label register uncompressed**: `Π_Cross` reads only the
edge databases, so compressing the label register (an isometry on it) does not change
`‖Π_Cross I_P ψ‖`. -/
theorem norm_cross_labelCtrl (ψ : EuclideanSpace ℂ (QB n W × PermReg (regSize n ℓ))) :
    ‖diagProj (fun p : ((QB n W × Equiv.Perm (Fin (labelMax n))) × Unit) × DbReg (eSize n ℓ) =>
        HasCrossing (withEmptyLabel p.2))
      (prodIso (eSize n ℓ) _ (Query.linearLift (labelCtrl n ℓ W) ψ))‖ =
      ‖crossProj n ℓ W (prodIso (regSize n ℓ) (QB n W) ψ)‖ := by
  let φ : EuclideanSpace ℂ ((QB n W × Equiv.Perm (Fin (labelMax n))) × PermReg (eSize n ℓ)) :=
    Query.linearLift (restInP (regSize n ℓ) (QB n W) none)
      (Query.linearLift (splitPW (regSize n ℓ) (QB n W) none) ψ)
  let Φ := prodIso (eSize n ℓ) (QB n W × Equiv.Perm (Fin (labelMax n))) φ
  let P : (QB n W × Equiv.Perm (Fin (labelMax n))) × DbReg (eSize n ℓ) → Prop :=
    fun p => HasCrossing (withEmptyLabel p.2)
  let e : QB n W × Equiv.Perm (Fin (labelMax n)) ≃
      (QB n W × Equiv.Perm (Fin (labelMax n))) × Unit := (Equiv.prodPUnit _).symm
  have hlc : Query.linearLift (labelCtrl n ℓ W) ψ =
      Query.linearLift (Equiv.prodCongr e (Equiv.refl (PermReg (eSize n ℓ)))) φ := rfl
  have hL : diagProj (fun p : ((QB n W × Equiv.Perm (Fin (labelMax n))) × Unit) ×
        DbReg (eSize n ℓ) => HasCrossing (withEmptyLabel p.2))
      (prodIso (eSize n ℓ) _ (Query.linearLift (labelCtrl n ℓ W) ψ)) =
      Query.linearLift (Equiv.prodCongr e (Equiv.refl (DbReg (eSize n ℓ)))) (diagProj P Φ) := by
    rw [hlc, prodIso_linearLift_workspace, linearLift_diagProj]
    rfl
  have hR : crossProj n ℓ W (prodIso (regSize n ℓ) (QB n W) ψ) =
      (Query.linearLift (splitW (regSize n ℓ) (QB n W) none)).symm
        (iso (QB n W × RestD (regSize n ℓ) none) (regSize n ℓ none)
          (Query.linearLift (restOutD (regSize n ℓ) (QB n W) none) (diagProj P Φ))) := by
    have hP : (fun p : QB n W × DbReg (regSize n ℓ) => HasCrossing p.2) =
        fun p => (fun y : (QB n W × RestD (regSize n ℓ) none) × Database (regSize n ℓ none) =>
          HasCrossing (withEmptyLabel y.1.2)) (splitW (regSize n ℓ) (QB n W) none p) := by
      funext p
      have h := hasCrossing_splitW_symm (splitW (regSize n ℓ) (QB n W) none p)
      rw [Equiv.symm_apply_apply] at h
      exact propext h
    rw [crossProj, prodIso_split (regSize n ℓ) (QB n W) none ψ, hP,
      ← linearLift_symm_diagProj (splitW (regSize n ℓ) (QB n W) none)
        (fun y => HasCrossing (withEmptyLabel y.1.2)),
      ← iso_diagProj fun a : QB n W × RestD (regSize n ℓ) none =>
        HasCrossing (withEmptyLabel a.2),
      restIso_eq_linearLift_prodIso, linearLift_diagProj]
    rfl
  rw [hL, hR, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map,
    LinearIsometryEquiv.norm_map]

/-- **Edge levels survive moving the label register into the control.** -/
theorem supportedAt_labelCtrl (b : EdgeClass ℓ)
    {K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (regSize n ℓ (some b)))))}
    {ψ : EuclideanSpace ℂ (QB n W × PermReg (regSize n ℓ))}
    (h : SupportedAt (regSize n ℓ) (QB n W) (some b) K ψ) :
    SupportedAt (eSize n ℓ) ((QB n W × Equiv.Perm (Fin (labelMax n))) × Unit)
      ⟨some b, Option.some_ne_none b⟩ K (Query.linearLift (labelCtrl n ℓ W) ψ) := by
  rintro ⟨⟨x, πL⟩, ⟨⟩⟩ ρ
  let full : Equiv.Perm (Fin (regSize n ℓ (some b))) → PermReg (regSize n ℓ) := fun σ =>
    (Equiv.piSplitAt none fun j => Equiv.Perm (Fin (regSize n ℓ j))).symm
      (πL, (Equiv.piSplitAt (⟨some b, Option.some_ne_none b⟩ : {j : Reg ℓ // j ≠ none})
        fun j => Equiv.Perm (Fin (eSize n ℓ j))).symm (σ, ρ))
  let ρ' : RestP (regSize n ℓ) (some b) := fun i => full 1 i.1
  have hfull : ∀ σ, (Equiv.piSplitAt (some b) fun j => Equiv.Perm (Fin (regSize n ℓ j))).symm
      (σ, ρ') = full σ := by
    intro σ
    funext i
    by_cases hi : i = some b
    · subst hi
      rw [piSplitAt_symm_apply_self]
      simp only [full]
      rw [piSplitAt_symm_apply_ne (Option.some_ne_none b), piSplitAt_symm_apply_self]
    · rw [piSplitAt_symm_apply_ne hi]
      simp [ρ', full, Equiv.piSplitAt_symm_apply, hi]
  convert h x ρ' using 1
  ext σ
  change ψ (x, full σ) = ψ (x, _)
  rw [hfull]

/-- The label-register point `z − 1` of a label `z` (`0` for the entrance label `0`). -/
private def longTestPt (z : Label n) : Fin (labelMax n) :=
  ⟨(z : ℕ) - 1, by have := z.isLt; have : 0 < labelMax n := Nat.two_pow_pos _; omega⟩

/-- A nonzero label is the label of its point. -/
private theorem longTestPt_succ {z : Label n} (hz : z ≠ 0) : (longTestPt z).succ = z := by
  ext
  have : (z : ℕ) ≠ 0 := fun h => hz (Fin.ext h)
  simp only [longTestPt, Fin.val_succ]
  omega

/-- The label-register points `y` whose label `y + 1` is (the structural index of) a vertex. -/
private def vertPts (n : ℕ) : Finset (Fin (labelMax n)) :=
  Finset.univ.filter fun y => (y : ℕ) + 1 < 2 * treeSize n

/-- At most `2^{n+2} − 2` label-register points are vertex labels. -/
private theorem card_vertPts_le : (vertPts n).card ≤ 2 * treeSize n := by
  calc (vertPts n).card ≤ (Finset.range (2 * treeSize n)).card :=
        Finset.card_le_card_of_injOn (fun y => (y : ℕ))
          (fun y hy => by
            simp only [vertPts, Finset.coe_filter, Finset.mem_univ, true_and,
              Set.mem_ofPred_eq] at hy
            simp only [Finset.coe_range, Set.mem_Iio]
            omega)
          (fun a _ b _ h => Fin.ext h)
    _ = 2 * treeSize n := Finset.card_range _

/-- **The inverse label tests of a long output** `zs = z₁, …, z_m`: test `i` asks
`π_label⁻¹(z_i − 1) ∈ vertPts`, that is, `σ_label⁻¹(z_i)` is a structural vertex. For an output
that is not a candidate with more than `2q + 1` steps, the tests accept nothing. -/
private def longTests (q : ℕ) (zs : List (Label n)) (i : Fin (2 * q + 1)) :
    AssignTest (regSize n ℓ) where
  reg := none
  inv := true
  pt := longTestPt (zs.getD i 0)
  vals := if IsCandidate zs ∧ 2 * q + 1 < zs.length then vertPts n else ∅

/-- A label whose structural index `σ_label⁻¹(p + 1)` is not a vertex is a fixed point of
`F_σ` for every color. -/
private theorem vert_of_nbLabel_ne (π : PermReg (regSize n ℓ)) (p : Fin (labelMax n)) (α : Color)
    (h : nbLabel (toInput π) p.succ α ≠ p.succ) :
    ((π none).symm p : ℕ) + 1 < 2 * treeSize n := by
  by_contra hc
  apply h
  have hv : labelSV? (((π none).symm p).succ : Label n) = none := by
    unfold labelSV?
    rw [dite_eq_right (by simpa [Fin.val_succ] using hc)]
  have hnb : nbIdx (toInput π).2 (((π none).symm p).succ : Label n) α =
      ((π none).symm p).succ := by
    unfold nbIdx
    rw [hv]
  change (labelPermOf (π none)).1
    (nbIdx (toInput π).2 ((labelPermOf (π none)).1.symm p.succ) α) = p.succ
  rw [labelPermOf_symm_succ, hnb, ← labelPermOf_symm_succ, Equiv.apply_symm_apply]

/-- A long accepted output passes all its inverse label tests. -/
private theorem holdsP_longTests {q : ℕ} {zs : List (Label n)} {π : PermReg (regSize n ℓ)}
    (h : LongAccept (nbLabel (toInput π)) q zs) (i : Fin (2 * q + 1)) :
    (longTests q zs i).HoldsP π := by
  obtain ⟨⟨hne, hnd⟩, hlen, hlong⟩ := h
  have hi : (i : ℕ) < zs.length := i.isLt.trans hlen
  have hmem : zs[(i : ℕ)] ∈ zs.take (2 * q + 1) := by
    have hik : (i : ℕ) < (zs.take (2 * q + 1)).length := by simp; omega
    exact List.mem_iff_getElem.mpr ⟨i, hik, by simp⟩
  have h0 : zs[(i : ℕ)] ≠ 0 := fun h0 => (List.nodup_cons.mp hnd).1 (h0 ▸ List.getElem_mem hi)
  obtain ⟨α, hα⟩ := hlong _ hmem
  rw [← longTestPt_succ h0] at hα
  have hv := vert_of_nbLabel_ne π _ α hα
  have hLC : IsCandidate zs ∧ 2 * q + 1 < zs.length := ⟨⟨hne, hnd⟩, hlen⟩
  simp only [AssignTest.HoldsP, longTests, Query.permutationAnswer, hLC, ↓reduceIte,
    List.getD_eq_getElem _ _ hi]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩

/-- Distinct inverse test points need that many database records. -/
theorem le_size_of_inverse_lookup {s k : ℕ} (D : Database s) (z : Fin k → Fin s)
    (hz : Function.Injective z) (h : ∀ i, ∃ y, D.inverse.lookup (z i) = some y) :
    k ≤ D.size := by
  have hm (i : Fin k) : z i ∈ D.image := by
    obtain ⟨y, hy⟩ := h i
    exact (D.mem_image (z i)).mpr ⟨y, by simpa using hy⟩
  let f : Fin k → D.image := fun i => ⟨z i, hm i⟩
  have hi : Function.Injective f := fun i j hij => hz (congrArg Subtype.val hij)
  have hc := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_fin, Fintype.card_coe, Database.card_image_eq_size] using hc

/-- Databases passing all inverse label tests of an output have at least `2q + 1` label records. -/
private theorem le_size_of_holdsD_longTests {q : ℕ} {zs : List (Label n)} {D : DbReg (regSize n ℓ)}
    (h : ∀ i, (longTests (ℓ := ℓ) q zs i).HoldsD D) : 2 * q + 1 ≤ (D none).size := by
  have hLC : IsCandidate zs ∧ 2 * q + 1 < zs.length := by
    obtain ⟨y, hy, -⟩ := h 0
    by_contra hc
    simp only [longTests, hc, ↓reduceIte] at hy
    exact Finset.notMem_empty _ hy
  obtain ⟨⟨hne, hnd⟩, hlen⟩ := hLC
  have hnd' : zs.Nodup := (List.nodup_cons.mp hnd).2
  have hpt (i : Fin (2 * q + 1)) :
      (longTestPt (zs.getD i 0)).succ = zs[(i : ℕ)]'(i.isLt.trans hlen) := by
    rw [List.getD_eq_getElem _ _ (i.isLt.trans hlen)]
    exact longTestPt_succ fun h0 => (List.nodup_cons.mp hnd).1 (h0 ▸ List.getElem_mem _)
  have hinj : Function.Injective fun i : Fin (2 * q + 1) => longTestPt (zs.getD i 0) := by
    intro i j hij
    have h2 := congrArg Fin.succ hij
    simp only [hpt] at h2
    exact Fin.ext ((hnd'.getElem_inj_iff).mp h2)
  refine le_size_of_inverse_lookup (D none) _ hinj fun i => ?_
  obtain ⟨y, -, hy⟩ := h i
  exact ⟨y, hy⟩

/-- A diagonal projection is dominated by a diagonal projection of a reindexed vector whose
predicate is implied. -/
theorem norm_diagProj_le_linearLift {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    {P : X → Prop} {Q : Y → Prop} (h : ∀ x, P x → Q (e x)) (ψ : EuclideanSpace ℂ X) :
    ‖diagProj P ψ‖ ≤ ‖diagProj Q (Query.linearLift e ψ)‖ := by
  have h1 : diagProj P ψ = diagProj P (diagProj (fun x => Q (e x)) ψ) := by
    ext x
    simp only [diagProj_apply]
    split_ifs with h2 h3 <;> first | rfl | exact absurd (h x h2) h3
  have h2 : Query.linearLift e (diagProj (fun x => Q (e x)) ψ) =
      diagProj Q (Query.linearLift e ψ) := by
    rw [linearLift_diagProj]
    simp only [Equiv.apply_symm_apply]
  calc ‖diagProj P ψ‖ = ‖diagProj P (diagProj (fun x => Q (e x)) ψ)‖ := by rw [← h1]
    _ ≤ ‖diagProj (fun x => Q (e x)) ψ‖ := norm_diagProj_le _ _
    _ = ‖Query.linearLift e (diagProj (fun x => Q (e x)) ψ)‖ :=
        (LinearIsometryEquiv.norm_map _ _).symm
    _ = _ := by rw [h2]

/-- Register levels survive relabeling the workspace. -/
theorem supportedAt_linearLift_workspace {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ}
    {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) {j : κ}
    {K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s j))))}
    {ψ : EuclideanSpace ℂ (X × PermReg s)} (h : SupportedAt s X j K ψ) :
    SupportedAt s Y j K (Query.linearLift (Equiv.prodCongr e (Equiv.refl (PermReg s))) ψ) :=
  fun a ρ => h (e.symm a) ρ

/-- Register levels survive a diagonal projection reading the workspace. -/
theorem supportedAt_diagProj_fst {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ}
    {X : Type*} [Fintype X] (P : X → Prop) {j : κ}
    {K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s j))))}
    {ψ : EuclideanSpace ℂ (X × PermReg s)} (h : SupportedAt s X j K ψ) :
    SupportedAt s X j K (diagProj (fun p => P p.1) ψ) := by
  intro a ρ
  by_cases hP : P a
  · convert h a ρ using 1
    ext π
    simp [sliceAt, diagProj_apply, hP]
  · convert K.zero_mem using 1
    ext π
    simp [sliceAt, diagProj_apply, hP]

/-- The label register of the purified standard run has level at most `2q`. -/
theorem labelLevel_stdRun (A : QAlg (Query n) (Word n) O W) (q : ℕ) :
    SupportedAt (regSize n ℓ) (QB n W) none (levelLE (labelMax n) (2 * q)) (stdRun A q) := by
  have hj := supported_stdRun (ℓ := ℓ) (B := {none})
    (fun x => extMeasurable_wordOracleMap (rL := 1) (rE := 0)
      (fun _ => le_rfl) (by simp) x) A q
  have hs := supportedAt_of_joint (j := none) (by simp : none ∈ ({none} : Finset (Reg ℓ))) hj
  simpa using hs

/-- **The long-output bound** (`longAccept_le`, stated here since `theorem_3_12` uses it). -/
theorem avgLongAccept_le (_hn : 2 ≤ n) (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ)
    (hq : 4 * (4 * q + 5) ≤ labelMax n) :
    avgWordSuccessProb (Dprod n ℓ) A q oracleInput (fun σ zs => LongAccept (nbLabel σ) q zs) ≤
      400 * (2 * (q : ℝ) + 1) / 2 ^ n := by
  rw [avgWordSuccessProb_Dprod]
  set e : QB n W ≃ QB n W × Unit := (Equiv.prodPUnit (QB n W)).symm
  set ξ := Query.linearLift (Equiv.prodCongr e (Equiv.refl (PermReg (regSize n ℓ))))
    (stdRun (ℓ := ℓ) A q) with hξ
  set tests : QB n W → Fin (2 * q + 1) → AssignTest (regSize n ℓ) :=
    fun b => longTests q (A.readout b)
  set Y : ℕ := (2 * q + 1) * (2 * treeSize n) with hYdef
  -- the permutation side dominates the long acceptance
  have hP : ‖diagProj (fun p : QB n W × PermReg (regSize n ℓ) =>
      LongAccept (nbLabel (toInput p.2)) q (A.readout p.1)) (stdRun A q)‖ ≤
      ‖testProjP tests ξ‖ :=
    norm_diagProj_le_linearLift _ (fun x hx i => holdsP_longTests hx i) _
  -- the database side vanishes: `I_P ξ` has at most `2q` label records
  have hD : testProjD tests (prodIso (regSize n ℓ) (QB n W × Unit) ξ) = 0 := by
    rw [hξ, prodIso_linearLift_workspace, ← exactRun_eq]
    ext p
    rw [testProjD, diagProj_apply]
    split_ifs with h
    · rw [linearLift_apply_symm]
      refine exactRun_supportedOn A q _ fun hs => ?_
      have h1 : (p.2 none).size ≤ 2 * q := hs.1
      have h2 := le_size_of_holdsD_longTests h
      omega
    · rfl
  -- label level `2q` in every control sector
  have hlev : ∀ c i, SupportedAt (regSize n ℓ) (QB n W × Unit) (tests c i).reg
      (levelLE (regSize n ℓ (tests c i).reg) (2 * q)) (diagProj (fun p => p.1.1 = c) ξ) :=
    fun c _ => supportedAt_diagProj_fst (fun a : QB n W × Unit => a.1 = c)
      (supportedAt_linearLift_workspace e (labelLevel_stdRun A q))
  have hY : ∀ c, ∑ i, (tests c i).vals.card ≤ Y := by
    intro c
    calc ∑ i, (tests c i).vals.card ≤ ∑ _i : Fin (2 * q + 1), 2 * treeSize n := by
          refine Finset.sum_le_sum fun i _ => ?_
          change (if _ then vertPts n else ∅).card ≤ _
          split_ifs
          · exact card_vertPts_le
          · simp
      _ = Y := by simp [hYdef]
  have h311 := lemma_3_11 tests (2 * q) (labelMax n) Y (by omega) (fun _ _ => le_rfl) hY ξ hlev
  rw [hD, norm_zero, zero_add, hξ, LinearIsometryEquiv.norm_map, norm_stdRun, mul_one] at h311
  -- arithmetic: `100 (2q + 1)(2^{n+2} − 2)/2^{2n} ≤ 400 (2q + 1)/2^n`
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hM : (labelMax n : ℝ) = 2 ^ n * 2 ^ n := by
    rw [labelMax, ← pow_add, two_mul]
    push_cast
    ring
  have hT : (2 * treeSize n : ℝ) ≤ 4 * 2 ^ n := by
    have h : 2 * treeSize n ≤ 4 * 2 ^ n := by
      rw [treeSize, pow_succ]
      omega
    exact_mod_cast h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hP.trans h311) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  refine hsq.trans ?_
  rw [hYdef, hM, mul_div_assoc', div_le_div_iff₀ (by positivity) h2n]
  push_cast
  have hq0 : (0 : ℝ) ≤ 2 * q + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 100 * (2 * q + 1) * 2 ^ n)]

/-- An edge assignment `π_b^{±1}(pt) = val` as a single-value assignment test on the edge
registers. -/
def EdgeAsg.toTest (a : EdgeAsg n ℓ) : AssignTest (eSize n ℓ) where
  reg := ⟨some a.cls, Option.some_ne_none a.cls⟩
  inv := a.inv
  pt := a.pt
  vals := {a.val}

/-- The test of an edge assignment holds for the edge registers of `π` iff the assignment holds
for `π`. -/
theorem EdgeAsg.toTest_holdsP_iff (a : EdgeAsg n ℓ) (π : PermReg (regSize n ℓ)) :
    (EdgeAsg.toTest a).HoldsP (fun j : {j : Reg ℓ // j ≠ none} => π j.1) ↔ a.HoldsP π :=
  Finset.mem_singleton

/-- The test of an edge assignment holds for the edge databases `D` iff the assignment is
recorded in `D` completed by an empty label database. -/
theorem EdgeAsg.toTest_holdsD_iff (a : EdgeAsg n ℓ) (D : DbReg (eSize n ℓ)) :
    (EdgeAsg.toTest a).HoldsD D ↔ a.HoldsD (withEmptyLabel D) := by
  have hD : withEmptyLabel D (some a.cls) = D ⟨some a.cls, Option.some_ne_none a.cls⟩ :=
    piSplitAt_symm_apply_ne (Option.some_ne_none a.cls) _ _
  rw [EdgeAsg.HoldsD, hD]
  exact ⟨fun ⟨y, hy, h⟩ => Finset.mem_singleton.mp hy ▸ h,
    fun h => ⟨a.val, Finset.mem_singleton_self _, h⟩⟩

/-- The `k`-th element of `L` taken cyclically, or `d` if `L` is empty: pads a list of edge
assignments to any number of tests. -/
def padAsg (L : List (EdgeAsg n ℓ)) (d : EdgeAsg n ℓ) (k : ℕ) : EdgeAsg n ℓ :=
  L[k % L.length]?.getD d

theorem padAsg_mem {L : List (EdgeAsg n ℓ)} (hL : L ≠ []) (d : EdgeAsg n ℓ) (k : ℕ) :
    padAsg L d k ∈ L := by
  have hk : k % L.length < L.length := Nat.mod_lt _ (List.length_pos_iff.mpr hL)
  simp only [padAsg, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

theorem padAsg_of_lt {L : List (EdgeAsg n ℓ)} (d : EdgeAsg n ℓ) {k : ℕ} (hk : k < L.length) :
    padAsg L d k = L[k] := by
  simp only [padAsg, Nat.mod_eq_of_lt hk, List.getElem?_eq_getElem hk, Option.getD_some]

section Diag

variable {X : Type*} [Fintype X]

private theorem norm_le_of_forall_norm_apply_le {φ χ : EuclideanSpace ℂ X}
    (h : ∀ x, ‖φ x‖ ≤ ‖χ x‖) : ‖φ‖ ≤ ‖χ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt
    (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2)

private theorem norm_diagProj_diagProj_le {p q r : X → Prop} (h : ∀ x, p x → q x → r x)
    (ψ : EuclideanSpace ℂ X) : ‖diagProj p (diagProj q ψ)‖ ≤ ‖diagProj r ψ‖ :=
  norm_le_of_forall_norm_apply_le fun x => by
    simp only [diagProj_apply]
    by_cases hp : p x
    · by_cases hq : q x
      · simp [hp, hq, h x hp hq]
      · simp [hq]
    · simp [hp]

private theorem norm_diagProj_le_linearLift_diagProj {Y : Type*} [Fintype Y] (e : X ≃ Y)
    {p r : X → Prop} {q : Y → Prop} (h : ∀ x, p x → r x ∧ q (e x)) (ψ : EuclideanSpace ℂ X) :
    ‖diagProj p ψ‖ ≤ ‖diagProj q (Query.linearLift e (diagProj r ψ))‖ := by
  rw [← LinearIsometryEquiv.norm_map (Query.linearLift e) (diagProj p ψ)]
  refine norm_le_of_forall_norm_apply_le fun y => ?_
  simp only [linearLift_apply_symm, diagProj_apply]
  by_cases hp : p (e.symm y)
  · obtain ⟨hr, hq⟩ := h _ hp
    rw [Equiv.apply_symm_apply] at hq
    simp [hp, hr, hq]
  · simp [hp]

private theorem diagProj_linearLift_eq {Y : Type*} [Fintype Y] (e : X ≃ Y) (q : Y → Prop)
    (ψ : EuclideanSpace ℂ X) :
    diagProj q (Query.linearLift e ψ) = Query.linearLift e (diagProj (fun x => q (e x)) ψ) := by
  ext y
  simp only [linearLift_apply_symm, diagProj_apply]
  rw [Equiv.apply_symm_apply]

private theorem diagProj_diagProj_and (p q : X → Prop) (ψ : EuclideanSpace ℂ X) :
    diagProj p (diagProj q ψ) = diagProj (fun x => p x ∧ q x) ψ := by
  ext x
  simp only [diagProj_apply]
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]

end Diag

/-- The edge registers of the purified run stay at level `q` after a projection reading only the
algorithm basis and the label register. -/
theorem supportedAt_diagProj_stdRun (A : QAlg (Query n) (Word n) O W) (q : ℕ) (b : EdgeClass ℓ)
    (P : QB n W → Equiv.Perm (Fin (labelMax n)) → Prop) :
    SupportedAt (regSize n ℓ) (QB n W) (some b) (levelLE (regSize n ℓ (some b)) q)
      (diagProj (fun p => P p.1 (p.2 none)) (stdRun A q)) := by
  have hj := supported_stdRun (ℓ := ℓ) (B := {some b})
    (fun x => extMeasurable_wordOracleMap (rL := 0) (rE := 1)
      (by simp) (fun _ _ => le_rfl) x) A q
  have hs := supportedAt_of_joint (j := some b)
    (by simp : some b ∈ ({some b} : Finset (Reg ℓ))) hj
  simp only [zero_add, add_zero, one_mul] at hs
  intro a ρ
  classical
  have he : sliceAt (regSize n ℓ) (QB n W) (some b)
      (diagProj (fun p => P p.1 (p.2 none)) (stdRun A q)) a ρ =
      (if P a (ρ ⟨none, (Option.some_ne_none b).symm⟩) then (1 : ℂ) else 0) •
        sliceAt (regSize n ℓ) (QB n W) (some b) (stdRun A q) a ρ := by
    ext π
    simp only [sliceAt, diagProj_apply, PiLp.smul_apply, smul_eq_mul]
    rw [piSplitAt_symm_apply_ne (Option.some_ne_none b).symm]
    split_ifs <;> simp
  rw [he]
  exact Submodule.smul_mem _ _ (hs a ρ)

/-- **P-side**: an accepted short output passes all its padded edge tests. -/
theorem holdsP_padAsg_of_shortAccept (hn : 2 ≤ n) (hℓn : ℓ + 1 ≤ n) (q : ℕ)
    (π : PermReg (regSize n ℓ)) {p : List (Color × Label n)} (hp : p.length ≤ 2 * q + 1)
    (hacc : VerAccept (nbLabel (toInput π)) q p) (d : EdgeAsg n ℓ) (k : ℕ) :
    (EdgeAsg.toTest (padAsg (shortAsg (ℓ := ℓ) (π none) p) d k)).HoldsP
      (fun j : {j : Reg ℓ // j ≠ none} => π j.1) :=
  (EdgeAsg.toTest_holdsP_iff _ π).mpr (holdsP_of_shortAccept hn q π hp hacc _
    (padAsg_mem (shortAsg_ne_nil hn hℓn q (π none) ⟨hp, π, rfl, hacc⟩) d k))

/-- **D-side**: if all padded edge tests of a short sector are recorded, the recorded graph has a
crossing. -/
theorem hasCrossing_of_holdsD_padAsg (hn : 2 ≤ n) (hℓn : ℓ + 1 ≤ n) (q : ℕ)
    (πL : Equiv.Perm (Fin (labelMax n))) {p : List (Color × Label n)}
    (hS : ShortStruct ℓ q πL p) (d : EdgeAsg n ℓ) (D : DbReg (eSize n ℓ))
    (hD : ∀ i : Fin (2 * q + 1),
      (EdgeAsg.toTest (padAsg (shortAsg (ℓ := ℓ) πL p) d i)).HoldsD D) :
    HasCrossing (withEmptyLabel D) := by
  refine hasCrossing_of_holdsD hn hℓn q πL hS _ fun a ha => ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  have hk' : k < 2 * q + 1 := lt_of_lt_of_le hk ((length_shortAsg_le πL p).trans hS.1)
  have h := hD ⟨k, hk'⟩
  rw [EdgeAsg.toTest_holdsD_iff, padAsg_of_lt d hk] at h
  exact h

/-- **The short branch of Theorem 3.12**: the accepted short outputs carry amplitude
at most `‖Π_Cross I_P ψ‖ + 10 (4(2q + 1)/N_ℓ)^{1/2}` in the purified standard run. -/
theorem short_le (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) (q : ℕ)
    (hq : 80 * (q + 1) ≤ 2 ^ (n - ℓ)) :
    ‖diagProj (fun p : QB n W × PermReg (regSize n ℓ) =>
        (A.readout p.1).length ≤ 2 * q + 1 ∧ VerAccept (nbLabel (toInput p.2)) q (A.readout p.1))
      (stdRun A q)‖ ≤
      Real.sqrt (crossProb ℓ A q) + 10 * Real.sqrt (4 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ)) := by
  have hn2 : 2 ≤ n := by omega
  have hℓn' : ℓ + 1 ≤ n := by omega
  -- the size bound `s₀ = N_ℓ/4` of the edge registers
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, 2 ^ (n - ℓ) = 4 * s₀ :=
    ⟨2 ^ (n - ℓ - 2), by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1
      omega⟩
  have hcard : ∀ b : EdgeClass ℓ, s₀ ≤ (edgeSet n ℓ b).card := fun b => by
    have := card_edgeSet_ge hn hℓ2 hℓn b
    omega
  -- a dummy assignment, for the sectors without edge assignments
  have hpos : 0 < (edgeSet n ℓ (.inr 0)).card := by
    have := hcard (.inr 0)
    omega
  let d : EdgeAsg n ℓ := ⟨.inr 0, false, ⟨0, hpos⟩, ⟨0, hpos⟩⟩
  -- the `2q + 1` edge tests of the control sector `(x, π_L)`
  let tests : QB n W × Equiv.Perm (Fin (labelMax n)) → Fin (2 * q + 1) →
      AssignTest (eSize n ℓ) := fun c i =>
    EdgeAsg.toTest (padAsg (shortAsg (ℓ := ℓ) c.2 (A.readout c.1)) d i)
  let Struct : QB n W × Equiv.Perm (Fin (labelMax n)) → Prop := fun c =>
    ShortStruct ℓ q c.2 (A.readout c.1)
  set ψ := stdRun (ℓ := ℓ) A q
  set φ := diagProj (fun p : QB n W × PermReg (regSize n ℓ) => Struct (p.1, p.2 none)) ψ
    with hφ
  set ξ := Query.linearLift (labelCtrl n ℓ W) φ with hξ
  -- the edge level of every control sector
  have hlev : ∀ (c : QB n W × Equiv.Perm (Fin (labelMax n))) (b : EdgeClass ℓ),
      SupportedAt (eSize n ℓ) ((QB n W × Equiv.Perm (Fin (labelMax n))) × Unit)
        ⟨some b, Option.some_ne_none b⟩ (levelLE (regSize n ℓ (some b)) q)
        (diagProj (fun p => p.1.1 = c) ξ) := by
    intro c b
    have h := supportedAt_labelCtrl b (supportedAt_diagProj_stdRun A q b
      (fun a πL => (a, πL) = c ∧ Struct (a, πL)))
    rw [hξ, diagProj_linearLift_eq, hφ, diagProj_diagProj_and]
    exact h
  have h311 := lemma_3_11 tests q s₀ (2 * q + 1) (by omega) (fun c i => hcard _)
    (fun c => by simp [tests, EdgeAsg.toTest]) ξ (fun c i => hlev c _)
  -- P-side: the accepted short outputs pass all the tests
  have hP : ‖diagProj (fun p : QB n W × PermReg (regSize n ℓ) =>
        (A.readout p.1).length ≤ 2 * q + 1 ∧ VerAccept (nbLabel (toInput p.2)) q (A.readout p.1))
        ψ‖ ≤ ‖testProjP tests ξ‖ :=
    norm_diagProj_le_linearLift_diagProj (labelCtrl n ℓ W)
      (fun p hp => ⟨⟨hp.1, p.2, rfl, hp.2⟩, fun i : Fin (2 * q + 1) =>
        holdsP_padAsg_of_shortAccept hn2 hℓn' q p.2 hp.1 hp.2 d i⟩) ψ
  -- D-side: recorded tests give a crossing
  have hD : ‖testProjD tests (prodIso (eSize n ℓ) _ ξ)‖ ≤ Real.sqrt (crossProb ℓ A q) := by
    have hξ' : ξ = diagProj (fun y : ((QB n W × Equiv.Perm (Fin (labelMax n))) × Unit) ×
        PermReg (eSize n ℓ) => Struct y.1.1) (Query.linearLift (labelCtrl n ℓ W) ψ) := by
      rw [hξ, hφ, diagProj_linearLift_eq]
      rfl
    rw [hξ', prodIso_diagProj (fun a : (QB n W × Equiv.Perm (Fin (labelMax n))) × Unit =>
      Struct a.1), crossProb, exactRun_eq, Real.sqrt_sq (norm_nonneg _), ← norm_cross_labelCtrl]
    exact norm_diagProj_diagProj_le
      (fun y hT hS => hasCrossing_of_holdsD_padAsg hn2 hℓn' q y.1.1.2 hS d y.2 hT) _
  have hξn : ‖ξ‖ ≤ 1 := by
    rw [hξ, LinearIsometryEquiv.norm_map, hφ, ← norm_stdRun (ℓ := ℓ) A q]
    exact norm_diagProj_apply_le _ _
  have hR : Real.sqrt (((2 * q + 1 : ℕ) : ℝ) / (s₀ : ℝ)) =
      Real.sqrt (4 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ)) := by
    have h4 : (2 : ℝ) ^ (n - ℓ) = 4 * (s₀ : ℝ) := by exact_mod_cast hs₀
    have hs : (s₀ : ℝ) ≠ 0 := by
      have : 0 < s₀ := by omega
      positivity
    rw [h4]
    congr 1
    push_cast
    field_simp
  calc _ ≤ ‖testProjP tests ξ‖ := hP
    _ ≤ _ := h311
    _ ≤ Real.sqrt (crossProb ℓ A q) +
          10 * Real.sqrt (4 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ)) * 1 := by
        rw [← hR]
        gcongr
    _ = _ := by rw [mul_one]

section Diag

variable {X : Type*} [Fintype X]

/-- **Pythagoras for a predicate split**: the part of `ψ` on `P` splits orthogonally into its parts
on `Q ∧ P` and on `¬Q ∧ P`. -/
theorem norm_sq_diagProj_eq_and_add_not_and (P Q : X → Prop) (ψ : EuclideanSpace ℂ X) :
    ‖diagProj P ψ‖ ^ 2 =
      ‖diagProj (fun x => Q x ∧ P x) ψ‖ ^ 2 + ‖diagProj (fun x => ¬Q x ∧ P x) ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, diagProj_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]

/-- **Diagonal projections are monotone** in the predicate. -/
theorem norm_diagProj_le_of_imp {P Q : X → Prop} (h : ∀ x, P x → Q x)
    (ψ : EuclideanSpace ℂ X) : ‖diagProj P ψ‖ ≤ ‖diagProj Q ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun x _ => ?_
  rw [diagProj_apply, diagProj_apply]
  by_cases hP : P x
  · simp only [hP, h x hP, ↓reduceIte, le_refl]
  · simp only [hP, ↓reduceIte, norm_zero, sq, zero_mul]
    positivity

end Diag

/-- The algorithm `A` with the colors dropped from its output (only the readout changes). -/
private def dropColors (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) :
    QAlg (Query n) (Word n) (List (Label n)) W :=
  { A with readout := fun x => (A.readout x).map Prod.snd }

/-- Dropping the colors from the output does not change the purified standard run. -/
private theorem stdRun_dropColors (A : QAlg (Query n) (Word n) (List (Color × Label n)) W)
    (t : ℕ) : stdRun (ℓ := ℓ) (dropColors A) t = stdRun A t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stdRun, stdRun, ih]
    rfl

/-- **[WT26, Theorem 3.12]**: for `16 ≤ n`, `2 ≤ ℓ ≤ n − 4` and `N_ℓ = 2^{n−ℓ} ≥ 80(q + 1)`, every
color-annotated algorithm `A` on every finite workspace, run with `q` queries, passes the verifier
of Algorithm 3.9 under `D_prod` with probability
`p_wt ≤ 2 p_cross + 1200 (2q + 1)/N_ℓ`. -/
theorem theorem_3_12 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) (q : ℕ)
    (hq : 80 * (q + 1) ≤ 2 ^ (n - ℓ)) :
    avgWordSuccessProb (Dprod n ℓ) A q oracleInput (fun σ p => VerAccept (nbLabel σ) q p) ≤
      2 * crossProb ℓ A q + 1200 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ) := by
  rw [avgWordSuccessProb_Dprod, norm_sq_diagProj_eq_and_add_not_and _
    (fun p : QB n W × PermReg (regSize n ℓ) => (A.readout p.1).length ≤ 2 * q + 1)]
  -- The long outputs pass the relaxed long-output test of the label-only algorithm.
  have hlong : ‖diagProj (fun p : QB n W × PermReg (regSize n ℓ) =>
      ¬(A.readout p.1).length ≤ 2 * q + 1 ∧ VerAccept (nbLabel (toInput p.2)) q (A.readout p.1))
      (stdRun A q)‖ ^ 2 ≤ 400 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ) := by
    have himp : ∀ p : QB n W × PermReg (regSize n ℓ),
        (¬(A.readout p.1).length ≤ 2 * q + 1 ∧
          VerAccept (nbLabel (toInput p.2)) q (A.readout p.1)) →
        LongAccept (nbLabel (toInput p.2)) q ((dropColors A).readout p.1) := by
      rintro p ⟨hlen, hcand, -, hlt⟩
      have hlen' : 2 * q + 1 < (A.readout p.1).length := Nat.lt_of_not_le hlen
      refine ⟨hcand, ?_, hlt hlen'⟩
      change 2 * q + 1 < ((A.readout p.1).map Prod.snd).length
      rw [List.length_map]
      exact hlen'
    have hlab : 4 * (4 * q + 5) ≤ labelMax n := by
      have hpow : 2 ^ (n - ℓ) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      unfold labelMax
      omega
    have hLA := avgLongAccept_le (ℓ := ℓ) (by omega) (dropColors A) q hlab
    rw [avgWordSuccessProb_Dprod, stdRun_dropColors] at hLA
    have hN : 400 * (2 * (q : ℝ) + 1) / 2 ^ n ≤ 400 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ) := by
      gcongr
      · norm_num
      · omega
    calc _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (norm_diagProj_le_of_imp himp _) 2
      _ ≤ _ := hLA
      _ ≤ _ := hN
  -- The short outputs: `(a + 10 b)² ≤ 2 a² + 2 (10 b)²`.
  have hshort := pow_le_pow_left₀ (norm_nonneg _) (short_le hn hℓ2 hℓn A q hq) 2
  set a := Real.sqrt (crossProb ℓ A q)
  set b := Real.sqrt (4 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ))
  have ha : a ^ 2 = crossProb ℓ A q := Real.sq_sqrt (by unfold crossProb; positivity)
  have hb : b ^ 2 = 4 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ) := Real.sq_sqrt (by positivity)
  have hab : (a + 10 * b) ^ 2 ≤ 2 * a ^ 2 + 2 * (10 * b) ^ 2 := by
    nlinarith [sq_nonneg (a - 10 * b)]
  calc _ ≤ (a + 10 * b) ^ 2 + 400 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ) := add_le_add hshort hlong
    _ ≤ 2 * a ^ 2 + 2 * (10 * b) ^ 2 + 400 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ) := by linarith
    _ = _ := by
        rw [mul_pow, ha, hb]
        ring

/-- **The relaxed long-output test is rarely passed under `D_prod`** [WT26, proof of
Theorem 3.12]: for `n ≥ 2` and `M ≥ 4(4q + 5)`, every label-only algorithm `A` on every finite
workspace, run with `q` queries, outputs a candidate with more than `2q + 1` steps whose first
`2q + 1` noninitial labels are labels of structural vertices with probability at most
`400 (2q + 1)/N`. -/
theorem longAccept_le (hn : 2 ≤ n) (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ)
    (hq : 4 * (4 * q + 5) ≤ labelMax n) :
    avgWordSuccessProb (Dprod n ℓ) A q oracleInput (fun σ zs => LongAccept (nbLabel σ) q zs) ≤
      400 * (2 * (q : ℝ) + 1) / 2 ^ n := by
  exact avgLongAccept_le hn A q hq

end QuantumQueryProblems.WeldedTrees.Compressed
