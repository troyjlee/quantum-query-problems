import QuantumQueryProblems.WeldedTrees.Compressed.Basic

/-!
# The ordinary compressed welded trees oracle (WT2, [WT26, Definition 3.4])

The recording operators of [WT26, Section 3.2] on the algorithm register and the databases
`I = (L, C)`, controlled by the query and by database entries, and their composite `cpWT` of
[WT26, (40)].

* `edgeAt v α`, `edgeHead`, `edgeClassAt`: the template edge `e = e_α(v)` (its tail, and whether
  `v` is its head), the head of an edge, and its class `b_edge(e)` (`none` if not permuted).
* `nbVia look v α`, `nbC D v α`: the partial neighbor map `Nb_C(v, α)` of [WT26, (29)], with the
  edge values supplied by `look`, resp. read from the edge databases. `nbC_ofPermutation`: for the
  full databases of a permutation register state it is the neighbor function `Nb_σ` of
  `Oracle.lean`.
* `sF D l α`: `sF(l, α, L, C) = Nb_C(L⁻¹(l), α)` of [WT26, (37)].
* `edgeInstr v α`: the edge query of `v` with color `α` (class, direction, point), as a `PermOracle`
  instruction.
* `compressReg X j inv x`: Kim's compression `pC_x` on register `j` (forward), or `F pC_x F`
  (inverse, `F` the flip `D_j ↦ D_j⁻¹`), with workspace `X`.
* `invLabelComp` (`pC^{inv}_{lab}`, (30)), `edgeComp` (`pC_{edge}`, (35)–(36)), `forLabelComp`
  (`pC^{for}_{lab}`, (38)–(39)), `answerXor` (`P`): each acts on a basis state as the operator
  selected by that basis state (`basisCtrl`); the controls (`l`; `L⁻¹(l)`; `sF(l, α, L, C)`) are
  unchanged by the selected operator, which is what makes these block operators.
* `cpWT` ([WT26, Definition 3.4, (40)]): `cpWT = pC^{inv}_{lab} · pC_{edge}† · pC^{for}_{lab}† · P ·
  pC^{for}_{lab} · pC_{edge} · pC^{inv}_{lab}†`.

Statements: each recording operator is a unitary involution, hence so is `cpWT`
(`cpWT_cpWT`, `norm_cpWT`), and `cpWT` changes the total number of records by at most six
(`supportedOn_cpWT`, used with `t' = t + 6` in [WT26, Section 3.3]).

Conventions: the idle index, the addresses above `M` (where `O^{(wt)}` is the identity) and the
entrance label `l = 0` in `pC^{inv}_{lab}` give the identity; the blank answer is fixed by `P`.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Compressed

open QuantumQueryComplexity QuantumOracle BasisLookup PermOracle

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! ### Template edges and the partial neighbor map -/

/-- **The template edge of color `α` at `v`** ([WT26]: `e_α(v)`), as its tail and whether `v` is
its head: the parent edge (tail `v`) for `α = χ(v)`, a weld edge at a leaf (tail `v` in `T₁`, tail
the partner leaf `swapSide v` from `T₂`), and the edge from the child of color `α` (tail the child)
otherwise; `none` for the missing color `0` at the roots. -/
def edgeAt (v : SVert n) (α : Color) : Option (SVert n × Bool) :=
  if α = v.parentColor then
    if v.IsRoot then none else some (v, false)
  else if v.IsLeaf then
    if v.InT1 then some (v, false) else some (v.swapSide, true)
  else some (v.child (decide (α = v.parentColor + 2)), true)

/-- **The head of the template edge** of color `α` with tail `t`: the parent for a tree edge
(`α = χ(t)`), the partner leaf `swapSide t` for a weld edge. -/
def edgeHead (t : SVert n) (α : Color) : SVert n :=
  if α = t.parentColor then (t.parent?).getD t else t.swapSide

/-- **The class of the template edge** of color `α` with tail `t` ([WT26]: `b_edge(e)`): the tree
class of `t` (`tailClass`, `none` outside the middle columns) for `α = χ(t)`, the weld class
`(wld, α)` otherwise. -/
def edgeClassAt (t : SVert n) (α : Color) : Option (EdgeClass ℓ) :=
  if α = t.parentColor then tailClass n ℓ t else some (.inr α)

/-- **The partial neighbor map with supplied edge values** ([WT26, (29)]): `look b inv e` is the
value `σ_b(e)` (`inv = false`) or `σ_b⁻¹(e)` (`inv = true`) at the point `e` of class `b`, or `⊥`.
An index that is not a structural vertex, and a missing color, give `v`; an unpermuted edge gives
its other endpoint; a permuted edge gives the head of `look b false e` from its tail, the tail of
`look b true e` from its head, and `⊥` if that value is missing. -/
def nbVia (look : (b : EdgeClass ℓ) → Bool → Fin (regSize n ℓ (some b)) →
      Option (Fin (regSize n ℓ (some b))))
    (v : Label n) (α : Color) : Option (Label n) :=
  match labelSV? v with
  | none => some v
  | some s =>
    match edgeAt s α with
    | none => some v
    | some (t, isHead) =>
      match edgeClassAt (ℓ := ℓ) t α with
      | none => some (svLabel (if isHead then t else edgeHead t α))
      | some b =>
        if h : t ∈ edgeSet n ℓ b then
          (look b isHead ((edgeEquiv n ℓ b).symm ⟨t, h⟩)).map fun f =>
            svLabel (if isHead then (edgeEquiv n ℓ b f).1 else edgeHead (edgeEquiv n ℓ b f).1 α)
        else some v

/-- **The partial neighbor map of the edge databases** `Nb_C(v, α)` [WT26, (29)]. -/
def nbC (D : DbReg (regSize n ℓ)) : Label n → Color → Option (Label n) :=
  nbVia fun b inv e => (if inv then (D (some b)).inverse else D (some b)).lookup e

/-- The heap index in `T₁`. -/
private theorem nbv_loc_of_InT1 {v : SVert n} (h : v.InT1) : v.loc = v := by
  simp [SVert.loc, h]

/-- The heap index in `T₂`. -/
private theorem nbv_loc_of_not_InT1 {v : SVert n} (h : ¬ v.InT1) : v.loc = v - treeSize n := by
  simp [SVert.loc, h]

/-- The heap index is below `treeSize n`. -/
private theorem nbv_loc_lt (v : SVert n) : v.loc < treeSize n := by
  have := v.2
  by_cases h : v.InT1
  · rw [nbv_loc_of_InT1 h]; exact h
  · rw [nbv_loc_of_not_InT1 h]; simp only [SVert.InT1] at h; omega

/-- `atLoc` has the requested heap index. -/
private theorem nbv_atLoc_loc (v : SVert n) {u : ℕ} (hu : u < treeSize n) :
    (v.atLoc u).loc = u := by
  by_cases h : v.InT1
  · have e : v.atLoc u = ⟨u, by omega⟩ := by simp [SVert.atLoc, hu, h]
    have h' : (v.atLoc u).InT1 := by rw [e]; exact hu
    rw [nbv_loc_of_InT1 h', e]
  · have e : v.atLoc u = ⟨treeSize n + u, by omega⟩ := by simp [SVert.atLoc, hu, h]
    have h' : ¬ (v.atLoc u).InT1 := by rw [e]; simp [SVert.InT1]
    rw [nbv_loc_of_not_InT1 h', e]
    simp

/-- `swapSide` flips the tree. -/
private theorem nbv_swapSide_InT1 (v : SVert n) : v.swapSide.InT1 ↔ ¬ v.InT1 := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    rw [e]; simp only [SVert.InT1] at h ⊢; omega
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    rw [e]; simp only [SVert.InT1] at h ⊢; omega

/-- `swapSide` keeps the heap index. -/
private theorem nbv_swapSide_loc (v : SVert n) : v.swapSide.loc = v.loc := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    have h' : ¬ v.swapSide.InT1 := by rw [nbv_swapSide_InT1]; exact not_not.2 h
    rw [nbv_loc_of_not_InT1 h', nbv_loc_of_InT1 h, e]
    simp
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    have h' : v.swapSide.InT1 := by rw [nbv_swapSide_InT1]; exact h
    rw [nbv_loc_of_InT1 h', nbv_loc_of_not_InT1 h, e]

/-- Both children of a non-leaf are in range. -/
private theorem nbv_two_mul_loc_add_two_lt {v : SVert n} (hl : ¬ v.IsLeaf) :
    2 * v.loc + 2 < treeSize n := by
  have hlt := nbv_loc_lt v
  have ht : treeSize n = 2 * 2 ^ n - 1 := by unfold treeSize; rw [pow_succ]; ring_nf
  have hle : v.depth < n + 1 := by
    unfold SVert.depth
    exact Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  have hd : v.depth < n := by unfold SVert.IsLeaf at hl; omega
  unfold SVert.depth at hd
  have := Nat.lt_pow_of_log_lt (by norm_num) hd
  omega

/-- The recursion of `locColor` at a left child. -/
private theorem nbv_locColor_left (u : ℕ) : locColor (2 * u + 1) = locColor u + 1 := by
  rw [locColor.eq_2]
  have h1 : 2 * u / 2 = u := by omega
  have h2 : 2 * u % 2 = 0 := by omega
  rw [h1, h2]
  simp

/-- The recursion of `locColor` at a right child. -/
private theorem nbv_locColor_right (u : ℕ) : locColor (2 * u + 2) = locColor u + 2 := by
  rw [locColor.eq_2]
  have h1 : (2 * u + 1) / 2 = u := by omega
  have h2 : (2 * u + 1) % 2 = 1 := by omega
  rw [h1, h2]
  simp

/-- The child of a non-leaf `v` selected by a color `α ≠ χ(v)` has parent color `α`. -/
private theorem nbv_child_parentColor {v : SVert n} (hl : ¬ v.IsLeaf) {α : Color}
    (hα : α ≠ v.parentColor) : (v.child (decide (α = v.parentColor + 2))).parentColor = α := by
  have h := nbv_two_mul_loc_add_two_lt hl
  have hc : ∀ a x : Color, a ≠ x → a ≠ x + 2 → a = x + 1 := by decide
  by_cases h2 : α = v.parentColor + 2
  · have e : (v.child true).loc = 2 * v.loc + 2 := nbv_atLoc_loc v (u := 2 * v.loc + 2) (by omega)
    rw [decide_eq_true h2, SVert.parentColor, e, nbv_locColor_right, h2]
    rfl
  · have e : (v.child false).loc = 2 * v.loc + 1 := nbv_atLoc_loc v (u := 2 * v.loc + 1) (by omega)
    rw [decide_eq_false h2, SVert.parentColor, e, nbv_locColor_left, hc α _ hα h2]
    rfl

/-- A tree class determined by a tail: the tail is in it, and its members share the parent color
and are not roots. -/
private theorem nbv_tailClass_some {v : SVert n} {b : EdgeClass ℓ}
    (h : tailClass n ℓ v = some b) :
    v ∈ edgeSet n ℓ b ∧ ∀ w ∈ edgeSet n ℓ b, w.parentColor = v.parentColor ∧ ¬ w.IsRoot := by
  unfold tailClass at h
  split_ifs at h with hc
  obtain ⟨hr, h1, _⟩ := hc
  cases h
  refine ⟨?_, ?_⟩
  · simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hr, by omega, trivial⟩
  · intro w hw
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨hw.2.2, hw.1⟩

/-- Membership in a weld class. -/
private theorem nbv_mem_weld {v : SVert n} {α : Color} :
    v ∈ edgeSet n ℓ (.inr α) ↔ v.InT1 ∧ v.IsLeaf ∧ v.parentColor ≠ α := by
  simp [edgeSet]

/-- A non-root vertex has a parent. -/
private theorem nbv_exists_parent {u : SVert n} (h : ¬ u.IsRoot) : ∃ p, u.parent? = some p := by
  unfold SVert.IsRoot at h
  simp [SVert.parent?, h]

/-- `σ_b` of `toInput π` on a member of `E_b`: `π_b` transported along `edgeEquiv`. -/
private theorem nbv_permApply_toInput (π : PermReg (regSize n ℓ)) {b : EdgeClass ℓ} {t : SVert n}
    (h : t ∈ edgeSet n ℓ b) :
    permApply (toInput π).2 b t =
      (edgeEquiv n ℓ b (π (some b) ((edgeEquiv n ℓ b).symm ⟨t, h⟩))).1 := by
  simp only [permApply, dite_eq_left h, toInput, Equiv.permCongr_apply]

/-- `σ_b⁻¹` of `toInput π` on a member of `E_b`: `π_b⁻¹` transported along `edgeEquiv`. -/
private theorem nbv_permApplyInv_toInput (π : PermReg (regSize n ℓ)) {b : EdgeClass ℓ}
    {t : SVert n} (h : t ∈ edgeSet n ℓ b) :
    permApplyInv (toInput π).2 b t =
      (edgeEquiv n ℓ b ((π (some b)).symm ((edgeEquiv n ℓ b).symm ⟨t, h⟩))).1 := by
  simp only [permApplyInv, dite_eq_left h, toInput, Equiv.permCongr_def, Equiv.symm_trans_apply,
    Equiv.symm_symm]

/-- A structural index read as a vertex is the label of that vertex. -/
theorem svLabel_of_labelSV? {l : Label n} {s : SVert n} (h : labelSV? l = some s) :
    svLabel s = l := by
  unfold labelSV? at h
  split_ifs at h with hl
  cases h
  apply Fin.ext
  simp [svLabel, Nat.mod_eq_of_lt l.2]

/-- **The partial neighbor map with permutation values is `Nb_σ`**: with
`look b inv e = σ_b^{±1}(e)` from the register state `π`, `nbVia` is the neighbor function of
`toInput π` on structural indices. -/
theorem nbVia_perm (π : PermReg (regSize n ℓ)) (v : Label n) (α : Color) :
    nbVia (fun b inv e => some (Query.permutationAnswer inv (π (some b)) e)) v α =
      some (nbIdx (toInput π).2 v α) := by
  cases hs : labelSV? v with
  | none => simp [nbVia, nbIdx, hs]
  | some s =>
    have hv := svLabel_of_labelSV? hs
    simp only [nbVia, nbIdx, hs]
    by_cases hα : α = s.parentColor
    · by_cases hr : s.IsRoot
      · -- the missing color at a root
        have hp : s.parent? = none := by simp [SVert.parent?, hr.symm]
        rw [edgeAt, ite_eq_left hα, ite_eq_left hr, nbSV, ite_eq_left hα, hp]
        simp only [hv]
      · -- the parent edge
        obtain ⟨p, hp⟩ := nbv_exists_parent hr
        rw [edgeAt, ite_eq_left hα, ite_eq_right hr, nbSV, ite_eq_left hα, hp]
        simp only [edgeClassAt, ite_eq_left hα]
        cases ht : tailClass n ℓ s with
        | none =>
          simp only [Bool.false_eq_true, ↓reduceIte, edgeHead, ite_eq_left hα, hp, Option.getD_some]
        | some b =>
          obtain ⟨hmem, hall⟩ := nbv_tailClass_some ht
          simp only [dite_eq_left hmem, Option.map_some, Bool.false_eq_true, ↓reduceIte,
            Query.permutationAnswer, Option.some.injEq]
          rw [nbv_permApply_toInput π hmem]
          generalize edgeEquiv n ℓ b (π (some b) ((edgeEquiv n ℓ b).symm ⟨s, hmem⟩)) = e
          obtain ⟨hχ, hr'⟩ := hall e.1 e.2
          obtain ⟨q, hq⟩ := nbv_exists_parent hr'
          rw [edgeHead, ite_eq_left (hα.trans hχ.symm), hq]
          rfl
    · by_cases hl : s.IsLeaf
      · by_cases h1 : s.InT1
        · -- a weld edge from `T₁`
          rw [edgeAt, ite_eq_right hα, ite_eq_left hl, ite_eq_left h1, nbSV, ite_eq_right hα,
            ite_eq_left hl, ite_eq_left h1]
          have hmem : s ∈ edgeSet n ℓ (.inr α) := nbv_mem_weld.2 ⟨h1, hl, Ne.symm hα⟩
          simp only [edgeClassAt, ite_eq_right hα, dite_eq_left hmem, Option.map_some,
            Bool.false_eq_true, ↓reduceIte, Query.permutationAnswer, Option.some.injEq]
          rw [nbv_permApply_toInput π hmem]
          generalize edgeEquiv n ℓ (.inr α) (π (some (.inr α))
            ((edgeEquiv n ℓ (.inr α)).symm ⟨s, hmem⟩)) = e
          have he := (nbv_mem_weld.1 e.2).2.2
          rw [edgeHead, ite_eq_right (fun h => he h.symm)]
        · -- a weld edge from `T₂`
          rw [edgeAt, ite_eq_right hα, ite_eq_left hl, ite_eq_right h1, nbSV, ite_eq_right hα,
            ite_eq_left hl, ite_eq_right h1]
          have hχ : s.swapSide.parentColor = s.parentColor := by
            simp only [SVert.parentColor, nbv_swapSide_loc]
          have hl' : s.swapSide.IsLeaf := by
            simpa only [SVert.IsLeaf, SVert.depth, nbv_swapSide_loc] using hl
          have hmem : s.swapSide ∈ edgeSet n ℓ (.inr α) :=
            nbv_mem_weld.2 ⟨(nbv_swapSide_InT1 s).2 h1, hl', hχ.trans_ne (Ne.symm hα)⟩
          simp only [edgeClassAt, ite_eq_right (hχ.symm ▸ hα), dite_eq_left hmem,
            Option.map_some, ↓reduceIte, Query.permutationAnswer]
          rw [nbv_permApplyInv_toInput π hmem]
      · -- a child edge
        have hu : (s.child (decide (α = s.parentColor + 2))).parentColor = α :=
          nbv_child_parentColor hl hα
        rw [edgeAt, ite_eq_right hα, ite_eq_right hl, nbSV, ite_eq_right hα, ite_eq_right hl]
        simp only [edgeClassAt, ite_eq_left hu.symm]
        cases ht : tailClass n ℓ (s.child (decide (α = s.parentColor + 2))) with
        | none => simp
        | some b =>
          have hmem := (nbv_tailClass_some ht).1
          simp only [dite_eq_left hmem, Option.map_some, ↓reduceIte, Query.permutationAnswer]
          rw [nbv_permApplyInv_toInput π hmem]

/-- **`Nb_C` of full databases is `Nb_σ`**: with the databases of a permutation register state,
the partial neighbor map is the neighbor function of `toInput π` on structural indices
([WT26]: `Nb_C` uses `C_b` exactly as `Nb_σ` uses `σ_b`). -/
theorem nbC_ofPermutation (π : PermReg (regSize n ℓ)) (v : Label n) (α : Color) :
    nbC (fun j => Database.ofPermutation (π j)) v α = some (nbIdx (toInput π).2 v α) := by
  rw [← nbVia_perm π v α, nbC]
  refine congrArg (fun look => nbVia look v α)
    (funext fun b => funext fun inv => funext fun e => ?_)
  cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, Database.inverse_ofPermutation,
    Database.lookup_ofPermutation, Query.permutationAnswer]

/-- **The neighbor of the queried vertex** `sF(l, α, L, C) = Nb_C(L⁻¹(l), α)` [WT26, (37)] (with
`L⁻¹(0) = 0`), and `⊥` if `l ∉ Im(L) ∪ {0}`. -/
def sF (D : DbReg (regSize n ℓ)) (l : Label n) (α : Color) : Option (Label n) :=
  (labelInv D l).bind fun v => nbC D v α

/-- **The edge query of vertex `v` with color `α`**: the permuted class `b` of `e = e_α(v)`, the
direction (`true` if `v` is the head of `e`, so that the query is `σ_b⁻¹(e)`) and the point of
`e`; `none` if `v` is not a structural vertex, the color is missing, or `e` is not permuted
([WT26, (35)]). -/
def edgeInstr (v : Label n) (α : Color) : Instr (regSize n ℓ) :=
  match labelSV? v with
  | none => none
  | some s =>
    match edgeAt s α with
    | none => none
    | some (t, isHead) =>
      match edgeClassAt (ℓ := ℓ) t α with
      | none => none
      | some b =>
        if h : t ∈ edgeSet n ℓ b then some ⟨some b, isHead, (edgeEquiv n ℓ b).symm ⟨t, h⟩⟩
        else none

/-! ### The recording operators -/

/-- The flip `D_j ↦ D_j⁻¹` of database register `j`. -/
def flipReg (j : Reg ℓ) : Equiv.Perm (DbReg (regSize n ℓ)) :=
  Function.Involutive.toPerm (fun D => Function.update D j (D j).inverse) fun D => by
    simp

/-- **Compression of one register**: Kim's `pC_x` on database register `j` (`inv = false`), or
`F pC_x F` (`inv = true`, `F` the flip of register `j`), with workspace `X`. -/
def compressReg (X : Type*) [Fintype X] (j : Reg ℓ) (inv : Bool) (x : Fin (regSize n ℓ j)) :
    EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ] EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) :=
  let C : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ] _ :=
    (compressAt (regSize n ℓ) X j x).toContinuousLinearEquiv
  let F : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ] _ :=
    (Query.linearLift ((Equiv.refl X).prodCongr (flipReg (n := n) j))).toContinuousLinearEquiv
  if inv then F ∘L C ∘L F else C

section BasisCtrl

variable {B K : Type*} [Fintype B]

/-- Coordinates-free form of `basisCtrl`: `basisCtrl op ψ = ∑_b op b (ψ_b |b⟩)`. -/
theorem basisCtrl_apply (op : B → (EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B))
    (ψ : EuclideanSpace ℂ B) :
    basisCtrl op ψ = ∑ b, op b (diagProj (fun c => c = b) ψ) := by
  simp only [basisCtrl, sum_apply, ContinuousLinearMap.comp_apply]

private theorem sum_diagProj_eq_self (ψ : EuclideanSpace ℂ B) :
    ∑ b, diagProj (fun c => c = b) ψ = ψ := by
  ext c
  simp [WithLp.ofLp_sum, diagProj_apply]

/-- **Sector formula for a basis-controlled operator**: if the operator `op b` selected by `b`
depends only on a control value `κ b` and keeps the set of basis states with that control value,
then on that set `basisCtrl op` acts as `op b`. -/
theorem diagProj_basisCtrl (κ : B → K)
    (op : B → (EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B))
    (hop : ∀ b c, κ c = κ b → op c = op b)
    (hkeep : ∀ b φ, SupportedOn (fun c => κ c = κ b) φ →
      SupportedOn (fun c => κ c = κ b) (op b φ))
    (b₀ : B) (ψ : EuclideanSpace ℂ B) :
    diagProj (fun c => κ c = κ b₀) (basisCtrl op ψ) =
      op b₀ (diagProj (fun c => κ c = κ b₀) ψ) := by
  have hterm : ∀ b, diagProj (fun c => κ c = κ b₀) (op b (diagProj (fun c => c = b) ψ)) =
      op b₀ (diagProj (fun c => κ c = κ b₀) (diagProj (fun c => c = b) ψ)) := by
    intro b
    by_cases hb : κ b = κ b₀
    · have hsupp : SupportedOn (fun c => κ c = κ b₀) (diagProj (fun c => c = b) ψ) := by
        intro c hc
        rw [diagProj_apply, ite_eq_right]
        rintro rfl
        exact hc hb
      rw [hop b₀ b hb, (supportedOn_iff_diagProj _ _).mp hsupp,
        (supportedOn_iff_diagProj _ _).mp (hkeep b₀ _ hsupp)]
    · have hsupp : SupportedOn (fun c => κ c = κ b) (diagProj (fun c => c = b) ψ) := by
        intro c hc
        rw [diagProj_apply, ite_eq_right]
        rintro rfl
        exact hc rfl
      have h0 : diagProj (fun c => κ c = κ b₀) (diagProj (fun c => c = b) ψ) = 0 := by
        ext c
        rw [diagProj_apply, diagProj_apply, PiLp.zero_apply]
        split_ifs with h1 h2
        · subst h2
          exact absurd h1 hb
        · rfl
        · rfl
      rw [h0, map_zero]
      ext c
      rw [diagProj_apply, PiLp.zero_apply]
      split_ifs with hc
      · exact hkeep b _ hsupp c fun h => hb (h.symm.trans hc)
      · rfl
  rw [basisCtrl_apply, map_sum, Finset.sum_congr rfl fun b _ => hterm b, ← map_sum, ← map_sum,
    sum_diagProj_eq_self]

/-- Coordinates of a basis-controlled operator with a kept control. -/
theorem basisCtrl_apply_coord (κ : B → K)
    (op : B → (EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B))
    (hop : ∀ b c, κ c = κ b → op c = op b)
    (hkeep : ∀ b φ, SupportedOn (fun c => κ c = κ b) φ →
      SupportedOn (fun c => κ c = κ b) (op b φ))
    (ψ : EuclideanSpace ℂ B) (b : B) :
    basisCtrl op ψ b = op b (diagProj (fun c => κ c = κ b) ψ) b := by
  have h := congrArg (fun v : EuclideanSpace ℂ B => v b) (diagProj_basisCtrl κ op hop hkeep b ψ)
  simpa only [diagProj_apply, ↓reduceIte] using h

/-- **A basis-controlled family of involutions keeping its control is an involution.** -/
theorem basisCtrl_basisCtrl (κ : B → K)
    (op : B → (EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B))
    (hop : ∀ b c, κ c = κ b → op c = op b)
    (hkeep : ∀ b φ, SupportedOn (fun c => κ c = κ b) φ →
      SupportedOn (fun c => κ c = κ b) (op b φ))
    (hinv : ∀ b φ, op b (op b φ) = φ) (ψ : EuclideanSpace ℂ B) :
    basisCtrl op (basisCtrl op ψ) = ψ := by
  ext b
  rw [basisCtrl_apply_coord κ op hop hkeep, diagProj_basisCtrl κ op hop hkeep, hinv,
    diagProj_apply, ite_eq_left rfl]

private theorem norm_sq_eq_sum_fiber (κ : B → K) (v : EuclideanSpace ℂ B) :
    ‖v‖ ^ 2 = ∑ k ∈ Finset.univ.image κ, ‖diagProj (fun c => κ c = k) v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, diagProj_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [apply_ite]

/-- **A basis-controlled family of norm-preserving operators keeping its control preserves
norms.** -/
theorem norm_basisCtrl (κ : B → K)
    (op : B → (EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B))
    (hop : ∀ b c, κ c = κ b → op c = op b)
    (hkeep : ∀ b φ, SupportedOn (fun c => κ c = κ b) φ →
      SupportedOn (fun c => κ c = κ b) (op b φ))
    (hnorm : ∀ b φ, ‖op b φ‖ = ‖φ‖) (ψ : EuclideanSpace ℂ B) :
    ‖basisCtrl op ψ‖ = ‖ψ‖ := by
  have h : ‖basisCtrl op ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_sum_fiber κ, norm_sq_eq_sum_fiber κ ψ]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hk
    rw [diagProj_basisCtrl κ op hop hkeep, hnorm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Support transport through a basis-controlled operator: if every selected operator maps
vectors supported on `P` to vectors supported on `P'`, so does `basisCtrl op`. -/
theorem supportedOn_basisCtrl (op : B → (EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B))
    {P P' : B → Prop} (hop : ∀ b φ, SupportedOn P φ → SupportedOn P' (op b φ))
    {ψ : EuclideanSpace ℂ B} (hψ : SupportedOn P ψ) : SupportedOn P' (basisCtrl op ψ) := by
  rw [basisCtrl_apply]
  refine supportedOn_sum _ _ fun b _ => hop b _ fun c hc => ?_
  rw [diagProj_apply, hψ c hc, ite_self]

end BasisCtrl

/-- A norm-preserving involution is self-adjoint. -/
theorem isSelfAdjoint_of_involutive_of_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) (hinv : ∀ v, T (T v) = v)
    (hnorm : ∀ v, ‖T v‖ = ‖v‖) : IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  let L : E →ₗᵢ[ℂ] E := ⟨T.toLinearMap, hnorm⟩
  calc inner ℂ (T u) v = inner ℂ (L u) (L (T v)) := by simp [L, hinv]
    _ = inner ℂ u (T v) := L.inner_map_map u (T v)

section CompressReg

/-- `(linearLift e)⁻¹ ψ` at `a` is `ψ` at `e a`. -/
private theorem linearLift_symm_apply' {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (ψ : EuclideanSpace ℂ β) (a : α) : (Query.linearLift e).symm ψ a = ψ (e a) := by
  rw [linearLift_symm_eq, linearLift_apply_symm, Equiv.symm_symm]

/-- The compression of register `j` is an involution. -/
theorem compressAt_compressAt {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ} {X : Type*}
    [Fintype X] (j : κ) (x : Fin (s j)) (φ : EuclideanSpace ℂ (X × DbReg s)) :
    compressAt s X j x (compressAt s X j x φ) = φ := by
  simp only [compressAt, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    CompressedQuery.compression_involutive, LinearIsometryEquiv.symm_apply_apply]

/-- **The compression of register `j` keeps every property that depends only on the workspace,
the other registers and the base `D_j.erase x`** (it acts within the compression fibers). -/
theorem supportedOn_compressAt {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ} {X : Type*}
    [Fintype X] (j : κ) (x : Fin (s j)) (Q : X × DbReg s → Prop)
    (hQ : ∀ c c' : X × DbReg s, c.1 = c'.1 → (∀ i, i ≠ j → c.2 i = c'.2 i) →
      (c.2 j).erase x = (c'.2 j).erase x → Q c → Q c')
    {φ : EuclideanSpace ℂ (X × DbReg s)} (hφ : SupportedOn Q φ) :
    SupportedOn Q (compressAt s X j x φ) := by
  intro c hc
  have e1 : compressAt s X j x φ c = CompressedQuery.compression (X × RestD s j) x
      (Query.linearLift (splitW s X j) φ) ((c.1, fun i => c.2 i), c.2 j) :=
    linearLift_symm_apply' (splitW s X j) _ c
  have hsymm : ∀ (K : Database (s j)), (splitW s X j).symm ((c.1, fun i => c.2 i), K) =
      (c.1, (Equiv.piSplitAt j fun i => Database (s i)).symm (K, fun i => c.2 i)) := fun _ => rfl
  set ps := (Equiv.piSplitAt j fun i => Database (s i)).symm
  have hps : ∀ K K', K.erase x = K'.erase x →
      Q (c.1, ps (K, fun i => c.2 i)) → Q (c.1, ps (K', fun i => c.2 i)) := by
    intro K K' hK hq
    refine hQ (c.1, ps (K, fun i => c.2 i)) (c.1, ps (K', fun i => c.2 i)) rfl
      (fun i hi => ?_) ?_ hq
    · simp only [ps, piSplitAt_symm_apply_ne hi]
    · simp only [ps, piSplitAt_symm_apply_self, hK]
  rw [e1, CompressedQuery.compression_apply]
  refine supportedOn_pC_erase x (fun K => Q (c.1, ps (K, fun i => c.2 i))) ?_ (c.2 j) ?_
  · intro J hJ
    change Query.linearLift (splitW s X j) φ ((c.1, fun i => c.2 i), J) = 0
    rw [linearLift_apply_symm, hsymm]
    exact hφ _ fun hq => hJ (hps J (J.erase x) (Database.erase_erase J x).symm hq)
  · refine fun hq => hc ?_
    have h1 : c = (c.1, ps (c.2 j, fun i => c.2 i)) := by
      ext i
      · rfl
      · by_cases hi : i = j
        · subst hi
          simp only [ps, piSplitAt_symm_apply_self]
        · simp only [ps, piSplitAt_symm_apply_ne hi]
    rw [h1]
    exact hps _ _ (Database.erase_erase _ x) hq

variable (X : Type*) [Fintype X]

private theorem flipReg_apply (j : Reg ℓ) (D : DbReg (regSize n ℓ)) :
    flipReg j D = Function.update D j (D j).inverse := rfl

private theorem flipReg_flipReg (j : Reg ℓ) (D : DbReg (regSize n ℓ)) :
    flipReg j (flipReg j D) = D :=
  (flipReg j).left_inv D

/-- The flip of register `j` (with workspace `X`) is an involution. -/
private theorem flipLift_flipLift (j : Reg ℓ) (φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) :
    Query.linearLift ((Equiv.refl X).prodCongr (flipReg j))
      (Query.linearLift ((Equiv.refl X).prodCongr (flipReg j)) φ) = φ :=
  CompressedQuery.linearLift_involutive _ (fun p => Prod.ext rfl (flipReg_flipReg j p.2)) φ

/-- The forward compression of a register is Kim's `pC_x` on that register. -/
theorem compressReg_false (j : Reg ℓ) (x : Fin (regSize n ℓ j))
    (φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) :
    compressReg X j false x φ = compressAt (regSize n ℓ) X j x φ := by
  simp only [compressReg, Bool.false_eq_true, ↓reduceIte, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- The inverse compression of a register is `F pC_x F`. -/
theorem compressReg_true (j : Reg ℓ) (x : Fin (regSize n ℓ j))
    (φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) :
    compressReg X j true x φ = Query.linearLift ((Equiv.refl X).prodCongr (flipReg j))
      (compressAt (regSize n ℓ) X j x
        (Query.linearLift ((Equiv.refl X).prodCongr (flipReg j)) φ)) := by
  simp only [compressReg, ↓reduceIte, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- The compression of one register is an involution. -/
theorem compressReg_compressReg (j : Reg ℓ) (inv : Bool) (x : Fin (regSize n ℓ j))
    (φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) :
    compressReg X j inv x (compressReg X j inv x φ) = φ := by
  cases inv
  · rw [compressReg_false, compressReg_false, compressAt_compressAt]
  · rw [compressReg_true, compressReg_true, flipLift_flipLift, compressAt_compressAt,
      flipLift_flipLift]

/-- The compression of one register preserves norms. -/
theorem norm_compressReg (j : Reg ℓ) (inv : Bool) (x : Fin (regSize n ℓ j))
    (φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) :
    ‖compressReg X j inv x φ‖ = ‖φ‖ := by
  cases inv
  · rw [compressReg_false, LinearIsometryEquiv.norm_map]
  · rw [compressReg_true, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]

/-- **The compression of register `j` keeps every property that depends only on the workspace,
the other registers and the base of register `j`** (`D_j.erase x`, or `D_j⁻¹.erase x` for the
inverse compression). -/
theorem supportedOn_compressReg (j : Reg ℓ) (inv : Bool) (x : Fin (regSize n ℓ j))
    (Q : X × DbReg (regSize n ℓ) → Prop)
    (hQ : ∀ c c' : X × DbReg (regSize n ℓ), c.1 = c'.1 → (∀ i, i ≠ j → c.2 i = c'.2 i) →
      (if inv then (c.2 j).inverse else c.2 j).erase x =
        (if inv then (c'.2 j).inverse else c'.2 j).erase x → Q c → Q c')
    {φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hφ : SupportedOn Q φ) :
    SupportedOn Q (compressReg X j inv x φ) := by
  cases inv
  · rw [compressReg_false]
    exact supportedOn_compressAt j x Q (fun c c' h1 h2 h3 => hQ c c' h1 h2 (by simpa using h3)) hφ
  · rw [compressReg_true]
    have hF : ∀ (ζ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) (c : X × DbReg (regSize n ℓ)),
        Query.linearLift ((Equiv.refl X).prodCongr (flipReg j)) ζ c = ζ (c.1, flipReg j c.2) :=
      fun _ _ => rfl
    have h1 : SupportedOn (fun c => Q (c.1, flipReg j c.2))
        (compressAt (regSize n ℓ) X j x
          (Query.linearLift ((Equiv.refl X).prodCongr (flipReg j)) φ)) := by
      refine supportedOn_compressAt j x _ (fun c c' e1 e2 e3 hq => ?_) (fun c hc => ?_)
      · refine hQ _ _ (by rw [e1]) (fun i hi => ?_) ?_ hq
        · simp only [flipReg_apply, Function.update_of_ne hi, e2 i hi]
        · simpa only [flipReg_apply, Function.update_self, Database.inverse_inverse,
            ↓reduceIte] using e3
      · rw [hF]
        exact hφ _ hc
    intro c hc
    rw [hF]
    refine h1 _ ?_
    change ¬Q (c.1, flipReg j (flipReg j c.2))
    rwa [flipReg_flipReg]

/-- The compression of one register changes the total number of records by at most one. -/
theorem supportedOn_compressReg_totalSize (j : Reg ℓ) (inv : Bool) (x : Fin (regSize n ℓ j))
    {t : ℕ} {φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (fun c => totalSize c.2 ≤ t) φ) :
    SupportedOn (fun c => totalSize c.2 ≤ t + 1) (compressReg X j inv x φ) := by
  have hview : ∀ D : DbReg (regSize n ℓ),
      (if inv then (D j).inverse else D j).size = (D j).size := by
    intro D
    split_ifs
    · exact Database.inverse_size _
    · rfl
  have hsplit : ∀ D : DbReg (regSize n ℓ),
      totalSize D = (D j).size + ∑ i ∈ Finset.univ.erase j, (D i).size := fun D =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  set Q : X × DbReg (regSize n ℓ) → Prop := fun c =>
    ((if inv then (c.2 j).inverse else c.2 j).erase x).size +
      ∑ i ∈ Finset.univ.erase j, (c.2 i).size ≤ t
  have hQ : SupportedOn Q (compressReg X j inv x φ) := by
    refine supportedOn_compressReg X j inv x Q (fun c c' _ e2 e3 hq => ?_) ?_
    · have hsum : ∑ i ∈ Finset.univ.erase j, (c.2 i).size =
          ∑ i ∈ Finset.univ.erase j, (c'.2 i).size :=
        Finset.sum_congr rfl fun i hi => by rw [e2 i (Finset.ne_of_mem_erase hi)]
      simpa only [Q, e3, hsum] using hq
    · refine supportedOn_mono (fun c hc => ?_) hφ
      have h1 := Database.erase_size_le (if inv then (c.2 j).inverse else c.2 j) x
      rw [hview] at h1
      have h2 := hsplit c.2
      simp only [Q]
      omega
  refine supportedOn_mono (fun c hc => ?_) hQ
  have h1 := size_le_size_erase_add_one (if inv then (c.2 j).inverse else c.2 j) x
  rw [hview] at h1
  have h2 := hsplit c.2
  simp only [Q] at hc
  omega

end CompressReg

section Selected

variable {X : Type*} [Fintype X]

/-- An operator that is the identity or a one-register compression is an involution. -/
private theorem involutive_of_id_or_compressReg
    {T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hT : T = ContinuousLinearMap.id ℂ _ ∨ ∃ j inv x, T = compressReg X j inv x)
    (φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) : T (T φ) = φ := by
  rcases hT with rfl | ⟨j, inv, x, rfl⟩
  · rfl
  · exact compressReg_compressReg X j inv x φ

/-- An operator that is the identity or a one-register compression preserves norms. -/
private theorem norm_of_id_or_compressReg
    {T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hT : T = ContinuousLinearMap.id ℂ _ ∨ ∃ j inv x, T = compressReg X j inv x)
    (φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) : ‖T φ‖ = ‖φ‖ := by
  rcases hT with rfl | ⟨j, inv, x, rfl⟩
  · rfl
  · exact norm_compressReg X j inv x φ

/-- An operator that is the identity or a one-register compression adds at most one record. -/
private theorem totalSize_of_id_or_compressReg
    {T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hT : T = ContinuousLinearMap.id ℂ _ ∨ ∃ j inv x, T = compressReg X j inv x) {t : ℕ}
    {φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (fun c => totalSize c.2 ≤ t) φ) :
    SupportedOn (fun c => totalSize c.2 ≤ t + 1) (T φ) := by
  rcases hT with rfl | ⟨j, inv, x, rfl⟩
  · exact supportedOn_mono (fun _ h => by omega) hφ
  · exact supportedOn_compressReg_totalSize X j inv x hφ

end Selected

/-- `L⁻¹` reads only the label register. -/
theorem labelInv_congr {D D' : DbReg (regSize n ℓ)} (h : D none = D' none) :
    labelInv D = labelInv D' := by
  funext l
  unfold labelInv
  rw [h]

/-- The partial neighbor map reads only the edge registers. -/
theorem nbC_congr {D D' : DbReg (regSize n ℓ)} (h : ∀ b, D (some b) = D' (some b)) :
    nbC D = nbC D' := by
  simp only [nbC, h]

/-- An edge query is a query of an edge register. -/
theorem edgeInstr_eq_some {v : Label n} {α : Color} {j : Reg ℓ} {inv : Bool}
    {x : Fin (regSize n ℓ j)} (h : edgeInstr (ℓ := ℓ) v α = some ⟨j, inv, x⟩) :
    ∃ b, j = some b := by
  unfold edgeInstr at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split_ifs at h
        cases h
        exact ⟨_, rfl⟩

/-- **The control of `pC^{for}_{lab}` is kept by its compression**: if `sF(l, α, L, C) = w ≠
L⁻¹(l)` with `w = x + 1`, then a database state that agrees with `D` on the edge registers and on
`L.erase x` has the same `L⁻¹(l)` and the same `sF(l, α, L, C)` (the record `L(L⁻¹(l)) = l` is not
at `x`). -/
theorem forLabel_control_congr {D D' : DbReg (regSize n ℓ)} {l w : Label n} {α : Color}
    {x : Fin (labelMax n)} (hedge : ∀ b, D' (some b) = D (some b))
    (herase : (D' none).erase x = (D none).erase x) (hw : sF D l α = some w)
    (hne : some w ≠ labelInv D l) (hx : ptOfLabel? w = some x) :
    labelInv D' l = labelInv D l ∧ sF D' l α = some w := by
  obtain ⟨v, hv, -⟩ := Option.bind_eq_some_iff.mp hw
  have hlab : labelInv D' l = labelInv D l := by
    rw [hv] at hne
    unfold labelInv at hv ⊢
    rcases hp : ptOfLabel? l with _ | p
    · rfl
    · simp only [hp] at hv
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hv
      have hux : u ≠ x := by
        rintro rfl
        apply hne
        rw [finSuccEquiv_eq_some.mp hx]
        rfl
      have h1 : (D' none).inverse.lookup p = some u := by
        rw [Database.lookup_eq_some, Database.mem_inverse] at hu ⊢
        have h2 : (u, p) ∈ ((D none).erase x).edges := (Database.mem_erase _ _ _ _).mpr ⟨hu, hux⟩
        rw [← herase, Database.mem_erase] at h2
        exact h2.1
      simp only [h1, hu]
  refine ⟨hlab, ?_⟩
  unfold sF
  rw [hlab, nbC_congr hedge]
  exact hw

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The inverse-label compression** `pC^{inv}_{lab}` [WT26, (30)]: the inverse compression of the
label register at the queried label `l ∈ [M]`; the identity at `l = 0`, on the idle index and on
addresses above `M`. -/
def invLabelComp (n ℓ : ℕ) (W : Type) [Fintype W] [DecidableEq W] :
    EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
  basisCtrl fun p =>
    match queryOf p.1 with
    | some (l, _) =>
      match ptOfLabel? l with
      | some x => compressReg (QB n W) none true x
      | none => ContinuousLinearMap.id ℂ _
    | none => ContinuousLinearMap.id ℂ _

/-- **The controlled edge compression** `pC_{edge}` [WT26, (35)–(36)]: with `v = L⁻¹(l)` (and
`v = 0` at `l = 0`), the compression of the register of the class of `e = e_α(v)` at the point `e`
— forward if `v` is the tail of `e`, inverse if it is the head — when that class is permuted
(`edgeInstr`); the identity otherwise. -/
def edgeComp (n ℓ : ℕ) (W : Type) [Fintype W] [DecidableEq W] :
    EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
  basisCtrl fun p =>
    match queryOf p.1 with
    | none => ContinuousLinearMap.id ℂ _
    | some (l, α) =>
      match labelInv p.2 l with
      | none => ContinuousLinearMap.id ℂ _
      | some v =>
        match edgeInstr (ℓ := ℓ) v α with
        | some ⟨j, inv, x⟩ => compressReg (QB n W) j inv x
        | none => ContinuousLinearMap.id ℂ _

/-- **The forward-label compression** `pC^{for}_{lab}` [WT26, (38)–(39)]: with
`w = sF(l, α, L, C)`, the compression of the label register at `w` when `w ∉ {⊥, L⁻¹(l), 0}`; the
identity otherwise. -/
def forLabelComp (n ℓ : ℕ) (W : Type) [Fintype W] [DecidableEq W] :
    EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
  basisCtrl fun p =>
    match queryOf p.1 with
    | none => ContinuousLinearMap.id ℂ _
    | some (l, α) =>
      match sF p.2 l α with
      | none => ContinuousLinearMap.id ℂ _
      | some w =>
        if some w = labelInv p.2 l then ContinuousLinearMap.id ℂ _
        else
          match ptOfLabel? w with
          | some x => compressReg (QB n W) none false x
          | none => ContinuousLinearMap.id ℂ _

/-- The word XORed by `P` [WT26, after (39)]: `L(w)` for `w = sF(l, α, L, C) ∈ Dom(L) ∪ {0}`
(with `L(0) = 0`), and the zero word otherwise. -/
def answerWord (i : Option (Query n)) (D : DbReg (regSize n ℓ)) : Word n :=
  match queryOfIdx i with
  | none => fun _ => false
  | some (l, α) =>
    match (sF D l α).bind (labelVal D) with
    | some l' => labelWord l'
    | none => fun _ => false

/-- **The answer operator** `P` [WT26, after (39)]: XOR `answerWord` into the answer register (the
blank answer is fixed). -/
def answerXor (n ℓ : ℕ) (W : Type) [Fintype W] [DecidableEq W] :
    EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
  Query.linearLift (Query.registerBasis fun D =>
    Equiv.prodShear (Equiv.refl (Option (Query n))) fun i =>
      Equiv.prodCongr (Equiv.optionCongr (xorPerm (answerWord i D))) (Equiv.refl W))

/-- **The ordinary compressed welded trees oracle** [WT26, Definition 3.4, (40)]:
`cpWT = pC^{inv}_{lab} · pC_{edge}† · pC^{for}_{lab}† · P · pC^{for}_{lab} · pC_{edge} ·
pC^{inv}_{lab}†`. -/
def cpWT (n ℓ : ℕ) (W : Type) [Fintype W] [DecidableEq W] :
    EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
  invLabelComp n ℓ W ∘L ContinuousLinearMap.adjoint (edgeComp n ℓ W) ∘L
    ContinuousLinearMap.adjoint (forLabelComp n ℓ W) ∘L
    ((answerXor n ℓ W).toContinuousLinearEquiv :
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ] _) ∘L
    forLabelComp n ℓ W ∘L edgeComp n ℓ W ∘L ContinuousLinearMap.adjoint (invLabelComp n ℓ W)

/-! ### Unitarity and record growth -/

/-- `pC^{inv}_{lab}` is basis-controlled by the query, which its selected compressions keep. -/
private theorem invLabelComp_ctrl :
    ∃ op : QB n W × DbReg (regSize n ℓ) → (EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
        EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))),
      invLabelComp n ℓ W = basisCtrl op ∧
      (∀ b c, queryOf c.1 = queryOf b.1 → op c = op b) ∧
      (∀ b φ, SupportedOn (fun c => queryOf c.1 = queryOf b.1) φ →
        SupportedOn (fun c => queryOf c.1 = queryOf b.1) (op b φ)) ∧
      ∀ b, op b = ContinuousLinearMap.id ℂ _ ∨ ∃ j inv x, op b = compressReg (QB n W) j inv x := by
  refine ⟨_, rfl, fun b c h => ?_, fun b φ hφ => ?_, fun b => ?_⟩
  · rw [h]
  · split
    · split
      · exact supportedOn_compressReg _ _ _ _ _ (fun c c' e1 _ _ hc => e1 ▸ hc) hφ
      · exact hφ
    · exact hφ
  · split
    · split
      · exact Or.inr ⟨_, _, _, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl

/-- `pC_{edge}` is basis-controlled by the query and `L⁻¹`, which its selected compressions (of
edge registers) keep. -/
private theorem edgeComp_ctrl :
    ∃ op : QB n W × DbReg (regSize n ℓ) → (EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
        EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))),
      edgeComp n ℓ W = basisCtrl op ∧
      (∀ b c, (queryOf c.1, labelInv c.2) = (queryOf b.1, labelInv b.2) → op c = op b) ∧
      (∀ b φ, SupportedOn (fun c => (queryOf c.1, labelInv c.2) = (queryOf b.1, labelInv b.2)) φ →
        SupportedOn (fun c => (queryOf c.1, labelInv c.2) = (queryOf b.1, labelInv b.2))
          (op b φ)) ∧
      ∀ b, op b = ContinuousLinearMap.id ℂ _ ∨ ∃ j inv x, op b = compressReg (QB n W) j inv x := by
  refine ⟨_, rfl, fun b c h => ?_, fun b φ hφ => ?_, fun b => ?_⟩
  · simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  · split
    · exact hφ
    · split
      · exact hφ
      · split
        · rename_i heq
          obtain ⟨b', rfl⟩ := edgeInstr_eq_some heq
          refine supportedOn_compressReg _ _ _ _ _ (fun c c' e1 e2 _ hc => ?_) hφ
          rw [← hc, e1, labelInv_congr (e2 none (by simp))]
        · exact hφ
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inr ⟨_, _, _, rfl⟩
        · exact Or.inl rfl

/-- `pC^{for}_{lab}` is basis-controlled by the query, `sF(l, α, L, C)` and `L⁻¹(l)`, which its
selected compression keeps (`forLabel_control_congr`). -/
private theorem forLabelComp_ctrl :
    ∃ op : QB n W × DbReg (regSize n ℓ) → (EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
        EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))),
      forLabelComp n ℓ W = basisCtrl op ∧
      (∀ b c, (queryOf c.1, (queryOf c.1).map fun q => (sF c.2 q.1 q.2, labelInv c.2 q.1)) =
          (queryOf b.1, (queryOf b.1).map fun q => (sF b.2 q.1 q.2, labelInv b.2 q.1)) →
        op c = op b) ∧
      (∀ b φ, SupportedOn (fun c =>
          (queryOf c.1, (queryOf c.1).map fun q => (sF c.2 q.1 q.2, labelInv c.2 q.1)) =
            (queryOf b.1, (queryOf b.1).map fun q => (sF b.2 q.1 q.2, labelInv b.2 q.1))) φ →
        SupportedOn (fun c =>
          (queryOf c.1, (queryOf c.1).map fun q => (sF c.2 q.1 q.2, labelInv c.2 q.1)) =
            (queryOf b.1, (queryOf b.1).map fun q => (sF b.2 q.1 q.2, labelInv b.2 q.1)))
          (op b φ)) ∧
      ∀ b, op b = ContinuousLinearMap.id ℂ _ ∨ ∃ j inv x, op b = compressReg (QB n W) j inv x := by
  refine ⟨_, rfl, fun b c h => ?_, fun b φ hφ => ?_, fun b => ?_⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨hq, hmap⟩ := h
    rw [hq] at hmap ⊢
    rcases hb : queryOf b.1 with _ | ⟨l, α⟩
    · rfl
    · simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      simp only [hmap.1, hmap.2]
  · split
    · exact hφ
    · split
      · exact hφ
      · split
        · exact hφ
        · split
          · rename_i _ l α hb _ w hw hne _ x hx
            refine supportedOn_compressReg _ _ _ _ _ (fun c c' e1 e2 e3 hc => ?_) hφ
            simp only [Bool.false_eq_true, ↓reduceIte] at e3
            simp only [hb, Prod.mk.injEq, Option.map_some] at hc
            obtain ⟨hqc, hmap⟩ := hc
            simp only [hqc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
            obtain ⟨h1, h2⟩ := forLabel_control_congr (D := c.2) (D' := c'.2)
              (fun b => (e2 (some b) (by simp)).symm) e3.symm (hmap.1.trans hw)
              (by rwa [hmap.2]) hx
            rw [← e1, hqc, hb, Option.map_some, Option.map_some, h1, h2, hmap.2, hw]
          · exact hφ
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inr ⟨_, _, _, rfl⟩
          · exact Or.inl rfl

/-- `pC^{inv}_{lab}` adds at most one record. -/
theorem supportedOn_invLabelComp {t : ℕ} {φ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (fun p => totalSize p.2 ≤ t) φ) :
    SupportedOn (fun p => totalSize p.2 ≤ t + 1) (invLabelComp n ℓ W φ) := by
  obtain ⟨op, hT, -, -, hs⟩ := invLabelComp_ctrl (n := n) (ℓ := ℓ) (W := W)
  rw [hT]
  exact supportedOn_basisCtrl op (fun b _ h => totalSize_of_id_or_compressReg (hs b) h) hφ

/-- `pC_{edge}` adds at most one record. -/
theorem supportedOn_edgeComp {t : ℕ} {φ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (fun p => totalSize p.2 ≤ t) φ) :
    SupportedOn (fun p => totalSize p.2 ≤ t + 1) (edgeComp n ℓ W φ) := by
  obtain ⟨op, hT, -, -, hs⟩ := edgeComp_ctrl (n := n) (ℓ := ℓ) (W := W)
  rw [hT]
  exact supportedOn_basisCtrl op (fun b _ h => totalSize_of_id_or_compressReg (hs b) h) hφ

/-- `pC^{for}_{lab}` adds at most one record. -/
theorem supportedOn_forLabelComp {t : ℕ} {φ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (fun p => totalSize p.2 ≤ t) φ) :
    SupportedOn (fun p => totalSize p.2 ≤ t + 1) (forLabelComp n ℓ W φ) := by
  obtain ⟨op, hT, -, -, hs⟩ := forLabelComp_ctrl (n := n) (ℓ := ℓ) (W := W)
  rw [hT]
  exact supportedOn_basisCtrl op (fun b _ h => totalSize_of_id_or_compressReg (hs b) h) hφ

/-- `P` keeps the databases. -/
theorem supportedOn_answerXor {P : DbReg (regSize n ℓ) → Prop}
    {φ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))} (hφ : SupportedOn (fun p => P p.2) φ) :
    SupportedOn (fun p => P p.2) (answerXor n ℓ W φ) :=
  fun _ hc => hφ _ hc

variable (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)))

/-- `pC^{inv}_{lab}` is an involution. -/
theorem invLabelComp_invLabelComp : invLabelComp n ℓ W (invLabelComp n ℓ W ψ) = ψ := by
  obtain ⟨op, hT, hc, hk, hs⟩ := invLabelComp_ctrl (n := n) (ℓ := ℓ) (W := W)
  rw [hT]
  exact basisCtrl_basisCtrl (fun c => queryOf c.1) op hc hk
    (fun b => involutive_of_id_or_compressReg (hs b)) ψ

/-- `pC^{inv}_{lab}` is norm preserving. -/
theorem norm_invLabelComp : ‖invLabelComp n ℓ W ψ‖ = ‖ψ‖ := by
  obtain ⟨op, hT, hc, hk, hs⟩ := invLabelComp_ctrl (n := n) (ℓ := ℓ) (W := W)
  rw [hT]
  exact norm_basisCtrl (fun c => queryOf c.1) op hc hk (fun b => norm_of_id_or_compressReg (hs b)) ψ

/-- `pC_{edge}` is an involution (its control `L⁻¹(l)` is untouched by the edge compression). -/
theorem edgeComp_edgeComp : edgeComp n ℓ W (edgeComp n ℓ W ψ) = ψ := by
  obtain ⟨op, hT, hc, hk, hs⟩ := edgeComp_ctrl (n := n) (ℓ := ℓ) (W := W)
  rw [hT]
  exact basisCtrl_basisCtrl (fun c => (queryOf c.1, labelInv c.2)) op hc hk
    (fun b => involutive_of_id_or_compressReg (hs b)) ψ

/-- `pC_{edge}` is norm preserving. -/
theorem norm_edgeComp : ‖edgeComp n ℓ W ψ‖ = ‖ψ‖ := by
  obtain ⟨op, hT, hc, hk, hs⟩ := edgeComp_ctrl (n := n) (ℓ := ℓ) (W := W)
  rw [hT]
  exact norm_basisCtrl (fun c => (queryOf c.1, labelInv c.2)) op hc hk
    (fun b => norm_of_id_or_compressReg (hs b)) ψ

/-- `pC^{for}_{lab}` is an involution (its control `sF(l, α, L, C)` is untouched by the compression
at `w ≠ L⁻¹(l)`). -/
theorem forLabelComp_forLabelComp : forLabelComp n ℓ W (forLabelComp n ℓ W ψ) = ψ := by
  obtain ⟨op, hT, hc, hk, hs⟩ := forLabelComp_ctrl (n := n) (ℓ := ℓ) (W := W)
  rw [hT]
  exact basisCtrl_basisCtrl _ op hc hk (fun b => involutive_of_id_or_compressReg (hs b)) ψ

/-- `pC^{for}_{lab}` is norm preserving. -/
theorem norm_forLabelComp : ‖forLabelComp n ℓ W ψ‖ = ‖ψ‖ := by
  obtain ⟨op, hT, hc, hk, hs⟩ := forLabelComp_ctrl (n := n) (ℓ := ℓ) (W := W)
  rw [hT]
  exact norm_basisCtrl _ op hc hk (fun b => norm_of_id_or_compressReg (hs b)) ψ

/-- `P` is an involution. -/
theorem answerXor_answerXor : answerXor n ℓ W (answerXor n ℓ W ψ) = ψ := by
  refine CompressedQuery.linearLift_involutive _ ?_ ψ
  rintro ⟨⟨i, a, w⟩, D⟩
  cases a <;> simp [Query.registerBasis, xorPerm]

/-- `pC^{inv}_{lab}` is self-adjoint. -/
theorem isSelfAdjoint_invLabelComp : IsSelfAdjoint (invLabelComp n ℓ W) :=
  isSelfAdjoint_of_involutive_of_norm _ invLabelComp_invLabelComp norm_invLabelComp

/-- `pC_{edge}` is self-adjoint. -/
theorem isSelfAdjoint_edgeComp : IsSelfAdjoint (edgeComp n ℓ W) :=
  isSelfAdjoint_of_involutive_of_norm _ edgeComp_edgeComp norm_edgeComp

/-- `pC^{for}_{lab}` is self-adjoint. -/
theorem isSelfAdjoint_forLabelComp : IsSelfAdjoint (forLabelComp n ℓ W) :=
  isSelfAdjoint_of_involutive_of_norm _ forLabelComp_forLabelComp norm_forLabelComp

/-- `cpWT = pC^{inv}_{lab} pC_{edge} pC^{for}_{lab} P pC^{for}_{lab} pC_{edge} pC^{inv}_{lab}`, the
recording operators being self-adjoint. -/
theorem cpWT_apply : cpWT n ℓ W ψ = invLabelComp n ℓ W (edgeComp n ℓ W (forLabelComp n ℓ W
    (answerXor n ℓ W (forLabelComp n ℓ W (edgeComp n ℓ W (invLabelComp n ℓ W ψ)))))) := by
  simp only [cpWT, isSelfAdjoint_invLabelComp.adjoint_eq, isSelfAdjoint_edgeComp.adjoint_eq,
    isSelfAdjoint_forLabelComp.adjoint_eq, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]

/-- **`cpWT` is an involution** [WT26, (40)]. -/
theorem cpWT_cpWT : cpWT n ℓ W (cpWT n ℓ W ψ) = ψ := by
  simp only [cpWT_apply, invLabelComp_invLabelComp, edgeComp_edgeComp, forLabelComp_forLabelComp,
    answerXor_answerXor]

/-- **`cpWT` is norm preserving**. -/
theorem norm_cpWT : ‖cpWT n ℓ W ψ‖ = ‖ψ‖ := by
  simp only [cpWT_apply, norm_invLabelComp, norm_edgeComp, norm_forLabelComp,
    LinearIsometryEquiv.norm_map]

/-- **`cpWT` adds or removes at most six records**: it maps states with at most `t` records in
total to states with at most `t + 6`. -/
theorem supportedOn_cpWT {t : ℕ} (hψ : SupportedOn (fun p => totalSize p.2 ≤ t) ψ) :
    SupportedOn (fun p => totalSize p.2 ≤ t + 6) (cpWT n ℓ W ψ) := by
  have h3 := supportedOn_forLabelComp <| supportedOn_edgeComp <| supportedOn_invLabelComp hψ
  rw [cpWT_apply]
  exact supportedOn_invLabelComp <| supportedOn_edgeComp <| supportedOn_forLabelComp <|
    supportedOn_answerXor (P := fun D => totalSize D ≤ t + 1 + 1 + 1) h3

end QuantumQueryProblems.WeldedTrees.Compressed
