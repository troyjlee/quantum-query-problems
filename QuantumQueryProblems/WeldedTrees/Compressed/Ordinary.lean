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

/-- **`Nb_C` of full databases is `Nb_σ`**: with the databases of a permutation register state,
the partial neighbor map is the neighbor function of `toInput π` on structural indices
([WT26]: `Nb_C` uses `C_b` exactly as `Nb_σ` uses `σ_b`). -/
theorem nbC_ofPermutation (π : PermReg (regSize n ℓ)) (v : Label n) (α : Color) :
    nbC (fun j => Database.ofPermutation (π j)) v α = some (nbIdx (toInput π).2 v α) := by
  sorry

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

variable (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)))

/-- `pC^{inv}_{lab}` is an involution. -/
theorem invLabelComp_invLabelComp : invLabelComp n ℓ W (invLabelComp n ℓ W ψ) = ψ := by
  sorry

/-- `pC^{inv}_{lab}` is norm preserving. -/
theorem norm_invLabelComp : ‖invLabelComp n ℓ W ψ‖ = ‖ψ‖ := by
  sorry

/-- `pC_{edge}` is an involution (its control `L⁻¹(l)` is untouched by the edge compression). -/
theorem edgeComp_edgeComp : edgeComp n ℓ W (edgeComp n ℓ W ψ) = ψ := by
  sorry

/-- `pC_{edge}` is norm preserving. -/
theorem norm_edgeComp : ‖edgeComp n ℓ W ψ‖ = ‖ψ‖ := by
  sorry

/-- `pC^{for}_{lab}` is an involution (its control `sF(l, α, L, C)` is untouched by the compression
at `w ≠ L⁻¹(l)`). -/
theorem forLabelComp_forLabelComp : forLabelComp n ℓ W (forLabelComp n ℓ W ψ) = ψ := by
  sorry

/-- `pC^{for}_{lab}` is norm preserving. -/
theorem norm_forLabelComp : ‖forLabelComp n ℓ W ψ‖ = ‖ψ‖ := by
  sorry

/-- `P` is an involution. -/
theorem answerXor_answerXor : answerXor n ℓ W (answerXor n ℓ W ψ) = ψ := by
  sorry

/-- **`cpWT` is an involution** [WT26, (40)]. -/
theorem cpWT_cpWT : cpWT n ℓ W (cpWT n ℓ W ψ) = ψ := by
  sorry

/-- **`cpWT` is norm preserving**. -/
theorem norm_cpWT : ‖cpWT n ℓ W ψ‖ = ‖ψ‖ := by
  sorry

/-- **`cpWT` adds or removes at most six records**: it maps states with at most `t` records in
total to states with at most `t + 6`. -/
theorem supportedOn_cpWT {t : ℕ} (hψ : SupportedOn (fun p => totalSize p.2 ≤ t) ψ) :
    SupportedOn (fun p => totalSize p.2 ≤ t + 6) (cpWT n ℓ W ψ) := by
  sorry

end QuantumQueryProblems.WeldedTrees.Compressed
