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

## Main statements (to be proved in WT1)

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

/-- For each color, `Nb_σ(·, α)` is an involution [WT26, after (25)]. -/
theorem nbSV_nbSV (σe : EdgePerm n ℓ) (v : SVert n) (α : Color) :
    nbSV σe (nbSV σe v α) α = v := by
  sorry

/-- For each color, `F_σ(·, α)` is an involution. -/
theorem nbLabel_nbLabel (hn : 2 ≤ n) (σ : WTInput n ℓ) (l : Label n) (α : Color) :
    nbLabel σ (nbLabel σ l α) α = l := by
  sorry

/-- **The permuted classes are large** [WT26, Observation 3.3]: `|E_b| ≥ N_ℓ/4`. -/
theorem card_edgeSet_ge (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (b : EdgeClass ℓ) :
    2 ^ (n - ℓ) ≤ 4 * (edgeSet n ℓ b).card := by
  sorry

/-- **The weld classes have order `N`**: `|E_{wld,α}| ≥ N/2`. -/
theorem card_edgeSet_weld (hn : 1 ≤ n) (α : Color) :
    2 ^ n ≤ 2 * (edgeSet n ℓ (.inr α)).card := by
  sorry

end QuantumQueryProblems.WeldedTrees
