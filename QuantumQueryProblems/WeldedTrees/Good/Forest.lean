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

/-- **Abstract vertices are indexed by `Fin m` with `m ≤ 2 t`**: every vertex has a label or an
edge, so `m ≤ 2 (|E(H)| + |Dom(λ_H)|)`. -/
theorem AbsForest.card_le_two_mul_records (H : AbsForest n m) : m ≤ 2 * H.records := by
  sorry

end QuantumQueryProblems.WeldedTrees.Good
