import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import QuantumQueryComplexity.Quantum.JointState.Conditioning
import QuantumQueryProblems.WeldedTrees.Oracle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees: the hard distributions and valid instances

[WT26, Section 3.1]. `D_prod` samples `σ = (σ_label, σ_edge)` uniformly from
`S_M^{(0)} × S_edge` (`Dprod`). The weld edges of `σ` form a 2-regular bipartite multigraph on the
leaves (each leaf has its two weld colors); it can split into several cycles, and two weld edges
can join the same pair of leaves. `D_sing` is `D_prod` conditioned on the event `S` that the weld
is a single cycle (`IsSingleCycle`), which for a 2-regular multigraph is the same as being
connected. Conditioning needs `0 < Pr[S]`; `Dsing` is defined by cases so that it does not
depend on a proof, and `probOf_isSingleCycle_pos` is the obligation that the first case holds.
By `Dsing_mass`, `D_sing` is the uniform distribution on the inputs with a single-cycle weld.

**Valid instances** (`IsWeldedTrees`) are defined independently of the construction, on a
neighbor function `F` on labels: each `F(·, α)` is an involution (the edges of each color form a
matching, so the coloring is proper), and there is a column function on the vertex labels such
that the entrance is the only vertex of column `0` and the exit the only one of column `2n + 1`,
non-vertex labels have no edges, every edge joins adjacent columns, every vertex of column `c` has
`upDeg n c` edge colors leading to column `c + 1` and `downDeg n c` leading to column `c − 1`
(two children and one parent in `T₁`, the reverse in `T₂`, and two weld edges on each side of the
weld), and the weld edges between columns `n` and `n + 1` form a connected graph, hence (being
2-regular) a single cycle. Columns `0, …, n` then form a binary tree of height `n` rooted at the
entrance, and columns `n + 1, …, 2n + 1` one rooted at the exit.

## Main definitions

* `weldGraph σ_edge`, `IsSingleCycle σ_edge`: the weld and the event `S`.
* `Dprod n ℓ`, `Dsing n ℓ`: the two distributions on `WTInput n ℓ`.
* `upDeg`, `downDeg`, `IsWeldedTrees n F entr exit`: labelled welded trees graphs.

## Main statements (to be proved in WT1)

* `probOf_isSingleCycle_pos`: `S` has positive probability (`n ≥ 2`).
* `Dsing_mass`: `D_sing` is uniform on the single-cycle inputs.
* `isWeldedTrees_of_mass_pos`: every input in the support of `D_sing` is a valid instance.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

variable {n ℓ : ℕ}

/-- **Weld adjacency**: a leaf `u` of `T₁` is joined, for each color `α ≠ χ(u)`, to the leaf
`swapSide (σ_{wld,α} u)` of `T₂`. -/
def WeldRel (σe : EdgePerm n ℓ) (u v : SVert n) : Prop :=
  u.InT1 ∧ u.IsLeaf ∧ ∃ α : Color, α ≠ u.parentColor ∧ v = (permApply σe (.inr α) u).swapSide

instance (σe : EdgePerm n ℓ) : DecidableRel (WeldRel σe) := fun u v =>
  inferInstanceAs (Decidable (u.InT1 ∧ u.IsLeaf ∧
    ∃ α : Color, α ≠ u.parentColor ∧ v = (permApply σe (.inr α) u).swapSide))

/-- **The weld** of `σ_edge`, as a simple graph on the structural vertices (its edges join the
leaves of `T₁` to those of `T₂`). -/
def weldGraph (σe : EdgePerm n ℓ) : SimpleGraph (SVert n) := SimpleGraph.fromRel (WeldRel σe)

instance (σe : EdgePerm n ℓ) : DecidableRel (weldGraph σe).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (WeldRel σe u v ∨ WeldRel σe v u)))

/-- **The event `S`** [WT26, Section 3.1]: the weld edges form a single cycle, i.e. any two leaves
are joined in the weld. (The weld is a 2-regular multigraph, so it is a single cycle iff it is
connected; a double edge would be a whole component.) -/
def IsSingleCycle (σe : EdgePerm n ℓ) : Prop :=
  ∀ u v : SVert n, u.IsLeaf → v.IsLeaf → (weldGraph σe).Reachable u v

instance : DecidablePred (IsSingleCycle (n := n) (ℓ := ℓ)) := fun σe =>
  inferInstanceAs (Decidable (∀ u v : SVert n, u.IsLeaf → v.IsLeaf → (weldGraph σe).Reachable u v))

/-- **`D_prod`** [WT26, Section 3.1]: `σ_label` and the permutations `σ_b` independent and
uniform. -/
noncomputable def Dprod (n ℓ : ℕ) : FinDist (WTInput n ℓ) := FinDist.uniform (WTInput n ℓ)

/-- **`D_sing = D_prod | S`** [WT26, Section 3.1]: `D_prod` conditioned on a single-cycle weld
(defined by cases; the event has positive probability by `probOf_isSingleCycle_pos`). -/
noncomputable def Dsing (n ℓ : ℕ) : FinDist (WTInput n ℓ) :=
  if h : 0 < (Dprod n ℓ).probOf (fun σ : WTInput n ℓ => IsSingleCycle σ.2) then
    (Dprod n ℓ).condOn _ h
  else Dprod n ℓ

/-- **The single-cycle event has positive probability**: some edge permutation welds the leaves
into one cycle. -/
theorem probOf_isSingleCycle_pos (hn : 2 ≤ n) :
    0 < (Dprod n ℓ).probOf (fun σ : WTInput n ℓ => IsSingleCycle σ.2) := by
  sorry

/-- **`D_sing` is uniform on the single-cycle inputs.** -/
theorem Dsing_mass (hn : 2 ≤ n) (σ : WTInput n ℓ) :
    (Dsing n ℓ).mass σ =
      if IsSingleCycle σ.2 then
        1 / ((Finset.univ.filter fun τ : WTInput n ℓ => IsSingleCycle τ.2).card : ℝ)
      else 0 := by
  sorry

/-- The number of edge colors at a vertex of column `c` leading to column `c + 1`. -/
def upDeg (n c : ℕ) : ℕ := if c ≤ n then 2 else if c ≤ 2 * n then 1 else 0

/-- The number of edge colors at a vertex of column `c` leading to column `c − 1`. -/
def downDeg (n c : ℕ) : ℕ := if c = 0 then 0 else if c ≤ n then 1 else 2

/-- **A labelled welded trees graph of height `n`** with entrance `entr` and exit `ext`, given by
its neighbor function `F` on labels (an absent edge is a fixed point). -/
def IsWeldedTrees (n : ℕ) (F : Label n → Color → Label n) (entr ext : Label n) : Prop :=
  (∀ l α, F (F l α) α = l) ∧
  ∃ col : Label n → Option ℕ,
    (∀ l, col l = some 0 ↔ l = entr) ∧
    (∀ l, col l = some (2 * n + 1) ↔ l = ext) ∧
    (∀ l c, col l = some c → c ≤ 2 * n + 1) ∧
    (∀ l α, col l = none → F l α = l) ∧
    (∀ l c α, col l = some c → F l α ≠ l →
      col (F l α) = some (c + 1) ∨ ∃ c', col (F l α) = some c' ∧ c' + 1 = c) ∧
    (∀ l c, col l = some c →
      (Finset.univ.filter fun α => F l α ≠ l ∧ col (F l α) = some (c + 1)).card = upDeg n c ∧
      (Finset.univ.filter fun α => F l α ≠ l ∧
        ∃ c', col (F l α) = some c' ∧ c' + 1 = c).card = downDeg n c) ∧
    (∀ l l', (col l = some n ∨ col l = some (n + 1)) → (col l' = some n ∨ col l' = some (n + 1)) →
      (SimpleGraph.fromRel fun a b =>
        col a = some n ∧ col b = some (n + 1) ∧ ∃ α, F a α = b).Reachable l l')

/-- **The support of `D_sing` consists of valid welded trees instances**, with entrance `0` and
exit `σ_label(2^{n+1} − 1)`. -/
theorem isWeldedTrees_of_mass_pos (hn : 2 ≤ n) (σ : WTInput n ℓ) (h : 0 < (Dsing n ℓ).mass σ) :
    IsWeldedTrees n (nbLabel σ) 0 (exitLabel σ) := by
  sorry

end QuantumQueryProblems.WeldedTrees
