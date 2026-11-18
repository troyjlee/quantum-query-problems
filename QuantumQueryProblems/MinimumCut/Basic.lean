import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Minimum cut: weighted graphs, cuts and the three outputs

Simon Apers and Troy Lee, *Quantum complexity of minimum cut* [AL], Section 2.1.

A weighted graph on a finite vertex type `V` is a symmetric, loopless, nonnegative weight function
`w : V → V → ℚ` (`WGraph`). Weight `0` means that there is no edge, so the edges are the
unordered pairs of positive weight (`WGraph.edges`). Rational weights cover the paper's binary
fixed-point weights exactly.

A **shore** is a set `S` with `∅ ≠ S ≠ V` (`IsShore`); its cut `Δ(S)` consists of the edges with
exactly one endpoint in `S` (`cutEdges`), of weight `w(Δ(S)) = ∑_{u ∈ S, v ∉ S} w(u, v)`
(`cutWeight`). The minimum cut value is `λ(G) = min_S w(Δ(S))` (`minCut`, defined as `0` when
`V` has fewer than two vertices and there is no shore). The two shores `S` and `Sᶜ` give the same
cut (`cutWeight_compl`, `cutEdges_compl`).

The three outputs distinguished by the paper, as relations on a graph:

* the **value** `λ(G)` (`minCut`, a function);
* a **minimum-cut shore**, either orientation (`IsMinShore`);
* the **edges of an `α`-approximate minimum cut**, `Δ(S)` for a shore with
  `w(Δ(S)) ≤ α λ(G)` (`IsApproxMinShore`, `IsApproxCutEdges`).

## Main definitions

* `WGraph V`, `WGraph.nbrs`, `WGraph.deg`, `WGraph.wPair`, `WGraph.edges`.
* `IsShore`, `cutWeight`, `minCut`, `cutEdges`.
* `IsMinShore`, `IsApproxMinShore`, `IsApproxCutEdges`.
-/

namespace QuantumQueryProblems.MinimumCut

open Finset

/-- **A weighted graph** [AL, Section 2.1]: symmetric, loopless, nonnegative rational weights.
Weight `0` means no edge. -/
structure WGraph (V : Type) where
  /-- The weight of the pair `{u, v}`. -/
  w : V → V → ℚ
  /-- Undirected: `w(u, v) = w(v, u)`. -/
  symm : ∀ u v, w u v = w v u
  /-- No loops. -/
  loopless : ∀ v, w v v = 0
  /-- Nonnegative weights. -/
  nonneg : ∀ u v, 0 ≤ w u v

namespace WGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V)

/-- The neighbours of `v`: the vertices joined to `v` by an edge of positive weight. -/
def nbrs (v : V) : Finset V := univ.filter fun u => 0 < G.w v u

/-- The (unweighted) degree of `v`: its number of neighbours. -/
def deg (v : V) : ℕ := (G.nbrs v).card

/-- The weight as a function of the unordered pair. -/
def wPair : Sym2 V → ℚ := Sym2.lift ⟨G.w, G.symm⟩

/-- The edges: the unordered pairs of positive weight (loops have weight `0`). -/
def edges : Finset (Sym2 V) := univ.filter fun e => 0 < G.wPair e

@[simp] lemma wPair_mk (u v : V) : G.wPair s(u, v) = G.w u v := rfl

end WGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A shore** [AL, Section 2.1]: a nonempty proper subset of the vertices. -/
def IsShore (S : Finset V) : Prop := S.Nonempty ∧ Sᶜ.Nonempty

instance : DecidablePred (IsShore (V := V)) := fun S => by unfold IsShore; infer_instance

/-- **The weight of the cut** `Δ(S)`: `∑_{u ∈ S} ∑_{v ∉ S} w(u, v)`. Each edge with exactly one
endpoint in `S` is counted once. -/
def cutWeight (G : WGraph V) (S : Finset V) : ℚ := ∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v

/-- **The minimum cut value** `λ(G)`, the least cut weight over all shores; `0` if `V` has fewer
than two vertices (no shore). -/
def minCut (G : WGraph V) : ℚ :=
  if h : (univ.filter (IsShore (V := V))).Nonempty then
    (univ.filter (IsShore (V := V))).inf' h (cutWeight G)
  else 0

/-- **The edges of the cut** `Δ(S)`: the edges with one endpoint in `S` and one outside. -/
def cutEdges (G : WGraph V) (S : Finset V) : Finset (Sym2 V) :=
  G.edges.filter fun e => ∃ u ∈ S, ∃ v ∈ Sᶜ, e = s(u, v)

/-- **A minimum-cut shore**: a shore whose cut weight is least among all shores. Both `S` and
`Sᶜ` are minimum-cut shores of the same cut (`isMinShore_compl`). -/
def IsMinShore (G : WGraph V) (S : Finset V) : Prop :=
  IsShore S ∧ ∀ T, IsShore T → cutWeight G S ≤ cutWeight G T

instance (G : WGraph V) : DecidablePred (IsMinShore G) := fun S => by
  unfold IsMinShore; infer_instance

/-- **An `α`-approximate minimum-cut shore** [AL, Section 2.1]: a shore with
`w(Δ(S)) ≤ α λ(G)`. -/
def IsApproxMinShore (G : WGraph V) (α : ℝ) (S : Finset V) : Prop :=
  IsShore S ∧ (cutWeight G S : ℝ) ≤ α * minCut G

noncomputable instance (G : WGraph V) (α : ℝ) : DecidablePred (IsApproxMinShore G α) :=
  Classical.decPred _

/-- **The edges of an `α`-approximate minimum cut**: `E = Δ(S)` for an `α`-approximate
minimum-cut shore `S`. -/
def IsApproxCutEdges (G : WGraph V) (α : ℝ) (E : Finset (Sym2 V)) : Prop :=
  ∃ S, IsApproxMinShore G α S ∧ cutEdges G S = E

noncomputable instance (G : WGraph V) (α : ℝ) : DecidablePred (IsApproxCutEdges G α) :=
  Classical.decPred _

variable (G : WGraph V)

/-- The cut weight counts the edges of the cut, each once:
`w(Δ(S)) = ∑_{e ∈ Δ(S)} w(e)`. -/
theorem cutWeight_eq_sum_cutEdges (S : Finset V) :
    cutWeight G S = ∑ e ∈ cutEdges G S, G.wPair e := by
  sorry

/-- `S` and `Sᶜ` have the same cut weight. -/
theorem cutWeight_compl (S : Finset V) : cutWeight G Sᶜ = cutWeight G S := by
  sorry

/-- `S` and `Sᶜ` have the same cut. -/
theorem cutEdges_compl (S : Finset V) : cutEdges G Sᶜ = cutEdges G S := by
  sorry

/-- Cut weights are nonnegative. -/
theorem cutWeight_nonneg (S : Finset V) : 0 ≤ cutWeight G S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => G.nonneg _ _

/-- `λ(G)` is at most the weight of every cut. -/
theorem minCut_le {S : Finset V} (hS : IsShore S) : minCut G ≤ cutWeight G S := by
  sorry

/-- With at least two vertices some shore attains `λ(G)`. -/
theorem exists_isMinShore (hV : 2 ≤ Fintype.card V) : ∃ S, IsMinShore G S := by
  sorry

/-- A minimum-cut shore is a shore of weight `λ(G)`. -/
theorem isMinShore_iff (S : Finset V) :
    IsMinShore G S ↔ IsShore S ∧ cutWeight G S = minCut G := by
  sorry

/-- The complement of a minimum-cut shore is a minimum-cut shore. -/
theorem isMinShore_compl {S : Finset V} (hS : IsMinShore G S) : IsMinShore G Sᶜ := by
  sorry

/-- For `α ≥ 1`, a minimum-cut shore is `α`-approximate. -/
theorem IsMinShore.isApproxMinShore {S : Finset V} (hS : IsMinShore G S) {α : ℝ} (hα : 1 ≤ α) :
    IsApproxMinShore G α S := by
  sorry

end QuantumQueryProblems.MinimumCut
