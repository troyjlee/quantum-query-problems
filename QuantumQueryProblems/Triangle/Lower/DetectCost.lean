import QuantumQueryProblems.Triangle.Lower.Main
import QuantumQueryComplexity.Quantum.Characterization
import QuantumQueryComplexity.Quantum.Simulation
import QuantumQueryComplexity.Duality.Main
import QuantumQueryComplexity.OrAnd

/-!
# The cost of triangle detection, and its regularity

Triangle detection on `m` vertices as a **total** Boolean function of the pair bits:
`triDetect m x` is `true` iff the graph whose edges are the non-diagonal pairs read `true` by `x`
(`graphOf x`) contains a triangle. Diagonal bits are ignored. Its bounded-error XOR query
complexity is `detCost m`, the `D(m)` of the search-to-decision reduction of
Cornelissen–Gilani–Patro [CGP26, Lemma 3.4].

Two properties of `D` drive that reduction:

* **Monotonicity** (`detCost_mono`): `D(m) ≤ D(m')` for `m ≤ m'`. A graph on `m` vertices is
  padded with isolated vertices; the padding is the library's index restriction with known zeros.
* **Regularity** (`detCost_regular`): `√k · D(m) ≤ 2¹⁵·72 · D(km)`. A graph on `km` vertices can
  be `k` disjoint graphs on `m` vertices, so `triDetect (km)` contains `OR_k ∘ triDetect m` as a
  restriction. The library's characterization `(1/72)·ADV± ≤ Qˣ_{1/3} ≤ 2¹⁵·ADV±`
  (`xorQQuery_characterized_by_advPM`), exact composition `ADV±(f ∘ g) = ADV±(f)·ADV±(g)`
  (`advPM_composeFun_eq`) and `√k ≤ ADV±(OR_k)` (`sqrt_card_le_advPM_orN`) then give the bound.
  [CGP26] cite Reichardt's composition theorem for this step.

Regularity bounds the cost at small sizes by the cost at large sizes. This is what lets the
reduction recurse on smaller vertex sets without a logarithmic loss.

## Main definitions

* `graphOf x`, `triDetect m`, `detCost m`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

/-- The graph on `Fin m` whose edges are the non-diagonal pairs read `true` by `x`. -/
def graphOf {m : ℕ} (x : Sym2 (Fin m) → Bool) : SimpleGraph (Fin m) :=
  SimpleGraph.fromEdgeSet {e | x e = true}

/-- **Triangle detection on `m` vertices**, a total Boolean function of the pair bits: `true` iff
`graphOf x` contains a triangle. -/
noncomputable def triDetect (m : ℕ) (x : Sym2 (Fin m) → Bool) : Bool := by
  classical exact decide (¬ (graphOf x).CliqueFree 3)

/-- **The detection cost** `D(m)`: the bounded-error (error `1/3`) XOR query complexity of
`triDetect m`. -/
noncomputable def detCost (m : ℕ) : ℕ :=
  xorQQueryOn (id : (Sym2 (Fin m) → Bool) → Sym2 (Fin m) → Bool) (triDetect m) (1 / 3)

/-- Reading a graph's adjacency bits and forgetting the diagonal gives the graph back. -/
theorem graphOf_adjRead {N : ℕ} (G : SimpleGraph (Fin N)) : graphOf (adjRead G) = G := by
  sorry

/-- On adjacency bits, `triDetect` answers whether the graph contains a triangle. -/
theorem triDetect_adjRead {N : ℕ} (G : SimpleGraph (Fin N)) :
    triDetect N (adjRead G) = true ↔ ¬ G.CliqueFree 3 := by
  sorry

/-- **Monotonicity**: detection on `m` vertices is no harder than on `m' ≥ m` vertices. -/
theorem detCost_mono {m m' : ℕ} (h : m ≤ m') : detCost m ≤ detCost m' := by
  sorry

/-- **Regularity**: `√k · D(m) ≤ 2¹⁵·72 · D(km)` for `k ≥ 1`, where `2¹⁵·72 = 2359296`. -/
theorem detCost_regular {k m : ℕ} (hk : 0 < k) :
    Real.sqrt k * detCost m ≤ 2359296 * detCost (k * m) := by
  sorry

end QuantumQueryProblems.Triangle.Lower
