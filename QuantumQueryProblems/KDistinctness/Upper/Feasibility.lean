import QuantumQueryProblems.KDistinctness.Upper.Construction

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: feasibility of the Section 6 dual

[Bel12, Section 6, "Feasibility" and Lemma 9]. For every positive `KBounded k` input `x` and every
negative input `y`, the arcs that query a position where `x` and `y` differ, and on whose loaded
set the two inputs agree, contribute exactly `1`:

    ∑_e [x_{load e} ≠ y_{load e}] [state x e = state y e] ⟨amp x e, amp y e⟩ = 1.

This holds for all part sizes with `r + k ≤ n` (otherwise no `R ∈ V_1` is consistent with `x`)
and all positive weights; the cost bound fixes them later (`Main.lean`). Through the generic
arc-system dual (KU1: one block per arc, indexed by the side bit, the arc, the state and the
component), the identity is the constraint of a `DualPairOn` on the pairs with different outputs;
pairs with equal outputs vanish by the side bit.

Proof outline (formalization plan, (F1)–(F7)): only arcs taken by `x` contribute, each for one
consistent `R` (F1); prefix stability (F2) and monotonicity of disagreement (F3); the first
disagreement on `R` contributes `q` and nothing else does (F4); if `x` and `y` agree on `R`, the
least `s` with `x_{a_s} ≠ y_{a_s}` selects stage `II.s` (F5), whose blocks contribute `q` by the
fault lemma (F6) and the inclusion–exclusion of Lemma 9 (F7).
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-- **Feasibility of the Section 6 dual** [Bel12, Section 6 and Lemma 9]: for `k ≥ 2`, part sizes
with `r + k ≤ n` and positive weights, every positive `KBounded k` input `x` and every negative
input `y` satisfy the dual constraint with value `1`. -/
theorem feasible (hk : 2 ≤ k) (r : ℕ → ℕ) (hr : totalSize k r + k ≤ n) (w : Weights)
    (hw : w.Pos) {x y : Fin n → σ} (hx : KBounded k x) (hxp : kdFun k x = true)
    (hy : kdFun k y = false) :
    (∑ e : Arc n k, if x e.load = y e.load then 0 else
      if state x e = state y e then ∑ c : Fin 2, amp k r w x e c * amp k r w y e c else 0) = 1 := by
  sorry

end QuantumQueryProblems.KDistinctness.Upper
