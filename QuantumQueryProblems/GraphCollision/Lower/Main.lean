import QuantumQueryProblems.GraphCollision.Lower.QueryBound
import QuantumQueryProblems.GraphCollision.Lower.Estimates
import QuantumQueryProblems.GraphCollision.Padding
import QuantumQueryComplexity.Quantum.Simulation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 6.1: the lower bound on the incidence graph

[CGKLPZ26, Theorem 6.1 and its proof]. Let `F` be a finite field with `q = |F|` elements, `G_q`
its point–line incidence graph (`incGraph F`, `2q²` vertices), `L = ln q`, and take the
parameters (6.1): `r = L/(8q)`, `p = r (1 − r)^{−(q−1)}`, `k = ⌈1/(q p²)⌉`. Assume (6.1)
(`ParamCond q`).

**The adversary ratio.** By Lemma 6.4 and `ParamCond.div_three_le_sqrt`, `‖Γ‖ ≥ q √L / 3`
(`ParamCond.div_three_le_norm`). By the denominator bound of `QueryBound` and
`ParamCond.denominator_le`, for every vertex `v`,

    ‖Γ ∘ Δ_v‖ ≤ 10 + ‖Γ‖ · 2 √p (1 + q r)/k ≤ ‖Γ‖ (30/(q √L) + 100/(q √L)),

that is, `‖Γ ∘ Δ_v‖ ≤ ‖Γ‖ · 130/(q √L)` (`ParamCond.norm_hadamard_queryMask_le_ratio`).

**The operational bound.** The rows of `Γ` are positive and its columns negative inputs of the
total function `graphCollision G_q` (`graphCollision_posRead`, `graphCollision_negRead`), and
`queryMask F v` is the library's `rectDOn posRead negRead v`. The library's rectangular adversary
bound (Lemma 2.10, `le_of_computes_rect`) with `c = ‖Γ‖ · 130/(q √L)` gives
`(1/36) · q √L / 130 ≤ t` for every algorithm that computes `graphCollision G_q` with error at most
`1/3` in `t` queries, on every finite workspace (`ParamCond.le_of_computes`).

**Theorem 6.1.** For every finite field with `q ≥ 2^20` elements (so that (6.1) holds), every
such algorithm makes at least `q √(ln q)/5000` value queries (`theorem_6_1`), so
`Q₂(gc_{G_q}) ≥ q √(ln q)/5000` (`theorem_6_1_boundedErrorQQuery`). In the XOR-oracle model, through
the library's simulation (two value queries per XOR query), the bound is `q √(ln q)/10000`
(`theorem_6_1_xor`, `theorem_6_1_xorQQuery`).

**Padding.** The same bound holds for `G_q` embedded in a larger vertex set with isolated vertices
(`theorem_6_1_map`): the rows and columns of `Γ` are read through `padInput e`, the masks at the
added vertices vanish, and the other masks are unchanged (see `Padding`).

Here `ln` is the natural logarithm (`Real.log`); queries use the library's value oracle unless
stated otherwise.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## The adversary ratio -/

/-- **The numerator for the parameters (6.1)** [CGKLPZ26, Lemma 6.4]: `‖Γ‖ ≥ q √(ln q)/3`. -/
theorem ParamCond.div_three_le_norm {q : ℕ} (h : ParamCond q) (hF : Fintype.card F = q) :
    q * √(Real.log q) / 3 ≤ ‖adversaryGamma F (gcR q) (gcP q) (gcK q)‖ := by
  sorry

/-- **The adversary ratio** [CGKLPZ26, proof of Theorem 6.1]: for every vertex `v`,
`‖Γ ∘ Δ_v‖ ≤ ‖Γ‖ · 130/(q √(ln q))`. -/
theorem ParamCond.norm_hadamard_queryMask_le_ratio {q : ℕ} (h : ParamCond q)
    (hF : Fintype.card F = q) (v : IncVertex F) :
    ‖adversaryGamma F (gcR q) (gcP q) (gcK q) ⊙ queryMask F v‖ ≤
      ‖adversaryGamma F (gcR q) (gcP q) (gcK q)‖ * (130 / (q * √(Real.log q))) := by
  sorry

/-! ## The operational bound -/

/-- **The library's rectangular adversary bound, applied to graph collision on `G_q`**
[CGKLPZ26, Lemma 2.10 and proof of Theorem 6.1]: every algorithm computing `graphCollision G_q`
with error at most `1/3` in `t` value queries, on every finite workspace, has
`(1/36) · q √(ln q)/130 ≤ t`. -/
theorem ParamCond.le_of_computes {q : ℕ} (h : ParamCond q) (hF : Fintype.card F = q) {W : Type}
    [Fintype W] [DecidableEq W] (A : QAlg (IncVertex F) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (1 / 36 : ℝ) * (q * √(Real.log q) / 130) ≤ t := by
  sorry

/-- **Theorem 6.1** [CGKLPZ26], value oracle: for a finite field with `q ≥ 2^20` elements, every
algorithm computing graph collision on `G_q` with error at most `1/3` in `t` queries, on every
finite workspace, has `q √(ln q)/5000 ≤ t`. -/
theorem theorem_6_1 (hq : 2 ^ 20 ≤ Fintype.card F) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (IncVertex F) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 5000 ≤ t := by
  sorry

/-- **Theorem 6.1** [CGKLPZ26], query complexity: `Q₂(gc_{G_q}) ≥ q √(ln q)/5000` for `q ≥ 2^20`. -/
theorem theorem_6_1_boundedErrorQQuery (hq : 2 ^ 20 ≤ Fintype.card F) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 5000 ≤
      boundedErrorQQuery (graphCollision (incGraph F)) := by
  sorry

/-- **Theorem 6.1** [CGKLPZ26], XOR oracle: `q √(ln q)/10000 ≤ t`, through the library's
simulation of an XOR query by two value queries. -/
theorem theorem_6_1_xor (hq : 2 ^ 20 ≤ Fintype.card F) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (IncVertex F) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 10000 ≤ t := by
  sorry

/-- **Theorem 6.1** [CGKLPZ26], XOR-oracle query complexity: at least `q √(ln q)/10000`. -/
theorem theorem_6_1_xorQQuery (hq : 2 ^ 20 ≤ Fintype.card F) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 10000 ≤
      xorQQueryOn id (graphCollision (incGraph F)) (1 / 3) := by
  sorry

/-- **Theorem 6.1 with isolated vertices** [CGKLPZ26, proof of Theorem 6.1]: for an embedding
`e` of the vertices of `G_q` into a finite type `V`, every algorithm computing graph collision on
the padded graph `G_q.map e` with error at most `1/3` in `t` value queries has
`q √(ln q)/5000 ≤ t`. -/
theorem theorem_6_1_map (hq : 2 ^ 20 ≤ Fintype.card F) {V : Type} [Fintype V] [DecidableEq V]
    (e : IncVertex F ↪ V) {W : Type} [Fintype W] [DecidableEq W] (A : QAlg V Bool Bool W)
    (t : ℕ) (hA : ComputesWithErrorOn A t id (graphCollision ((incGraph F).map e)) (1 / 3)) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 5000 ≤ t := by
  sorry

end

end QuantumQueryProblems.GraphCollision.Lower
