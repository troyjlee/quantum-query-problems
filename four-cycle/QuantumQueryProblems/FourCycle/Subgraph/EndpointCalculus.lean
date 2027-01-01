import QuantumQueryProblems.FourCycle.Quadratic.PivotTranslate
import QuantumQueryProblems.FourCycle.Subgraph.QueryBoundD
import QuantumQueryProblems.FourCycle.Subgraph.EndpointPivot

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the calculus of S3–S8 under the non-product count

Milestone E6a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`: every bound of S3–S8 on the path
from the single-slot count to the comparison bound of the map `Υ` at degree `d`
(`Extra.compBound_upsilonD`, for every extra family `Fc`) restated under `Quadratic.PivotBound`,
the count of the non-product indicator `Nᵢⱼ` (`Quadratic.NonProd`), in place of
`Quadratic.InteractionBound`, the count of the interaction indicator `Aᵢⱼ = CondBern.Interact`.
`Quadratic.Pivot` explains why the critical planting density needs the new count; milestone E5
proves it there (`forestPivotHyp_partnersGood_pow`). Additive: no existing declaration changes.

**The path.** The proof of `Extra.compBound_upsilonD` reaches the count through 33 theorems whose
statements take `InteractionBound`, `Extra.StarHyp` or `Extra.ForestHyp` (S4's and S7's hypotheses,
which contain it): [Ta, (15)] and [Ta, (22)] in `Quadratic`; (11) of `Subgraph.TwoSlot`; the first
bound of (13) and its steps in `Subgraph.Mixed`; the forms `S_k`, `J_k` and (9), (10), (11) in
`Subgraph.Powers`; one smoothing step, (14) and (15) in `Subgraph.SmoothingD`; (12) in
`Subgraph.Forests`; and (15) at the coefficients and `CompBound` in `Subgraph.QueryBoundD`. Their
proofs read the count only through the fields of the hypotheses and through six leaf lemmas, whose
own proofs inspect `Aᵢⱼ`. E3 proved five of them again with `Nᵢⱼ` ((13), the first step of (16),
(14), (4.18) in norm form and S3's (7)); the sixth, the symmetry `Aᵢⱼ = Aⱼᵢ`, is `nonProdOp_symm`
of this module, since E3's `nonProdOp_comm` asks `i ≠ j`.

**The dictionary** (`pivot_map`, `Quadratic.PivotTranslate`), in three groups:
* **the indicator**: `CondBern.Interact ↦ NonProd`, with its decidability instance, and its
  diagonal operator `CondBern.interactOp ↦ nonProdOp`;
* **the hypotheses**: `InteractionBound ↦ PivotBound`, `Extra.StarHyp ↦ Extra.StarPivotHyp` and
  `Extra.ForestHyp ↦ Extra.ForestPivotHyp` (E5), with `InteractionBound.b_nonneg`,
  `wmax_nonneg`, `mono` and `Extra.StarHyp.b_nonneg`. The check of `pivot_map` on the structures
  shows that `PivotBound` is `InteractionBound` with `Nᵢⱼ` in place of `Aᵢⱼ`: its constructor and
  each of its seven fields have the translated types of those of `InteractionBound` (the count
  field `nonProd_le` is the translation of `interact_le`; the other six are unchanged), and
  likewise `Extra.ForestPivotHyp` is `Extra.ForestHyp` with `Extra.StarPivotHyp` for
  `Extra.StarHyp`;
* **the leaves** (E3's proofs with `Nᵢⱼ`): (13) `sum_jNormSq_interactOp_le ↦
  sum_jNormSq_nonProdOp_le`; the first step of (16) and (14) (`jNormSq_varOp_comm_condDiff_le_sum`
  and `jNormSq_varOp_comm_condDiff_le` `↦ …_pivot`); (4.18) in norm form (the private
  `jNormSq_diffComm_le_two` of `Quadratic.SecondOrder` `↦ jNormSq_diffComm_le_nonProd_condDiff`);
  the symmetry `interactOp_comm ↦ nonProdOp_symm` (new here: E3's `nonProdOp_comm` asks `i ≠ j`;
  on the diagonal both sides are the same operator, so `nonProdOp_symm` holds for all `i, j`, as
  `interactOp_comm` does; `not_nonProd_self` adds that `Nᵢᵢ` never holds); and S3's (7)
  `jNormSq_varOp_comm_condDiff_le_of_degreeBound ↦ …_pivot`, through an adapter (E3 declares the
  workspace type after the instances of `ι`).

**The translations** (`pivot_translate`): each theorem `c` of the path gives `c_pivot`, whose
statement is that of `c` with every source of the dictionary replaced by its counterpart and whose
proof is that of `c`, translated; the kernel checks each. The headline ones:
* `Quadratic.sum_jNormSq_varOp_comm_condDiff_le_pivot` ([Ta, (15)]) and
  `Quadratic.sum_jNormSq_resolvent_condDiff_le_pivot` ([Ta, (22)]);
* `sum_re_jInner_condDiff_resolvent_le_pivot` ((11) at `k = 1`);
* `jNormSq_varOp_comm_ordProd_le_pivot` (the first bound of (13));
* `sPow_succ_le_pivot`, `sPow_succ_le_of_degreeBound_pivot` ((11)), `jPow_succ_le_pivot` and
  `le_jPow_succ_pivot` (the two directions of (10)), `jPow_partial_le_pivot` (the partial-sum
  consequence of (10), by induction) and `re_jInner_resolvent_pow_le_partial_pivot` ((9));
* `jNormSq_ordProd_resolvent_mul_le_pivot` (one smoothing step);
* `Extra.ForestFamily.sum_jNormSq_copyAvg_pow_le_pivot` ((12), second estimate),
  `Extra.ForestFamily.sum_jNormSq_ordProd_smooth_le_pivot` ((14)),
  `Extra.ForestFamily.famLev_queryErrPow_le_pivot` ((15)) and
  `Extra.famLev_queryErrPow_le_coef_pivot`;
* **`Extra.compBound_upsilonD_pivot`**: `CompBound` for `Υ = Extra.upsilonD T hE Fc q R d b` with
  the coefficients `alphaD` and `betaD` of S8, on every finite workspace, under
  `Extra.ForestPivotHyp T hE Fc q wmax G G' bm bd dI Λ` and the other hypotheses of
  `Extra.compBound_upsilonD`, unchanged.
The private `sPow_one_le`, `sPow_two_le`, `ten_even` and `ten_odd` of `Subgraph.Powers` become
private theorems of this module.

**Completeness.** `pivot_translate` refuses a proof that uses a constant outside the dictionary
whose type mentions a source, so each of the 33 proofs reaches the count only through the
dictionary. The driver `Test/EndpointCalculus.lean` checks this independently: every declaration
on the path from `Extra.compBound_upsilonD` whose type mentions the count, the interaction
indicator or the hypotheses is in the dictionary, and each translated statement is its source's
with the indicator and the hypotheses replaced.

**One proof for both indicators.** `InteractionBound.toPivot` (E3) and `Extra.StarHyp.toPivot`,
`Extra.ForestHyp.toPivot` (E5) turn the old hypotheses into the new ones with the same data, so
each statement of the path follows from its translation (the driver derives
`Extra.compBound_upsilonD` from `Extra.compBound_upsilonD_pivot`). The old declarations are not
changed.

**What is left for E6.** The closing step at `θ_P` (E6b: `Extra.compBound_upsilonD_pivot` at
`Fc = capFamily T H` with E5's `forestPivotHyp_partnersGood_pow`, E2's `rC_le_four_capFamily` and
the closing bounds of S8), the parameters (E6c) and the statements (E6d); see section 4 of the
plan.
-/

namespace QuantumQueryProblems.FourCycle.Quadratic

open QuantumQueryComplexity

variable {ι : Type} [Fintype ι] [DecidableEq ι] (μ : CondBern ι)

/-- **`Nᵢᵢ` never holds**: in the `{i, i}`-fibre the single insertion `01` is the double
insertion `11`, which cannot be both allowed and not. -/
theorem not_nonProd_self (i : ι) (x : ι → Bool) : ¬ NonProd μ i i x := by
  rintro ⟨-, h2, h3⟩
  simp only [fibrePt, Function.update_idem] at h2 h3
  exact h3 h2

/-- **`Nᵢⱼ = Nⱼᵢ` for all `i, j`** (`nonProdOp_comm` for `i ≠ j`; for `i = j` both sides are the
same operator), in the form of `interactOp_comm`. -/
theorem nonProdOp_symm (i j : ι) : nonProdOp μ i j = nonProdOp μ j i := by
  by_cases h : i = j
  · subst h
    rfl
  · exact nonProdOp_comm μ h

end QuantumQueryProblems.FourCycle.Quadratic

/-! ## The dictionary -/

/-! The indicator and its operator. -/

pivot_map QuantumQueryComplexity.CondBern.Interact =>
  QuantumQueryProblems.FourCycle.Quadratic.NonProd
pivot_map QuantumQueryComplexity.CondBern.instDecidablePredForallBoolInteract =>
  QuantumQueryProblems.FourCycle.Quadratic.instDecidablePredForallBoolNonProd
pivot_map QuantumQueryComplexity.CondBern.interactOp =>
  QuantumQueryProblems.FourCycle.Quadratic.nonProdOp

/-! The hypotheses and their basic facts. -/

pivot_map QuantumQueryProblems.FourCycle.Quadratic.InteractionBound =>
  QuantumQueryProblems.FourCycle.Quadratic.PivotBound
pivot_map QuantumQueryProblems.FourCycle.Subgraph.Extra.StarHyp =>
  QuantumQueryProblems.FourCycle.Subgraph.Extra.StarPivotHyp
pivot_map QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestHyp =>
  QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestPivotHyp
pivot_map QuantumQueryProblems.FourCycle.Quadratic.InteractionBound.b_nonneg =>
  QuantumQueryProblems.FourCycle.Quadratic.PivotBound.b_nonneg
pivot_map QuantumQueryProblems.FourCycle.Quadratic.InteractionBound.wmax_nonneg =>
  QuantumQueryProblems.FourCycle.Quadratic.PivotBound.wmax_nonneg
pivot_map QuantumQueryProblems.FourCycle.Quadratic.InteractionBound.mono =>
  QuantumQueryProblems.FourCycle.Quadratic.PivotBound.mono
pivot_map QuantumQueryProblems.FourCycle.Subgraph.Extra.StarHyp.b_nonneg =>
  QuantumQueryProblems.FourCycle.Subgraph.Extra.StarPivotHyp.b_nonneg

/-! The leaves, whose proofs inspect the indicator: E3's proofs with `Nᵢⱼ`, and the symmetry. -/

pivot_map QuantumQueryProblems.FourCycle.Quadratic.sum_jNormSq_interactOp_le =>
  QuantumQueryProblems.FourCycle.Quadratic.sum_jNormSq_nonProdOp_le
pivot_map QuantumQueryProblems.FourCycle.Quadratic.jNormSq_varOp_comm_condDiff_le_sum =>
  QuantumQueryProblems.FourCycle.Quadratic.jNormSq_varOp_comm_condDiff_le_sum_pivot
pivot_map QuantumQueryProblems.FourCycle.Quadratic.jNormSq_varOp_comm_condDiff_le =>
  QuantumQueryProblems.FourCycle.Quadratic.jNormSq_varOp_comm_condDiff_le_pivot
pivot_map QuantumQueryProblems.FourCycle.Quadratic.jNormSq_diffComm_le_two =>
  QuantumQueryProblems.FourCycle.Quadratic.jNormSq_diffComm_le_nonProd_condDiff
pivot_map QuantumQueryProblems.FourCycle.Quadratic.interactOp_comm =>
  QuantumQueryProblems.FourCycle.Quadratic.nonProdOp_symm
pivot_map QuantumQueryProblems.FourCycle.Subgraph.jNormSq_varOp_comm_condDiff_le_of_degreeBound
  => QuantumQueryProblems.FourCycle.Subgraph.jNormSq_varOp_comm_condDiff_le_of_degreeBound_pivot

/-! ## The translations, in dependency order -/

/-! [Ta, (15)] and [Ta, (22)] (`Quadratic.SecondOrder`, `Quadratic.Resolvents`); (11) at `k = 1`
(`Subgraph.TwoSlot`). -/

pivot_translate QuantumQueryProblems.FourCycle.Quadratic.sum_jNormSq_varOp_comm_condDiff_le
  QuantumQueryProblems.FourCycle.Quadratic.sum_jNormSq_resolvent_condDiff_le
  QuantumQueryProblems.FourCycle.Subgraph.sum_re_jInner_condDiff_resolvent_le

/-! The first bound of (13) and its steps (`Subgraph.Mixed`). -/

pivot_translate QuantumQueryProblems.FourCycle.Subgraph.mixTail_nonneg
  QuantumQueryProblems.FourCycle.Subgraph.sqrt_jNormSq_varOp_comm_condDiff_le
  QuantumQueryProblems.FourCycle.Subgraph.sqrt_jNormSq_ordProd_varOp_comm_le
  QuantumQueryProblems.FourCycle.Subgraph.jNormSq_split_le
  QuantumQueryProblems.FourCycle.Subgraph.jNormSq_varOp_comm_ordProd_le

/-! The forms `S_k` and `J_k`, and (9), (10), (11) (`Subgraph.Powers`; `sPow_one_le`,
`sPow_two_le`, `ten_even` and `ten_odd` are private there, and their translations here). -/

pivot_translate QuantumQueryProblems.FourCycle.Subgraph.sPow_one_le
  QuantumQueryProblems.FourCycle.Subgraph.sPow_two_le
  QuantumQueryProblems.FourCycle.Subgraph.sPow_succ_le
  QuantumQueryProblems.FourCycle.Subgraph.sum_jNormSq_comm_le
  QuantumQueryProblems.FourCycle.Subgraph.sum_jNormSq_commErr_le
  QuantumQueryProblems.FourCycle.Subgraph.ten_even
  QuantumQueryProblems.FourCycle.Subgraph.ten_odd
  QuantumQueryProblems.FourCycle.Subgraph.jPow_succ_le
  QuantumQueryProblems.FourCycle.Subgraph.le_jPow_succ
  QuantumQueryProblems.FourCycle.Subgraph.jPow_partial_le
  QuantumQueryProblems.FourCycle.Subgraph.re_jInner_resolvent_pow_le_partial
  QuantumQueryProblems.FourCycle.Subgraph.sPow_succ_le_of_degreeBound

/-! One smoothing step (`Subgraph.SmoothingD`). -/

pivot_translate QuantumQueryProblems.FourCycle.Subgraph.c1_le_one
  QuantumQueryProblems.FourCycle.Subgraph.jNormSq_ordProd_resolvent_mul_le

/-! (12), second estimate (`Subgraph.Forests`). -/

pivot_translate QuantumQueryProblems.FourCycle.Subgraph.Extra.sum_admLists_re_jInner_succ_le
  QuantumQueryProblems.FourCycle.Subgraph.Extra.sum_admLists_re_jInner_le
  QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestFamily.sum_jNormSq_copyAvg_pow_le

/-! (14) and (15) (`Subgraph.SmoothingD`). -/

pivot_translate QuantumQueryProblems.FourCycle.Subgraph.Extra.levSum_copyAvg_step_le
  QuantumQueryProblems.FourCycle.Subgraph.Extra.famLev_copyAvg_step_le
  QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestFamily.famLev_smooth_le
  QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestFamily.sum_jNormSq_ordProd_smooth_le
  QuantumQueryProblems.FourCycle.Subgraph.Extra.levSum_queryErrPow_step_le
  QuantumQueryProblems.FourCycle.Subgraph.Extra.ForestFamily.famLev_queryErrPow_le

/-! (15) at the coefficients, and the comparison bound of `Υ` (`Subgraph.QueryBoundD`). -/

pivot_translate QuantumQueryProblems.FourCycle.Subgraph.Extra.famLev_queryErrPow_le_coef
  QuantumQueryProblems.FourCycle.Subgraph.Extra.compBound_upsilonD
