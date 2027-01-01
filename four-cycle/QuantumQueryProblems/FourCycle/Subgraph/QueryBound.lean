import QuantumQueryProblems.FourCycle.Subgraph.QueryError
import QuantumQueryProblems.FourCycle.Subgraph.Finder
import QuantumQueryProblems.FourCycle.Quadratic.QueryBound

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the quadratic query bound

Milestone S4 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, last part: the comparison bound
(`CompBound`, [CGZ, (4.1)]) for the map `Υ = (P_C F_C)_C` of the plan's section 4 at degree
`d = 2` with one resolvent power, along Q7 of the `13/12` plan (`Quadratic.QueryBound`).

**The map.** `upsilonS T hE q R = stackMap T H hE q (fun C => localMap T H hE q C 2 * F_C)`, with
`F_C = copyAvg T hE q R C` (`Subgraph.Smoothing`) and the local map `P_C` of `Subgraph.Local`; it
sends `|μ⟩` to `|ν⟩` when `H` has at least three edges (`upsilonS_mulVec_ket`).

**The per-copy discrepancy (45).** `copyErr T hE q R e f C = (Q⁺ₑ P_C F_C − P_C F_C Qₑ) f`
splits as `(Q⁺ₑ P_C − P_C Qₑ) h_C + P_C q_C` with `h_C = F_C f` and the query error
`q_C = [Qₑ, F_C] f` of `Subgraph.QueryError` (`copyErr_eq`). For `e ∈ C` the first term is
(16) of the notes (`phaseComm_localMap_mul_of_mem`); for `e ∉ C` it vanishes
(`phaseComm_localMap_of_not_mem`), and if moreover no endpoint of `e` is a vertex of `C`, then
`q_C = 0` and `copyErr = 0` (`copyErr_eq_zero`).

**Per-copy bounds** ((5) of the notes, `jNormSq_mixDiff_le`, with `r_C ≤ 4`): with `a = 2^m`,
* `e ∉ C`: `‖P_C h‖² ≤ a (4‖h‖² + (4/p) ∑_{i ∈ C} ‖Dᵢh‖² + ∑_{S ⊆ C, |S| = 2} ‖∂_S h‖²)`
  (`jNormSq_localMap_le_of_not_mem`);
* `e ∈ C`: the sets through `e` lose their difference at `e` (`‖Dₑx‖ ≤ ‖x‖`), so
  `‖P_C h‖² ≤ a ((4 + 4/p)‖h‖² + (4/p + 4/p²) ∑_{i ∈ C∖e} ‖Dᵢh‖² + ∑_{S ⊆ C∖e, |S| = 2} ‖∂_S h‖²)`
  (`jNormSq_localMap_le_of_mem`), and `‖(Q⁺ₑP_C − P_CQₑ) h‖² ≤ 4a ∑_{S ⊆ C∖e, |S| = 2} ‖∂_S h‖²`
  (`jNormSq_phaseComm_localMap_le`);
* every pair: `‖∂_{{i,j}} h‖² ≤ (4/p²) ‖DⱼDᵢh‖²`, in either order (`jNormSq_mixDiff_pair_le`);
* the discrepancy: `jNormSq_copyErr_le_of_mem` and `jNormSq_copyErr_le_of_not_mem`.

**The class sums** (`sum_classA_le`, `sum_classB_le`). The copies through `e` (`classA`) are
covered by the families of the first kind (`cover_classA`, which needs `H` triangle-free), the
copies not through `e` that meet an endpoint of `e` (`classB`) by those of the second kind
(`cover_classB`); the cover sums of `Subgraph.Families` turn the sums over copies, slots and pairs
into family sums (a copy of the second kind may contain both endpoints of `e`; its pairs may then
be covered by families pinned at either endpoint, and the cover sums need only one cover per
pair, the terms being nonnegative), which Propositions 16′ (`famMixSq_smoothed_le`) and 17′
(`famNormSq_queryErr_le`, `famDiffSq_queryErr_le`, `famMixSq_queryErr_le`) bound uniformly. There
are at most `16 v⁶ |W|^{v−4}` and `8 v⁵ |W|^{v−3}` families (`card_famIdx_pinsA_le`,
`card_famIdx_pinsB_le`), and `|W| ≤ 2n`.

**The query bound** `compBound_upsilonS`: under `StarHyp T hE q w G b d` with `n ≤ w`, `r_C ≤ 4`
for every copy, `H` triangle-free with `m ≥ 3` edges, `np ≥ 1`, `R ≥ 1`, `R² ≥ 12` and
`(np)² ≤ R³`, on every finite workspace and for every queried slot, `CompBound` holds with
`α = alphaS = 10⁷ · 2^m 2^v v⁶ n^{v−4}/M · (R²/p² + n²/R + n³p/R²)` and
`β = betaS = 10⁹ · 2^m 2^v v⁶ n^{v−1} w⁴ b/M`, `M` the number of copies. At `v = 4` (`H = C₄`,
`n^{v−4} = 1`) the three monomials of `α` are those of `queryBound13` (`alphaS_card_four`).

**The closing condition** `closing_le`: for a triangle-free `H` with `m ≥ 3` edges (so `v ≥ 4`),
`M ≥ c_M n^v` with `c_M > 0`, `D = np ≥ 1`, `R > 0` with `R⁴ = D³`, `w = vn` and `0 ≤ b ≤ n^{−A}`
with `A ≥ 8`, `sup_e α_e + ∑_e β_e ≤ K_H n^{−2} D/R²` with
`K_H = closingConst H c_M = (3·10⁷ + 10⁹ v⁴) 2^m 2^v v⁶ / c_M`: `α ≤ 3·10⁷ 2^m 2^v v⁶/c_M ·
n^{−2} D/R²` (`alphaS_le_closing`, from `R²/p² = n² D/R²`, `n²/R ≤ n² D/R²` and
`n³p/R² = n² D/R²`) and `∑_e β_e ≤ 10⁹ v⁴ 2^m 2^v v⁶/c_M · n^{−2} D/R²` (`sum_betaS_le_closing`:
with `w = vn`, `β = K₂' n^u b/M` with `u = v + 3`, at most `n²` slots, and `n^{−1} ≤ D/R²` as
`R⁴ = D³ ≤ (nD)²`). At `R = D^{3/4}` (`radiusS`), `R⁴ = D³` (`radiusS_pow_four`) and
`D/R² = D^{−1/2}` (`div_radiusS_sq`). The exponent `A` is fixed by gap a, `A ≥ u + 5 − v = 8`:
`starHyp_of_pow` gives `StarHyp` with `b = n^{−A}` for any `A`, under the moment and degree
thresholds of S2, and `queryBound_closing` instantiates it at `A = 8`, with `r_C ≤ 4` from
`rC_le_four_of`, and returns the comparison bound together with the closing condition
`sup_e α_e + ∑_e β_e ≤ K_H n^{−2} D^{−1/2}`.

## Constants

Per family, the bracket of the first kind is at most
`(4224000 R²/p² + 1530112 n²/R) N + 164512000 n² w⁴ b I` (`bracketA_le`, `famBracketA_le`) and
`n` times that of the second kind at most
`(2080000 R²/p² + 653312 n²/R + 97216 n³p/R²) N + 80168000 n³ w⁴ b I` (`bracketB_le`,
`famBracketB_le`), with `N = ‖f‖²` and `I = ‖f‖∞²`, using `pn²/R² ≤ n²/R`, `n²/R² ≤ n²/R`,
`n/R ≤ n²/R`, `n/(pR) ≤ n²/R`, `1/p ≤ R²/p²`, `n/p ≤ R²/p²` (`np ≤ R²`), `1/p, 1/p² ≤ n²` and
`n/p, n/p² ≤ n³`. With the family counts (`card_famIdx_pinsA_le'`, `card_famIdx_pinsB_le'`:
`16 · 2^{v−4} = 8 · 2^{v−3} = 2^v`), `v⁵ ≤ v⁶` and `n² ≤ n³`, the coefficients
`6304000, 2183424, 97216 ≤ 10⁷` and `244680000 ≤ 10⁹` remain.

**The extra family** (milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`). Constant
preservation of the smoothing holds for the law with an extra forbidden family `Fc`
(`Extra.copyAvg_mulVec_ket`). The names above are the case `Fc = ∅`, made by `empty_family`
(`Subgraph.ExtraFamily`), with the statements they had before. The quadratic comparison map and its
bounds stay with the law of copies: the endpoint track uses the map of degree `d` of
`Subgraph.QueryBoundD`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Quadratic (jNormSq_add_le_two)
open scoped Matrix MatrixOrder ComplexOrder

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {A : Type} [Fintype A] [DecidableEq A]

/-! ## Sets of at most two slots -/

section SmallSets

variable {M : Type} [AddCommMonoid M]

/-- The sets of at most one element of `s`: `∅` and the singletons. -/
theorem sum_powerset_card_le_one (s : Finset ι) (g : Finset ι → M) :
    ∑ S ∈ s.powerset.filter (fun S => S.card ≤ 1), g S = g ∅ + ∑ i ∈ s, g {i} := by
  have h : ∀ S : Finset ι, (if S.card ≤ 1 then g S else 0)
      = (if S.card = 0 then g S else 0) + (if S.card = 1 then g S else 0) := by
    intro S
    rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ 2 ≤ S.card) with h | h | h
    · simp [h]
    · simp [h]
    · simp [show ¬ S.card ≤ 1 by omega, show S.card ≠ 0 by omega, show S.card ≠ 1 by omega]
  rw [sum_filter, sum_congr rfl fun S _ => h S, sum_add_distrib, ← sum_filter, ← sum_filter,
    ← powersetCard_eq_filter, ← powersetCard_eq_filter, powersetCard_zero, powersetCard_one,
    sum_singleton, sum_map]
  rfl

/-- The sets of at most two elements of `s`: `∅`, the singletons and the pairs. -/
theorem sum_powerset_card_le_two (s : Finset ι) (g : Finset ι → M) :
    ∑ S ∈ s.powerset.filter (fun S => S.card ≤ 2), g S
      = g ∅ + ∑ i ∈ s, g {i} + ∑ S ∈ s.powersetCard 2, g S := by
  have h : ∀ S : Finset ι, (if S.card ≤ 2 then g S else 0)
      = (if S.card ≤ 1 then g S else 0) + (if S.card = 2 then g S else 0) := by
    intro S
    rcases (by omega : S.card ≤ 1 ∨ S.card = 2 ∨ 3 ≤ S.card) with h | h | h
    · simp [h, show S.card ≤ 2 by omega, show S.card ≠ 2 by omega]
    · simp [h]
    · simp [show ¬ S.card ≤ 2 by omega, show ¬ S.card ≤ 1 by omega, show S.card ≠ 2 by omega]
  rw [sum_filter, sum_congr rfl fun S _ => h S, sum_add_distrib, ← sum_filter, ← sum_filter,
    ← powersetCard_eq_filter, sum_powerset_card_le_one]

/-- The sets of at most two elements of `insert e s`, `e ∉ s`: those inside `s`, and `{e}` and
the pairs `{e, i}`, `i ∈ s`. -/
theorem sum_powerset_insert_card_le_two {s : Finset ι} {e : ι} (he : e ∉ s) (g : Finset ι → M) :
    ∑ S ∈ (insert e s).powerset.filter (fun S => S.card ≤ 2), g S
      = (g ∅ + ∑ i ∈ s, g {i} + ∑ S ∈ s.powersetCard 2, g S) + (g {e} + ∑ i ∈ s, g {e, i}) := by
  rw [sum_filter, sum_powerset_insert he, ← sum_filter, sum_powerset_card_le_two]
  congr 1
  have h : ∀ S ∈ s.powerset, (if (insert e S).card ≤ 2 then g (insert e S) else 0)
      = if S.card ≤ 1 then g (insert e S) else 0 := fun S hS => by
    have heS : e ∉ S := fun h => he (mem_powerset.1 hS h)
    rw [card_insert_of_notMem heS]
    simp only [Nat.add_le_add_iff_right, show (2 : ℕ) = 1 + 1 from rfl]
  rw [sum_congr rfl h, ← sum_filter (fun S => S.card ≤ 1) (fun S => g (insert e S)),
    sum_powerset_card_le_one s (fun S => g (insert e S))]
  rfl

end SmallSets

/-! ## The smoothing preserves the constant -/

namespace Extra

section Map

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density}

/-- `F_C |μ⟩ = |μ⟩`. -/
theorem copyAvg_mulVec_ket {R : ℝ} (hR : 0 < R) (C : T.Copy H) :
    copyAvg T hE Fc q R C *ᵥ (negDist T H hE Fc q).ket = (negDist T H hE Fc q).ket :=
  ((negDist T H hE Fc q).lemma_4_2 hR (T.vertWeight_nonneg _)).2.2.2.2.1

end Map

end Extra

empty_family copyAvg_mulVec_ket

/-! ## The comparison map and the per-copy discrepancy -/

section Map

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **The comparison map** `Υ = (P_C F_C)_C` of the plan's section 4 at degree `2` with one
resolvent power: the stacked map of `f ↦ (P_C F_C f)_C`. -/
noncomputable def upsilonS [Nonempty (T.Copy H)] (R : ℝ) :
    Matrix (posMix T H hE q).Supp (negDist T H hE q).Supp ℂ :=
  stackMap T H hE q fun C => localMap T H hE q C 2 * copyAvg T hE q R C

/-- **The per-copy discrepancy** `(Q⁺ₑ P_C F_C − P_C F_C Qₑ) f`. -/
noncomputable def copyErr (R : ℝ) (e : ι) (f : JVec (negDist T H hE q).Supp A) (C : T.Copy H) :
    JVec (posDist T H hE q C).Supp A :=
  phaseComm (fun y : (posDist T H hE q C).Supp => y.1) (fun x : (negDist T H hE q).Supp => x.1)
    (localMap T H hE q C 2 * copyAvg T hE q R C) e * f

variable {T hE q}

/-- **Constant preservation**: for `m ≥ 3` and `R > 0`, `Υ |μ⟩ = |ν⟩`. -/
theorem upsilonS_mulVec_ket [Nonempty (T.Copy H)] (hm : 3 ≤ H.edgeFinset.card) {R : ℝ}
    (hR : 0 < R) :
    upsilonS T hE q R *ᵥ (negDist T H hE q).ket = (posMix T H hE q).ket := by
  have h := stackMap_localMap_mulVec_ket T H hE q (d := 2) (by omega) (copyAvg T hE q R)
    (fun C => copyAvg_mulVec_ket hR C) 1
  simp only [pow_one] at h
  exact h

/-- **The split (45)**: `(Q⁺ₑ P_C F_C − P_C F_C Qₑ) f = (Q⁺ₑ P_C − P_C Qₑ) h_C + P_C q_C`. -/
theorem copyErr_eq (R : ℝ) (e : ι) (f : JVec (negDist T H hE q).Supp A) (C : T.Copy H) :
    copyErr T hE q R e f C
      = phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
          (fun x : (negDist T H hE q).Supp => x.1) (localMap T H hE q C 2) e
          * (copyAvg T hE q R C * f)
        + localMap T H hE q C 2 * queryErr T hE q R e f C := by
  simp only [copyErr, queryErr, phaseComm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- **No discrepancy away from the query**: if `e ∉ C` and no endpoint of `e` is a vertex of `C`,
the per-copy discrepancy vanishes. -/
theorem copyErr_eq_zero {R : ℝ} (hR : 0 < R) {e : ι} (f : JVec (negDist T H hE q).Supp A)
    {C : T.Copy H} (heC : e ∉ C.1) (hw : ∀ w ∈ T.ends e, w ∉ T.verts C.1) :
    copyErr T hE q R e f C = 0 := by
  have h0 : T.vertWeight (T.verts C.1) e = 0 := by
    unfold Host.vertWeight
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    exact fun w hwC hwe => hw w hwe hwC
  rw [copyErr_eq, phaseComm_localMap_of_not_mem T H hE q C 2 heC,
    queryErr_eq_zero_of_weight hR f h0, Matrix.zero_mul, Matrix.mul_zero, zero_add]

end Map

/-! ## Per-copy bounds -/

section PerCopy

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {q : Density}

/-- A set of fewer than `m` slots of a copy is a proper subset. -/
private lemma ssubset_of_card_lt (C : T.Copy H) {S : Finset ι} (hSC : S ⊆ C.1)
    (hS : S.card < H.edgeFinset.card) : S ⊂ C.1 :=
  Finset.ssubset_iff_subset_ne.2 ⟨hSC, fun h => by
    rw [h, Host.card_of_mem_slotCopies C.2] at hS
    exact lt_irrefl _ hS⟩

/-- `r_C / p^k ≤ 4 / p^k` for `r_C ≤ 4`. -/
private lemma rC_div_le {C : T.Copy H} (hr : rC T H hE q C ≤ 4) (k : ℕ) :
    rC T H hE q C / q.p ^ k ≤ 4 / q.p ^ k := by
  have := q.pos
  gcongr

/-- `‖∂_∅ h‖² ≤ 4 ‖h‖²` for `r_C ≤ 4` (from the sharper `‖∂_∅ h‖² ≤ r_C ‖h‖²`, (5) of S1 at
`A = ∅`, `jNormSq_mixDiff_le`). -/
theorem jNormSq_mixDiff_empty_le (C : T.Copy H) (hm : 1 ≤ H.edgeFinset.card)
    (hr : rC T H hE q C ≤ 4) (h : JVec (negDist T H hE q).Supp A) :
    jNormSq (mixDiff T H hE q C ∅ h) ≤ 4 * jNormSq h := by
  have := jNormSq_mixDiff_le T H hE q C
    (ssubset_of_card_lt C (empty_subset _) (by rw [card_empty]; omega))
    (L := []) List.nodup_nil rfl h
  rw [condDiffs_nil, Matrix.one_mul, card_empty, pow_zero, div_one] at this
  exact this.trans (mul_le_mul_of_nonneg_right hr (jNormSq_nonneg _))

/-- `‖∂_{{i}} h‖² ≤ (4/p) ‖Dᵢh‖²` for a slot `i ∈ C`. -/
theorem jNormSq_mixDiff_singleton_le (C : T.Copy H) (hm : 2 ≤ H.edgeFinset.card)
    (hr : rC T H hE q C ≤ 4) {i : ι} (hi : i ∈ C.1) (h : JVec (negDist T H hE q).Supp A) :
    jNormSq (mixDiff T H hE q C {i} h) ≤ 4 / q.p * jNormSq ((negDist T H hE q).condDiff i * h) := by
  have := jNormSq_mixDiff_le T H hE q C
    (ssubset_of_card_lt C (singleton_subset_iff.2 hi) (by rw [card_singleton]; omega))
    (L := [i]) (List.nodup_singleton i) (by simp) h
  rw [condDiffs_cons, condDiffs_nil, Matrix.mul_one, card_singleton, pow_one] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by simpa using rC_div_le hr 1) (jNormSq_nonneg _))

/-- `‖∂_{{i,j}} h‖² ≤ (4/p²) ‖DⱼDᵢh‖²` for distinct slots `i, j ∈ C`, `m ≥ 3`. -/
theorem jNormSq_mixDiff_pair_le (C : T.Copy H) (hm : 3 ≤ H.edgeFinset.card)
    (hr : rC T H hE q C ≤ 4) {i j : ι} (hi : i ∈ C.1) (hj : j ∈ C.1) (hij : i ≠ j)
    (h : JVec (negDist T H hE q).Supp A) :
    jNormSq (mixDiff T H hE q C {i, j} h)
      ≤ 4 / q.p ^ 2 * jNormSq ((negDist T H hE q).condDiff j
          * ((negDist T H hE q).condDiff i * h)) := by
  have hsub : ({i, j} : Finset ι) ⊆ C.1 := insert_subset hi (singleton_subset_iff.2 hj)
  have hcard : ({i, j} : Finset ι).card = 2 := card_pair hij
  have := jNormSq_mixDiff_le T H hE q C (ssubset_of_card_lt C hsub (by omega))
    (L := [j, i]) (by simp [hij.symm]) (by ext x; simp [or_comm]) h
  rw [condDiffs_cons, condDiffs_cons, condDiffs_nil, Matrix.mul_one, Matrix.mul_assoc,
    hcard] at this
  exact this.trans (mul_le_mul_of_nonneg_right (rC_div_le hr 2) (jNormSq_nonneg _))

/-- `‖∂_{{e}} h‖² ≤ (4/p) ‖h‖²` for `e ∈ C`, by `‖Dₑx‖ ≤ ‖x‖`. -/
theorem jNormSq_mixDiff_singleton_le' (C : T.Copy H) (hm : 2 ≤ H.edgeFinset.card)
    (hr : rC T H hE q C ≤ 4) {e : ι} (he : e ∈ C.1) (h : JVec (negDist T H hE q).Supp A) :
    jNormSq (mixDiff T H hE q C {e} h) ≤ 4 / q.p * jNormSq h := by
  have hp := q.pos
  refine (jNormSq_mixDiff_singleton_le C hm hr he h).trans ?_
  exact mul_le_mul_of_nonneg_left (FinDist.jNormSq_condDiff_mul_le _ e h) (by positivity)

/-- `‖∂_{{e,i}} h‖² ≤ (4/p²) ‖Dᵢh‖²` for distinct `e, i ∈ C`, by `‖Dₑx‖ ≤ ‖x‖`. -/
theorem jNormSq_mixDiff_pair_le' (C : T.Copy H) (hm : 3 ≤ H.edgeFinset.card)
    (hr : rC T H hE q C ≤ 4) {e i : ι} (he : e ∈ C.1) (hi : i ∈ C.1) (hei : e ≠ i)
    (h : JVec (negDist T H hE q).Supp A) :
    jNormSq (mixDiff T H hE q C {e, i} h)
      ≤ 4 / q.p ^ 2 * jNormSq ((negDist T H hE q).condDiff i * h) := by
  have hp := q.pos
  rw [pair_comm]
  refine (jNormSq_mixDiff_pair_le C hm hr hi he hei.symm h).trans ?_
  exact mul_le_mul_of_nonneg_left (FinDist.jNormSq_condDiff_mul_le _ e _) (by positivity)

/-- **The local map in norm**: `‖P_C h‖² ≤ 2^m ∑_{S ⊆ C, |S| ≤ 2} ‖∂_S h‖²`. -/
theorem jNormSq_localMap_le_sum (C : T.Copy H) (h : JVec (negDist T H hE q).Supp A) :
    jNormSq (localMap T H hE q C 2 * h)
      ≤ 2 ^ H.edgeFinset.card * ∑ S ∈ C.1.powerset.filter (fun S => S.card ≤ 2),
          jNormSq (mixDiff T H hE q C S h) := by
  rw [localMap_mul_eq]
  refine (jNormSq_finsetSum_le _ _).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => jNormSq_nonneg _))
  have h1 : (C.1.powerset.filter fun S => S.card ≤ 2).card ≤ 2 ^ H.edgeFinset.card := by
    calc _ ≤ C.1.powerset.card := card_filter_le _ _
      _ = 2 ^ H.edgeFinset.card := by rw [card_powerset, Host.card_of_mem_slotCopies C.2]
  exact_mod_cast h1

/-- **The local map in norm, `e ∉ C`**: for `m ≥ 3` and `r_C ≤ 4`,
`‖P_C h‖² ≤ 2^m (4‖h‖² + (4/p) ∑_{i ∈ C} ‖Dᵢh‖² + ∑_{S ⊆ C, |S| = 2} ‖∂_S h‖²)`. -/
theorem jNormSq_localMap_le_of_not_mem (C : T.Copy H) (hm : 3 ≤ H.edgeFinset.card)
    (hr : rC T H hE q C ≤ 4) (h : JVec (negDist T H hE q).Supp A) :
    jNormSq (localMap T H hE q C 2 * h)
      ≤ 2 ^ H.edgeFinset.card * (4 * jNormSq h
        + 4 / q.p * ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i * h)
        + ∑ S ∈ C.1.powersetCard 2, jNormSq (mixDiff T H hE q C S h)) := by
  refine (jNormSq_localMap_le_sum C h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_powerset_card_le_two, mul_sum]
  have h0 := jNormSq_mixDiff_empty_le C (by omega) hr h
  have h1 : ∑ i ∈ C.1, jNormSq (mixDiff T H hE q C {i} h)
      ≤ ∑ i ∈ C.1, 4 / q.p * jNormSq ((negDist T H hE q).condDiff i * h) :=
    sum_le_sum fun i hi => jNormSq_mixDiff_singleton_le C (by omega) hr hi h
  linarith

/-- **The local map in norm, `e ∈ C`**: for `m ≥ 3` and `r_C ≤ 4`,
`‖P_C h‖² ≤ 2^m ((4 + 4/p)‖h‖² + (4/p + 4/p²) ∑_{i ∈ C∖e} ‖Dᵢh‖²
+ ∑_{S ⊆ C∖e, |S| = 2} ‖∂_S h‖²)`. -/
theorem jNormSq_localMap_le_of_mem (C : T.Copy H) (hm : 3 ≤ H.edgeFinset.card)
    (hr : rC T H hE q C ≤ 4) {e : ι} (he : e ∈ C.1) (h : JVec (negDist T H hE q).Supp A) :
    jNormSq (localMap T H hE q C 2 * h)
      ≤ 2 ^ H.edgeFinset.card * ((4 + 4 / q.p) * jNormSq h
        + (4 / q.p + 4 / q.p ^ 2)
          * ∑ i ∈ C.1.erase e, jNormSq ((negDist T H hE q).condDiff i * h)
        + ∑ S ∈ (C.1.erase e).powersetCard 2, jNormSq (mixDiff T H hE q C S h)) := by
  refine (jNormSq_localMap_le_sum C h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hdec := sum_powerset_insert_card_le_two (notMem_erase e C.1)
    (fun S => jNormSq (mixDiff T H hE q C S h))
  rw [insert_erase he] at hdec
  rw [hdec]
  have h0 := jNormSq_mixDiff_empty_le C (by omega) hr h
  have h1 : ∑ i ∈ C.1.erase e, jNormSq (mixDiff T H hE q C {i} h)
      ≤ ∑ i ∈ C.1.erase e, 4 / q.p * jNormSq ((negDist T H hE q).condDiff i * h) :=
    sum_le_sum fun i hi => jNormSq_mixDiff_singleton_le C (by omega) hr (mem_of_mem_erase hi) h
  have h2 := jNormSq_mixDiff_singleton_le' C (by omega) hr he h
  have h3 : ∑ i ∈ C.1.erase e, jNormSq (mixDiff T H hE q C {e, i} h)
      ≤ ∑ i ∈ C.1.erase e, 4 / q.p ^ 2 * jNormSq ((negDist T H hE q).condDiff i * h) :=
    sum_le_sum fun i hi => jNormSq_mixDiff_pair_le' C hm hr he (mem_of_mem_erase hi)
      (ne_of_mem_erase hi).symm h
  rw [← mul_sum] at h1 h3
  have e1 : (4 + 4 / q.p) * jNormSq h = 4 * jNormSq h + 4 / q.p * jNormSq h := by ring
  have e2 : (4 / q.p + 4 / q.p ^ 2)
        * ∑ i ∈ C.1.erase e, jNormSq ((negDist T H hE q).condDiff i * h)
      = 4 / q.p * ∑ i ∈ C.1.erase e, jNormSq ((negDist T H hE q).condDiff i * h)
        + 4 / q.p ^ 2 * ∑ i ∈ C.1.erase e, jNormSq ((negDist T H hE q).condDiff i * h) := by ring
  linarith

/-- **(16) in norm**: for `e ∈ C`,
`‖(Q⁺ₑP_C − P_CQₑ) h‖² ≤ 4 · 2^m ∑_{S ⊆ C∖e, |S| = 2} ‖∂_S h‖²`. -/
theorem jNormSq_phaseComm_localMap_le (C : T.Copy H) {e : ι} (he : e ∈ C.1)
    (h : JVec (negDist T H hE q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
        (fun x : (negDist T H hE q).Supp => x.1) (localMap T H hE q C 2) e * h)
      ≤ 4 * 2 ^ H.edgeFinset.card
          * ∑ S ∈ (C.1.erase e).powersetCard 2, jNormSq (mixDiff T H hE q C S h) := by
  rw [phaseComm_localMap_mul_of_mem T H hE q C 2 he h, jNormSq_smul]
  have h4 : Complex.normSq (-2) = 4 := by norm_num [Complex.normSq_apply]
  rw [h4, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((jNormSq_finsetSum_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => jNormSq_nonneg _))) (by norm_num)
  have h1 : ((C.1.erase e).powersetCard 2).card ≤ 2 ^ H.edgeFinset.card := by
    calc _ ≤ (C.1.erase e).powerset.card :=
          card_le_card fun S hS => mem_powerset.2 (mem_powersetCard.1 hS).1
      _ = 2 ^ (C.1.erase e).card := card_powerset _
      _ ≤ 2 ^ H.edgeFinset.card := by
          rw [card_erase_of_mem he, Host.card_of_mem_slotCopies C.2]
          exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  exact_mod_cast h1

/-- **The discrepancy of a copy through `e`**: `‖g_C‖² ≤ 8·2^m ∑_S ‖∂_S h_C‖²
+ 2·2^m ((4 + 4/p)‖q_C‖² + (4/p + 4/p²) ∑_{i ∈ C∖e} ‖Dᵢq_C‖² + ∑_S ‖∂_S q_C‖²)`, the sums over
the pairs `S` of `C∖e`. -/
theorem jNormSq_copyErr_le_of_mem (C : T.Copy H) (hm : 3 ≤ H.edgeFinset.card)
    (hr : rC T H hE q C ≤ 4) {R : ℝ} {e : ι} (he : e ∈ C.1) (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (copyErr T hE q R e f C)
      ≤ 8 * 2 ^ H.edgeFinset.card * ∑ S ∈ (C.1.erase e).powersetCard 2,
            jNormSq (mixDiff T H hE q C S (copyAvg T hE q R C * f))
        + 2 * 2 ^ H.edgeFinset.card * ((4 + 4 / q.p) * jNormSq (queryErr T hE q R e f C)
          + (4 / q.p + 4 / q.p ^ 2) * ∑ i ∈ C.1.erase e,
              jNormSq ((negDist T H hE q).condDiff i * queryErr T hE q R e f C)
          + ∑ S ∈ (C.1.erase e).powersetCard 2,
              jNormSq (mixDiff T H hE q C S (queryErr T hE q R e f C))) := by
  rw [copyErr_eq]
  have h1 := jNormSq_add_le_two
    (phaseComm (fun y : (posDist T H hE q C).Supp => y.1) (fun x : (negDist T H hE q).Supp => x.1)
      (localMap T H hE q C 2) e * (copyAvg T hE q R C * f))
    (localMap T H hE q C 2 * queryErr T hE q R e f C)
  have h2 := jNormSq_phaseComm_localMap_le C he (copyAvg T hE q R C * f)
  have h3 := jNormSq_localMap_le_of_mem C hm hr he (queryErr T hE q R e f C)
  linarith

/-- **The discrepancy of a copy not through `e`**: `g_C = P_C q_C`, so
`‖g_C‖² ≤ 2^m (4‖q_C‖² + (4/p) ∑_{i ∈ C} ‖Dᵢq_C‖² + ∑_{S ⊆ C, |S| = 2} ‖∂_S q_C‖²)`. -/
theorem jNormSq_copyErr_le_of_not_mem (C : T.Copy H) (hm : 3 ≤ H.edgeFinset.card)
    (hr : rC T H hE q C ≤ 4) {R : ℝ} {e : ι} (he : e ∉ C.1)
    (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (copyErr T hE q R e f C)
      ≤ 2 ^ H.edgeFinset.card * (4 * jNormSq (queryErr T hE q R e f C)
        + 4 / q.p * ∑ i ∈ C.1,
            jNormSq ((negDist T H hE q).condDiff i * queryErr T hE q R e f C)
        + ∑ S ∈ C.1.powersetCard 2, jNormSq (mixDiff T H hE q C S (queryErr T hE q R e f C))) := by
  rw [copyErr_eq, phaseComm_localMap_of_not_mem T H hE q C 2 he, Matrix.zero_mul, zero_add]
  exact jNormSq_localMap_le_of_not_mem C hm hr _

end PerCopy

/-! ## The class sums -/

section Classes

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {q : Density}

/-- The family of index `x` for the slot `e`. -/
noncomputable abbrev famOf (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (e : ι)
    (x : Σ _ : Role V × Finset V, V → W) : AdmFamily T H :=
  labFamily T H e x.1.1 x.2

variable (hE q) in
/-- **The bracket of the first kind** of a family `J` for the slot `e`:
`B_A(J) = (32/p²) P₂(h)² + (8 + 8/p) P₀(q)² + (8/p + 8/p²) P₁(q)² + (8/p²) P₂(q)²`, with
`h_C = F_C f` and `q_C` the query error. -/
noncomputable def famBracketA (J : AdmFamily T H) (R : ℝ) (e : ι)
    (f : JVec (negDist T H hE q).Supp A) : ℝ :=
  32 / q.p ^ 2 * famMixSq hE q J (fun C => copyAvg T hE q R C * f)
    + (8 + 8 / q.p) * famNormSq hE q J (queryErr T hE q R e f)
    + (8 / q.p + 8 / q.p ^ 2) * famDiffSq hE q J (queryErr T hE q R e f)
    + 8 / q.p ^ 2 * famMixSq hE q J (queryErr T hE q R e f)

variable (hE q) in
/-- **The bracket of the second kind** of a family `J` for the slot `e`:
`B_B(J) = 4 P₀(q)² + (4/p) P₁(q)² + (4/p²) P₂(q)²`. -/
noncomputable def famBracketB (J : AdmFamily T H) (R : ℝ) (e : ι)
    (f : JVec (negDist T H hE q).Supp A) : ℝ :=
  4 * famNormSq hE q J (queryErr T hE q R e f)
    + 4 / q.p * famDiffSq hE q J (queryErr T hE q R e f)
    + 4 / q.p ^ 2 * famMixSq hE q J (queryErr T hE q R e f)

/-- **Pairs, through the families**: if every pair of `U C` is covered, then
`∑_C ∑_{S ⊆ U C, |S| = 2} ‖∂_S y_C‖² ≤ (4/p²) ∑_k P₂(y)²` over the families `k ∈ I`. -/
theorem sum_mixDiff_le_famMixSq (hm : 3 ≤ H.edgeFinset.card) (hr : ∀ C, rC T H hE q C ≤ 4)
    {κ : Type} (I : Finset κ) (F : κ → AdmFamily T H) (𝒦 : Finset (T.Copy H))
    (U : T.Copy H → Finset ι)
    (hcov : ∀ C ∈ 𝒦, ∀ S ∈ (U C).powersetCard 2, ∃ k ∈ I, ∃ t ∈ (F k).triples,
      t.1 = C ∧ ({t.2.1, t.2.2} : Finset ι) = S)
    (y : T.Copy H → JVec (negDist T H hE q).Supp A) :
    ∑ C ∈ 𝒦, ∑ S ∈ (U C).powersetCard 2, jNormSq (mixDiff T H hE q C S (y C))
      ≤ 4 / q.p ^ 2 * ∑ k ∈ I, famMixSq hE q (F k) y := by
  have hp := q.pos
  refine (sum_coverPairs_le I F 𝒦 U hcov (fun C S => jNormSq (mixDiff T H hE q C S (y C)))
    (fun t => 4 / q.p ^ 2 * jNormSq ((negDist T H hE q).condDiff t.2.2
      * ((negDist T H hE q).condDiff t.2.1 * y t.1)))
    (fun t => mul_nonneg (by positivity) (jNormSq_nonneg _)) fun k _ t ht =>
      jNormSq_mixDiff_pair_le t.1 hm (hr _) ((F k).fst_mem t ht) ((F k).snd_mem t ht)
        ((F k).fst_ne_snd t ht) _).trans_eq ?_
  simp only [famMixSq, mul_sum]

/-- **The copies through `e`**: `∑_{C ∋ e} ‖g_C‖² ≤ 2^m ∑_x B_A(x)` over the families of the first
kind (`famBracketA`). -/
theorem sum_classA_le (hT : H.CliqueFree 3) (hm : 3 ≤ H.edgeFinset.card)
    (hr : ∀ C, rC T H hE q C ≤ 4) (R : ℝ) (e : ι) (f : JVec (negDist T H hE q).Supp A) :
    ∑ C ∈ classA T H e, jNormSq (copyErr T hE q R e f C)
      ≤ 2 ^ H.edgeFinset.card * ∑ x ∈ famIdx T H e (pinsA H),
          famBracketA hE q (famOf T H e x) R e f := by
  have hp := q.pos
  set a : ℝ := 2 ^ H.edgeFinset.card with ha
  have ha0 : 0 ≤ a := by positivity
  set I := famIdx T H e (pinsA H) with hI
  set U : T.Copy H → Finset ι := fun C => C.1.erase e with hU
  set h : T.Copy H → JVec (negDist T H hE q).Supp A := fun C => copyAvg T hE q R C * f with hh
  set y := queryErr T hE q R e f with hy
  have hcov : ∀ C ∈ classA T H e, ∀ S ∈ (U C).powersetCard 2, ∃ k ∈ I,
      ∃ t ∈ (famOf T H e k).triples, t.1 = C ∧ ({t.2.1, t.2.2} : Finset ι) = S :=
    fun C hC S hS => cover_classA hT (mem_filter.1 hC).2 hS
  have hU2 : ∀ C ∈ classA T H e, 2 ≤ (U C).card := fun C hC => by
    simp only [hU]
    rw [card_erase_of_mem (mem_filter.1 hC).2, Host.card_of_mem_slotCopies C.2]
    omega
  have key : ∀ C ∈ classA T H e, jNormSq (copyErr T hE q R e f C)
      ≤ 8 * a * ∑ S ∈ (U C).powersetCard 2, jNormSq (mixDiff T H hE q C S (h C))
        + 2 * a * (4 + 4 / q.p) * jNormSq (y C)
        + 2 * a * (4 / q.p + 4 / q.p ^ 2)
            * ∑ i ∈ U C, jNormSq ((negDist T H hE q).condDiff i * y C)
        + 2 * a * ∑ S ∈ (U C).powersetCard 2, jNormSq (mixDiff T H hE q C S (y C)) :=
    fun C hC => (jNormSq_copyErr_le_of_mem C hm (hr C) (mem_filter.1 hC).2 f).trans_eq
      (by simp only [hU, hh, hy, ha]; ring)
  have X1 := sum_mixDiff_le_famMixSq hm hr I (famOf T H e) (classA T H e) U hcov h
  have X4 := sum_mixDiff_le_famMixSq hm hr I (famOf T H e) (classA T H e) U hcov y
  have X2 : ∑ C ∈ classA T H e, jNormSq (y C) ≤ ∑ x ∈ I, famNormSq hE q (famOf T H e x) y :=
    sum_coverCopies_le I (famOf T H e) (classA T H e) U hU2 hcov (fun C => jNormSq (y C))
      fun C => jNormSq_nonneg _
  have X3 : ∑ C ∈ classA T H e, ∑ i ∈ U C, jNormSq ((negDist T H hE q).condDiff i * y C)
      ≤ ∑ x ∈ I, famDiffSq hE q (famOf T H e x) y :=
    sum_coverSlots_le I (famOf T H e) (classA T H e) U hU2 hcov
      (fun C i => jNormSq ((negDist T H hE q).condDiff i * y C)) fun C i => jNormSq_nonneg _
  calc ∑ C ∈ classA T H e, jNormSq (copyErr T hE q R e f C)
      ≤ ∑ C ∈ classA T H e, (8 * a * ∑ S ∈ (U C).powersetCard 2,
            jNormSq (mixDiff T H hE q C S (h C))
          + 2 * a * (4 + 4 / q.p) * jNormSq (y C)
          + 2 * a * (4 / q.p + 4 / q.p ^ 2)
              * ∑ i ∈ U C, jNormSq ((negDist T H hE q).condDiff i * y C)
          + 2 * a * ∑ S ∈ (U C).powersetCard 2, jNormSq (mixDiff T H hE q C S (y C))) :=
        sum_le_sum key
    _ = 8 * a * ∑ C ∈ classA T H e, ∑ S ∈ (U C).powersetCard 2,
          jNormSq (mixDiff T H hE q C S (h C))
        + 2 * a * (4 + 4 / q.p) * ∑ C ∈ classA T H e, jNormSq (y C)
        + 2 * a * (4 / q.p + 4 / q.p ^ 2) * ∑ C ∈ classA T H e,
            ∑ i ∈ U C, jNormSq ((negDist T H hE q).condDiff i * y C)
        + 2 * a * ∑ C ∈ classA T H e, ∑ S ∈ (U C).powersetCard 2,
            jNormSq (mixDiff T H hE q C S (y C)) := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ 8 * a * (4 / q.p ^ 2 * ∑ x ∈ I, famMixSq hE q (famOf T H e x) h)
        + 2 * a * (4 + 4 / q.p) * ∑ x ∈ I, famNormSq hE q (famOf T H e x) y
        + 2 * a * (4 / q.p + 4 / q.p ^ 2) * ∑ x ∈ I, famDiffSq hE q (famOf T H e x) y
        + 2 * a * (4 / q.p ^ 2 * ∑ x ∈ I, famMixSq hE q (famOf T H e x) y) := by
        gcongr
    _ = _ := by
        simp only [mul_sum]
        rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        simp only [famBracketA]
        ring

/-- **The copies not through `e` meeting an endpoint of `e`**: `∑_C ‖g_C‖² ≤ 2^m ∑_x B_B(x)` over
the families of the second kind (`famBracketB`). -/
theorem sum_classB_le (hm : 3 ≤ H.edgeFinset.card) (hr : ∀ C, rC T H hE q C ≤ 4) (R : ℝ)
    (e : ι) (f : JVec (negDist T H hE q).Supp A) :
    ∑ C ∈ classB T H e, jNormSq (copyErr T hE q R e f C)
      ≤ 2 ^ H.edgeFinset.card * ∑ x ∈ famIdx T H e (pinsB V),
          famBracketB hE q (famOf T H e x) R e f := by
  have hp := q.pos
  set a : ℝ := 2 ^ H.edgeFinset.card with ha
  have ha0 : 0 ≤ a := by positivity
  set I := famIdx T H e (pinsB V) with hI
  set U : T.Copy H → Finset ι := fun C => C.1 with hU
  set y := queryErr T hE q R e f with hy
  have hcov : ∀ C ∈ classB T H e, ∀ S ∈ (U C).powersetCard 2, ∃ k ∈ I,
      ∃ t ∈ (famOf T H e k).triples, t.1 = C ∧ ({t.2.1, t.2.2} : Finset ι) = S :=
    fun C hC S hS => by
      obtain ⟨heC, w, hw, hwC⟩ := (mem_filter.1 hC).2
      exact cover_classB heC hw hwC hS
  have hU2 : ∀ C ∈ classB T H e, 2 ≤ (U C).card := fun C _ => by
    simp only [hU]
    rw [Host.card_of_mem_slotCopies C.2]
    omega
  have key : ∀ C ∈ classB T H e, jNormSq (copyErr T hE q R e f C)
      ≤ 4 * a * jNormSq (y C)
        + 4 / q.p * a * ∑ i ∈ U C, jNormSq ((negDist T H hE q).condDiff i * y C)
        + a * ∑ S ∈ (U C).powersetCard 2, jNormSq (mixDiff T H hE q C S (y C)) :=
    fun C hC => (jNormSq_copyErr_le_of_not_mem C hm (hr C) (mem_filter.1 hC).2.1 f).trans_eq
      (by simp only [hU, hy, ha]; ring)
  have X4 := sum_mixDiff_le_famMixSq hm hr I (famOf T H e) (classB T H e) U hcov y
  have X2 : ∑ C ∈ classB T H e, jNormSq (y C) ≤ ∑ x ∈ I, famNormSq hE q (famOf T H e x) y :=
    sum_coverCopies_le I (famOf T H e) (classB T H e) U hU2 hcov (fun C => jNormSq (y C))
      fun C => jNormSq_nonneg _
  have X3 : ∑ C ∈ classB T H e, ∑ i ∈ U C, jNormSq ((negDist T H hE q).condDiff i * y C)
      ≤ ∑ x ∈ I, famDiffSq hE q (famOf T H e x) y :=
    sum_coverSlots_le I (famOf T H e) (classB T H e) U hU2 hcov
      (fun C i => jNormSq ((negDist T H hE q).condDiff i * y C)) fun C i => jNormSq_nonneg _
  calc ∑ C ∈ classB T H e, jNormSq (copyErr T hE q R e f C)
      ≤ ∑ C ∈ classB T H e, (4 * a * jNormSq (y C)
          + 4 / q.p * a * ∑ i ∈ U C, jNormSq ((negDist T H hE q).condDiff i * y C)
          + a * ∑ S ∈ (U C).powersetCard 2, jNormSq (mixDiff T H hE q C S (y C))) :=
        sum_le_sum key
    _ = 4 * a * ∑ C ∈ classB T H e, jNormSq (y C)
        + 4 / q.p * a * ∑ C ∈ classB T H e,
            ∑ i ∈ U C, jNormSq ((negDist T H hE q).condDiff i * y C)
        + a * ∑ C ∈ classB T H e, ∑ S ∈ (U C).powersetCard 2,
            jNormSq (mixDiff T H hE q C S (y C)) := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ 4 * a * ∑ x ∈ I, famNormSq hE q (famOf T H e x) y
        + 4 / q.p * a * ∑ x ∈ I, famDiffSq hE q (famOf T H e x) y
        + a * (4 / q.p ^ 2 * ∑ x ∈ I, famMixSq hE q (famOf T H e x) y) := by
        gcongr
    _ = _ := by
        simp only [mul_sum]
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        simp only [famBracketB]
        ring

/-- **The three classes**: every copy with a nonzero discrepancy passes through `e` or meets an
endpoint of `e`, so `∑_C ‖g_C‖² ≤ ∑_{C ∈ classA} ‖g_C‖² + ∑_{C ∈ classB} ‖g_C‖²`. -/
theorem sum_copyErr_le_classes {R : ℝ} (hR : 0 < R) (e : ι) (f : JVec (negDist T H hE q).Supp A) :
    ∑ C : T.Copy H, jNormSq (copyErr T hE q R e f C)
      ≤ ∑ C ∈ classA T H e, jNormSq (copyErr T hE q R e f C)
        + ∑ C ∈ classB T H e, jNormSq (copyErr T hE q R e f C) := by
  have h : ∀ C : T.Copy H, jNormSq (copyErr T hE q R e f C)
      ≤ (if C ∈ classA T H e then jNormSq (copyErr T hE q R e f C) else 0)
        + (if C ∈ classB T H e then jNormSq (copyErr T hE q R e f C) else 0) := fun C => by
    have h0 := jNormSq_nonneg (copyErr T hE q R e f C)
    split_ifs with hA hB hB
    · linarith
    · linarith
    · linarith
    · have heC : e ∉ C.1 := fun h => hA (mem_filter.2 ⟨mem_univ _, h⟩)
      have hw : ∀ w ∈ T.ends e, w ∉ T.verts C.1 := fun w hw hwC =>
        hB (mem_filter.2 ⟨mem_univ _, heC, w, hw, hwC⟩)
      rw [copyErr_eq_zero hR f heC hw]
      simp [jNormSq, qNormSq_def]
  refine (sum_le_sum fun C _ => h C).trans_eq ?_
  rw [sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter]

end Classes

/-! ## The scalar brackets -/

section Scalar

/-- **The bracket of the first kind**, scalar form: with `W = w⁴ b ‖f‖∞²`, the four bounds of
Propositions 16′ and 17′ give `(32/p²) Y₁ + (8 + 8/p) Y₂ + (8/p + 8/p²) Y₃ + (8/p²) Y₄
≤ (4224000 R²/p² + 1530112 n²/R) N + 164512000 n² W`, for `np ≥ 1`, `p ≤ 1/2` and `R ≥ 1`. -/
theorem bracketA_le {p n R w b N I Y₁ Y₂ Y₃ Y₄ : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) (hR : 1 ≤ R)
    (h1 : 1 ≤ n * p) (hN : 0 ≤ N) (hI : 0 ≤ I) (hb : 0 ≤ b)
    (hY₁ : Y₁ ≤ 2000 * R ^ 2 * N + 120000 * w ^ 4 * b * I)
    (hY₂ : Y₂ ≤ 16 * p * n ^ 2 / R ^ 2 * N)
    (hY₃ : Y₃ ≤ (3328 * p * n / R + 288 * p ^ 2 * n ^ 2 / R ^ 2) * N + 42000 * w ^ 4 * b * I)
    (hY₄ : Y₄ ≤ (520000 * p + 160000 * p ^ 2 * n / R + 24000 * p ^ 3 * n ^ 2 / R ^ 2) * N
      + 20000000 * w ^ 4 * b * I) :
    32 / p ^ 2 * Y₁ + (8 + 8 / p) * Y₂ + (8 / p + 8 / p ^ 2) * Y₃ + 8 / p ^ 2 * Y₄
      ≤ (4224000 * (R ^ 2 / p ^ 2) + 1530112 * (n ^ 2 / R)) * N
        + 164512000 * n ^ 2 * (w ^ 4 * b * I) := by
  have hR0 : 0 < R := by linarith
  have hn : 1 ≤ n := by nlinarith
  have hW : 0 ≤ w ^ 4 * b * I := by positivity
  have hpn : 1 / p ≤ n := by rw [div_le_iff₀ hp]; linarith
  have r1 : 1 / p ≤ R ^ 2 / p ^ 2 := by
    rw [div_le_div_iff₀ hp (by positivity)]
    have hpR : p ≤ R ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hpR hp.le
    linarith
  have r2 : p * n ^ 2 / R ^ 2 ≤ n ^ 2 / R := by
    rw [div_le_div_iff₀ (by positivity) hR0]
    have : p * R ≤ R ^ 2 := by nlinarith
    nlinarith
  have r3 : n ^ 2 / R ^ 2 ≤ n ^ 2 / R :=
    div_le_div_of_nonneg_left (by positivity) hR0 (by nlinarith)
  have r4 : n / R ≤ n ^ 2 / R := div_le_div_of_nonneg_right (by nlinarith) hR0.le
  have r5 : n / (p * R) ≤ n ^ 2 / R := by
    rw [div_le_div_iff₀ (by positivity) hR0]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ n * R)
    linarith
  have r6 : 1 / p ^ 2 ≤ n ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have r7 : 1 / p ≤ n ^ 2 := hpn.trans (by nlinarith)
  calc 32 / p ^ 2 * Y₁ + (8 + 8 / p) * Y₂ + (8 / p + 8 / p ^ 2) * Y₃ + 8 / p ^ 2 * Y₄
      ≤ 32 / p ^ 2 * (2000 * R ^ 2 * N + 120000 * w ^ 4 * b * I)
        + (8 + 8 / p) * (16 * p * n ^ 2 / R ^ 2 * N)
        + (8 / p + 8 / p ^ 2)
          * ((3328 * p * n / R + 288 * p ^ 2 * n ^ 2 / R ^ 2) * N + 42000 * w ^ 4 * b * I)
        + 8 / p ^ 2 * ((520000 * p + 160000 * p ^ 2 * n / R + 24000 * p ^ 3 * n ^ 2 / R ^ 2) * N
          + 20000000 * w ^ 4 * b * I) := by gcongr
    _ = 64000 * (R ^ 2 / p ^ 2) * N + 4160000 * (1 / p) * N
        + 194432 * (p * n ^ 2 / R ^ 2) * N + 2432 * (n ^ 2 / R ^ 2) * N
        + 1306624 * (n / R) * N + 26624 * (n / (p * R)) * N
        + 164176000 * (1 / p ^ 2) * (w ^ 4 * b * I) + 336000 * (1 / p) * (w ^ 4 * b * I) := by
        field_simp
        ring
    _ ≤ _ := by
        have m1 := mul_le_mul_of_nonneg_right r1 hN
        have m2 := mul_le_mul_of_nonneg_right r2 hN
        have m3 := mul_le_mul_of_nonneg_right r3 hN
        have m4 := mul_le_mul_of_nonneg_right r4 hN
        have m5 := mul_le_mul_of_nonneg_right r5 hN
        have m6 := mul_le_mul_of_nonneg_right r6 hW
        have m7 := mul_le_mul_of_nonneg_right r7 hW
        linarith

/-- **The bracket of the second kind**, scalar form, multiplied by `n`: with `W = w⁴ b ‖f‖∞²`,
`n (4 Y₂ + (4/p) Y₃ + (4/p²) Y₄) ≤ (2080000 R²/p² + 653312 n²/R + 97216 n³p/R²) N
+ 80168000 n³ W`, for `np ≥ 1`, `np ≤ R²` and `p ≤ 1/2`. -/
theorem bracketB_le {p n R w b N I Y₂ Y₃ Y₄ : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) (hR : 0 < R)
    (h1 : 1 ≤ n * p) (hnpR : n * p ≤ R ^ 2) (hN : 0 ≤ N) (hI : 0 ≤ I) (hb : 0 ≤ b)
    (hY₂ : Y₂ ≤ 16 * p * n ^ 2 / R ^ 2 * N)
    (hY₃ : Y₃ ≤ (3328 * p * n / R + 288 * p ^ 2 * n ^ 2 / R ^ 2) * N + 42000 * w ^ 4 * b * I)
    (hY₄ : Y₄ ≤ (520000 * p + 160000 * p ^ 2 * n / R + 24000 * p ^ 3 * n ^ 2 / R ^ 2) * N
      + 20000000 * w ^ 4 * b * I) :
    n * (4 * Y₂ + 4 / p * Y₃ + 4 / p ^ 2 * Y₄)
      ≤ (2080000 * (R ^ 2 / p ^ 2) + 653312 * (n ^ 2 / R) + 97216 * (n ^ 3 * p / R ^ 2)) * N
        + 80168000 * n ^ 3 * (w ^ 4 * b * I) := by
  have hn : 1 ≤ n := by nlinarith
  have hW : 0 ≤ w ^ 4 * b * I := by positivity
  have s1 : n / p ≤ R ^ 2 / p ^ 2 := by
    rw [div_le_div_iff₀ hp (by positivity)]
    nlinarith
  have s2 : n / p ≤ n ^ 3 := by
    rw [div_le_iff₀ hp]
    have : n ≤ n ^ 2 * (n * p) := by nlinarith
    nlinarith
  have s3 : n / p ^ 2 ≤ n ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ (n * p) ^ 2 := by nlinarith
    nlinarith
  calc n * (4 * Y₂ + 4 / p * Y₃ + 4 / p ^ 2 * Y₄)
      ≤ n * (4 * (16 * p * n ^ 2 / R ^ 2 * N)
        + 4 / p * ((3328 * p * n / R + 288 * p ^ 2 * n ^ 2 / R ^ 2) * N + 42000 * w ^ 4 * b * I)
        + 4 / p ^ 2 * ((520000 * p + 160000 * p ^ 2 * n / R + 24000 * p ^ 3 * n ^ 2 / R ^ 2) * N
          + 20000000 * w ^ 4 * b * I)) := by
        have hn0 : 0 ≤ n := by linarith
        gcongr
    _ = 97216 * (n ^ 3 * p / R ^ 2) * N + 653312 * (n ^ 2 / R) * N + 2080000 * (n / p) * N
        + 168000 * (n / p) * (w ^ 4 * b * I) + 80000000 * (n / p ^ 2) * (w ^ 4 * b * I) := by
        field_simp
        ring
    _ ≤ _ := by
        have m1 := mul_le_mul_of_nonneg_right s1 hN
        have m2 := mul_le_mul_of_nonneg_right s2 hW
        have m3 := mul_le_mul_of_nonneg_right s3 hW
        linarith

end Scalar

/-! ## The family brackets and the counts -/

section FamilyBrackets

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d R : ℝ}

/-- **A family of the first kind**: under `StarHyp` with `n ≤ w`, `np ≥ 1`, `R ≥ 1`, `R² ≥ 12`
and `(np)² ≤ R³`, for a family avoiding `e`,
`B_A(J) ≤ (4224000 R²/p² + 1530112 n²/R) ‖f‖² + 164512000 n² w⁴ b ‖f‖∞²`. -/
theorem famBracketA_le (hS : StarHyp T hE q wmax G b d) (h1 : 1 ≤ (n : ℝ) * q.p)
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    (J : AdmFamily T H) {e : ι} (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
    (f : JVec (negDist T H hE q).Supp A) :
    famBracketA hE q J R e f
      ≤ (4224000 * (R ^ 2 / q.p ^ 2) + 1530112 * ((n : ℝ) ^ 2 / R)) * jNormSq f
        + 164512000 * (n : ℝ) ^ 2 * (wmax ^ 4 * b * (negDist T H hE q).infNormSq f) := by
  have hp := q.pos
  have hp2 := q.le_half
  have hn : (1 : ℝ) ≤ n := by nlinarith
  exact bracketA_le hp hp2 hR h1 (jNormSq_nonneg f) ((negDist T H hE q).infNormSq_nonneg f)
    hS.b_nonneg (famMixSq_smoothed_le hS hn hnw hR hR12 hnp J f)
    (famNormSq_queryErr_le (by linarith) J e f) (famDiffSq_queryErr_le hS hnw hR hnp J he f)
    (famMixSq_queryErr_le hS hn hnw hR hR12 hnp J he f)

/-- **A family of the second kind**, times `n`: under the same hypotheses,
`n B_B(J) ≤ (2080000 R²/p² + 653312 n²/R + 97216 n³p/R²) ‖f‖² + 80168000 n³ w⁴ b ‖f‖∞²`. -/
theorem famBracketB_le (hS : StarHyp T hE q wmax G b d) (h1 : 1 ≤ (n : ℝ) * q.p)
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    (J : AdmFamily T H) {e : ι} (he : ∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e)
    (f : JVec (negDist T H hE q).Supp A) :
    (n : ℝ) * famBracketB hE q J R e f
      ≤ (2080000 * (R ^ 2 / q.p ^ 2) + 653312 * ((n : ℝ) ^ 2 / R)
          + 97216 * ((n : ℝ) ^ 3 * q.p / R ^ 2)) * jNormSq f
        + 80168000 * (n : ℝ) ^ 3 * (wmax ^ 4 * b * (negDist T H hE q).infNormSq f) := by
  have hp := q.pos
  have hp2 := q.le_half
  have hn : (1 : ℝ) ≤ n := by nlinarith
  have hnpR : (n : ℝ) * q.p ≤ R ^ 2 := by
    have h0 : 0 ≤ (n : ℝ) * q.p := by positivity
    have h3 : R ^ 3 ≤ (R ^ 2) ^ 2 := by nlinarith
    nlinarith
  exact bracketB_le hp hp2 (by linarith) h1 hnpR (jNormSq_nonneg f)
    ((negDist T H hE q).infNormSq_nonneg f) hS.b_nonneg
    (famNormSq_queryErr_le (by linarith) J e f) (famDiffSq_queryErr_le hS hnw hR hnp J he f)
    (famMixSq_queryErr_le hS hn hnw hR hR12 hnp J he f)

/-- **The count of the first kind**, with `|W| ≤ 2n`: at most `2^v v⁶ n^{v−4}` families. -/
theorem card_famIdx_pinsA_le' (hv : 4 ≤ Fintype.card V) (e : ι) :
    ((famIdx T H e (pinsA H)).card : ℝ)
      ≤ 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6 * (n : ℝ) ^ (Fintype.card V - 4) := by
  have e2 : (2 : ℕ) ^ Fintype.card V = 16 * 2 ^ (Fintype.card V - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, Nat.add_sub_cancel' hv]
  have h : (famIdx T H e (pinsA H)).card
      ≤ 2 ^ Fintype.card V * Fintype.card V ^ 6 * n ^ (Fintype.card V - 4) := by
    calc _ ≤ 16 * Fintype.card V ^ 6 * Fintype.card W ^ (Fintype.card V - 4) :=
          card_famIdx_pinsA_le e
      _ ≤ 16 * Fintype.card V ^ 6 * (2 * n) ^ (Fintype.card V - 4) := by
          gcongr
          exact T.card_vert_le
      _ = _ := by rw [mul_pow, e2]; ring
  exact_mod_cast h

/-- **The count of the second kind**, with `|W| ≤ 2n`: at most `2^v v⁵ n^{v−4} n` families. -/
theorem card_famIdx_pinsB_le' (hv : 4 ≤ Fintype.card V) (e : ι) :
    ((famIdx T H e (pinsB V)).card : ℝ)
      ≤ 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 5 * (n : ℝ) ^ (Fintype.card V - 4) * n := by
  have e2 : (2 : ℕ) ^ Fintype.card V = 8 * 2 ^ (Fintype.card V - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have e3 : n ^ (Fintype.card V - 3) = n ^ (Fintype.card V - 4) * n := by
    rw [← pow_succ]
    congr 1
    omega
  have h : (famIdx T H e (pinsB V)).card
      ≤ 2 ^ Fintype.card V * Fintype.card V ^ 5 * n ^ (Fintype.card V - 4) * n := by
    calc _ ≤ 8 * Fintype.card V ^ 5 * Fintype.card W ^ (Fintype.card V - 3) :=
          card_famIdx_pinsB_le e
      _ ≤ 8 * Fintype.card V ^ 5 * (2 * n) ^ (Fintype.card V - 3) := by
          gcongr
          exact T.card_vert_le
      _ = _ := by rw [mul_pow, e2, e3]; ring
  exact_mod_cast h

end FamilyBrackets

/-! ## The query bound -/

section QueryBound

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The coefficient `α`** of the comparison criterion:
`α = 10⁷ 2^m 2^v v⁶ n^{v−4}/M · (R²/p² + n²/R + n³p/R²)`, `M` the number of copies. -/
noncomputable def alphaS (q : Density) (R : ℝ) : ℝ :=
  10 ^ 7 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6
      * (n : ℝ) ^ (Fintype.card V - 4) / Fintype.card (T.Copy H)
    * (R ^ 2 / q.p ^ 2 + (n : ℝ) ^ 2 / R + (n : ℝ) ^ 3 * q.p / R ^ 2)

/-- **The exceptional coefficient `β`** of the comparison criterion:
`β = 10⁹ 2^m 2^v v⁶ n^{v−1} w⁴ b/M`. -/
noncomputable def betaS (wmax b : ℝ) : ℝ :=
  10 ^ 9 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6
    * (n : ℝ) ^ (Fintype.card V - 1) * wmax ^ 4 * b / Fintype.card (T.Copy H)

variable {T H}

/-- `α ≥ 0` for `R > 0`. -/
theorem alphaS_nonneg (q : Density) {R : ℝ} (hR : 0 < R) : 0 ≤ alphaS T H q R := by
  unfold alphaS
  have := q.pos
  positivity

/-- `β ≥ 0` for `b ≥ 0`. -/
theorem betaS_nonneg (wmax : ℝ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ betaS T H wmax b := by
  unfold betaS
  positivity

variable {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop}
  [DecidablePred G] {b d : ℝ}

/-- **The query bound** (the plan's S4): under `StarHyp T hE q w G b d` with `n ≤ w`, for a
triangle-free pattern with `m ≥ 3` edges, `r_C ≤ 4` for every copy, `np ≥ 1`, `R ≥ 1`,
`R² ≥ 12` and `(np)² ≤ R³`, on every finite workspace `Y` the map `Υ = upsilonS T hE q R`
satisfies the comparison criterion `CompBound` with `αₑ = alphaS T H q R` and
`βₑ = betaS T H w b` for every queried slot `e`:
`‖(Q⁺ₑΥ − ΥQₑ) f‖² ≤ α ‖f‖² + β ‖f‖∞²`. -/
theorem compBound_upsilonS [Nonempty (T.Copy H)] (hS : StarHyp T hE q wmax G b d)
    (hT : H.CliqueFree 3) (hm : 3 ≤ H.edgeFinset.card) (hr : ∀ C, rC T H hE q C ≤ 4)
    (h1 : 1 ≤ (n : ℝ) * q.p) (hnw : (n : ℝ) ≤ wmax) {R : ℝ} (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2)
    (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
      (upsilonS T hE q R) (fun _ => alphaS T H q R) (fun _ => betaS T H wmax b) Y := by
  refine compBound_stackMap T H hE q _ fun e f => ?_
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hp2 := q.le_half
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hn : (1 : ℝ) ≤ n := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hv := four_le_card_of_cliqueFree hT hm
  have hN := jNormSq_nonneg f
  have hI := (negDist T H hE q).infNormSq_nonneg f
  have hM : (0 : ℝ) < Fintype.card (T.Copy H) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 ^ H.edgeFinset.card := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6 * (n : ℝ) ^ (Fintype.card V - 4) :=
    ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ Wb : ℝ, Wb = wmax ^ 4 * b * (negDist T H hE q).infNormSq f := ⟨_, rfl⟩
  obtain ⟨BA, hBA⟩ : ∃ BA : ℝ, BA = (4224000 * (R ^ 2 / q.p ^ 2) + 1530112 * ((n : ℝ) ^ 2 / R))
      * jNormSq f + 164512000 * (n : ℝ) ^ 2 * Wb := ⟨_, rfl⟩
  obtain ⟨BB, hBB⟩ : ∃ BB : ℝ, BB = (2080000 * (R ^ 2 / q.p ^ 2) + 653312 * ((n : ℝ) ^ 2 / R)
      + 97216 * ((n : ℝ) ^ 3 * q.p / R ^ 2)) * jNormSq f + 80168000 * (n : ℝ) ^ 3 * Wb :=
    ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hWb0 : 0 ≤ Wb := by rw [hWb]; positivity
  have hBA0 : 0 ≤ BA := by rw [hBA]; positivity
  have hBB0 : 0 ≤ BB := by rw [hBB]; positivity
  have hsplit := sum_copyErr_le_classes hR0 e f
  have hA := sum_classA_le hT hm hr R e f
  have hB := sum_classB_le hm hr R e f
  rw [← ha] at hA hB
  have hsA : ∑ x ∈ famIdx T H e (pinsA H), famBracketA hE q (famOf T H e x) R e f ≤ K * BA := by
    refine (sum_le_card_nsmul _ _ BA fun x _ => ?_).trans ?_
    · rw [hBA, hWb]
      exact famBracketA_le hS h1 hnw hR hR12 hnp _ (fun t ht => labFamily_ne ht) f
    · rw [nsmul_eq_mul, hK]
      exact mul_le_mul_of_nonneg_right (card_famIdx_pinsA_le' hv e) hBA0
  have hsB : ∑ x ∈ famIdx T H e (pinsB V), famBracketB hE q (famOf T H e x) R e f ≤ K * BB := by
    refine le_of_mul_le_mul_left ?_ hn0
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ BB fun x _ => ?_).trans ?_
    · rw [hBB, hWb]
      exact famBracketB_le hS h1 hnw hR hR12 hnp _ (fun t ht => labFamily_ne ht) f
    · rw [nsmul_eq_mul, hK]
      have hv56 : (Fintype.card V : ℝ) ^ 5 ≤ (Fintype.card V : ℝ) ^ 6 :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Fintype.card V)) (by norm_num)
      calc ((famIdx T H e (pinsB V)).card : ℝ) * BB
          ≤ 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 5 * (n : ℝ) ^ (Fintype.card V - 4) * n
              * BB := mul_le_mul_of_nonneg_right (card_famIdx_pinsB_le' hv e) hBB0
        _ ≤ 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6 * (n : ℝ) ^ (Fintype.card V - 4) * n
              * BB := by gcongr
        _ = _ := by ring
  have hsum : BA + BB ≤ 10 ^ 7 * (R ^ 2 / q.p ^ 2 + (n : ℝ) ^ 2 / R + (n : ℝ) ^ 3 * q.p / R ^ 2)
      * jNormSq f + 10 ^ 9 * (n : ℝ) ^ 3 * Wb := by
    have t1 : 0 ≤ R ^ 2 / q.p ^ 2 * jNormSq f := by positivity
    have t2 : 0 ≤ (n : ℝ) ^ 2 / R * jNormSq f := by positivity
    have t3 : 0 ≤ (n : ℝ) ^ 3 * q.p / R ^ 2 * jNormSq f := by positivity
    have t4 : (n : ℝ) ^ 2 * Wb ≤ (n : ℝ) ^ 3 * Wb :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hWb0
    have t5 : 0 ≤ (n : ℝ) ^ 2 * Wb := by positivity
    rw [hBA, hBB]
    linarith
  have htot : ∑ C : T.Copy H, jNormSq (copyErr T hE q R e f C)
      ≤ a * K * (10 ^ 7 * (R ^ 2 / q.p ^ 2 + (n : ℝ) ^ 2 / R + (n : ℝ) ^ 3 * q.p / R ^ 2)
        * jNormSq f + 10 ^ 9 * (n : ℝ) ^ 3 * Wb) := by
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    have := mul_le_mul_of_nonneg_left hsum (mul_nonneg ha0 hK0)
    have h2 := mul_le_mul_of_nonneg_left hsA ha0
    have h3 := mul_le_mul_of_nonneg_left hsB ha0
    nlinarith
  have hpow : (n : ℝ) ^ (Fintype.card V - 1) = (n : ℝ) ^ (Fintype.card V - 4) * (n : ℝ) ^ 3 := by
    rw [← pow_add]
    congr 1
    omega
  change (Fintype.card (T.Copy H) : ℝ)⁻¹ * ∑ C : T.Copy H, jNormSq (copyErr T hE q R e f C)
    ≤ alphaS T H q R * jNormSq f + betaS T H wmax b * (negDist T H hE q).infNormSq f
  refine (mul_le_mul_of_nonneg_left htot (inv_nonneg.2 hM.le)).trans_eq ?_
  unfold alphaS betaS
  rw [hpow, ha, hK, hWb]
  field_simp

/-! ## The closing condition -/

/-- **The radius** `R = D^{3/4}` at `D = np`. -/
noncomputable def radiusS (n : ℕ) (q : Density) : ℝ := ((n : ℝ) * q.p) ^ ((3 : ℝ) / 4)

/-- `R⁴ = D³` at `R = D^{3/4}`. -/
theorem radiusS_pow_four (n : ℕ) (q : Density) : radiusS n q ^ 4 = ((n : ℝ) * q.p) ^ 3 := by
  have h0 : 0 ≤ (n : ℝ) * q.p := mul_nonneg (Nat.cast_nonneg n) q.pos.le
  unfold radiusS
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- `D/R² = D^{−1/2}` at `R = D^{3/4}`, `D > 0`. -/
theorem div_radiusS_sq {n : ℕ} (q : Density) (h0 : 0 < (n : ℝ) * q.p) :
    (n : ℝ) * q.p / radiusS n q ^ 2 = ((n : ℝ) * q.p) ^ (-(1 : ℝ) / 2) := by
  unfold radiusS
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le,
    show -(1 : ℝ) / 2 = 1 - (3 / 4 * ((2 : ℕ) : ℝ)) by norm_num, Real.rpow_sub h0, Real.rpow_one]

variable (H) in
/-- **The constant `K_H`** of the closing condition, for `M ≥ c_M n^v` with `c_M > 0` (at
`c_M = 0` Lean's division gives `K_H = 0`, and the closing bounds need `c_M > 0`):
`K_H = (3·10⁷ + 10⁹ v⁴) 2^m 2^v v⁶ / c_M`. -/
noncomputable def closingConst (cM : ℝ) : ℝ :=
  (3 * 10 ^ 7 + 10 ^ 9 * (Fintype.card V : ℝ) ^ 4) * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V
    * (Fintype.card V : ℝ) ^ 6 / cM

/-- **`α` at the closing scale**: for `v ≥ 4` (the natural subtraction `v − 4` of `alphaS` does
not truncate), `M ≥ c_M n^v` with `c_M > 0`, `D = np ≥ 1` and `R > 0` with `R⁴ = D³`,
`α ≤ (3·10⁷ 2^m 2^v v⁶ / c_M) n^{−2} D/R²`. -/
theorem alphaS_le_closing [Nonempty (T.Copy H)] (hv : 4 ≤ Fintype.card V) {cM : ℝ}
    (hcM : 0 < cM) (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (h1 : 1 ≤ (n : ℝ) * q.p) {R : ℝ} (hR : 0 < R) (hR4 : R ^ 4 = ((n : ℝ) * q.p) ^ 3) :
    alphaS T H q R
      ≤ 3 * 10 ^ 7 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6 / cM
        * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p / R ^ 2)) := by
  have hp := q.pos
  have hp2 := q.le_half
  have hn : (1 : ℝ) ≤ n := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hD0 : (0 : ℝ) ≤ n * q.p := by positivity
  have hRD : R ≤ (n : ℝ) * q.p := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hD0 ?_
    rw [hR4]
    exact pow_le_pow_right₀ h1 (by norm_num)
  have hBr : R ^ 2 / q.p ^ 2 + (n : ℝ) ^ 2 / R + (n : ℝ) ^ 3 * q.p / R ^ 2
      ≤ 3 * ((n : ℝ) ^ 2 * ((n : ℝ) * q.p / R ^ 2)) := by
    have e1 : R ^ 2 / q.p ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) * q.p / R ^ 2) := by
      field_simp
      linear_combination hR4
    have e2 : (n : ℝ) ^ 2 / R ≤ (n : ℝ) ^ 2 * ((n : ℝ) * q.p / R ^ 2) :=
      calc (n : ℝ) ^ 2 / R = (n : ℝ) ^ 2 / R * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ 2 / R * ((n : ℝ) * q.p / R) :=
            mul_le_mul_of_nonneg_left ((one_le_div hR).2 hRD) (by positivity)
        _ = _ := by ring
    have e3 : (n : ℝ) ^ 3 * q.p / R ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) * q.p / R ^ 2) := by ring
    linarith
  have hM0 : 0 < cM * (n : ℝ) ^ Fintype.card V := by positivity
  have hpre : 10 ^ 7 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6
        * (n : ℝ) ^ (Fintype.card V - 4) / Fintype.card (T.Copy H)
      ≤ 10 ^ 7 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6
        * (n : ℝ) ^ (Fintype.card V - 4) / (cM * (n : ℝ) ^ Fintype.card V) :=
    div_le_div_of_nonneg_left (by positivity) hM0 hM
  have hpow : (n : ℝ) ^ Fintype.card V = (n : ℝ) ^ (Fintype.card V - 4) * (n : ℝ) ^ 4 := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  unfold alphaS
  calc _ ≤ 10 ^ 7 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6
        * (n : ℝ) ^ (Fintype.card V - 4) / (cM * (n : ℝ) ^ Fintype.card V)
        * (3 * ((n : ℝ) ^ 2 * ((n : ℝ) * q.p / R ^ 2))) :=
        mul_le_mul hpre hBr (by positivity) (by positivity)
    _ = _ := by
        rw [hpow]
        field_simp

/-- **`∑ₑ β` at the closing scale**: for `v ≥ 4`, with `w = vn`, `0 ≤ b ≤ n^{−A}` for `A ≥ 8`,
`M ≥ c_M n^v` with `c_M > 0`, `D = np ≥ 1` and `R > 0` with `R⁴ = D³`,
`∑ₑ β ≤ (10⁹ v⁴ 2^m 2^v v⁶ / c_M) n^{−2} D/R²` (gap a: `u = v + 3`, `A ≥ u + 5 − v = 8`). -/
theorem sum_betaS_le_closing [Nonempty (T.Copy H)] (hv : 4 ≤ Fintype.card V) {cM : ℝ}
    (hcM : 0 < cM) (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (h1 : 1 ≤ (n : ℝ) * q.p) {R : ℝ} (hR : 0 < R) (hR4 : R ^ 4 = ((n : ℝ) * q.p) ^ 3)
    {A : ℕ} (hA : 8 ≤ A) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ ((n : ℝ) ^ A)⁻¹) :
    ∑ _e : ι, betaS T H ((Fintype.card V : ℝ) * n) b
      ≤ 10 ^ 9 * (Fintype.card V : ℝ) ^ 4 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V
          * (Fintype.card V : ℝ) ^ 6 / cM * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p / R ^ 2)) := by
  have hp := q.pos
  have hp2 := q.le_half
  have hn : (1 : ℝ) ≤ n := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hD0 : (0 : ℝ) ≤ n * q.p := by positivity
  -- `1/n ≤ D/R²`: `R⁴ = D³ ≤ (nD)²` as `D ≤ n²`.
  have hRn : R ^ 2 ≤ (n : ℝ) * ((n : ℝ) * q.p) := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [← pow_mul, hR4]
    have hDn : (n : ℝ) * q.p ≤ (n : ℝ) ^ 2 := by nlinarith
    calc ((n : ℝ) * q.p) ^ 3 = ((n : ℝ) * q.p) * ((n : ℝ) * q.p) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * q.p) ^ 2 := by gcongr
      _ = _ := by ring
  have hinv : ((n : ℝ))⁻¹ ≤ (n : ℝ) * q.p / R ^ 2 := by
    rw [le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ hn0]
    linarith
  have hb8 : b ≤ ((n : ℝ) ^ 8)⁻¹ :=
    hb.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn hA))
  have hι : (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast T.card_slot_le
  have hM0 : 0 < cM * (n : ℝ) ^ Fintype.card V := by positivity
  have hpow1 : (n : ℝ) ^ (Fintype.card V - 1) = (n : ℝ) ^ (Fintype.card V - 4) * (n : ℝ) ^ 3 := by
    rw [← pow_add]
    congr 1
    omega
  have hpow : (n : ℝ) ^ Fintype.card V = (n : ℝ) ^ (Fintype.card V - 4) * (n : ℝ) ^ 4 := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  rw [sum_const, card_univ, nsmul_eq_mul]
  unfold betaS
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 10 ^ 9 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V
      * (Fintype.card V : ℝ) ^ 6 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  calc (Fintype.card ι : ℝ) * (10 ^ 9 * 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V
        * (Fintype.card V : ℝ) ^ 6 * (n : ℝ) ^ (Fintype.card V - 1)
        * ((Fintype.card V : ℝ) * n) ^ 4 * b / Fintype.card (T.Copy H))
      ≤ (n : ℝ) ^ 2 * (c * (n : ℝ) ^ (Fintype.card V - 1) * ((Fintype.card V : ℝ) * n) ^ 4
          * ((n : ℝ) ^ 8)⁻¹ / (cM * (n : ℝ) ^ Fintype.card V)) := by
        rw [← hc]
        gcongr
    _ = c * (Fintype.card V : ℝ) ^ 4 / cM * ((n : ℝ)⁻¹ * ((n : ℝ) ^ 2)⁻¹) := by
        rw [hpow1, hpow]
        field_simp
    _ ≤ c * (Fintype.card V : ℝ) ^ 4 / cM * ((n : ℝ) * q.p / R ^ 2 * ((n : ℝ) ^ 2)⁻¹) := by
        gcongr
    _ = _ := by
        rw [hc]
        ring

/-- **The closing condition** (the plan's S4): for a triangle-free `H` with `m ≥ 3` edges,
`M ≥ c_M n^v` with `c_M > 0`, `D = np ≥ 1`, `R > 0` with `R⁴ = D³`, `w = vn` and `0 ≤ b ≤ n^{−A}`
with `A ≥ 8`, `sup_e α_e + ∑_e β_e ≤ K_H n^{−2} D/R²`. -/
theorem closing_le [Nonempty (T.Copy H)] (hT : H.CliqueFree 3) (hm : 3 ≤ H.edgeFinset.card)
    {cM : ℝ} (hcM : 0 < cM) (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (h1 : 1 ≤ (n : ℝ) * q.p) {R : ℝ} (hR : 0 < R) (hR4 : R ^ 4 = ((n : ℝ) * q.p) ^ 3)
    {A : ℕ} (hA : 8 ≤ A) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ ((n : ℝ) ^ A)⁻¹) :
    (⨆ _e : ι, alphaS T H q R) + ∑ _e : ι, betaS T H ((Fintype.card V : ℝ) * n) b
      ≤ closingConst H cM * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p / R ^ 2)) := by
  have hv := four_le_card_of_cliqueFree hT hm
  obtain ⟨C⟩ := ‹Nonempty (T.Copy H)›
  have : Nonempty ι := by
    have : 0 < C.1.card := by rw [Host.card_of_mem_slotCopies C.2]; omega
    exact ⟨(card_pos.1 this).choose⟩
  rw [ciSup_const]
  have h2 := alphaS_le_closing hv hcM hM h1 hR hR4 (T := T) (H := H)
  have h3 := sum_betaS_le_closing hv hcM hM h1 hR hR4 hA hb0 hb (T := T) (H := H)
  calc _ ≤ _ := add_le_add h2 h3
    _ = _ := by
        unfold closingConst
        ring

/-! ## The check at `C₄` -/

/-- **The check at `C₄`**: for a pattern on four vertices, `n^{v−4} = 1` and `α` has the three
monomials `R²/p² + n³p/R² + n²/R` of `α₁₃` (`Quadratic.alpha13`, the coefficient of
`queryBound13`): `α M = (10⁷ 2^m 2^{16} / K₁) α₁₃ |Rect|`, `M` the number of copies and `|Rect|`
the number of rectangles of the `13/12` proof. -/
theorem alphaS_card_four [Nonempty (T.Copy H)] [Nonempty (Rect (Fin n) (Fin n))]
    (hv : Fintype.card V = 4) (q : Density) (R : ℝ) :
    alphaS T H q R * Fintype.card (T.Copy H)
      = 10 ^ 7 * 2 ^ H.edgeFinset.card * 2 ^ 16 / Quadratic.qb13K₁
        * (Quadratic.alpha13 Quadratic.qb13K₁ n q R * Fintype.card (Rect (Fin n) (Fin n))) := by
  have hM : (Fintype.card (T.Copy H) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hRect : (Fintype.card (Rect (Fin n) (Fin n)) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hp : q.p ≠ 0 := q.pos.ne'
  unfold alphaS Quadratic.alpha13 Quadratic.qb13K₁
  rw [hv]
  field_simp
  ring

/-! ## The query bound at the parameters -/

/-- **The quadratic query bound at the parameters** (the plan's S4 endpoint, gap a at `A = 8`):
under the hypotheses of S2 (`starHyp_of_pow` at `A = 8`: `OverlapHyp`, `OverlapGap`, `n ≥ 2`,
`p ≤ c n^{−θ}`, `K ≤ 1/10`, the moment threshold `(v q₈)^v ≤ n^γ` and
`9 log n + log 4 ≤ np`), the planting condition of `rC_le_four_of` (`2^{m+v+1} v^v c ≤ 1`,
`mp ≤ 1/2`), a triangle-free pattern with `m ≥ 3` edges, `R = D^{3/4}` with `D = np` and
`R² ≥ 12`, and `M ≥ c_M n^v` copies with `c_M > 0`, on every finite workspace `Y`:
* `Υ = upsilonS T hE q R` satisfies `CompBound` with `αₑ = alphaS T H q R` and
  `βₑ = betaS T H (vn) n^{−8}` for every queried slot;
* **the closing condition** `sup_e α_e + ∑_e β_e ≤ K_H n^{−2} D^{−1/2}`, with
  `K_H = closingConst H c_M`. -/
theorem queryBound_closing [Nonempty (T.Copy H)] (hE : H.edgeFinset.Nonempty) (q : Density)
    {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hT : H.CliqueFree 3)
    (hm : 3 ≤ H.edgeFinset.card) (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
      * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (hK : momentConst H c ≤ 1 / 10)
    (hk : ((Fintype.card V * momentOrder 8 n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : 9 * Real.log n + Real.log 4 ≤ n * q.p) (hR12 : 12 ≤ radiusS n q ^ 2) {cM : ℝ}
    (hcM : 0 < cM) (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
        (upsilonS T hE q (radiusS n q)) (fun _ => alphaS T H q (radiusS n q))
        (fun _ => betaS T H ((Fintype.card V : ℝ) * n) ((n : ℝ) ^ 8)⁻¹) Y
      ∧ (⨆ _e : ι, alphaS T H q (radiusS n q))
          + ∑ _e : ι, betaS T H ((Fintype.card V : ℝ) * n) ((n : ℝ) ^ 8)⁻¹
        ≤ closingConst H cM * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(1 : ℝ) / 2)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    linarith
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have h1 : 1 ≤ (n : ℝ) * q.p := by
    have := Real.log_nonneg hn1
    linarith
  have hD0 : 0 < (n : ℝ) * q.p := by linarith
  have hS := starHyp_of_pow T hE q hθ hγ hn hc0 hc1 hp hK 8 hk (by push_cast; linarith)
  have hr := rC_le_four_of T H hE q hθ (by omega) hc0 hc hp hmp
  have hR0 : 0 < radiusS n q := Real.rpow_pos_of_pos hD0 _
  have hR4 := radiusS_pow_four n q
  have hR1 : 1 ≤ radiusS n q := Real.one_le_rpow h1 (by norm_num)
  have hnp : ((n : ℝ) * q.p) ^ 2 ≤ radiusS n q ^ 3 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    calc (((n : ℝ) * q.p) ^ 2) ^ 4 = ((n : ℝ) * q.p) ^ 8 := by ring
      _ ≤ ((n : ℝ) * q.p) ^ 9 := pow_le_pow_right₀ h1 (by norm_num)
      _ = (radiusS n q ^ 4) ^ 3 := by rw [hR4]; ring
      _ = (radiusS n q ^ 3) ^ 4 := by ring
  refine ⟨compBound_upsilonS hS hT hm hr h1 (le_card_mul_of_edge hE) hR1 hR12 hnp Y, ?_⟩
  rw [← div_radiusS_sq q hD0]
  exact closing_le hT hm hcM hM h1 hR0 hR4 le_rfl (by positivity) le_rfl

end QueryBound

end QuantumQueryProblems.FourCycle.Subgraph
