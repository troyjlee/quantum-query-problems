import QuantumQueryProblems.FourCycle.Subgraph.ForestCover
import QuantumQueryProblems.FourCycle.Subgraph.QueryBound

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the query bound at degree `d`

Milestone S8 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 6, "S8"), the query bound:
the comparison bound `CompBound` ([CGZ, (4.1)]) for the map `Υ = (P_C F_C^b)_C` of the notes
(`subgraph-interpolation.tex`, pp. 4–8) at any degree `d` and resolvent power `b`, with explicit
nonnegative coefficients, and the closing condition at `R = D^{(d+1)/(d+2)}` (gap a). This is the
degree-`d` counterpart of S4's `Subgraph.QueryBound`, which it does not change.

**The map.** `upsilonD T hE q R d b = stackMap T H hE q (fun C => P_C^{(d)} F_C^b)`, with the
local map `P_C^{(d)} = localMap T H hE q C d` and `F_C = copyAvg T hE q R C`; it sends `|μ⟩` to
`|ν⟩` for `d < m` (`upsilonD_mulVec_ket`).

**The per-copy discrepancy.** `copyErrD = (Q⁺ₑ P_C F_C^b − P_C F_C^b Qₑ) f` splits as
`(Q⁺ₑ P_C − P_C Qₑ) h_C + P_C y_C` with `h_C = F_C^b f` and `y_C = queryErrPow … b f C`
(`copyErrD_eq`); it vanishes on copies that neither contain `e` nor meet an endpoint of `e`
(`copyErrD_eq_zero`). With `r_C ≤ 4`, and the factor `2^m` (at most `2^m` sets `S`; this is not
the occupancy `a` of the coefficients below):
* every copy: `‖P_C y‖² ≤ 2^m ∑_{S ⊆ C, |S| ≤ d} ‖∂_S y‖²` (`jNormSq_localMapD_le_sum`);
* `e ∈ C`: the sets through `e` are `insert e S` with `S ⊆ C ∖ e`, `|S| < d`
  (`sum_powerset_le_insert`), and
  `‖(Q⁺ₑP_C − P_CQₑ) h‖² ≤ 4·2^m ∑_{S ⊆ C∖e, |S| = d} ‖∂_S h‖²` ((16), `jNormSq_phaseCommD_le`);
* `(5)` with the list of a family: `‖∂_S z‖² ≤ (4/p^{|S|}) ‖D_L z‖²` for `L.toFinset = S`, and
  `‖∂_{S ∪ e} z‖² ≤ (4/p^{|S|+1}) ‖D_L z‖²` (the difference at `e` acts last and is a
  contraction; `jNormSq_mixDiff_list_le`, `jNormSq_mixDiff_insert_le`).

**The class sums.** The copies through `e` (S4's `classA`) are covered, for each `s ≤ d`, by
the labelled forest families of the first kind of `Subgraph.ForestCover` (`cover_forestA`, which
needs every set of at most `s + 1` edges acyclic: the girth condition of `InterpHyp H d`); the
copies not through `e` meeting an endpoint of `e` (`classB`) by those of the second kind
(`cover_forestB`). `sum_classAD_le`, `sum_classBD_le` turn the class sums into level sums over
the families (`famLev`), which (14) (`ForestFamily.sum_jNormSq_ordProd_smooth_le`, at `r = d`,
`c = b`) and (15) (`ForestFamily.famLev_queryErrPow_le`, at `r = t = s`) bound uniformly.

**The coefficients** (`alphaD`, `betaD`), for S7's occupancy constant `a = 2Λ + 2p wmax` (the
`a` of `smoothConst` and `qCoefD`; `Λ` the occupancy of the degree event): with
`cA(s) = v^{2s+2} 2^{s+2} (2n)^{v−s−2}`,
`cB(s) = v^{2s+1} 2^{s+1} (2n)^{v−s−1}` the family counts (`card_forestIdxA_le`,
`card_forestIdxB_le`, `|W| ≤ 2n`),
`α = 2^m/M · (32 cA(d) p^{−d} Σ + ∑_{s ≤ d} (8 cA(s)(p^{−s} + p^{−s−1}) + 4 cB(s) p^{−s}) Q_s)`
with `Σ = smoothConst a R d b` the coefficient of `‖f‖²` of (14) and
`Q_s = queryY s^{b+s} p · 128 (s+1) 16^s smoothY s · 2^s a^s / R²` that of (15), and `β` the
same with the coefficients of `‖f‖∞²` (`smoothTailB` and the tails of (15)), in which the degree
tail `bd` (the failure bound of the degree events) and the moment tail `bm` (that of
`InteractionBound`) enter; the letter `b` is the resolvent power. `compBound_upsilonD`
proves `CompBound` with them on every finite workspace, under S7's `ForestHyp`, `r_C ≤ 4`, the
girth condition, `d < m`, `d ≤ v`, `d ≤ 2b` and the absorption conditions of (14) and (15).

**The closing condition** (`alphaD_le_closing`, `sum_betaD_le_closing`): in the scale `u ≥ 1`
with `D = np = u^{d+2}` and `R = u^{d+1}` (so `R = D^{(d+1)/(d+2)}` and `D^{−d/(d+2)} = u^{−d}`),
`M ≥ c_M n^v` and `0 ≤ a ≤ 12v D`:
* `α ≤ K₁ n^{−2} u^{−d}` with the explicit `K₁ = closingConstD H d b c_M` (`(R/D)^d = u^{−d}`,
  `D/R² = u^{−d}`, `R^{−2} ≤ u^{−d}`, `1 + d · mixConst a d ≤ (1 + d(1 + 24v + 32d²)) D`);
* `∑ₑ β ≤ n^{−(d+2)} ≤ n^{−2} u^{−d}` when both tails `bd`, `bm` are at most `n^{−A}` with
  `A ≥ tailExp d = 11d + 8` and `n ≥ tailConstD H d b c_M` (gap a: under `TailScale` every tail
  is at most a constant times `X^{10d+4} δ` with `X = (12v + 2) n`, `δ = n^{−A}`; the highest
  power comes from `forestTail`, `R^d n^d` against the `Θ^{2d} = O(X^{8d})` of `nineTail`; the
  constants `ftConst`, `stbConst`, `qtConst` and `tailPolyD` are explicit).

**At the parameters** (`queryBoundD_closing`): `R = radiusD n q d = D^{(d+1)/(d+2)}`, the scale
`u = scaleD n q d = D^{1/(d+2)}`, S7's `forestHyp_of_pow` at `A = tailExp d` (`wmax = vn`,
`Λ = v ⌈4np⌉`, so `a = aD v n q ≤ 12v D`) and `ν = nuD v n q d = 1 + (a + 1)/R`. If
`u ≥ scaleMin d v = 12 d² 8^d + 32 d² + 38v + 1`, the absorption conditions `12 d² 8^d ≤ R²`,
`mixConst a d ≤ R²` and `ν^{d−2} ≤ R²` hold (`closing_conds`, for `d ≥ 1`), and with the
planting condition and `n ≥ tailConstD H d b c_M` the map `upsilonD T hE q R d b` satisfies
`CompBound` with `αₑ = alphaPar T H q d b`, `βₑ = betaPar T H q c d b`, and
`sup_e α_e + ∑_e β_e ≤ (closingConstD H d b c_M + 1) n^{−2} D^{−d/(d+2)}`.

**The extra family** (milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`). The map `Υ` at
degree `d`, its per-copy and class bounds and `CompBound` (`Extra.compBound_upsilonD`) are stated in
the namespace `Extra` for the law with an extra forbidden family `Fc`. The names above are the case
`Fc = ∅`, made by `empty_family` (`Subgraph.ExtraFamily`), with the statements they had before. The
closing condition `queryBoundD_closing` stays with the law of copies (it takes the forest
hypotheses from S2 and S3 by `forestHyp_of_pow`); milestone E6 states its endpoint form in a new
module.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Quadratic (jNormSq_add_le_two)
open scoped Matrix MatrixOrder ComplexOrder

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {A : Type} [Fintype A] [DecidableEq A]

/-! ## Sets of at most `d` slots -/

section Sets

variable {M : Type} [AddCommMonoid M]

/-- The sets of at most `d` elements of `s`, by size. -/
theorem sum_powerset_filter_card_le (s : Finset ι) (d : ℕ) (g : Finset ι → M) :
    ∑ S ∈ s.powerset.filter (fun S => S.card ≤ d), g S
      = ∑ k ∈ range (d + 1), ∑ S ∈ s.powersetCard k, g S := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (d + 1))
    (fun S hS => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hS).2))]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hk)
  congr 1
  ext S
  simp only [mem_filter, mem_powerset, mem_powersetCard]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2 ▸ hk'⟩, h2⟩

/-- **The sets of at most `d` elements of `insert e s`**, `e ∉ s`: those inside `s` (by size,
`k ≤ d`) and the sets `insert e S` with `S ⊆ s`, `|S| = k < d`. -/
theorem sum_powerset_le_insert {s : Finset ι} {e : ι} (he : e ∉ s) (d : ℕ) (g : Finset ι → M) :
    ∑ S ∈ (insert e s).powerset.filter (fun S => S.card ≤ d), g S
      = ∑ k ∈ range (d + 1), ∑ S ∈ s.powersetCard k, g S
        + ∑ k ∈ range d, ∑ S ∈ s.powersetCard k, g (insert e S) := by
  rw [sum_filter, sum_powerset_insert he, ← sum_filter, sum_powerset_filter_card_le]
  congr 1
  have h : ∀ S ∈ s.powerset, (if (insert e S).card ≤ d then g (insert e S) else 0)
      = if S.card ≤ d - 1 ∧ 1 ≤ d then g (insert e S) else 0 := fun S hS => by
    have heS : e ∉ S := fun h => he (mem_powerset.1 hS h)
    rw [card_insert_of_notMem heS]
    congr 1
    exact propext ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega⟩
  rw [sum_congr rfl h]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have h' : ∀ S ∈ s.powerset, (if S.card ≤ d - 1 ∧ 1 ≤ d then g (insert e S) else 0)
        = if S.card ≤ d - 1 then g (insert e S) else 0 := fun S _ => by
      simp only [show 1 ≤ d from hd, and_true]
    rw [sum_congr rfl h', ← sum_filter (fun S => S.card ≤ d - 1) (fun S => g (insert e S)),
      sum_powerset_filter_card_le s (d - 1) (fun S => g (insert e S)), Nat.sub_add_cancel hd]

end Sets

/-! ## The labelled forest families -/

/-- The labelled forest family of index `x` and length `s` for the slot `e`. -/
noncomputable abbrev forestOf (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (e : ι)
    (s : ℕ) (x : Σ _ : List (V × V) × Finset V, V → W) : ForestFamily T H s :=
  roleFamily (T := T) (H := H) e s x.1.1 x.2

/-! ## Copies -/

section Copies

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]

/-- A set of fewer than `m` slots of a copy is a proper subset. -/
theorem ssubset_copy_of_card_lt (C : T.Copy H) {S : Finset ι} (hSC : S ⊆ C.1)
    (hS : S.card < H.edgeFinset.card) : S ⊂ C.1 :=
  Finset.ssubset_iff_subset_ne.2 ⟨hSC, fun h => by
    rw [h, Host.card_of_mem_slotCopies C.2] at hS
    exact lt_irrefl _ hS⟩

end Copies

/-! ## The comparison map and the per-copy discrepancy -/

namespace Extra

section Map

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The comparison map** `Υ = (P_C F_C^b)_C` of the notes at degree `d` with `b` resolvent
powers: the stacked map of `f ↦ (P_C^{(d)} F_C^b f)_C`. -/
noncomputable def upsilonD [Nonempty (T.Copy H)] (R : ℝ) (d b : ℕ) :
    Matrix (posMix T H hE Fc q).Supp (negDist T H hE Fc q).Supp ℂ :=
  stackMap T H hE Fc q fun C => localMap T H hE Fc q C d * copyAvg T hE Fc q R C ^ b

/-- **The per-copy discrepancy** `(Q⁺ₑ P_C F_C^b − P_C F_C^b Qₑ) f` at degree `d`. -/
noncomputable def copyErrD (R : ℝ) (d b : ℕ) (e : ι) (f : JVec (negDist T H hE Fc q).Supp A)
    (C : T.Copy H) : JVec (posDist T H hE Fc q C).Supp A :=
  phaseComm (fun y : (posDist T H hE Fc q C).Supp => y.1)
      (fun x : (negDist T H hE Fc q).Supp => x.1)
    (localMap T H hE Fc q C d * copyAvg T hE Fc q R C ^ b) e * f

variable {T hE Fc q}

/-- **Constant preservation**: for `d < m` and `R > 0`, `Υ |μ⟩ = |ν⟩`. -/
theorem upsilonD_mulVec_ket [Nonempty (T.Copy H)] {d : ℕ} (hd : d < H.edgeFinset.card) {R : ℝ}
    (hR : 0 < R) (b : ℕ) :
    upsilonD T hE Fc q R d b *ᵥ (negDist T H hE Fc q).ket = (posMix T H hE Fc q).ket :=
  stackMap_localMap_mulVec_ket T H hE Fc q hd (copyAvg T hE Fc q R)
      (fun C => copyAvg_mulVec_ket hR C) b

/-- **The split**: `(Q⁺ₑ P_C F_C^b − P_C F_C^b Qₑ) f = (Q⁺ₑ P_C − P_C Qₑ) h_C + P_C y_C` with
`h_C = F_C^b f` and `y_C = [Qₑ, F_C^b] f`. -/
theorem copyErrD_eq (R : ℝ) (d b : ℕ) (e : ι) (f : JVec (negDist T H hE Fc q).Supp A)
    (C : T.Copy H) :
    copyErrD T hE Fc q R d b e f C
      = phaseComm (fun y : (posDist T H hE Fc q C).Supp => y.1)
          (fun x : (negDist T H hE Fc q).Supp => x.1) (localMap T H hE Fc q C d) e
          * (copyAvg T hE Fc q R C ^ b * f)
        + localMap T H hE Fc q C d * queryErrPow T hE Fc q R e b f C := by
  simp only [copyErrD, queryErrPow, phaseComm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- The query errors of all powers vanish when the weight of the copy at `e` is zero. -/
theorem queryErrPow_eq_zero_of_weight {R : ℝ} (hR : 0 < R) {e : ι}
    (f : JVec (negDist T H hE Fc q).Supp A) {C : T.Copy H}
    (h0 : T.vertWeight (T.verts C.1) e = 0) : ∀ l, queryErrPow T hE Fc q R e l f C = 0
  | 0 => queryErrPow_zero R e f C
  | l + 1 => by
    rw [queryErrPow_succ hR, queryErrPow_eq_zero_of_weight hR f h0 l, h0, zero_div,
      Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_zero]

/-- **No discrepancy away from the query**: if `e ∉ C` and no endpoint of `e` is a vertex of `C`,
the per-copy discrepancy vanishes. -/
theorem copyErrD_eq_zero {R : ℝ} (hR : 0 < R) (d b : ℕ) {e : ι}
    (f : JVec (negDist T H hE Fc q).Supp A) {C : T.Copy H} (heC : e ∉ C.1)
    (hw : ∀ w ∈ T.ends e, w ∉ T.verts C.1) : copyErrD T hE Fc q R d b e f C = 0 := by
  have h0 : T.vertWeight (T.verts C.1) e = 0 := by
    unfold Host.vertWeight
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    exact fun w hwC hwe => hw w hwe hwC
  rw [copyErrD_eq, phaseComm_localMap_of_not_mem T H hE Fc q C d heC,
    queryErrPow_eq_zero_of_weight hR f h0, Matrix.zero_mul, Matrix.mul_zero, zero_add]

end Map

/-! ## Per-copy bounds -/

section PerCopy

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density}

/-- **The local map in norm** at degree `d`: `‖P_C h‖² ≤ 2^m ∑_{S ⊆ C, |S| ≤ d} ‖∂_S h‖²`. -/
theorem jNormSq_localMapD_le_sum (C : T.Copy H) (d : ℕ) (h : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq (localMap T H hE Fc q C d * h)
      ≤ 2 ^ H.edgeFinset.card * ∑ S ∈ C.1.powerset.filter (fun S => S.card ≤ d),
          jNormSq (mixDiff T H hE Fc q C S h) := by
  rw [localMap_mul_eq]
  refine (jNormSq_finsetSum_le _ _).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => jNormSq_nonneg _))
  have h1 : (C.1.powerset.filter fun S => S.card ≤ d).card ≤ 2 ^ H.edgeFinset.card := by
    calc _ ≤ C.1.powerset.card := card_filter_le _ _
      _ = 2 ^ H.edgeFinset.card := by rw [card_powerset, Host.card_of_mem_slotCopies C.2]
  exact_mod_cast h1

/-- **(16) in norm** at degree `d`: for `e ∈ C`,
`‖(Q⁺ₑP_C − P_CQₑ) h‖² ≤ 4 · 2^m ∑_{S ⊆ C∖e, |S| = d} ‖∂_S h‖²`. -/
theorem jNormSq_phaseCommD_le (C : T.Copy H) (d : ℕ) {e : ι} (he : e ∈ C.1)
    (h : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist T H hE Fc q C).Supp => y.1)
        (fun x : (negDist T H hE Fc q).Supp => x.1) (localMap T H hE Fc q C d) e * h)
      ≤ 4 * 2 ^ H.edgeFinset.card
          * ∑ S ∈ (C.1.erase e).powersetCard d, jNormSq (mixDiff T H hE Fc q C S h) := by
  rw [phaseComm_localMap_mul_of_mem T H hE Fc q C d he h, jNormSq_smul]
  have h4 : Complex.normSq (-2) = 4 := by norm_num [Complex.normSq_apply]
  rw [h4, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((jNormSq_finsetSum_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => jNormSq_nonneg _))) (by norm_num)
  have h1 : ((C.1.erase e).powersetCard d).card ≤ 2 ^ H.edgeFinset.card := by
    calc _ ≤ (C.1.erase e).powerset.card :=
          card_le_card fun S hS => mem_powerset.2 (mem_powersetCard.1 hS).1
      _ = 2 ^ (C.1.erase e).card := card_powerset _
      _ ≤ 2 ^ H.edgeFinset.card := by
          rw [card_erase_of_mem he, Host.card_of_mem_slotCopies C.2]
          exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  exact_mod_cast h1

/-- **(5) along a list**: for a list `L` of distinct slots of `C`, fewer than `m`, with
`L.toFinset = S`, `‖∂_S z‖² ≤ (4/p^{|L|}) ‖D_L z‖²` when `r_C ≤ 4`. -/
theorem jNormSq_mixDiff_list_le (C : T.Copy H) (hr : rC T H hE Fc q C ≤ 4) {L : List ι}
    (hL : L.Nodup) (hLC : ∀ i ∈ L, i ∈ C.1) (hlen : L.length < H.edgeFinset.card)
    (z : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq (mixDiff T H hE Fc q C L.toFinset z)
      ≤ 4 / q.p ^ L.length * jNormSq (ordProd (negDist T H hE Fc q).condDiff L * z) := by
  have hp := q.pos
  have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL
  have hsub : L.toFinset ⊆ C.1 := fun i hi => hLC i (List.mem_toFinset.1 hi)
  have h := jNormSq_mixDiff_le T H hE Fc q C (ssubset_copy_of_card_lt C hsub (by omega)) hL rfl z
  rw [hcard, condDiffs_eq_ordProd] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (jNormSq_nonneg _))
  gcongr

/-- **(5) through `e`**: for a list `L` of distinct slots of `C` other than `e`, with `e ∈ C` and
`|L| + 1 < m`, `‖∂_{insert e L} z‖² ≤ (4/p^{|L|+1}) ‖D_L z‖²`: the ordering `e :: L` puts the
difference at `e` last, and it is a contraction. -/
theorem jNormSq_mixDiff_insert_le (C : T.Copy H) (hr : rC T H hE Fc q C ≤ 4) {e : ι}
    (he : e ∈ C.1) {L : List ι} (hL : L.Nodup) (heL : e ∉ L) (hLC : ∀ i ∈ L, i ∈ C.1)
    (hlen : L.length + 1 < H.edgeFinset.card) (z : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq (mixDiff T H hE Fc q C (insert e L.toFinset) z)
      ≤ 4 / q.p ^ (L.length + 1) * jNormSq (ordProd (negDist T H hE Fc q).condDiff L * z) := by
  have hp := q.pos
  have h := jNormSq_mixDiff_list_le C hr (L := e :: L) (List.nodup_cons.2 ⟨heL, hL⟩)
    (fun i hi => by
      rcases List.mem_cons.1 hi with rfl | hi
      exacts [he, hLC i hi]) (by simpa using hlen) z
  rw [List.toFinset_cons, List.length_cons, ordProd_cons, Matrix.mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_left (FinDist.jNormSq_condDiff_mul_le _ e _) ?_)
  positivity

end PerCopy

/-! ## The class sums -/

section Classes

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density}

/-- A member of a forest family of length `s < m`: `‖∂_{L.toFinset} z‖² ≤ (4/p^s) ‖D_L z‖²`. -/
theorem jNormSq_mixDiff_member_le {s : ℕ} (F : ForestFamily T H s)
    (hs : s < H.edgeFinset.card) (hr : ∀ C, rC T H hE Fc q C ≤ 4)
    (z : T.Copy H → JVec (negDist T H hE Fc q).Supp A) {m : T.Copy H × List ι} (hm : m ∈ F.mem) :
    jNormSq (mixDiff T H hE Fc q m.1 m.2.toFinset (z m.1))
      ≤ 4 / q.p ^ s * jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2 * z m.1) := by
  have h := jNormSq_mixDiff_list_le m.1 (hr m.1) (F.nodup m hm) (F.sub m hm)
    (by rw [F.length_eq hm]; exact hs) (z m.1)
  rwa [F.length_eq hm] at h

/-- **Sets avoiding `e` of the copies through `e`, through the families**: for `s < m` and every
set of at most `s + 1` edges of `H` acyclic,
`∑_{C ∋ e} ∑_{S ⊆ C∖e, |S| = s} ‖∂_S z_C‖² ≤ (4/p^s) ∑_x famLev(z, s)` over the forest
families of the first kind. -/
theorem sum_classA_mixDiff_le {s : ℕ} (hs : s < H.edgeFinset.card)
    (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ s + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hr : ∀ C, rC T H hE Fc q C ≤ 4) (e : ι) (z : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    ∑ C ∈ classA T H e, ∑ S ∈ (C.1.erase e).powersetCard s, jNormSq (mixDiff T H hE Fc q C S (z C))
      ≤ 4 / q.p ^ s * ∑ x ∈ forestIdx T H e s (pinsA H), famLev hE Fc q
          (forestOf T H e s x) z s := by
  have hp := q.pos
  refine (sum_coverForest_le (forestIdx T H e s (pinsA H)) (forestOf T H e s) (classA T H e)
    (fun C => C.1.erase e) (fun C hC S hS => cover_forestA hac (mem_filter.1 hC).2 hS)
    (fun C S => jNormSq (mixDiff T H hE Fc q C S (z C)))
    (fun m => 4 / q.p ^ s * jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2 * z m.1))
    (fun m => mul_nonneg (by positivity) (jNormSq_nonneg _))
    fun k _ m hm => jNormSq_mixDiff_member_le _ hs hr z hm).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [famLev_full, mul_sum]

/-- **Sets through `e` of the copies through `e`, through the families**: for `s + 1 < m`,
`∑_{C ∋ e} ∑_{S ⊆ C∖e, |S| = s} ‖∂_{S ∪ e} z_C‖² ≤ (4/p^{s+1}) ∑_x famLev(z, s)` over the
forest families of the first kind (their lists avoid `e`). -/
theorem sum_classA_mixDiff_insert_le {s : ℕ} (hs : s + 1 < H.edgeFinset.card)
    (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ s + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hr : ∀ C, rC T H hE Fc q C ≤ 4) (e : ι) (z : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    ∑ C ∈ classA T H e, ∑ S ∈ (C.1.erase e).powersetCard s,
        jNormSq (mixDiff T H hE Fc q C (insert e S) (z C))
      ≤ 4 / q.p ^ (s + 1)
          * ∑ x ∈ forestIdx T H e s (pinsA H), famLev hE Fc q (forestOf T H e s x) z s := by
  have hp := q.pos
  refine (sum_coverForest_le (forestIdx T H e s (pinsA H)) (forestOf T H e s)
    (classA T H e) (fun C => C.1.erase e)
    (fun C hC S hS => cover_forestA hac (mem_filter.1 hC).2 hS)
    (fun C S => if e ∈ C.1 then jNormSq (mixDiff T H hE Fc q C (insert e S) (z C)) else 0)
    (fun m => 4 / q.p ^ (s + 1) * jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2 * z m.1))
    (fun m => mul_nonneg (by positivity) (jNormSq_nonneg _))
    fun k _ m hm => ?_).trans_eq' ?_ |>.trans_eq ?_
  · split_ifs with he
    · have h := jNormSq_mixDiff_insert_le m.1 (hr m.1) he ((forestOf T H e s k).nodup m hm)
        (roleFamily_avoid hm) ((forestOf T H e s k).sub m hm)
        (by rw [(forestOf T H e s k).length_eq hm]; exact hs) (z m.1)
      rwa [(forestOf T H e s k).length_eq hm] at h
    · exact mul_nonneg (by positivity) (jNormSq_nonneg _)
  · refine sum_congr rfl fun C hC => sum_congr rfl fun S _ => ?_
    rw [ite_eq_left (mem_filter.1 hC).2]
  · rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [famLev_full, mul_sum]

/-- **The copies not through `e` meeting an endpoint of `e`, through the families**: for
`s < m` and every set of at most `s` edges of `H` acyclic,
`∑_{C} ∑_{S ⊆ C, |S| = s} ‖∂_S z_C‖² ≤ (4/p^s) ∑_x famLev(z, s)` over the forest families of
the second kind. -/
theorem sum_classB_mixDiff_le {s : ℕ} (hs : s < H.edgeFinset.card)
    (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ s →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hr : ∀ C, rC T H hE Fc q C ≤ 4) (e : ι) (z : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    ∑ C ∈ classB T H e, ∑ S ∈ C.1.powersetCard s, jNormSq (mixDiff T H hE Fc q C S (z C))
      ≤ 4 / q.p ^ s * ∑ x ∈ forestIdx T H e s (pinsB V), famLev hE Fc q
          (forestOf T H e s x) z s := by
  have hp := q.pos
  refine (sum_coverForest_le (forestIdx T H e s (pinsB V)) (forestOf T H e s) (classB T H e)
    (fun C => C.1) (fun C hC S hS => by
      obtain ⟨heC, w, hw, hwC⟩ := (mem_filter.1 hC).2
      exact cover_forestB hac heC hw hwC hS)
    (fun C S => jNormSq (mixDiff T H hE Fc q C S (z C)))
    (fun m => 4 / q.p ^ s * jNormSq (ordProd (negDist T H hE Fc q).condDiff m.2 * z m.1))
    (fun m => mul_nonneg (by positivity) (jNormSq_nonneg _))
    fun k _ m hm => jNormSq_mixDiff_member_le _ hs hr z hm).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [famLev_full, mul_sum]

/-- **The copies through `e`**: with `h_C = F_C^b f`, `y_C = [Qₑ, F_C^b] f` and `a = 2^m`,
`∑_{C ∋ e} ‖g_C‖² ≤ 8a (4/p^d) ∑_x famLev(h, d)
+ 2a ∑_{k ≤ d} (4/p^k + 4/p^{k+1}) ∑_x famLev(y, k)` over the forest families of the first kind,
for `d < m`, `r_C ≤ 4` and every set of at most `d + 1` edges acyclic. -/
theorem sum_classAD_le {d : ℕ} (hd : d < H.edgeFinset.card)
    (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hr : ∀ C, rC T H hE Fc q C ≤ 4) (R : ℝ) (b : ℕ) (e : ι)
        (f : JVec (negDist T H hE Fc q).Supp A) :
    ∑ C ∈ classA T H e, jNormSq (copyErrD T hE Fc q R d b e f C)
      ≤ 8 * 2 ^ H.edgeFinset.card * (4 / q.p ^ d * ∑ x ∈ forestIdx T H e d (pinsA H),
          famLev hE Fc q (forestOf T H e d x) (fun C => copyAvg T hE Fc q R C ^ b * f) d)
        + 2 * 2 ^ H.edgeFinset.card * ∑ k ∈ range (d + 1), (4 / q.p ^ k + 4 / q.p ^ (k + 1))
          * ∑ x ∈ forestIdx T H e k (pinsA H),
              famLev hE Fc q (forestOf T H e k x) (fun C => queryErrPow T hE Fc q R e b f C) k := by
  have hp := q.pos
  set a : ℝ := 2 ^ H.edgeFinset.card with ha
  have ha0 : 0 ≤ a := by positivity
  set h : T.Copy H → JVec (negDist T H hE Fc q).Supp A := fun C => copyAvg T hE Fc q R C ^ b * f
    with hh
  set y : T.Copy H → JVec (negDist T H hE Fc q).Supp A := fun C => queryErrPow T hE Fc q R e b f C
    with hy
  set FL : ℕ → ℝ := fun k =>
    ∑ x ∈ forestIdx T H e k (pinsA H), famLev hE Fc q (forestOf T H e k x) y k with hFL
  have hFL0 : ∀ k, 0 ≤ FL k := fun k => sum_nonneg fun x _ => famLev_nonneg _ _ _
  have hacs : ∀ k ≤ d, ∀ J ⊆ H.edgeFinset, J.card ≤ k + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic :=
    fun k hk J hJ hJk => hac J hJ (by omega)
  -- per copy
  have key : ∀ C ∈ classA T H e, jNormSq (copyErrD T hE Fc q R d b e f C)
      ≤ 8 * a * ∑ S ∈ (C.1.erase e).powersetCard d, jNormSq (mixDiff T H hE Fc q C S (h C))
        + 2 * a * (∑ k ∈ range (d + 1), ∑ S ∈ (C.1.erase e).powersetCard k,
            jNormSq (mixDiff T H hE Fc q C S (y C))
          + ∑ k ∈ range d, ∑ S ∈ (C.1.erase e).powersetCard k,
            jNormSq (mixDiff T H hE Fc q C (insert e S) (y C))) := fun C hC => by
    have heC : e ∈ C.1 := (mem_filter.1 hC).2
    rw [copyErrD_eq]
    have h1 := jNormSq_add_le_two
      (phaseComm (fun y : (posDist T H hE Fc q C).Supp => y.1)
        (fun x : (negDist T H hE Fc q).Supp => x.1) (localMap T H hE Fc q C d) e
        * (copyAvg T hE Fc q R C ^ b * f))
      (localMap T H hE Fc q C d * queryErrPow T hE Fc q R e b f C)
    have h2 := jNormSq_phaseCommD_le C d heC (copyAvg T hE Fc q R C ^ b * f)
    have h3 := jNormSq_localMapD_le_sum C d (queryErrPow T hE Fc q R e b f C)
    have hdec := sum_powerset_le_insert (notMem_erase e C.1) d
      (fun S => jNormSq (mixDiff T H hE Fc q C S (queryErrPow T hE Fc q R e b f C)))
    rw [insert_erase heC] at hdec
    rw [hdec] at h3
    simp only [hh, hy, ha] at h2 h3 ⊢
    nlinarith
  -- the three class sums
  have X1 := sum_classA_mixDiff_le (by omega) hac hr e h
  have X2 : ∀ k ∈ range (d + 1), ∑ C ∈ classA T H e, ∑ S ∈ (C.1.erase e).powersetCard k,
      jNormSq (mixDiff T H hE Fc q C S (y C)) ≤ 4 / q.p ^ k * FL k := fun k hk =>
    sum_classA_mixDiff_le (by have := mem_range.1 hk; omega)
      (hacs k (by have := mem_range.1 hk; omega)) hr e y
  have X3 : ∀ k ∈ range d, ∑ C ∈ classA T H e, ∑ S ∈ (C.1.erase e).powersetCard k,
      jNormSq (mixDiff T H hE Fc q C (insert e S) (y C)) ≤ 4 / q.p ^ (k + 1) * FL k := fun k hk =>
    sum_classA_mixDiff_insert_le (by have := mem_range.1 hk; omega)
      (hacs k (by have := mem_range.1 hk; omega)) hr e y
  have X3' : ∑ k ∈ range d, 4 / q.p ^ (k + 1) * FL k
      ≤ ∑ k ∈ range (d + 1), 4 / q.p ^ (k + 1) * FL k :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ d))
      fun k _ _ => mul_nonneg (by positivity) (hFL0 k)
  calc ∑ C ∈ classA T H e, jNormSq (copyErrD T hE Fc q R d b e f C)
      ≤ ∑ C ∈ classA T H e, (8 * a * ∑ S ∈ (C.1.erase e).powersetCard d,
            jNormSq (mixDiff T H hE Fc q C S (h C))
          + 2 * a * (∑ k ∈ range (d + 1), ∑ S ∈ (C.1.erase e).powersetCard k,
              jNormSq (mixDiff T H hE Fc q C S (y C))
            + ∑ k ∈ range d, ∑ S ∈ (C.1.erase e).powersetCard k,
              jNormSq (mixDiff T H hE Fc q C (insert e S) (y C)))) := sum_le_sum key
    _ = 8 * a * ∑ C ∈ classA T H e, ∑ S ∈ (C.1.erase e).powersetCard d,
            jNormSq (mixDiff T H hE Fc q C S (h C))
        + 2 * a * (∑ k ∈ range (d + 1), ∑ C ∈ classA T H e,
              ∑ S ∈ (C.1.erase e).powersetCard k, jNormSq (mixDiff T H hE Fc q C S (y C))
            + ∑ k ∈ range d, ∑ C ∈ classA T H e, ∑ S ∈ (C.1.erase e).powersetCard k,
              jNormSq (mixDiff T H hE Fc q C (insert e S) (y C))) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_comm (s := classA T H e)
          (t := range (d + 1)), sum_comm (s := classA T H e) (t := range d)]
    _ ≤ 8 * a * (4 / q.p ^ d * ∑ x ∈ forestIdx T H e d (pinsA H),
            famLev hE Fc q (forestOf T H e d x) h d)
        + 2 * a * (∑ k ∈ range (d + 1), 4 / q.p ^ k * FL k
            + ∑ k ∈ range (d + 1), 4 / q.p ^ (k + 1) * FL k) := by
        exact add_le_add (mul_le_mul_of_nonneg_left X1 (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum X2) ((sum_le_sum X3).trans X3'))
            (by positivity))
    _ = _ := by
        rw [← sum_add_distrib]
        simp only [add_mul, hFL]

/-- **The copies not through `e` meeting an endpoint of `e`**: `g_C = P_C y_C`, so
`∑_C ‖g_C‖² ≤ a ∑_{k ≤ d} (4/p^k) ∑_x famLev(y, k)` over the forest families of the second
kind, for `d < m`, `r_C ≤ 4` and every set of at most `d` edges acyclic. -/
theorem sum_classBD_le {d : ℕ} (hd : d < H.edgeFinset.card)
    (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ d →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hr : ∀ C, rC T H hE Fc q C ≤ 4) (R : ℝ) (b : ℕ) (e : ι)
        (f : JVec (negDist T H hE Fc q).Supp A) :
    ∑ C ∈ classB T H e, jNormSq (copyErrD T hE Fc q R d b e f C)
      ≤ 2 ^ H.edgeFinset.card * ∑ k ∈ range (d + 1), 4 / q.p ^ k
          * ∑ x ∈ forestIdx T H e k (pinsB V),
              famLev hE Fc q (forestOf T H e k x) (fun C => queryErrPow T hE Fc q R e b f C) k := by
  have hp := q.pos
  set y : T.Copy H → JVec (negDist T H hE Fc q).Supp A := fun C => queryErrPow T hE Fc q R e b f C
    with hy
  have key : ∀ C ∈ classB T H e, jNormSq (copyErrD T hE Fc q R d b e f C)
      ≤ 2 ^ H.edgeFinset.card * ∑ k ∈ range (d + 1), ∑ S ∈ C.1.powersetCard k,
          jNormSq (mixDiff T H hE Fc q C S (y C)) := fun C hC => by
    rw [copyErrD_eq, phaseComm_localMap_of_not_mem T H hE Fc q C d (mem_filter.1 hC).2.1,
      Matrix.zero_mul, zero_add, ← sum_powerset_filter_card_le]
    exact jNormSq_localMapD_le_sum C d _
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (by positivity)
  exact sum_classB_mixDiff_le (by have := mem_range.1 hk; omega)
    (fun J hJ hJk => hac J hJ (by have := mem_range.1 hk; omega)) hr e y

/-- **The three classes** at degree `d`: every copy with a nonzero discrepancy passes through
`e` or meets an endpoint of `e`. -/
theorem sum_copyErrD_le_classes {R : ℝ} (hR : 0 < R) (d b : ℕ) (e : ι)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    ∑ C : T.Copy H, jNormSq (copyErrD T hE Fc q R d b e f C)
      ≤ ∑ C ∈ classA T H e, jNormSq (copyErrD T hE Fc q R d b e f C)
        + ∑ C ∈ classB T H e, jNormSq (copyErrD T hE Fc q R d b e f C) := by
  have h : ∀ C : T.Copy H, jNormSq (copyErrD T hE Fc q R d b e f C)
      ≤ (if C ∈ classA T H e then jNormSq (copyErrD T hE Fc q R d b e f C) else 0)
        + (if C ∈ classB T H e then jNormSq (copyErrD T hE Fc q R d b e f C) else 0) := fun C => by
    have h0 := jNormSq_nonneg (copyErrD T hE Fc q R d b e f C)
    split_ifs with hA hB hB
    · linarith
    · linarith
    · linarith
    · have heC : e ∉ C.1 := fun h => hA (mem_filter.2 ⟨mem_univ _, h⟩)
      have hw : ∀ w ∈ T.ends e, w ∉ T.verts C.1 := fun w hw hwC =>
        hB (mem_filter.2 ⟨mem_univ _, heC, w, hw, hwC⟩)
      rw [copyErrD_eq_zero hR d b f heC hw]
      simp [jNormSq, qNormSq_def]
  refine (sum_le_sum fun C _ => h C).trans_eq ?_
  rw [sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter]

end Classes

end Extra

empty_family upsilonD copyErrD upsilonD_mulVec_ket copyErrD_eq queryErrPow_eq_zero_of_weight
  copyErrD_eq_zero jNormSq_localMapD_le_sum jNormSq_phaseCommD_le jNormSq_mixDiff_list_le
  jNormSq_mixDiff_insert_le jNormSq_mixDiff_member_le sum_classA_mixDiff_le
  sum_classA_mixDiff_insert_le sum_classB_mixDiff_le sum_classAD_le sum_classBD_le
  sum_copyErrD_le_classes

/-! ## The coefficients -/

section Coefficients

/-- **The number of forest families of the first kind** of length `k`, as a real bound:
`v^{2k+2} 2^{k+2} (2n)^{v−k−2}`. -/
noncomputable def cntA (v n k : ℕ) : ℝ :=
  (v : ℝ) ^ (2 * k + 2) * 2 ^ (k + 2) * (2 * (n : ℝ)) ^ (v - (k + 2))

/-- **The number of forest families of the second kind** of length `k`, as a real bound:
`v^{2k+1} 2^{k+1} (2n)^{v−k−1}`. -/
noncomputable def cntB (v n k : ℕ) : ℝ :=
  (v : ℝ) ^ (2 * k + 1) * 2 ^ (k + 1) * (2 * (n : ℝ)) ^ (v - (k + 1))

/-- **The coefficient of `‖f‖²` of (15)** at `r = t = k` and power `b`:
`queryY k^{b+k} p · 128 (k+1) 16^k smoothY k · 2^k a^k / R²`. -/
noncomputable def qCoefD (p a R : ℝ) (b k : ℕ) : ℝ :=
  queryY k ^ (b + k) * (p * (128 * (k + 1) * 16 ^ k * smoothY k) * (2 ^ k * a ^ k)) / R ^ 2

/-- **The coefficient of `‖f‖∞²` of (15)** at `r = t = k` and power `b`. -/
noncomputable def qTailD (p wmax b' bm dI a R : ℝ) (n b k : ℕ) : ℝ :=
  queryY k ^ (b + k) * (p * (128 * (k + 1) * 16 ^ k * smoothY k)
      * smoothTail p wmax b' bm dI n a k
    + 48 * (k : ℝ) ^ 2 * 8 ^ k * (n : ℝ) ^ k * mixTail p wmax b' bm dI) / R ^ 2

/-- **The weight of level `k`**: `8 cA(k) (p^{−k} + p^{−k−1}) + 4 cB(k) p^{−k}`, from the copies
through `e` (sets avoiding `e`, and through `e`) and those meeting an endpoint of `e`. -/
noncomputable def levWeight (v n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  8 * cntA v n k * (1 / p ^ k + 1 / p ^ (k + 1)) + 4 * cntB v n k / p ^ k

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The coefficient `α`** of the comparison criterion at degree `d`, power `b` and
`a = 2Λ + 2p wmax`:
`2^m/M (32 cA(d) p^{−d} smoothConst a R d b + ∑_{k ≤ d} levWeight k · qCoefD k)`,
`M` the number of copies. -/
noncomputable def alphaD (q : Density) (R : ℝ) (d b : ℕ) (a : ℝ) : ℝ :=
  2 ^ H.edgeFinset.card / Fintype.card (T.Copy H)
    * (32 * cntA (Fintype.card V) n d / q.p ^ d * smoothConst a R d b
      + ∑ k ∈ range (d + 1), levWeight (Fintype.card V) n q.p k * qCoefD q.p a R b k)

/-- **The exceptional coefficient `β`** at degree `d` and power `b`, for the parameters of
`ForestHyp` (`wmax`, the degree tail `b'`, the moment tail `bm`, the interaction bound `dI`, the
occupancy `Λ`) and `ν`: the same with the coefficients of `‖f‖∞²` of (14) and (15). -/
noncomputable def betaD (q : Density) (R : ℝ) (d b : ℕ) (wmax b' bm dI Λ ν : ℝ) : ℝ :=
  2 ^ H.edgeFinset.card / Fintype.card (T.Copy H)
    * (32 * cntA (Fintype.card V) n d / q.p ^ d * smoothTailB q.p wmax b' Λ bm dI ν R n d b
      + ∑ k ∈ range (d + 1), levWeight (Fintype.card V) n q.p k
          * qTailD q.p wmax b' bm dI (2 * Λ + 2 * q.p * wmax) R n b k)

variable {T H}

theorem cntA_nonneg (v n k : ℕ) : 0 ≤ cntA v n k := by unfold cntA; positivity

theorem cntB_nonneg (v n k : ℕ) : 0 ≤ cntB v n k := by unfold cntB; positivity

theorem levWeight_nonneg (v n : ℕ) {p : ℝ} (hp : 0 < p) (k : ℕ) : 0 ≤ levWeight v n p k := by
  unfold levWeight
  have := cntA_nonneg v n k
  have := cntB_nonneg v n k
  positivity

theorem qCoefD_nonneg {p a R : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (b k : ℕ) : 0 ≤ qCoefD p a R b k := by
  unfold qCoefD queryY smoothY
  positivity

theorem smoothConst_nonneg {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (r c : ℕ) :
    0 ≤ smoothConst a R r c := by
  unfold smoothConst forestConst smoothY
  have := mixConst_nonneg ha r
  positivity

/-- The tails are nonnegative for nonnegative parameters. -/
theorem smoothTailB_nonneg {p wmax b' Λ bm dI ν R : ℝ} (hp : 0 ≤ p) (hW : 0 ≤ wmax)
    (hb' : 0 ≤ b') (hΛ : 0 ≤ Λ) (hbm : 0 ≤ bm) (hdI : 0 ≤ dI) (hν : 0 ≤ ν) (hR : 0 ≤ R)
    (n r c : ℕ) : 0 ≤ smoothTailB p wmax b' Λ bm dI ν R n r c := by
  unfold smoothTailB forestTail forestKernel nineTail powZ degTail powTheta smoothTail levTail
    mixTail forestConst smoothY
  positivity

theorem qTailD_nonneg {p wmax b' bm dI a R : ℝ} (hp : 0 ≤ p) (hW : 0 ≤ wmax) (hb' : 0 ≤ b')
    (hbm : 0 ≤ bm) (hdI : 0 ≤ dI) (ha : 0 ≤ a) (n b k : ℕ) :
    0 ≤ qTailD p wmax b' bm dI a R n b k := by
  unfold qTailD smoothTail levTail mixTail queryY smoothY
  positivity

/-- `α ≥ 0` for `a ≥ 0` and `R > 0`. -/
theorem alphaD_nonneg (q : Density) {R : ℝ} (hR : 0 < R) (d b : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ alphaD T H q R d b a := by
  unfold alphaD
  have hp := q.pos
  have := cntA_nonneg (Fintype.card V) n d
  have := smoothConst_nonneg ha hR d b
  have : 0 ≤ ∑ k ∈ range (d + 1), levWeight (Fintype.card V) n q.p k * qCoefD q.p a R b k :=
    sum_nonneg fun k _ => mul_nonneg (levWeight_nonneg _ _ hp k) (qCoefD_nonneg hp.le ha b k)
  positivity

/-- `β ≥ 0` for nonnegative parameters. -/
theorem betaD_nonneg (q : Density) {R : ℝ} (hR : 0 ≤ R) (d b : ℕ) {wmax b' bm dI Λ ν : ℝ}
    (hW : 0 ≤ wmax) (hb' : 0 ≤ b') (hbm : 0 ≤ bm) (hdI : 0 ≤ dI) (hΛ : 0 ≤ Λ) (hν : 0 ≤ ν) :
    0 ≤ betaD T H q R d b wmax b' bm dI Λ ν := by
  unfold betaD
  have hp := q.pos
  have := cntA_nonneg (Fintype.card V) n d
  have := smoothTailB_nonneg hp.le hW hb' hΛ hbm hdI hν hR n d b
  have : 0 ≤ ∑ k ∈ range (d + 1), levWeight (Fintype.card V) n q.p k
      * qTailD q.p wmax b' bm dI (2 * Λ + 2 * q.p * wmax) R n b k :=
    sum_nonneg fun k _ => mul_nonneg (levWeight_nonneg _ _ hp k)
      (qTailD_nonneg hp.le hW hb' hbm hdI (by positivity) n b k)
  positivity

end Coefficients

/-! ## The family counts -/

section Counts

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The families of the first kind of length `k`: at most `cA(k)`. -/
theorem card_forestIdxA_le_real (e : ι) (k : ℕ) :
    ((forestIdx T H e k (pinsA H)).card : ℝ) ≤ cntA (Fintype.card V) n k := by
  have h := card_forestIdxA_le (T := T) (H := H) e k
  have hW : (Fintype.card W : ℝ) ≤ 2 * n := by exact_mod_cast T.card_vert_le
  unfold cntA
  calc ((forestIdx T H e k (pinsA H)).card : ℝ)
      ≤ (Fintype.card V : ℝ) ^ (2 * k + 2) * 2 ^ (k + 2)
          * (Fintype.card W : ℝ) ^ (Fintype.card V - (k + 2)) := by exact_mod_cast h
    _ ≤ _ := by gcongr

/-- The families of the second kind of length `k`: at most `cB(k)`. -/
theorem card_forestIdxB_le_real (e : ι) (k : ℕ) :
    ((forestIdx T H e k (pinsB V)).card : ℝ) ≤ cntB (Fintype.card V) n k := by
  have h := card_forestIdxB_le (T := T) (H := H) e k
  have hW : (Fintype.card W : ℝ) ≤ 2 * n := by exact_mod_cast T.card_vert_le
  unfold cntB
  calc ((forestIdx T H e k (pinsB V)).card : ℝ)
      ≤ (Fintype.card V : ℝ) ^ (2 * k + 1) * 2 ^ (k + 1)
          * (Fintype.card W : ℝ) ^ (Fintype.card V - (k + 1)) := by exact_mod_cast h
    _ ≤ _ := by gcongr

/-- A uniform bound per family, times a bound on the number of families. -/
theorem sum_le_cnt_mul {κ : Type} (I : Finset κ) (φ : κ → ℝ) {c B : ℝ} (hB : 0 ≤ B)
    (hI : (I.card : ℝ) ≤ c) (hφ : ∀ x ∈ I, φ x ≤ B) : ∑ x ∈ I, φ x ≤ c * B :=
  (sum_le_card_nsmul I φ B hφ).trans (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hI hB)

end Counts

/-! ## The query bound at degree `d` -/

namespace Extra

section QueryBound

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G']
  {bm bd dI Λ : ℝ}

/-- **(15) at `r = t = k`** in the form of the coefficients: for a forest family of length `k`
whose lists avoid `e`, `famLev(y, k) ≤ qCoefD k ‖f‖² + qTailD k ‖f‖∞²`. -/
theorem famLev_queryErrPow_le_coef {k : ℕ} (Fm : ForestFamily T H k)
    (hF : ForestHyp T hE Fc q wmax G G' bm bd dI Λ) (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax)
    {R : ℝ} (hR : 1 ≤ R) (hRabs : 12 * (k : ℝ) ^ 2 * 8 ^ k ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) k ≤ R ^ 2) {e : ι} (he : ∀ m ∈ Fm.mem, e ∉ m.2)
    (f : JVec (negDist T H hE Fc q).Supp A) (b : ℕ) :
    famLev hE Fc q Fm (fun C => queryErrPow T hE Fc q R e b f C) k
      ≤ qCoefD q.p (2 * Λ + 2 * q.p * wmax) R b k * jNormSq f
        + qTailD q.p wmax bd bm dI (2 * Λ + 2 * q.p * wmax) R n b k
          * (negDist T H hE Fc q).infNormSq f := by
  refine (ForestFamily.famLev_queryErrPow_le Fm hF hn hnw hR hRabs hmix he f b le_rfl).trans_eq ?_
  rw [Nat.sub_self, pow_zero, mul_one]
  unfold qCoefD qTailD
  ring

/-- **The query bound at degree `d`** (the plan's S8): under `ForestHyp T hE q wmax G G' bm bd dI Λ`
with `1 ≤ n ≤ wmax`, every set of at most `d + 1` edges of `H` acyclic, `d < m`, `d ≤ v`,
`d ≤ 2b`, `r_C ≤ 4` for every copy, `R ≥ 1`, the absorption conditions `12 d² 8^d ≤ R²` and
`mixConst a d ≤ R²` (`a = 2Λ + 2p wmax`) of (14) and (15), `1 + (a + 1)/R ≤ ν` and
`ν^{d−2} ≤ R²`, on every finite workspace `Y` the map `Υ = upsilonD T hE q R d b` satisfies the
comparison criterion `CompBound` with `αₑ = alphaD T H q R d b a` and
`βₑ = betaD T H q R d b wmax bd bm dI Λ ν` for every queried slot `e`. -/
theorem compBound_upsilonD [Nonempty (T.Copy H)] (hF : ForestHyp T hE Fc q wmax G G' bm bd dI Λ)
    {d b : ℕ} (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hd : d < H.edgeFinset.card) (hdv : d ≤ Fintype.card V) (hdb : d ≤ 2 * b)
    (hr : ∀ C, rC T H hE Fc q C ≤ 4) (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax) {R ν : ℝ}
    (hR : 1 ≤ R) (hRabs : 12 * (d : ℝ) ^ 2 * 8 ^ d ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) d ≤ R ^ 2)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hsc : ν ^ (d - 2) ≤ R ^ 2)
    (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (negDist T H hE Fc q) (fun cy : (posMix T H hE Fc q).Supp => cy.1.2) (fun x => x)
      (upsilonD T hE Fc q R d b) (fun _ => alphaD T H q R d b (2 * Λ + 2 * q.p * wmax))
      (fun _ => betaD T H q R d b wmax bd bm dI Λ ν) Y := by
  refine compBound_stackMap T H hE Fc q _ fun e f => ?_
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hD0e := hF.degree ∅ (by simp)
  have hI0e := hF.star ∅ (by simp)
  have hΛ := hD0e.occ_nonneg
  have hW := hD0e.wmax_nonneg
  have hbd := hD0e.b_nonneg
  have hbm := hI0e.b_nonneg
  have hdI := hI0e.d_nonneg
  have hν1 := one_le_nu hD0e hR hν
  have hN := jNormSq_nonneg f
  have hX := (negDist T H hE Fc q).infNormSq_nonneg f
  have hM : (0 : ℝ) < Fintype.card (T.Copy H) := Nat.cast_pos.mpr Fintype.card_pos
  set a := 2 * Λ + 2 * q.p * wmax with ha
  have ha0 : 0 ≤ a := by positivity
  set N := jNormSq f with hNdef
  set X := (negDist T H hE Fc q).infNormSq f with hXdef
  set Sc := smoothConst a R d b with hSc
  set Sb := smoothTailB q.p wmax bd Λ bm dI ν R n d b with hSb
  set Qc : ℕ → ℝ := fun k => qCoefD q.p a R b k with hQc
  set Qt : ℕ → ℝ := fun k => qTailD q.p wmax bd bm dI a R n b k with hQt
  set cA : ℕ → ℝ := fun k => cntA (Fintype.card V) n k with hcA
  set cB : ℕ → ℝ := fun k => cntB (Fintype.card V) n k with hcB
  have hSc0 : 0 ≤ Sc := smoothConst_nonneg ha0 hR0 d b
  have hSb0 : 0 ≤ Sb := smoothTailB_nonneg hp.le hW hbd hΛ hbm hdI (by linarith) hR0.le n d b
  have hQ0 : ∀ k, 0 ≤ Qc k * N + Qt k * X := fun k =>
    add_nonneg (mul_nonneg (qCoefD_nonneg hp.le ha0 b k) hN)
      (mul_nonneg (qTailD_nonneg hp.le hW hbd hbm hdI ha0 n b k) hX)
  have hRk : ∀ k ≤ d, 12 * (k : ℝ) ^ 2 * 8 ^ k ≤ R ^ 2 := fun k hk => by
    have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
    have : (8 : ℝ) ^ k ≤ 8 ^ d := pow_le_pow_right₀ (by norm_num) hk
    have : (k : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by gcongr
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) k]
  have hmk : ∀ k ≤ d, mixConst a k ≤ R ^ 2 := fun k hk => by
    refine le_trans ?_ hmix
    unfold mixConst
    have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
    have : (k : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by gcongr
    linarith
  -- per family
  have hh : ∀ x ∈ forestIdx T H e d (pinsA H),
      famLev hE Fc q (forestOf T H e d x) (fun C => copyAvg T hE Fc q R C ^ b * f) d
          ≤ Sc * N + Sb * X :=
    fun x _ => by
      rw [famLev_full]
      exact ForestFamily.sum_jNormSq_ordProd_smooth_le (forestOf T H e d x) hF hn hnw hR hRabs
        hmix hν hdv hsc hdb f
  have hyA : ∀ k ≤ d, ∀ x ∈ forestIdx T H e k (pinsA H),
      famLev hE Fc q (forestOf T H e k x) (fun C => queryErrPow T hE Fc q R e b f C) k
        ≤ Qc k * N + Qt k * X := fun k hk x _ =>
    famLev_queryErrPow_le_coef _ hF hn hnw hR (hRk k hk) (hmk k hk)
      (fun m hm => roleFamily_avoid hm) f b
  have hyB : ∀ k ≤ d, ∀ x ∈ forestIdx T H e k (pinsB V),
      famLev hE Fc q (forestOf T H e k x) (fun C => queryErrPow T hE Fc q R e b f C) k
        ≤ Qc k * N + Qt k * X := fun k hk x _ =>
    famLev_queryErrPow_le_coef _ hF hn hnw hR (hRk k hk) (hmk k hk)
      (fun m hm => roleFamily_avoid hm) f b
  -- the class sums
  have hA := sum_classAD_le hd hac hr R b e f
  have hB := sum_classBD_le hd (fun J hJ hJd => hac J hJ (by omega)) hr R b e f
  have hsh := sum_le_cnt_mul _ _ (add_nonneg (mul_nonneg hSc0 hN) (mul_nonneg hSb0 hX))
    (card_forestIdxA_le_real e d) hh
  have hsA : ∀ k ∈ range (d + 1), ∑ x ∈ forestIdx T H e k (pinsA H),
      famLev hE Fc q (forestOf T H e k x) (fun C => queryErrPow T hE Fc q R e b f C) k
        ≤ cA k * (Qc k * N + Qt k * X) := fun k hk =>
    sum_le_cnt_mul _ _ (hQ0 k) (card_forestIdxA_le_real e k)
      (hyA k (Nat.lt_succ_iff.1 (mem_range.1 hk)))
  have hsB : ∀ k ∈ range (d + 1), ∑ x ∈ forestIdx T H e k (pinsB V),
      famLev hE Fc q (forestOf T H e k x) (fun C => queryErrPow T hE Fc q R e b f C) k
        ≤ cB k * (Qc k * N + Qt k * X) := fun k hk =>
    sum_le_cnt_mul _ _ (hQ0 k) (card_forestIdxB_le_real e k)
      (hyB k (Nat.lt_succ_iff.1 (mem_range.1 hk)))
  set a2 : ℝ := 2 ^ H.edgeFinset.card with ha2
  have ha20 : 0 ≤ a2 := by positivity
  have htot : ∑ C : T.Copy H, jNormSq (copyErrD T hE Fc q R d b e f C)
      ≤ a2 * ((32 * cA d / q.p ^ d * Sc
          + ∑ k ∈ range (d + 1), levWeight (Fintype.card V) n q.p k * Qc k) * N
        + (32 * cA d / q.p ^ d * Sb
          + ∑ k ∈ range (d + 1), levWeight (Fintype.card V) n q.p k * Qt k) * X) := by
    refine (sum_copyErrD_le_classes hR0 d b e f).trans ?_
    have e1 : 8 * a2 * (4 / q.p ^ d * (cA d * (Sc * N + Sb * X)))
        + 2 * a2 * ∑ k ∈ range (d + 1), (4 / q.p ^ k + 4 / q.p ^ (k + 1))
            * (cA k * (Qc k * N + Qt k * X))
        + a2 * ∑ k ∈ range (d + 1), 4 / q.p ^ k * (cB k * (Qc k * N + Qt k * X))
        = a2 * ((32 * cA d / q.p ^ d * Sc
          + ∑ k ∈ range (d + 1), levWeight (Fintype.card V) n q.p k * Qc k) * N
        + (32 * cA d / q.p ^ d * Sb
          + ∑ k ∈ range (d + 1), levWeight (Fintype.card V) n q.p k * Qt k) * X) := by
      set lw : ℕ → ℝ := fun k => levWeight (Fintype.card V) n q.p k with hlw
      have hterm : ∀ k ∈ range (d + 1),
          2 * a2 * ((4 / q.p ^ k + 4 / q.p ^ (k + 1)) * (cA k * (Qc k * N + Qt k * X)))
            + a2 * (4 / q.p ^ k * (cB k * (Qc k * N + Qt k * X)))
          = a2 * lw k * (Qc k * N + Qt k * X) := fun k _ => by
        simp only [hlw, levWeight, hcA, hcB]
        ring
      have hsplit : ∑ k ∈ range (d + 1), a2 * lw k * (Qc k * N + Qt k * X)
          = a2 * ((∑ k ∈ range (d + 1), lw k * Qc k) * N)
            + a2 * ((∑ k ∈ range (d + 1), lw k * Qt k) * X) := by
        rw [sum_mul, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by ring
      calc 8 * a2 * (4 / q.p ^ d * (cA d * (Sc * N + Sb * X)))
            + 2 * a2 * ∑ k ∈ range (d + 1), (4 / q.p ^ k + 4 / q.p ^ (k + 1))
                * (cA k * (Qc k * N + Qt k * X))
            + a2 * ∑ k ∈ range (d + 1), 4 / q.p ^ k * (cB k * (Qc k * N + Qt k * X))
          = 8 * a2 * (4 / q.p ^ d * (cA d * (Sc * N + Sb * X)))
            + ∑ k ∈ range (d + 1), (2 * a2 * ((4 / q.p ^ k + 4 / q.p ^ (k + 1))
                * (cA k * (Qc k * N + Qt k * X)))
              + a2 * (4 / q.p ^ k * (cB k * (Qc k * N + Qt k * X)))) := by
            rw [mul_sum, mul_sum, sum_add_distrib]
            ring
        _ = 8 * a2 * (4 / q.p ^ d * (cA d * (Sc * N + Sb * X)))
            + ∑ k ∈ range (d + 1), a2 * lw k * (Qc k * N + Qt k * X) := by
            rw [sum_congr rfl hterm]
        _ = _ := by
            rw [hsplit]
            ring
    calc _ ≤ 8 * a2 * (4 / q.p ^ d * (cA d * (Sc * N + Sb * X)))
          + 2 * a2 * ∑ k ∈ range (d + 1), (4 / q.p ^ k + 4 / q.p ^ (k + 1))
              * (cA k * (Qc k * N + Qt k * X))
          + a2 * ∑ k ∈ range (d + 1), 4 / q.p ^ k * (cB k * (Qc k * N + Qt k * X)) := by
          refine add_le_add (hA.trans (add_le_add ?_ ?_)) ?_
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsh (by positivity))
              (by positivity)
          · exact mul_le_mul_of_nonneg_left (sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (hsA k hk) (by positivity)) (by positivity)
          · exact hB.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (hsB k hk) (by positivity)) ha20)
      _ = _ := e1
  change (Fintype.card (T.Copy H) : ℝ)⁻¹ * ∑ C : T.Copy H, jNormSq (copyErrD T hE Fc q R d b e f C)
    ≤ alphaD T H q R d b a * N + betaD T H q R d b wmax bd bm dI Λ ν * X
  refine (mul_le_mul_of_nonneg_left htot (inv_nonneg.2 hM.le)).trans_eq ?_
  unfold alphaD betaD
  rw [← ha2]
  simp only [hcA, hSc, hSb, hQc, hQt]
  ring

end QueryBound

end Extra

empty_family famLev_queryErrPow_le_coef compBound_upsilonD

/-! ## The closing condition: `α` -/

section ClosingAlpha

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The constant `K₁`** of `α` at the closing scale, for `M ≥ c_M n^v`:
`2^m 2^v/c_M · (32 v^{2d+2} (2 forestConst d + 6 b² d² 16^d (1 + d(1 + 24v + 32d²))
smoothY d^{b+d} (12v)^d) + ∑_{k ≤ d} (16 v^{2k+2} + 4 v^{2k+1}) (12v)^k 2^k queryY k^{b+k}
· 128 (k+1) 16^k smoothY k)`. -/
noncomputable def closingConstD (d b : ℕ) (cM : ℝ) : ℝ :=
  2 ^ H.edgeFinset.card * 2 ^ Fintype.card V / cM
    * (32 * (Fintype.card V : ℝ) ^ (2 * d + 2) * (2 * forestConst d
        + 6 * (b : ℝ) ^ 2 * (d : ℝ) ^ 2 * 16 ^ d
          * (1 + d * (1 + 24 * (Fintype.card V : ℝ) + 32 * (d : ℝ) ^ 2)) * smoothY d ^ (b + d)
          * (12 * (Fintype.card V : ℝ)) ^ d)
      + ∑ k ∈ range (d + 1), (16 * (Fintype.card V : ℝ) ^ (2 * k + 2)
          + 4 * (Fintype.card V : ℝ) ^ (2 * k + 1)) * (12 * (Fintype.card V : ℝ)) ^ k * 2 ^ k
          * queryY k ^ (b + k) * (128 * (k + 1) * 16 ^ k * smoothY k))

variable {H}

theorem closingConstD_nonneg (d b : ℕ) {cM : ℝ} (hcM : 0 ≤ cM) : 0 ≤ closingConstD H d b cM := by
  unfold closingConstD forestConst smoothY queryY
  have : 0 ≤ ∑ k ∈ range (d + 1), (16 * (Fintype.card V : ℝ) ^ (2 * k + 2)
      + 4 * (Fintype.card V : ℝ) ^ (2 * k + 1)) * (12 * (Fintype.card V : ℝ)) ^ k * 2 ^ k
      * (16 + 24 * (k : ℝ) ^ 3 * 16 ^ k) ^ (b + k)
      * (128 * (k + 1) * 16 ^ k * (5 + 12 * (k : ℝ) ^ 3 * 16 ^ k)) :=
    sum_nonneg fun k _ => by positivity
  positivity

/-- `cA(k) = v^{2k+2} 2^v n^{v−k−2}` for `k + 2 ≤ v`. -/
theorem cntA_eq {v k : ℕ} (n : ℕ) (hk : k + 2 ≤ v) :
    cntA v n k = (v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)) := by
  unfold cntA
  rw [mul_pow, ← mul_assoc, mul_assoc _ (2 ^ (k + 2)), ← pow_add, Nat.add_sub_cancel' hk]

/-- `cB(k) = v^{2k+1} 2^v n^{v−k−1}` for `k + 1 ≤ v`. -/
theorem cntB_eq {v k : ℕ} (n : ℕ) (hk : k + 1 ≤ v) :
    cntB v n k = (v : ℝ) ^ (2 * k + 1) * 2 ^ v * (n : ℝ) ^ (v - (k + 1)) := by
  unfold cntB
  rw [mul_pow, ← mul_assoc, mul_assoc _ (2 ^ (k + 1)), ← pow_add, Nat.add_sub_cancel' hk]

/-- `a^k ≤ (c n)^k p^k` from `0 ≤ a ≤ c n p`. -/
theorem pow_le_of_le_mul {a c p x : ℝ} (ha : 0 ≤ a) (h : a ≤ c * x * p) (k : ℕ) :
    a ^ k ≤ (c * x) ^ k * p ^ k := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ ha h k

/-- **The level coefficients at the closing scale**: for `k ≤ d`, `d + 2 ≤ v`, `u ≥ 1` with
`D = np = u^{d+2}`, `R = u^{d+1}`, `n ≥ 1` and `0 ≤ a ≤ 12v D`,
`levWeight k · qCoefD k ≤ (16 v^{2k+2} + 4 v^{2k+1}) (12v)^k 2^k queryY k^{b+k}
· 128 (k+1) 16^k smoothY k · 2^v n^{v−2} u^{−d}`. -/
theorem levWeight_mul_qCoefD_le {d k b v : ℕ} (hk : k ≤ d) (hdv : d + 2 ≤ v) {n : ℕ}
    (hn : 1 ≤ (n : ℝ)) {p u R a : ℝ} (hp : 0 < p) (hu : 1 ≤ u) (hD : (n : ℝ) * p = u ^ (d + 2))
    (hR : R = u ^ (d + 1)) (ha0 : 0 ≤ a) (ha : a ≤ 12 * v * ((n : ℝ) * p)) :
    levWeight v n p k * qCoefD p a R b k
      ≤ (16 * (v : ℝ) ^ (2 * k + 2) + 4 * (v : ℝ) ^ (2 * k + 1)) * (12 * (v : ℝ)) ^ k * 2 ^ k
          * queryY k ^ (b + k) * (128 * (k + 1) * 16 ^ k * smoothY k)
          * (2 ^ v * ((n : ℝ) ^ (v - 2) * (u ^ d)⁻¹)) := by
  have hu0 : 0 < u := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set Y := queryY k ^ (b + k) * (128 * (k + 1) * 16 ^ k * smoothY k) with hY
  have hY0 : 0 ≤ Y := by rw [hY]; unfold queryY smoothY; positivity
  have hak := pow_le_of_le_mul ha0 (by linarith : a ≤ (12 * v) * (n : ℝ) * p) k
  have hR2 : R ^ 2 = u ^ (2 * d + 2) := by rw [hR, ← pow_mul]; ring_nf
  have hR0 : 0 < R ^ 2 := by rw [hR2]; positivity
  -- `p/R² ≤ u^{−d}`, `1/R² ≤ u^{−d}` and `D/R² = u^{−d}`
  have hpD : p ≤ u ^ (d + 2) := by rw [← hD]; nlinarith
  have hud : u ^ d ≤ u ^ (2 * d + 2) := pow_le_pow_right₀ hu (by omega)
  have e1 : p / R ^ 2 ≤ (u ^ d)⁻¹ := by
    rw [div_le_iff₀ hR0, hR2, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc p * u ^ d ≤ u ^ (d + 2) * u ^ d := by gcongr
      _ = u ^ (2 * d + 2) := by ring
  have e2 : 1 / R ^ 2 ≤ (u ^ d)⁻¹ := by
    rw [div_le_iff₀ hR0, hR2, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact hud
  have e3 : (n : ℝ) * p / R ^ 2 = (u ^ d)⁻¹ := by
    rw [hD, hR2, div_eq_iff (by positivity)]
    field_simp
    ring
  have hnk : (n : ℝ) ^ (v - (k + 2)) * (n : ℝ) ^ k = (n : ℝ) ^ (v - 2) := by
    rw [← pow_add]; congr 1; omega
  have hnk' : (n : ℝ) ^ (v - (k + 1)) * (n : ℝ) ^ k = (n : ℝ) ^ (v - 2) * n := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hq : qCoefD p a R b k = Y * 2 ^ k * (p * a ^ k / R ^ 2) := by
    unfold qCoefD; rw [hY]; ring
  rw [hq]
  unfold levWeight
  rw [cntA_eq n (by omega : k + 2 ≤ v), cntB_eq n (by omega : k + 1 ≤ v)]
  set Z := (n : ℝ) ^ (v - 2) * (u ^ d)⁻¹ with hZ
  set c := (12 * (v : ℝ)) with hc
  -- the three terms
  have t1 : (v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)) * (1 / p ^ k)
        * (p * a ^ k / R ^ 2) ≤ (v : ℝ) ^ (2 * k + 2) * 2 ^ v * c ^ k * Z := by
    calc (v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)) * (1 / p ^ k)
          * (p * a ^ k / R ^ 2)
        = (v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)) * (a ^ k / p ^ k)
            * (p / R ^ 2) := by field_simp
      _ ≤ (v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)) * ((c * n) ^ k)
            * (u ^ d)⁻¹ := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; exact hak
      _ = _ := by rw [hZ, ← hnk]; ring
  have t2 : (v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)) * (1 / p ^ (k + 1))
        * (p * a ^ k / R ^ 2) ≤ (v : ℝ) ^ (2 * k + 2) * 2 ^ v * c ^ k * Z := by
    calc (v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)) * (1 / p ^ (k + 1))
          * (p * a ^ k / R ^ 2)
        = (v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)) * (a ^ k / p ^ k)
            * (1 / R ^ 2) := by field_simp; ring
      _ ≤ (v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)) * ((c * n) ^ k)
            * (u ^ d)⁻¹ := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; exact hak
      _ = _ := by rw [hZ, ← hnk]; ring
  have t3 : (v : ℝ) ^ (2 * k + 1) * 2 ^ v * (n : ℝ) ^ (v - (k + 1)) / p ^ k
        * (p * a ^ k / R ^ 2) ≤ (v : ℝ) ^ (2 * k + 1) * 2 ^ v * c ^ k * Z := by
    calc (v : ℝ) ^ (2 * k + 1) * 2 ^ v * (n : ℝ) ^ (v - (k + 1)) / p ^ k
          * (p * a ^ k / R ^ 2)
        = (v : ℝ) ^ (2 * k + 1) * 2 ^ v * (n : ℝ) ^ (v - (k + 1)) * (a ^ k / p ^ k)
            * (p / R ^ 2) := by field_simp
      _ ≤ (v : ℝ) ^ (2 * k + 1) * 2 ^ v * (n : ℝ) ^ (v - (k + 1)) * ((c * n) ^ k)
            * (p / R ^ 2) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; exact hak
      _ = (v : ℝ) ^ (2 * k + 1) * 2 ^ v * c ^ k * ((n : ℝ) ^ (v - 2) * ((n : ℝ) * p / R ^ 2)) := by
          rw [mul_div_assoc, ← mul_assoc ((n : ℝ) ^ (v - 2)), ← hnk', mul_pow]; ring
      _ = _ := by rw [e3, hZ]
  have hsum : (8 * ((v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)))
        * (1 / p ^ k + 1 / p ^ (k + 1))
      + 4 * ((v : ℝ) ^ (2 * k + 1) * 2 ^ v * (n : ℝ) ^ (v - (k + 1))) / p ^ k)
        * (p * a ^ k / R ^ 2)
      = 8 * ((v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)) * (1 / p ^ k)
          * (p * a ^ k / R ^ 2))
        + 8 * ((v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)) * (1 / p ^ (k + 1))
          * (p * a ^ k / R ^ 2))
        + 4 * ((v : ℝ) ^ (2 * k + 1) * 2 ^ v * (n : ℝ) ^ (v - (k + 1)) / p ^ k
          * (p * a ^ k / R ^ 2)) := by ring
  calc _ = Y * 2 ^ k * ((8 * ((v : ℝ) ^ (2 * k + 2) * 2 ^ v * (n : ℝ) ^ (v - (k + 2)))
        * (1 / p ^ k + 1 / p ^ (k + 1))
      + 4 * ((v : ℝ) ^ (2 * k + 1) * 2 ^ v * (n : ℝ) ^ (v - (k + 1))) / p ^ k)
        * (p * a ^ k / R ^ 2)) := by ring
    _ ≤ Y * 2 ^ k * (8 * ((v : ℝ) ^ (2 * k + 2) * 2 ^ v * c ^ k * Z)
        + 8 * ((v : ℝ) ^ (2 * k + 2) * 2 ^ v * c ^ k * Z)
        + 4 * ((v : ℝ) ^ (2 * k + 1) * 2 ^ v * c ^ k * Z)) := by
        rw [hsum]
        gcongr
    _ = _ := by rw [hY]; ring

/-- **The smoothed term at the closing scale**: for `d + 2 ≤ v`, `u ≥ 1` with `D = np = u^{d+2}`,
`R = u^{d+1}`, `n ≥ 1` and `0 ≤ a ≤ 12v D`,
`32 cA(d) p^{−d} smoothConst a R d b ≤ 32 v^{2d+2} (2 forestConst d + 6 b² d² 16^d
(1 + d(1 + 24v + 32d²)) smoothY d^{b+d} (12v)^d) · 2^v n^{v−2} u^{−d}`: `(R/D)^d = u^{−d}` and
`mixConst a d · a^d/R² ≤ (1 + 24v + 32d²) D (12v)^d D^d/R²`, `D/R² = u^{−d}`. -/
theorem smoothTerm_le {d b v : ℕ} (hdv : d + 2 ≤ v) {n : ℕ} (hn : 1 ≤ (n : ℝ)) {p u R a : ℝ}
    (hp : 0 < p) (hu : 1 ≤ u) (hD : (n : ℝ) * p = u ^ (d + 2)) (hR : R = u ^ (d + 1))
    (ha0 : 0 ≤ a) (ha : a ≤ 12 * v * ((n : ℝ) * p)) :
    32 * cntA v n d / p ^ d * smoothConst a R d b
      ≤ 32 * (v : ℝ) ^ (2 * d + 2) * (2 * forestConst d
          + 6 * (b : ℝ) ^ 2 * (d : ℝ) ^ 2 * 16 ^ d * (1 + d * (1 + 24 * (v : ℝ) + 32 * (d : ℝ) ^ 2))
            * smoothY d ^ (b + d) * (12 * (v : ℝ)) ^ d)
        * (2 ^ v * ((n : ℝ) ^ (v - 2) * (u ^ d)⁻¹)) := by
  have hu0 : 0 < u := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hR2 : R ^ 2 = u ^ (2 * d + 2) := by rw [hR, ← pow_mul]; ring_nf
  have hR0 : 0 < R ^ 2 := by rw [hR2]; positivity
  have hD1 : 1 ≤ (n : ℝ) * p := by rw [hD]; exact one_le_pow₀ hu
  have hak := pow_le_of_le_mul ha0 (by linarith : a ≤ (12 * v) * (n : ℝ) * p) d
  have hnd : (n : ℝ) ^ (v - (d + 2)) * (n : ℝ) ^ d = (n : ℝ) ^ (v - 2) := by
    rw [← pow_add]; congr 1; omega
  -- `R^d/p^d = n^d/u^d`
  have hRp : R ^ d / p ^ d = (n : ℝ) ^ d / u ^ d := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc R ^ d * u ^ d = (u ^ (d + 2)) ^ d := by rw [hR]; ring
      _ = ((n : ℝ) * p) ^ d := by rw [hD]
      _ = (n : ℝ) ^ d * p ^ d := mul_pow _ _ _
  have e3 : (n : ℝ) * p / R ^ 2 = (u ^ d)⁻¹ := by
    rw [hD, hR2, div_eq_iff (by positivity)]
    field_simp
    ring
  -- `1 + d · mixConst a d ≤ c₁ D`
  set c₁ : ℝ := 1 + d * (1 + 24 * (v : ℝ) + 32 * (d : ℝ) ^ 2) with hc₁
  have hmix : 1 + d * mixConst a d ≤ c₁ * ((n : ℝ) * p) := by
    unfold mixConst
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have h1 : 1 + 2 * a + 32 * (d : ℝ) ^ 2
        ≤ (1 + 24 * (v : ℝ) + 32 * (d : ℝ) ^ 2) * ((n : ℝ) * p) := by
      nlinarith
    rw [hc₁]
    nlinarith
  set Z := (n : ℝ) ^ (v - 2) * (u ^ d)⁻¹ with hZ
  set B := 6 * (b : ℝ) ^ 2 * (d : ℝ) ^ 2 * 16 ^ d * smoothY d ^ (b + d) with hB
  have hB0 : 0 ≤ B := by rw [hB]; unfold smoothY; positivity
  have hsc : smoothConst a R d b = 2 * forestConst d * R ^ d + B * (1 + d * mixConst a d)
      * (a ^ d / R ^ 2) := by
    unfold smoothConst; rw [hB]; ring
  rw [hsc, cntA_eq n hdv]
  have hfc : 0 ≤ forestConst d := by unfold forestConst; positivity
  have t1 : (v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - (d + 2)) / p ^ d * R ^ d
      = (v : ℝ) ^ (2 * d + 2) * 2 ^ v * Z := by
    calc (v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - (d + 2)) / p ^ d * R ^ d
        = (v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - (d + 2)) * (R ^ d / p ^ d) := by ring
      _ = _ := by rw [hRp, hZ, ← hnd]; ring
  have t2 : (v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - (d + 2)) / p ^ d
        * ((1 + d * mixConst a d) * (a ^ d / R ^ 2))
      ≤ (v : ℝ) ^ (2 * d + 2) * 2 ^ v * c₁ * (12 * (v : ℝ)) ^ d * Z := by
    calc (v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - (d + 2)) / p ^ d
          * ((1 + d * mixConst a d) * (a ^ d / R ^ 2))
        = (v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - (d + 2)) * (1 + d * mixConst a d)
            * (a ^ d / p ^ d) / R ^ 2 := by field_simp
      _ ≤ (v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - (d + 2)) * (c₁ * ((n : ℝ) * p))
            * ((12 * (v : ℝ) * n) ^ d) / R ^ 2 := by
          have hmc : 0 ≤ 1 + d * mixConst a d := by
            have := mixConst_nonneg ha0 d; positivity
          gcongr
          rw [div_le_iff₀ (by positivity)]; exact hak
      _ = (v : ℝ) ^ (2 * d + 2) * 2 ^ v * c₁ * (12 * (v : ℝ)) ^ d
            * (((n : ℝ) ^ (v - (d + 2)) * (n : ℝ) ^ d) * ((n : ℝ) * p / R ^ 2)) := by ring
      _ = _ := by rw [hnd, e3, hZ]
  calc 32 * ((v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - (d + 2))) / p ^ d
        * (2 * forestConst d * R ^ d + B * (1 + d * mixConst a d) * (a ^ d / R ^ 2))
      = 32 * (2 * forestConst d * ((v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - (d + 2))
            / p ^ d * R ^ d)
          + B * ((v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - (d + 2)) / p ^ d
            * ((1 + d * mixConst a d) * (a ^ d / R ^ 2)))) := by ring
    _ ≤ 32 * (2 * forestConst d * ((v : ℝ) ^ (2 * d + 2) * 2 ^ v * Z)
          + B * ((v : ℝ) ^ (2 * d + 2) * 2 ^ v * c₁ * (12 * (v : ℝ)) ^ d * Z)) := by
        rw [t1]
        gcongr
    _ = _ := by rw [hB, hZ]; ring

variable {T : Host ι W n}

/-- **`α` at the closing scale**: for `d + 2 ≤ v`, `M ≥ c_M n^v` with `c_M > 0`, `u ≥ 1` with
`D = np = u^{d+2}`, `R = u^{d+1}` and `0 ≤ a ≤ 12v D`,
`α ≤ K₁ n^{−2} u^{−d}` with `K₁ = closingConstD H d b c_M`; at `R = D^{(d+1)/(d+2)}`,
`u^{−d} = D^{−d/(d+2)}`. -/
theorem alphaD_le_closing [Nonempty (T.Copy H)] {d b : ℕ} (hdv : d + 2 ≤ Fintype.card V)
    {cM : ℝ} (hcM : 0 < cM) (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (q : Density) {u R a : ℝ} (hu : 1 ≤ u) (hD : (n : ℝ) * q.p = u ^ (d + 2))
    (hR : R = u ^ (d + 1)) (ha0 : 0 ≤ a) (ha : a ≤ 12 * Fintype.card V * ((n : ℝ) * q.p)) :
    alphaD T H q R d b a ≤ closingConstD H d b cM * (((n : ℝ) ^ 2)⁻¹ * (u ^ d)⁻¹) := by
  have hp := q.pos
  have hp2 := q.le_half
  have hD1 : 1 ≤ (n : ℝ) * q.p := by rw [hD]; exact one_le_pow₀ hu
  have hn : (1 : ℝ) ≤ n := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hu0 : 0 < u := by linarith
  set v := Fintype.card V with hv
  set Z := (n : ℝ) ^ (v - 2) * (u ^ d)⁻¹ with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have h1 := smoothTerm_le (b := b) hdv hn hp hu hD hR ha0 ha
  have h2 : ∑ k ∈ range (d + 1), levWeight v n q.p k * qCoefD q.p a R b k
      ≤ ∑ k ∈ range (d + 1), (16 * (v : ℝ) ^ (2 * k + 2) + 4 * (v : ℝ) ^ (2 * k + 1))
          * (12 * (v : ℝ)) ^ k * 2 ^ k * queryY k ^ (b + k) * (128 * (k + 1) * 16 ^ k * smoothY k)
          * (2 ^ v * Z) :=
    sum_le_sum fun k hk => levWeight_mul_qCoefD_le (Nat.lt_succ_iff.1 (mem_range.1 hk)) hdv hn hp
      hu hD hR ha0 ha
  have hM0 : 0 < cM * (n : ℝ) ^ v := by positivity
  have hpre : (2 : ℝ) ^ H.edgeFinset.card / Fintype.card (T.Copy H)
      ≤ 2 ^ H.edgeFinset.card / (cM * (n : ℝ) ^ v) :=
    div_le_div_of_nonneg_left (by positivity) hM0 hM
  have hpow : (n : ℝ) ^ v = (n : ℝ) ^ (v - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ v)]
  have hin0 : 0 ≤ 32 * cntA v n d / q.p ^ d * smoothConst a R d b
      + ∑ k ∈ range (d + 1), levWeight v n q.p k * qCoefD q.p a R b k := by
    have := cntA_nonneg v n d
    have := smoothConst_nonneg ha0 (by rw [hR]; positivity : 0 < R) d b
    have : 0 ≤ ∑ k ∈ range (d + 1), levWeight v n q.p k * qCoefD q.p a R b k :=
      sum_nonneg fun k _ => mul_nonneg (levWeight_nonneg _ _ hp k) (qCoefD_nonneg hp.le ha0 b k)
    positivity
  unfold alphaD
  rw [← hv]
  calc _ ≤ 2 ^ H.edgeFinset.card / (cM * (n : ℝ) ^ v)
        * (32 * (v : ℝ) ^ (2 * d + 2) * (2 * forestConst d
          + 6 * (b : ℝ) ^ 2 * (d : ℝ) ^ 2 * 16 ^ d
            * (1 + d * (1 + 24 * (v : ℝ) + 32 * (d : ℝ) ^ 2)) * smoothY d ^ (b + d)
            * (12 * (v : ℝ)) ^ d) * (2 ^ v * Z)
          + ∑ k ∈ range (d + 1), (16 * (v : ℝ) ^ (2 * k + 2) + 4 * (v : ℝ) ^ (2 * k + 1))
            * (12 * (v : ℝ)) ^ k * 2 ^ k * queryY k ^ (b + k)
            * (128 * (k + 1) * 16 ^ k * smoothY k) * (2 ^ v * Z)) :=
        mul_le_mul hpre (add_le_add h1 h2) hin0 (by positivity)
    _ = _ := by
        unfold closingConstD
        rw [← hv, hZ, hpow, ← sum_mul]
        field_simp
        congr 1
        exact sum_congr rfl fun k _ => by ring

end ClosingAlpha

/-! ## The closing condition: the tails

Every tail is bounded crudely by a power of one scale `X ≥ 1` (at the parameters
`X = (12v + 2) n`) times one small factor `δ` (at the parameters `n^{−A}`), under
`0 ≤ p ≤ 1`, `0 ≤ wmax, dI ≤ X`, `0 ≤ Λ`, `a = 2Λ + 2p wmax ≤ X`, `1 ≤ ν, R ≤ X`, `n ≤ X` and
`0 ≤ b', bm ≤ δ`. The highest power is `X^{10d+4}`, from `forestTail` (`R^d n^d` against the
`Θ^{2d} = O(X^{8d})` of `nineTail`). -/

section Tails

/-- The crude hypotheses on the parameters of the tails. -/
structure TailScale (p wmax b' Λ bm dI ν R : ℝ) (n : ℕ) (X δ : ℝ) : Prop where
  one_le : 1 ≤ X
  p_nonneg : 0 ≤ p
  p_le : p ≤ 1
  w_nonneg : 0 ≤ wmax
  w_le : wmax ≤ X
  occ_nonneg : 0 ≤ Λ
  a_le : 2 * Λ + 2 * p * wmax ≤ X
  dI_nonneg : 0 ≤ dI
  dI_le : dI ≤ X
  one_le_nu : 1 ≤ ν
  nu_le : ν ≤ X
  one_le_R : 1 ≤ R
  R_le : R ≤ X
  n_le : (n : ℝ) ≤ X
  b'_nonneg : 0 ≤ b'
  b'_le : b' ≤ δ
  bm_nonneg : 0 ≤ bm
  bm_le : bm ≤ δ

/-- **The constant of `forestTail`**: `(r+1) forestConst r 2^{r+1} 4^r (1088 r³ 100^r +
34 · 2^r (r+1))`, the coefficient of `X^{10r+4} δ`. -/
noncomputable def ftConst (r : ℕ) : ℝ :=
  (r + 1) * forestConst r * 2 ^ (r + 1) * 4 ^ r
    * (1088 * (r : ℝ) ^ 3 * 100 ^ r + 34 * 2 ^ r * (r + 1))

/-- **The constant of `smoothTailB`**: `2 ftConst r + 6 c² r² ((1+r) 8^r smoothY r^{c+r}
(2r 16^r + 240 r² 8^r) + 20 · 4^r)`. -/
noncomputable def stbConst (r c : ℕ) : ℝ :=
  2 * ftConst r + 6 * (c : ℝ) ^ 2 * (r : ℝ) ^ 2 * ((1 + r) * 8 ^ r * smoothY r ^ (c + r)
    * (2 * r * 16 ^ r + 240 * (r : ℝ) ^ 2 * 8 ^ r) + 20 * 4 ^ r)

/-- **The constant of `qTailD`**: `queryY k^{b+k} (128 (k+1) 16^k smoothY k (2k 16^k +
240 k² 8^k) + 960 k² 8^k)`. -/
noncomputable def qtConst (b k : ℕ) : ℝ :=
  queryY k ^ (b + k) * (128 * (k + 1) * 16 ^ k * smoothY k
    * (2 * k * 16 ^ k + 240 * (k : ℝ) ^ 2 * 8 ^ k) + 960 * (k : ℝ) ^ 2 * 8 ^ k)

namespace TailScale

variable {p wmax b' Λ bm dI ν R X δ : ℝ} {n : ℕ}
  (h : TailScale p wmax b' Λ bm dI ν R n X δ)
include h

theorem X_nonneg : 0 ≤ X := by linarith [h.one_le]

theorem delta_nonneg : 0 ≤ δ := h.b'_nonneg.trans h.b'_le

theorem a_nonneg : 0 ≤ 2 * Λ + 2 * p * wmax := by
  have := h.occ_nonneg; have := h.p_nonneg; have := h.w_nonneg; positivity

theorem pow_le_pow {i j : ℕ} (hij : i ≤ j) : X ^ i ≤ X ^ j := pow_le_pow_right₀ h.one_le hij

theorem mixTail_nonneg : 0 ≤ mixTail p wmax b' bm dI := by
  have := h.p_nonneg; have := h.dI_nonneg; have := h.w_nonneg; have := h.b'_nonneg
  have := h.bm_nonneg
  unfold mixTail; positivity

theorem mixTail_le : mixTail p wmax b' bm dI ≤ 20 * X ^ 2 * δ := by
  have hX := h.X_nonneg
  have hδ := h.delta_nonneg
  have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ h.p_nonneg h.p_le
  have hp1 : 1 + p ≤ 2 := by linarith [h.p_le]
  unfold mixTail
  have e1 : (1 + p) * p ^ 2 * dI * (2 * wmax * b') ≤ 2 * 1 * X * (2 * X * δ) := by
    have := h.p_nonneg; have := h.dI_nonneg; have := h.w_nonneg; have := h.b'_nonneg
    gcongr
    all_goals first | exact h.dI_le | exact h.w_le | exact h.b'_le
  have e2 : 16 * p ^ 2 * wmax ^ 2 * bm ≤ 16 * 1 * X ^ 2 * δ := by
    have := h.w_nonneg; have := h.bm_nonneg
    gcongr
    all_goals first | exact h.w_le | exact h.bm_le
  nlinarith

theorem levTail_le (k : ℕ) :
    levTail wmax b' n (2 * Λ + 2 * p * wmax) k ≤ 2 * k * 16 ^ k * X ^ (k + 1) * δ := by
  have hX := h.X_nonneg
  have ha := h.a_nonneg
  unfold levTail
  have hna : (n : ℝ) + (2 * Λ + 2 * p * wmax) ≤ 2 * X := by linarith [h.n_le, h.a_le]
  calc 2 * wmax * b' * (k * 8 ^ k * ((n : ℝ) + (2 * Λ + 2 * p * wmax)) ^ k)
      ≤ 2 * X * δ * (k * 8 ^ k * (2 * X) ^ k) := by
        have := h.w_nonneg; have := h.b'_nonneg; have := h.delta_nonneg
        gcongr
        all_goals first | exact h.w_le | exact h.b'_le
    _ = _ := by rw [mul_pow, show (16 : ℝ) ^ k = 8 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; ring

theorem smoothTail_le (k : ℕ) :
    smoothTail p wmax b' bm dI n (2 * Λ + 2 * p * wmax) k
      ≤ (2 * k * 16 ^ k + 240 * (k : ℝ) ^ 2 * 8 ^ k) * X ^ (k + 2) * δ := by
  have hX := h.X_nonneg
  have hδ := h.delta_nonneg
  unfold smoothTail
  have e1 := h.levTail_le k
  have e2 : 12 * (k : ℝ) ^ 2 * 8 ^ k * (n : ℝ) ^ k * mixTail p wmax b' bm dI
      ≤ 12 * (k : ℝ) ^ 2 * 8 ^ k * X ^ k * (20 * X ^ 2 * δ) := by
    have := h.mixTail_nonneg
    gcongr
    all_goals first | exact h.n_le | exact h.mixTail_le
  have e3 : X ^ (k + 1) ≤ X ^ (k + 2) := h.pow_le_pow (by omega)
  have e4 : 2 * (k : ℝ) * 16 ^ k * X ^ (k + 1) * δ ≤ 2 * (k : ℝ) * 16 ^ k * X ^ (k + 2) * δ := by
    gcongr
  calc _ ≤ 2 * (k : ℝ) * 16 ^ k * X ^ (k + 2) * δ
        + 12 * (k : ℝ) ^ 2 * 8 ^ k * X ^ k * (20 * X ^ 2 * δ) := add_le_add (e1.trans e4) e2
    _ = _ := by ring

theorem degTail_le : degTail p wmax b' Λ ≤ 8 * X ^ 3 * δ := by
  have hX := h.X_nonneg
  have hδ := h.delta_nonneg
  have hX1 := h.one_le
  have hW := h.w_nonneg
  unfold degTail
  have e1 : 2 * Λ + 2 * p * wmax + 1 + 2 * wmax ^ 2 ≤ 4 * X ^ 2 := by
    have : wmax ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hW h.w_le 2
    nlinarith [h.a_le]
  have e2 : 2 * wmax * b' ≤ 2 * X * δ := by
    have := h.b'_nonneg
    gcongr
    all_goals first | exact h.w_le | exact h.b'_le
  have e0 : 0 ≤ 2 * Λ + 2 * p * wmax + 1 + 2 * wmax ^ 2 := by
    have := h.a_nonneg; positivity
  calc _ ≤ 4 * X ^ 2 * (2 * X * δ) :=
        mul_le_mul e1 e2 (by have := h.b'_nonneg; positivity) (by positivity)
    _ = _ := by ring

theorem degTail_nonneg : 0 ≤ degTail p wmax b' Λ := by
  have := h.a_nonneg; have := h.w_nonneg; have := h.b'_nonneg
  unfold degTail; positivity

theorem powTheta_le : powTheta ν wmax ≤ 10 * X ^ 4 := by
  have hX := h.X_nonneg
  have hX1 := h.one_le
  unfold powTheta
  have e1 : ν ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith [h.one_le_nu]) h.nu_le 2
  have e2 : 2 + 8 * wmax ^ 2 ≤ 10 * X ^ 2 := by
    have : wmax ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ h.w_nonneg h.w_le 2
    nlinarith
  calc ν ^ 2 * (2 + 8 * wmax ^ 2) ≤ X ^ 2 * (10 * X ^ 2) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = _ := by ring

theorem powTheta_nonneg : 0 ≤ powTheta ν wmax := by unfold powTheta; positivity

theorem powZ_le : powZ p wmax b' Λ bm ≤ 1088 * X ^ 4 * δ := by
  have hX := h.X_nonneg
  have hδ := h.delta_nonneg
  have hX1 := h.one_le
  unfold powZ
  have e1 : 128 * wmax + 3 * (2 * Λ + 2 * p * wmax) + 1 ≤ 132 * X := by
    nlinarith [h.w_le, h.a_le]
  have e2 := h.degTail_le
  have e3 : 16 * p ^ 2 * wmax ^ 3 * bm ≤ 16 * 1 * X ^ 3 * δ := by
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ h.p_nonneg h.p_le
    have := h.w_nonneg; have := h.bm_nonneg
    gcongr
    all_goals first | exact h.w_le | exact h.bm_le
  have e0 : 0 ≤ 128 * wmax + 3 * (2 * Λ + 2 * p * wmax) + 1 := by
    have := h.a_nonneg; have := h.w_nonneg; positivity
  have e4 : X ^ 3 ≤ X ^ 4 := h.pow_le_pow (by norm_num)
  calc _ ≤ 132 * X * (8 * X ^ 3 * δ) + 2 * (16 * 1 * X ^ 3 * δ) := by
        gcongr
        · exact h.degTail_nonneg
    _ ≤ 132 * X * (8 * X ^ 3 * δ) + 2 * (16 * 1 * X ^ 4 * δ) := by gcongr
    _ = _ := by ring

theorem powZ_nonneg : 0 ≤ powZ p wmax b' Λ bm := by
  have := h.a_nonneg; have := h.w_nonneg; have := h.bm_nonneg; have := h.degTail_nonneg
  have := h.p_nonneg
  unfold powZ; positivity

theorem nineTail_le (k : ℕ) :
    nineTail p wmax b' Λ bm ν k ≤ 1088 * (k : ℝ) ^ 3 * 100 ^ k * X ^ (8 * k + 4) * δ := by
  have hX := h.X_nonneg
  have hδ := h.delta_nonneg
  unfold nineTail
  have e1 : powTheta ν wmax ^ (2 * k) ≤ (10 * X ^ 4) ^ (2 * k) :=
    pow_le_pow_left₀ h.powTheta_nonneg h.powTheta_le _
  calc (k : ℝ) ^ 3 * powZ p wmax b' Λ bm * powTheta ν wmax ^ (2 * k)
      ≤ (k : ℝ) ^ 3 * (1088 * X ^ 4 * δ) * (10 * X ^ 4) ^ (2 * k) := by
        have := h.powZ_nonneg
        have := pow_nonneg h.powTheta_nonneg (2 * k)
        gcongr
        exact h.powZ_le
    _ = _ := by
        rw [mul_pow, ← pow_mul, pow_mul, show (10 : ℝ) ^ 2 = 100 by norm_num]
        ring

theorem nineTail_nonneg (k : ℕ) : 0 ≤ nineTail p wmax b' Λ bm ν k := by
  have := h.powZ_nonneg; have := h.powTheta_nonneg
  unfold nineTail; positivity

/-- The coefficient of `forestKernel`: `1088 r³ 100^r + 34 · 2^r (r+1)`. -/
theorem forestKernel_le (r : ℕ) :
    forestKernel p wmax b' Λ bm ν r
      ≤ (1088 * (r : ℝ) ^ 3 * 100 ^ r + 34 * 2 ^ r * (r + 1)) * X ^ (8 * r + 4) * δ := by
  have hX := h.X_nonneg
  have hδ := h.delta_nonneg
  have hX1 := h.one_le
  unfold forestKernel
  have e1 := h.nineTail_le r
  have e2 : 32 * p ^ 2 * wmax ^ 3 * bm + 2 * wmax * b' ≤ 34 * X ^ 3 * δ := by
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ h.p_nonneg h.p_le
    have := h.w_nonneg; have := h.bm_nonneg; have := h.b'_nonneg
    have f1 : 32 * p ^ 2 * wmax ^ 3 * bm ≤ 32 * 1 * X ^ 3 * δ := by
      gcongr
      all_goals first | exact h.w_le | exact h.bm_le
    have f2 : 2 * wmax * b' ≤ 2 * X * δ := by
      gcongr
      all_goals first | exact h.w_le | exact h.b'_le
    have f3 : X ≤ X ^ 3 := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 3 := h.pow_le_pow (by norm_num)
    nlinarith
  have e3 : ν ^ r ≤ X ^ r := pow_le_pow_left₀ (by linarith [h.one_le_nu]) h.nu_le r
  have e4 : X ^ r * X ^ 3 ≤ X ^ (8 * r + 4) := by
    rw [← pow_add]; exact h.pow_le_pow (by omega)
  have e0 : 0 ≤ 32 * p ^ 2 * wmax ^ 3 * bm + 2 * wmax * b' := by
    have := h.w_nonneg; have := h.bm_nonneg; have := h.b'_nonneg; positivity
  calc _ ≤ 1088 * (r : ℝ) ^ 3 * 100 ^ r * X ^ (8 * r + 4) * δ
        + 2 ^ r * (r + 1) * X ^ r * (34 * X ^ 3 * δ) := by
        gcongr
    _ = 1088 * (r : ℝ) ^ 3 * 100 ^ r * X ^ (8 * r + 4) * δ
        + 34 * 2 ^ r * (r + 1) * (X ^ r * X ^ 3) * δ := by ring
    _ ≤ 1088 * (r : ℝ) ^ 3 * 100 ^ r * X ^ (8 * r + 4) * δ
        + 34 * 2 ^ r * (r + 1) * X ^ (8 * r + 4) * δ := by gcongr
    _ = _ := by ring

theorem forestTail_le (r : ℕ) :
    forestTail p wmax b' Λ bm ν R n r ≤ ftConst r * X ^ (10 * r + 4) * δ := by
  have hX := h.X_nonneg
  have hδ := h.delta_nonneg
  unfold forestTail ftConst
  have hfc : 0 ≤ forestConst r := by unfold forestConst; positivity
  have e1 : R ^ r ≤ X ^ r := pow_le_pow_left₀ (by linarith [h.one_le_R]) h.R_le r
  have e2 : (4 * (n : ℝ)) ^ r ≤ (4 * X) ^ r := pow_le_pow_left₀ (by positivity)
    (by linarith [h.n_le]) r
  have hk : 0 ≤ forestKernel p wmax b' Λ bm ν r := by
    have := h.nineTail_nonneg r
    have := h.p_nonneg; have := h.w_nonneg; have := h.bm_nonneg; have := h.b'_nonneg
    have := h.one_le_nu
    unfold forestKernel; positivity
  calc _ ≤ (r + 1) * forestConst r * 2 ^ (r + 1) * X ^ r * (4 * X) ^ r
        * ((1088 * (r : ℝ) ^ 3 * 100 ^ r + 34 * 2 ^ r * (r + 1)) * X ^ (8 * r + 4) * δ) := by
        gcongr
        exact h.forestKernel_le r
    _ = _ := by
        rw [mul_pow, show 10 * r + 4 = r + r + (8 * r + 4) by ring, pow_add, pow_add]
        ring

theorem smoothTailB_le (r c : ℕ) :
    smoothTailB p wmax b' Λ bm dI ν R n r c ≤ stbConst r c * X ^ (10 * r + 4) * δ := by
  have hX := h.X_nonneg
  have hδ := h.delta_nonneg
  unfold smoothTailB stbConst
  have e1 := h.forestTail_le r
  have hsY : 0 ≤ smoothY r := by unfold smoothY; positivity
  have e2 := h.smoothTail_le r
  have e3 : (n : ℝ) ^ r * mixTail p wmax b' bm dI ≤ X ^ r * (20 * X ^ 2 * δ) := by
    have := h.mixTail_nonneg
    gcongr
    all_goals first | exact h.n_le | exact h.mixTail_le
  have hpow1 : X ^ (r + 2) ≤ X ^ (10 * r + 4) := h.pow_le_pow (by omega)
  have hpow2 : X ^ r * X ^ 2 ≤ X ^ (10 * r + 4) := by
    rw [← pow_add]; exact h.pow_le_pow (by omega)
  have e2' : smoothTail p wmax b' bm dI n (2 * Λ + 2 * p * wmax) r
      ≤ (2 * r * 16 ^ r + 240 * (r : ℝ) ^ 2 * 8 ^ r) * X ^ (10 * r + 4) * δ :=
    e2.trans (by gcongr)
  have e3' : (n : ℝ) ^ r * mixTail p wmax b' bm dI ≤ 20 * X ^ (10 * r + 4) * δ := by
    calc _ ≤ X ^ r * (20 * X ^ 2 * δ) := e3
      _ = 20 * (X ^ r * X ^ 2) * δ := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ 2 * (ftConst r * X ^ (10 * r + 4) * δ)
        + 6 * (c : ℝ) ^ 2 * (r : ℝ) ^ 2 * ((1 + r) * 8 ^ r * smoothY r ^ (c + r)
          * ((2 * r * 16 ^ r + 240 * (r : ℝ) ^ 2 * 8 ^ r) * X ^ (10 * r + 4) * δ)
          + 4 ^ r * (20 * X ^ (10 * r + 4) * δ)) := by
        have := h.mixTail_nonneg
        rw [mul_assoc (4 ^ r : ℝ)]
        gcongr
    _ = _ := by ring

theorem qTailD_le (b k : ℕ) :
    qTailD p wmax b' bm dI (2 * Λ + 2 * p * wmax) R n b k ≤ qtConst b k * X ^ (k + 2) * δ := by
  have hX := h.X_nonneg
  have hδ := h.delta_nonneg
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ h.one_le_R
  have hsY : 0 ≤ smoothY k := by unfold smoothY; positivity
  have hqY : 0 ≤ queryY k := by unfold queryY; positivity
  unfold qTailD qtConst
  have e2 := h.smoothTail_le k
  have e3 : (n : ℝ) ^ k * mixTail p wmax b' bm dI ≤ 20 * X ^ (k + 2) * δ := by
    have := h.mixTail_nonneg
    calc (n : ℝ) ^ k * mixTail p wmax b' bm dI ≤ X ^ k * (20 * X ^ 2 * δ) := by
          gcongr
          all_goals first | exact h.n_le | exact h.mixTail_le
      _ = _ := by ring
  have hst : 0 ≤ smoothTail p wmax b' bm dI n (2 * Λ + 2 * p * wmax) k := by
    have := h.mixTail_nonneg; have := h.w_nonneg; have := h.b'_nonneg; have := h.a_nonneg
    unfold smoothTail levTail; positivity
  set Y := 128 * ((k : ℝ) + 1) * 16 ^ k * smoothY k with hY
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hnum0 : 0 ≤ queryY k ^ (b + k) * (p * Y
      * smoothTail p wmax b' bm dI n (2 * Λ + 2 * p * wmax) k
      + 48 * (k : ℝ) ^ 2 * 8 ^ k * (n : ℝ) ^ k * mixTail p wmax b' bm dI) := by
    have := h.mixTail_nonneg; have := h.p_nonneg; positivity
  have hnum : queryY k ^ (b + k) * (p * Y
      * smoothTail p wmax b' bm dI n (2 * Λ + 2 * p * wmax) k
      + 48 * (k : ℝ) ^ 2 * 8 ^ k * (n : ℝ) ^ k * mixTail p wmax b' bm dI)
      ≤ queryY k ^ (b + k) * (1 * Y
      * ((2 * k * 16 ^ k + 240 * (k : ℝ) ^ 2 * 8 ^ k) * X ^ (k + 2) * δ)
      + 48 * (k : ℝ) ^ 2 * 8 ^ k * (20 * X ^ (k + 2) * δ)) := by
    have := h.mixTail_nonneg; have := h.p_nonneg
    rw [mul_assoc (48 * (k : ℝ) ^ 2 * 8 ^ k)]
    gcongr
    exact h.p_le
  calc _ ≤ queryY k ^ (b + k) * (p * Y
      * smoothTail p wmax b' bm dI n (2 * Λ + 2 * p * wmax) k
      + 48 * (k : ℝ) ^ 2 * 8 ^ k * (n : ℝ) ^ k * mixTail p wmax b' bm dI) :=
        div_le_self hnum0 hR2
    _ ≤ _ := hnum
    _ = _ := by rw [hY]; ring

end TailScale

theorem ftConst_nonneg (r : ℕ) : 0 ≤ ftConst r := by
  unfold ftConst forestConst; positivity

theorem stbConst_nonneg (r c : ℕ) : 0 ≤ stbConst r c := by
  have := ftConst_nonneg r
  unfold stbConst smoothY; positivity

theorem qtConst_nonneg (b k : ℕ) : 0 ≤ qtConst b k := by
  unfold qtConst queryY smoothY; positivity

/-- **The polynomial of the tails**: `32 v^{2d+2} stbConst d b + ∑_{k ≤ d} (16 v^{2k+2} +
4 v^{2k+1}) qtConst b k`. -/
noncomputable def tailPolyD (v d b : ℕ) : ℝ :=
  32 * (v : ℝ) ^ (2 * d + 2) * stbConst d b
    + ∑ k ∈ range (d + 1), (16 * (v : ℝ) ^ (2 * k + 2) + 4 * (v : ℝ) ^ (2 * k + 1)) * qtConst b k

theorem tailPolyD_nonneg (v d b : ℕ) : 0 ≤ tailPolyD v d b := by
  unfold tailPolyD
  have := stbConst_nonneg d b
  have : 0 ≤ ∑ k ∈ range (d + 1), (16 * (v : ℝ) ^ (2 * k + 2) + 4 * (v : ℝ) ^ (2 * k + 1))
      * qtConst b k := sum_nonneg fun k _ => mul_nonneg (by positivity) (qtConst_nonneg b k)
  positivity

/-- `p^{−k} ≤ n^k` for `np ≥ 1`. -/
theorem one_div_pow_le {n : ℕ} {p : ℝ} (hp : 0 < p) (hnp : 1 ≤ (n : ℝ) * p) (k : ℕ) :
    1 / p ^ k ≤ (n : ℝ) ^ k := by
  rw [div_le_iff₀ (by positivity), ← mul_pow]
  exact one_le_pow₀ hnp

/-- **The level weight** for `np ≥ 1` and `k + 2 ≤ v`: `levWeight k ≤ (16 v^{2k+2} + 4 v^{2k+1})
2^v n^{v−1}`. -/
theorem levWeight_le {v k n : ℕ} (hk : k + 2 ≤ v) (hn : 1 ≤ (n : ℝ)) {p : ℝ} (hp : 0 < p)
    (hnp : 1 ≤ (n : ℝ) * p) :
    levWeight v n p k
      ≤ (16 * (v : ℝ) ^ (2 * k + 2) + 4 * (v : ℝ) ^ (2 * k + 1)) * 2 ^ v * (n : ℝ) ^ (v - 1) := by
  have h1 := one_div_pow_le hp hnp k
  have h2 := one_div_pow_le hp hnp (k + 1)
  have e1 : (n : ℝ) ^ (v - (k + 2)) * (n : ℝ) ^ k ≤ (n : ℝ) ^ (v - 1) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hn (by omega)
  have e2 : (n : ℝ) ^ (v - (k + 2)) * (n : ℝ) ^ (k + 1) = (n : ℝ) ^ (v - 1) := by
    rw [← pow_add]; congr 1; omega
  have e3 : (n : ℝ) ^ (v - (k + 1)) * (n : ℝ) ^ k = (n : ℝ) ^ (v - 1) := by
    rw [← pow_add]; congr 1; omega
  unfold levWeight
  rw [cntA_eq n (by omega : k + 2 ≤ v), cntB_eq n (by omega : k + 1 ≤ v)]
  set c := (v : ℝ) ^ (2 * k + 2) * 2 ^ v with hc
  set c' := (v : ℝ) ^ (2 * k + 1) * 2 ^ v with hc'
  have hc0 : 0 ≤ c := by positivity
  have hc0' : 0 ≤ c' := by positivity
  have f1 : c * (n : ℝ) ^ (v - (k + 2)) * (1 / p ^ k + 1 / p ^ (k + 1))
      ≤ c * (n : ℝ) ^ (v - (k + 2)) * ((n : ℝ) ^ k + (n : ℝ) ^ (k + 1)) := by gcongr
  have f2 : c' * (n : ℝ) ^ (v - (k + 1)) / p ^ k ≤ c' * (n : ℝ) ^ (v - (k + 1)) * (n : ℝ) ^ k := by
    rw [div_eq_mul_one_div]; gcongr
  calc 8 * (c * (n : ℝ) ^ (v - (k + 2))) * (1 / p ^ k + 1 / p ^ (k + 1))
        + 4 * (c' * (n : ℝ) ^ (v - (k + 1))) / p ^ k
      = 8 * (c * (n : ℝ) ^ (v - (k + 2)) * (1 / p ^ k + 1 / p ^ (k + 1)))
        + 4 * (c' * (n : ℝ) ^ (v - (k + 1)) / p ^ k) := by ring
    _ ≤ 8 * (c * (n : ℝ) ^ (v - (k + 2)) * ((n : ℝ) ^ k + (n : ℝ) ^ (k + 1)))
        + 4 * (c' * (n : ℝ) ^ (v - (k + 1)) * (n : ℝ) ^ k) := by gcongr
    _ = 8 * c * ((n : ℝ) ^ (v - (k + 2)) * (n : ℝ) ^ k)
        + 8 * c * ((n : ℝ) ^ (v - (k + 2)) * (n : ℝ) ^ (k + 1))
        + 4 * c' * ((n : ℝ) ^ (v - (k + 1)) * (n : ℝ) ^ k) := by ring
    _ ≤ 8 * c * (n : ℝ) ^ (v - 1) + 8 * c * (n : ℝ) ^ (v - 1) + 4 * c' * (n : ℝ) ^ (v - 1) := by
        rw [e2, e3]; gcongr
    _ = _ := by rw [hc, hc']; ring

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **`β` from the tail scale**: for `d + 2 ≤ v`, `M ≥ c_M n^v` with `c_M > 0`, `np ≥ 1`,
`n ≥ 1` and `TailScale p wmax b' Λ bm dI ν R n X δ`,
`β ≤ (2^m 2^v/c_M) tailPolyD v d b X^{10d+4} δ / n`. -/
theorem betaD_le_tail [Nonempty (T.Copy H)] {d b : ℕ} (hdv : d + 2 ≤ Fintype.card V) {cM : ℝ}
    (hcM : 0 < cM) (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (q : Density) (hn : 1 ≤ (n : ℝ)) (hnp : 1 ≤ (n : ℝ) * q.p)
    {R wmax b' bm dI Λ ν X δ : ℝ} (hT : TailScale q.p wmax b' Λ bm dI ν R n X δ) :
    betaD T H q R d b wmax b' bm dI Λ ν
      ≤ 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V / cM * tailPolyD (Fintype.card V) d b
        * X ^ (10 * d + 4) * δ * (n : ℝ)⁻¹ := by
  have hp := q.pos
  have hX := hT.X_nonneg
  have hδ := hT.delta_nonneg
  set v := Fintype.card V with hv
  have hn0 : (0 : ℝ) < n := by linarith
  -- the first term
  have hA : 32 * cntA v n d / q.p ^ d ≤ 32 * (v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - 1) := by
    have := one_div_pow_le hp hnp d
    have e : (n : ℝ) ^ (v - (d + 2)) * (n : ℝ) ^ d ≤ (n : ℝ) ^ (v - 1) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hn (by omega)
    calc 32 * cntA v n d / q.p ^ d
        = 32 * ((v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - (d + 2))) * (1 / q.p ^ d) := by
          rw [cntA_eq n hdv]; ring
      _ ≤ 32 * ((v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - (d + 2))) * (n : ℝ) ^ d := by
          gcongr
      _ = 32 * (v : ℝ) ^ (2 * d + 2) * 2 ^ v * ((n : ℝ) ^ (v - (d + 2)) * (n : ℝ) ^ d) := by ring
      _ ≤ _ := by gcongr
  have hS := hT.smoothTailB_le d b
  have hSB0 : 0 ≤ smoothTailB q.p wmax b' Λ bm dI ν R n d b := by
    have := hT.p_nonneg; have := hT.w_nonneg; have := hT.b'_nonneg; have := hT.occ_nonneg
    have := hT.bm_nonneg; have := hT.dI_nonneg; have := hT.one_le_nu; have := hT.one_le_R
    exact smoothTailB_nonneg (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) n d b
  have hterm1 : 32 * cntA v n d / q.p ^ d * smoothTailB q.p wmax b' Λ bm dI ν R n d b
      ≤ 2 ^ v * (n : ℝ) ^ (v - 1)
        * (32 * (v : ℝ) ^ (2 * d + 2) * stbConst d b * X ^ (10 * d + 4) * δ) := by
    calc _ ≤ 32 * (v : ℝ) ^ (2 * d + 2) * 2 ^ v * (n : ℝ) ^ (v - 1)
          * (stbConst d b * X ^ (10 * d + 4) * δ) := by
          have := cntA_nonneg v n d
          gcongr
      _ = _ := by ring
  -- the level terms
  have hterm2 : ∑ k ∈ range (d + 1), levWeight v n q.p k
        * qTailD q.p wmax b' bm dI (2 * Λ + 2 * q.p * wmax) R n b k
      ≤ 2 ^ v * (n : ℝ) ^ (v - 1) * ((∑ k ∈ range (d + 1),
          (16 * (v : ℝ) ^ (2 * k + 2) + 4 * (v : ℝ) ^ (2 * k + 1)) * qtConst b k)
          * X ^ (10 * d + 4) * δ) := by
    rw [sum_mul, sum_mul, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hq0 : 0 ≤ qTailD q.p wmax b' bm dI (2 * Λ + 2 * q.p * wmax) R n b k := by
      have := hT.p_nonneg; have := hT.w_nonneg; have := hT.b'_nonneg
      have := hT.bm_nonneg; have := hT.dI_nonneg
      exact qTailD_nonneg (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        hT.a_nonneg n b k
    have hX' : X ^ (k + 2) ≤ X ^ (10 * d + 4) := hT.pow_le_pow (by omega)
    calc levWeight v n q.p k * qTailD q.p wmax b' bm dI (2 * Λ + 2 * q.p * wmax) R n b k
        ≤ (16 * (v : ℝ) ^ (2 * k + 2) + 4 * (v : ℝ) ^ (2 * k + 1)) * 2 ^ v * (n : ℝ) ^ (v - 1)
          * (qtConst b k * X ^ (k + 2) * δ) :=
          mul_le_mul (levWeight_le (by omega) hn hp hnp) (hT.qTailD_le b k) hq0 (by positivity)
      _ ≤ (16 * (v : ℝ) ^ (2 * k + 2) + 4 * (v : ℝ) ^ (2 * k + 1)) * 2 ^ v * (n : ℝ) ^ (v - 1)
          * (qtConst b k * X ^ (10 * d + 4) * δ) := by
          have := qtConst_nonneg b k
          gcongr
      _ = _ := by ring
  have hM0 : 0 < cM * (n : ℝ) ^ v := by positivity
  have hpre : (2 : ℝ) ^ H.edgeFinset.card / Fintype.card (T.Copy H)
      ≤ 2 ^ H.edgeFinset.card / (cM * (n : ℝ) ^ v) :=
    div_le_div_of_nonneg_left (by positivity) hM0 hM
  have hin0 : 0 ≤ 32 * cntA v n d / q.p ^ d * smoothTailB q.p wmax b' Λ bm dI ν R n d b
      + ∑ k ∈ range (d + 1), levWeight v n q.p k
        * qTailD q.p wmax b' bm dI (2 * Λ + 2 * q.p * wmax) R n b k := by
    have := cntA_nonneg v n d
    refine add_nonneg (by positivity) (sum_nonneg fun k _ => mul_nonneg
      (levWeight_nonneg _ _ hp k) ?_)
    have := hT.p_nonneg; have := hT.w_nonneg; have := hT.b'_nonneg
    have := hT.bm_nonneg; have := hT.dI_nonneg
    exact qTailD_nonneg (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hT.a_nonneg n b k
  have hpow : (n : ℝ) ^ v = (n : ℝ) ^ (v - 1) * n := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ v)]
  unfold betaD
  rw [← hv]
  calc _ ≤ 2 ^ H.edgeFinset.card / (cM * (n : ℝ) ^ v)
        * (2 ^ v * (n : ℝ) ^ (v - 1)
          * (32 * (v : ℝ) ^ (2 * d + 2) * stbConst d b * X ^ (10 * d + 4) * δ)
        + 2 ^ v * (n : ℝ) ^ (v - 1) * ((∑ k ∈ range (d + 1),
          (16 * (v : ℝ) ^ (2 * k + 2) + 4 * (v : ℝ) ^ (2 * k + 1)) * qtConst b k)
          * X ^ (10 * d + 4) * δ)) :=
        mul_le_mul hpre (add_le_add hterm1 hterm2) hin0 (by positivity)
    _ = _ := by
        unfold tailPolyD
        rw [hpow]
        field_simp

end Tails

/-! ## The closing condition at the parameters -/

section Closing

/-- **The radius at degree `d`**: `R = D^{(d+1)/(d+2)}` with `D = np`. -/
noncomputable def radiusD (n : ℕ) (q : Density) (d : ℕ) : ℝ :=
  ((n : ℝ) * q.p) ^ (((d : ℝ) + 1) / ((d : ℝ) + 2))

/-- **The scale at degree `d`**: `u = D^{1/(d+2)}`, so `D = u^{d+2}` and `R = u^{d+1}`. -/
noncomputable def scaleD (n : ℕ) (q : Density) (d : ℕ) : ℝ :=
  ((n : ℝ) * q.p) ^ ((1 : ℝ) / ((d : ℝ) + 2))

/-- **The occupancy sum** `a = 2Λ + 2p wmax` at `Λ = v ⌈4np⌉` and `wmax = vn`. -/
noncomputable def aD (v n : ℕ) (q : Density) : ℝ :=
  2 * ((v : ℝ) * (dThr n q : ℝ)) + 2 * q.p * ((v : ℝ) * (n : ℝ))

/-- **The growth factor** `ν = 1 + (a + 1)/R` at degree `d`. -/
noncomputable def nuD (v n : ℕ) (q : Density) (d : ℕ) : ℝ := 1 + (aD v n q + 1) / radiusD n q d

/-- **A sufficient scale** for the closing (not the least one): `u ≥ 12 d² 8^d + 32 d² + 38 v + 1`
makes the absorption conditions of (14) and (15) hold at `R = u^{d+1}` (`closing_conds`). -/
noncomputable def scaleMin (d v : ℕ) : ℝ := 12 * (d : ℝ) ^ 2 * 8 ^ d + 32 * (d : ℝ) ^ 2 + 38 * v + 1

/-- **The tail exponent** `A = 11d + 8`: the two tails `bd, bm ≤ n^{−A}` (the degree tail and the
moment tail; `b` is the resolvent power) beat `X^{10d+4}` with room `n^{−d−4}`. -/
def tailExp (d : ℕ) : ℕ := 11 * d + 8

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The constant of the tails**: `2^m 2^v/c_M · tailPolyD v d b · (12v + 2)^{10d+4}`; the
closing needs `n` at least this. -/
noncomputable def tailConstD (d b : ℕ) (cM : ℝ) : ℝ :=
  2 ^ H.edgeFinset.card * 2 ^ Fintype.card V / cM * tailPolyD (Fintype.card V) d b
    * (12 * (Fintype.card V : ℝ) + 2) ^ (10 * d + 4)

variable {H}

theorem scaleD_pow {n : ℕ} (q : Density) (d : ℕ) :
    scaleD n q d ^ (d + 2) = (n : ℝ) * q.p := by
  have h0 : 0 ≤ (n : ℝ) * q.p := mul_nonneg (Nat.cast_nonneg _) q.pos.le
  unfold scaleD
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  have : (1 : ℝ) / ((d : ℝ) + 2) * ((d + 2 : ℕ) : ℝ) = 1 := by
    push_cast; field_simp
  rw [this, Real.rpow_one]

theorem radiusD_eq {n : ℕ} (q : Density) (d : ℕ) : radiusD n q d = scaleD n q d ^ (d + 1) := by
  have h0 : 0 ≤ (n : ℝ) * q.p := mul_nonneg (Nat.cast_nonneg _) q.pos.le
  unfold radiusD scaleD
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  congr 1
  push_cast
  ring

theorem rpow_neg_eq_scaleD {n : ℕ} (q : Density) (d : ℕ) (h0 : 0 < (n : ℝ) * q.p) :
    ((n : ℝ) * q.p) ^ (-(d : ℝ) / ((d : ℝ) + 2)) = (scaleD n q d ^ d)⁻¹ := by
  unfold scaleD
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_neg h0.le]
  congr 1
  ring

theorem one_le_scaleMin (d v : ℕ) : 1 ≤ scaleMin d v := by
  unfold scaleMin; have : (0 : ℝ) ≤ 12 * (d : ℝ) ^ 2 * 8 ^ d + 32 * (d : ℝ) ^ 2 + 38 * v := by
    positivity
  linarith

/-- **The absorption conditions from the scale**: for `d ≥ 1`, `v ≥ 1`,
`u ≥ scaleMin d v` and `0 ≤ a ≤ 12v u^{d+2}`, at `R = u^{d+1}`: `12 d² 8^d ≤ R²`,
`mixConst a d ≤ R²` and `ν^{d−2} ≤ R²` with `ν = 1 + (a + 1)/R`. -/
theorem closing_conds {d v : ℕ} (hd1 : 1 ≤ d) (hv1 : 1 ≤ v) {u : ℝ} (hu : scaleMin d v ≤ u)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 12 * v * u ^ (d + 2)) :
    12 * (d : ℝ) ^ 2 * 8 ^ d ≤ (u ^ (d + 1)) ^ 2 ∧ mixConst a d ≤ (u ^ (d + 1)) ^ 2
      ∧ (1 + (a + 1) / u ^ (d + 1)) ^ (d - 2) ≤ (u ^ (d + 1)) ^ 2 := by
  have hu1 : 1 ≤ u := (one_le_scaleMin d v).trans hu
  have hu0 : 0 < u := by linarith
  have hv : (1 : ℝ) ≤ v := by exact_mod_cast hv1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hR2 : (u ^ (d + 1)) ^ 2 = u ^ (2 * d + 2) := by rw [← pow_mul]; ring_nf
  have hc1 : 0 ≤ 12 * (d : ℝ) ^ 2 * 8 ^ d := by positivity
  have hc2 : 0 ≤ 32 * (d : ℝ) ^ 2 := by positivity
  have hum : u ≤ u ^ (2 * d + 2) := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ _ := pow_le_pow_right₀ hu1 (by omega)
  have hsm : scaleMin d v = 12 * (d : ℝ) ^ 2 * 8 ^ d + 32 * (d : ℝ) ^ 2 + 38 * v + 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hR2]
    calc 12 * (d : ℝ) ^ 2 * 8 ^ d ≤ u := by linarith
      _ ≤ _ := hum
  · rw [hR2]
    unfold mixConst
    have hD1 : 1 ≤ u ^ (d + 2) := one_le_pow₀ hu1
    have h1 : 1 + 2 * a + 32 * (d : ℝ) ^ 2 ≤ (1 + 32 * (d : ℝ) ^ 2 + 24 * v) * u ^ (d + 2) := by
      nlinarith
    have h2 : (1 + 32 * (d : ℝ) ^ 2 + 24 * v) * u ^ (d + 2) ≤ u * u ^ (d + 2) := by
      gcongr
      linarith
    have h3 : u * u ^ (d + 2) ≤ u ^ (2 * d + 2) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hu1 (by omega)
    linarith
  · have hR0 : 0 < u ^ (d + 1) := by positivity
    have hR1 : 1 ≤ u ^ (d + 1) := one_le_pow₀ hu1
    have hν0 : 0 ≤ 1 + (a + 1) / u ^ (d + 1) := by positivity
    have hν : 1 + (a + 1) / u ^ (d + 1) ≤ u ^ 2 := by
      have e1 : (a + 1) / u ^ (d + 1) ≤ 12 * v * u + 1 := by
        rw [div_le_iff₀ hR0]
        have : u ^ (d + 2) = u * u ^ (d + 1) := by ring
        nlinarith
      have e2 : 2 + 12 * (v : ℝ) * u ≤ u * u := by nlinarith
      nlinarith
    calc (1 + (a + 1) / u ^ (d + 1)) ^ (d - 2) ≤ (u ^ 2) ^ (d - 2) :=
          pow_le_pow_left₀ hν0 hν _
      _ = u ^ (2 * (d - 2)) := by rw [← pow_mul]
      _ ≤ u ^ (2 * d + 2) := pow_le_pow_right₀ hu1 (by omega)
      _ = _ := hR2.symm

variable {T : Host ι W n}

/-- **`∑ₑ β` at the closing scale**: for `d + 2 ≤ v`, `M ≥ c_M n^v` with `c_M > 0`, `np ≥ 1`,
`n ≥ 1`, the tail scale at `X = (12v + 2) n` and `δ ≤ n^{−A}` with `A ≥ 11d + 8`, and
`n ≥ tailConstD H d b c_M`: `∑ₑ β ≤ n^{−(d+2)}`. -/
theorem sum_betaD_le_closing [Nonempty (T.Copy H)] {d b : ℕ} (hdv : d + 2 ≤ Fintype.card V)
    {cM : ℝ} (hcM : 0 < cM) (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (q : Density) (hn : 1 ≤ (n : ℝ)) (hnp : 1 ≤ (n : ℝ) * q.p) {R wmax b' bm dI Λ ν δ : ℝ}
    (hT : TailScale q.p wmax b' Λ bm dI ν R n ((12 * (Fintype.card V : ℝ) + 2) * n) δ)
    {A : ℕ} (hA : tailExp d ≤ A) (hδ : δ ≤ ((n : ℝ) ^ A)⁻¹)
    (hK : tailConstD H d b cM ≤ n) :
    ∑ _e : ι, betaD T H q R d b wmax b' bm dI Λ ν ≤ ((n : ℝ) ^ (d + 2))⁻¹ := by
  have hb := betaD_le_tail (T := T) (H := H) (b := b) hdv hcM hM q hn hnp hT
  have hι : (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast T.card_slot_le
  have hn0 : (0 : ℝ) < n := by linarith
  set v := Fintype.card V with hv
  set K := 2 ^ H.edgeFinset.card * 2 ^ v / cM * tailPolyD v d b with hKdef
  have hK0 : 0 ≤ K := by
    have := tailPolyD_nonneg v d b; positivity
  have hδ0 := hT.delta_nonneg
  have hK' : K * (12 * (v : ℝ) + 2) ^ (10 * d + 4) ≤ n := by
    have : tailConstD H d b cM = K * (12 * (v : ℝ) + 2) ^ (10 * d + 4) := by
      unfold tailConstD; rw [hKdef, ← hv]
    rw [← this]; exact hK
  have hβ0 : 0 ≤ betaD T H q R d b wmax b' bm dI Λ ν := by
    have := hT.p_nonneg; have := hT.w_nonneg; have := hT.b'_nonneg; have := hT.occ_nonneg
    have := hT.bm_nonneg; have := hT.dI_nonneg; have := hT.one_le_nu; have := hT.one_le_R
    exact betaD_nonneg q (by linarith) d b (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  have hpowA : (n : ℝ) ^ (10 * d + 4) * (n : ℝ) ^ 2 * (n : ℝ) ^ (d + 2) ≤ (n : ℝ) ^ A := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hn (by unfold tailExp at hA; omega)
  rw [sum_const, card_univ, nsmul_eq_mul]
  calc (Fintype.card ι : ℝ) * betaD T H q R d b wmax b' bm dI Λ ν
      ≤ (n : ℝ) ^ 2 * (K * ((12 * (v : ℝ) + 2) * n) ^ (10 * d + 4) * δ * (n : ℝ)⁻¹) :=
        mul_le_mul hι hb hβ0 (by positivity)
    _ = K * (12 * (v : ℝ) + 2) ^ (10 * d + 4) * ((n : ℝ) ^ (10 * d + 4) * (n : ℝ) * δ) := by
        rw [mul_pow]
        field_simp
    _ ≤ n * ((n : ℝ) ^ (10 * d + 4) * (n : ℝ) * ((n : ℝ) ^ A)⁻¹) := by
        gcongr
    _ ≤ ((n : ℝ) ^ (d + 2))⁻¹ := by
        rw [← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ (by positivity)]
        calc (n : ℝ) * ((n : ℝ) ^ (10 * d + 4) * n) * (n : ℝ) ^ (d + 2)
            = (n : ℝ) ^ (10 * d + 4) * (n : ℝ) ^ 2 * (n : ℝ) ^ (d + 2) := by ring
          _ ≤ _ := hpowA

end Closing

section AtParameters

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **`α` at the parameters**: `alphaD` at `R = D^{(d+1)/(d+2)}` and `a = aD v n q`. -/
noncomputable def alphaPar (q : Density) (d b : ℕ) : ℝ :=
  alphaD T H q (radiusD n q d) d b (aD (Fintype.card V) n q)

/-- **`β` at the parameters** (those of `forestHyp_of_pow` at `A = tailExp d`): `wmax = vn`, the
degree tail `bd = 2n e^{−c₀ np}` with S2's constant `c₀ = cTail = 4 log 4 − 3` (not the density
constant `c`), the moment tail `bm = n^{−A}`, the interaction bound `min (4K/p) (vn)` with
`K = momentConst H c`, the occupancy `v ⌈4np⌉` and `ν = nuD`. -/
noncomputable def betaPar (q : Density) (c : ℝ) (d b : ℕ) : ℝ :=
  betaD T H q (radiusD n q d) d b ((Fintype.card V : ℝ) * n)
    (2 * n * Real.exp (-(cTail * n * q.p))) ((n : ℝ) ^ tailExp d)⁻¹
    (min (4 * (momentConst H c / q.p)) ((Fintype.card V : ℝ) * n))
    ((Fintype.card V : ℝ) * (dThr n q : ℝ)) (nuD (Fintype.card V) n q d)

variable {T H}

/-- **The query bound at degree `d` at the parameters** (the plan's S8, gap a at `A = 11d + 8`):
under the hypotheses of S2 (`forestHyp_of_pow` at `A = tailExp d`: `OverlapHyp`, `OverlapGap`,
`n ≥ 2`, `p ≤ c n^{−θ}`, `K ≤ 1/10`, the moment threshold `(v q_A)^v ≤ n^γ` and
`(A + 1) log n + log 4 ≤ np`), the planting condition of `rC_le_four_of`
(`2^{m+v+1} v^v c ≤ 1`, `mp ≤ 1/2`), every set of at most `d + 1` edges acyclic, `1 ≤ d < m`,
`d + 2 ≤ v`, `d ≤ 2b`, the scale `u = D^{1/(d+2)} ≥ scaleMin d v`, `M ≥ c_M n^v` copies with
`c_M > 0` and `n ≥ tailConstD H d b c_M`, on every finite workspace `Y`:
* `Υ = upsilonD T hE q R d b` at `R = D^{(d+1)/(d+2)}` satisfies `CompBound` with
  `αₑ = alphaPar T H q d b` and `βₑ = betaPar T H q c d b` for every queried slot;
* **the closing condition** `sup_e α_e + ∑_e β_e ≤ K_H n^{−2} D^{−d/(d+2)}` with
  `K_H = closingConstD H d b c_M + 1`. -/
theorem queryBoundD_closing [Nonempty (T.Copy H)] (hE : H.edgeFinset.Nonempty) (q : Density)
    {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) {d b : ℕ}
    (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hd1 : 1 ≤ d) (hdm : d < H.edgeFinset.card) (hdv : d + 2 ≤ Fintype.card V)
    (hdb : d ≤ 2 * b) (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
      * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (hK : momentConst H c ≤ 1 / 10)
    (hk : ((Fintype.card V * momentOrder (tailExp d) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ γ)
    (hD : (tailExp d + 1) * Real.log n + Real.log 4 ≤ n * q.p)
    (hu : scaleMin d (Fintype.card V) ≤ scaleD n q d) {cM : ℝ} (hcM : 0 < cM)
    (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hKβ : tailConstD H d b cM ≤ n) (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
        (upsilonD T hE q (radiusD n q d) d b) (fun _ => alphaPar T H q d b)
        (fun _ => betaPar T H q c d b) Y
      ∧ (⨆ _e : ι, alphaPar T H q d b) + ∑ _e : ι, betaPar T H q c d b
        ≤ (closingConstD H d b cM + 1)
          * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(d : ℝ) / ((d : ℝ) + 2))) := by
  set v := Fintype.card V with hv
  have hv1 : 1 ≤ v := by omega
  have hv1' : (1 : ℝ) ≤ v := by exact_mod_cast hv1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hp0 := q.pos
  have hp2 := q.le_half
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    linarith
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have h1 : 1 ≤ (n : ℝ) * q.p := by
    have := Real.log_nonneg hn1
    have : (0 : ℝ) ≤ (tailExp d + 1) * Real.log n := by positivity
    linarith
  have hF := forestHyp_of_pow T hE q hθ hγ hn hc0 hc1 hp hK (tailExp d) hk hD
  have hr := rC_le_four_of T H hE q hθ (by omega) hc0 hc hp hmp
  set u := scaleD n q d with hu_def
  have hu1 : 1 ≤ u := (one_le_scaleMin d v).trans hu
  have hDu : (n : ℝ) * q.p = u ^ (d + 2) := (scaleD_pow q d).symm
  have hRu : radiusD n q d = u ^ (d + 1) := radiusD_eq q d
  have hR1 : 1 ≤ radiusD n q d := by rw [hRu]; exact one_le_pow₀ hu1
  have hR0 : 0 < radiusD n q d := by linarith
  -- `a ≤ 12 v D`
  have hdT := dThr_le (n := n) (q := q) h1
  have ha0 : 0 ≤ aD v n q := by unfold aD; positivity
  have ha : aD v n q ≤ 12 * v * ((n : ℝ) * q.p) := by
    unfold aD
    have : (v : ℝ) * (dThr n q : ℝ) ≤ v * (5 * n * q.p) := by gcongr
    nlinarith
  obtain ⟨hRabs, hmix, hsc⟩ := closing_conds hd1 hv1 hu ha0 (by rw [← hDu]; exact ha)
  rw [← hRu] at hRabs hmix
  have hνeq : nuD v n q d = 1 + (aD v n q + 1) / u ^ (d + 1) := by rw [nuD, hRu]
  rw [← hνeq, ← hRu] at hsc
  -- the comparison criterion
  have hcb := compBound_upsilonD hF hac hdm (by omega) hdb hr hn1
    (le_mul_of_one_le_left hn0.le hv1') hR1 hRabs hmix le_rfl hsc Y
  refine ⟨hcb, ?_⟩
  -- the closing condition
  have := Host.nonempty_slot (T := T) hE
  rw [ciSup_const]
  have hα : alphaPar T H q d b ≤ closingConstD H d b cM * (((n : ℝ) ^ 2)⁻¹ * (u ^ d)⁻¹) :=
    alphaD_le_closing hdv hcM hM q hu1 hDu hRu ha0 ha
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hX1 : (1 : ℝ) ≤ (12 * (v : ℝ) + 2) * n :=
    one_le_mul_of_one_le_of_one_le (by linarith) hn1
  have hvn : (v : ℝ) * n ≤ (12 * (v : ℝ) + 2) * n :=
    mul_le_mul_of_nonneg_right (by linarith) hn0.le
  have h6 : 12 * (v : ℝ) * ((n : ℝ) * q.p) ≤ 6 * v * n := by
    calc 12 * (v : ℝ) * ((n : ℝ) * q.p) ≤ 12 * (v : ℝ) * ((n : ℝ) * (1 / 2)) := by gcongr
      _ = 6 * v * n := by ring
  have h7 : 6 * (v : ℝ) * n + 2 * n ≤ (12 * (v : ℝ) + 2) * n := by
    have : 6 * (v : ℝ) * n ≤ 12 * (v : ℝ) * n := by
      have : (0 : ℝ) ≤ 6 * (v : ℝ) * n := by positivity
      linarith
    linarith
  have hnpn : (n : ℝ) * q.p ≤ n := mul_le_of_le_one_right hn0.le (by linarith)
  have hnX : (n : ℝ) ≤ (12 * (v : ℝ) + 2) * n := le_mul_of_one_le_left hn0.le (by linarith)
  have hK0 : 0 ≤ momentConst H c := by unfold momentConst; positivity
  have hTS : TailScale q.p ((v : ℝ) * n) (2 * n * Real.exp (-(cTail * n * q.p)))
      ((v : ℝ) * (dThr n q : ℝ)) ((n : ℝ) ^ tailExp d)⁻¹
      (min (4 * (momentConst H c / q.p)) ((v : ℝ) * n)) (nuD v n q d) (radiusD n q d) n
      ((12 * (v : ℝ) + 2) * n) ((n : ℝ) ^ tailExp d)⁻¹ := {
    one_le := hX1
    p_nonneg := hp0.le
    p_le := by linarith
    w_nonneg := by positivity
    w_le := hvn
    occ_nonneg := by positivity
    a_le := by
      change aD v n q ≤ _
      have : (0 : ℝ) ≤ 2 * n := by positivity
      linarith
    dI_nonneg := le_min (by positivity) (by positivity)
    dI_le := (min_le_right _ _).trans hvn
    one_le_nu := by
      unfold nuD
      have : 0 ≤ (aD v n q + 1) / radiusD n q d := by positivity
      linarith
    nu_le := by
      unfold nuD
      have : (aD v n q + 1) / radiusD n q d ≤ aD v n q + 1 := div_le_self (by positivity) hR1
      linarith
    one_le_R := hR1
    R_le := by
      rw [hRu]
      calc u ^ (d + 1) ≤ u ^ (d + 2) := pow_le_pow_right₀ hu1 (by omega)
        _ = (n : ℝ) * q.p := hDu.symm
        _ ≤ n := hnpn
        _ ≤ _ := hnX
    n_le := hnX
    b'_nonneg := by positivity
    b'_le := (two_mul_exp_le_of_log_le (tailExp d) (by omega) hD).trans
      (half_le_self (by positivity))
    bm_nonneg := by positivity
    bm_le := le_rfl }
  have hβ : ∑ _e : ι, betaPar T H q c d b ≤ ((n : ℝ) ^ (d + 2))⁻¹ :=
    sum_betaD_le_closing hdv hcM hM q hn1 h1 hTS le_rfl le_rfl hKβ
  have hun : u ≤ n := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (d + 2) := pow_le_pow_right₀ hu1 (by omega)
      _ = (n : ℝ) * q.p := hDu.symm
      _ ≤ n := hnpn
  have hβ' : ((n : ℝ) ^ (d + 2))⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ * (u ^ d)⁻¹ := by
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    calc (n : ℝ) ^ 2 * u ^ d ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ d := by
          have : 0 ≤ u := by linarith
          gcongr
      _ = (n : ℝ) ^ (d + 2) := by ring
  rw [rpow_neg_eq_scaleD q d (by linarith), ← hu_def]
  calc _ ≤ closingConstD H d b cM * (((n : ℝ) ^ 2)⁻¹ * (u ^ d)⁻¹)
        + ((n : ℝ) ^ 2)⁻¹ * (u ^ d)⁻¹ := add_le_add hα (hβ.trans hβ')
    _ = _ := by ring

end AtParameters

end QuantumQueryProblems.FourCycle.Subgraph
