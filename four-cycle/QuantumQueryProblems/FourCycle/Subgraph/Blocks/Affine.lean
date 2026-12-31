import QuantumQueryProblems.FourCycle.Subgraph.Finder
import QuantumQueryProblems.FourCycle.Subgraph.TwoSlot

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Block transfer: the affine estimate (A2, steps 1–3)

Milestone A2 of `four-cycle/BLOCK_TRANSFER_PLAN.md` (section 5), the part that holds on every
host: the comparison map of degree one with one resolvent, and the query bound `CompBound` for it
with explicit coefficients. It is the generalization of the `19/18` analysis of `Lower`
(`Lower.QueryBound`, `Lower.RectangleSums`, `Lower.StarAverages`, `Lower.QueryError`) from
rectangles to the copies of any pattern `H` (`v` vertices, `m ≥ 2` edges) in any host
`T : Host ι W n`, built on S1 (`Subgraph.Local` at `d = 1`), S2 (`Quadratic.InteractionBound` for
the star weights), S3 (`Subgraph.TwoSlot`, (11) at `k = 1`) and the S5 finder (`stackMap`).
`Subgraph.Blocks.Uniform` fixes the parameters on the complete host.

**Notation.** `μ = negDist`, `ν_C = posDist C`, `Dᵢ` the conditional differences of `μ`,
`p = q.p`, `Qₑ` the phase of the query `e`, `Kₑ = [Dₑ, Qₑ]` (`recordComm`). For a set `U` of host
vertices, `B_U = ∑_j vertWeight U j · Dⱼ` is the sum of the star operators of the vertices of
`U` and `F_U = (I + B_U/R)⁻¹` (`vertRes`); for a copy `C`, `F_C = F_{V(C)}` with `V(C)` its
vertex set (`T.verts C`), and `F_w = F_{{w}}` for a vertex `w`.

## The comparison map

`Φ_C = P_C F_C` (`affMap`) with `P_C = localMap C 1`, the local map of degree one
(`P_C f = f_∅ + ∑_{i ∈ C} ∂_i f`), and `Υ = stackMap Φ` (`affUpsilon`). It maps `|μ⟩` to `|ν⟩`
(`affUpsilon_mulVec_ket`), since `F_C|μ⟩ = |μ⟩` and `P_C|μ⟩ = |ν_C⟩` for `1 < m`.

## The estimates (each on every finite workspace)

Fix a query `e` and a joint vector `f`, and write `g_C = (Q⁺ₑΦ_C − Φ_CQₑ) f`. Then
`g_C = (Q⁺ₑP_C − P_CQₑ) F_C f + P_C [Qₑ, F_C] f` (`phaseComm_mul_eq`) and, by the library's
`phaseOp_comm_resolvent`, `[Qₑ, F_C] = (w_C(e)/R) F_C Kₑ F_C` with `w_C(e) ≤ 2` the number of
endpoints of `e` in `V(C)`; `‖[Qₑ, F_C] f‖² ≤ 16p/R² ‖f‖²` (`jNormSq_phase_vertRes_le`).

* **The local map at degree one** (`jNormSq_localMap_one_mul_le`,
  `jNormSq_localMap_one_mul_le_div`): with `r_C ≤ 4`,
  `‖P_C g‖² ≤ 4(m + 1)(‖g‖² + p⁻¹ ∑_{i ∈ C} ‖Dᵢ g‖²) ≤ 4(m + 1)² p⁻¹ ‖g‖²`, from S1's
  `jNormSq_localMap_mul_le` (Cauchy–Schwarz over the `m + 1` sets `S ⊆ C` with `|S| ≤ 1` and (5)
  of the notes).
* **`e ∈ C`** (`jNormSq_phaseComm_affMap_of_mem`): by (16) of the notes at `d = 1`
  (`jNormSq_phaseComm_localMap_mul_le`) and the operator form above,
  `‖g_C‖² ≤ (32m/p) ∑_{i ∈ C ∖ e} ‖Dᵢ F_C f‖² + (128(m + 1)²/R²) ‖f‖²`.
* **`e ∉ C`** (`jNormSq_phaseComm_affMap_of_not_mem`): the first term vanishes
  (`phaseComm_localMap_of_not_mem`), and `g_C = P_C q_C` with `q_C = (w/R) F_C Kₑ F_C f`. For
  `i ∈ C` (so `i ≠ e`), Lemma 4.6 (`CondBern.lemma_4_6`, the move estimate) on `Kₑ F_C f`,
  `Dᵢ Kₑ = Kₑ Dᵢ + [Dᵢ, Kₑ]`, `‖Kₑ‖² ≤ 4p`, `‖[Dᵢ, Kₑ]‖² ≤ 4p²` and `‖Kₑ h‖∞² ≤ 4‖h‖∞²` give
  `‖Dᵢ q_C‖² ≤ (4/R²)(32p ‖Dᵢ F_C f‖² + 36p² ‖f‖² + 256 p² w²_max b ‖f‖∞²)`
  (`jNormSq_condDiff_q_le`), hence
  `‖g_C‖² ≤ (640m(m + 1)p/R²) ‖f‖² + (512(m + 1)/R²) ∑_{i ∈ C} ‖Dᵢ F_C f‖²
    + 4096 m(m + 1) w²_max b ‖f‖∞²`.
  If `e` has no endpoint in `V(C)`, then `w_C(e) = 0` and `g_C = 0`
  (`phaseComm_affMap_eq_zero`).
* **Move and order** (`jNormSq_condDiff_vertRes_le`): for `w ∈ U`,
  `‖Dᵢ F_U f‖² ≤ 4 Re⟨Dᵢ f, F_w Dᵢ f⟩ + (p/R) ‖f‖² + (64p² w²_max b/R²) ‖f‖∞²`: Lemma 4.6 with
  the interaction bound of the stars of `U`, then `F_U² ⪯ F_U ⪯ F_w` since `B_{{w}} ⪯ B_U`
  (the paper's (order)).
* **Block** (`sum_star_jInner_le`): `S_w(f) = ∑_{j ∈ star w} Re⟨Dⱼ f, F_w Dⱼ f⟩ ≤
  3R ‖f‖² + (16 p² w³_max b/R²) ‖f‖∞²`, S3's (11) at `k = 1` for `U = {w}`
  (`sum_re_jInner_condDiff_resolvent_le` with `vertWeight_singleton`), in place of `starAvg_block`.

The hypotheses are the interaction bounds `InteractionBound (subCB) (vertWeight U) wmax G b d` for
the vertex sets `U` used (`V(C)` and the singletons), and `r_C ≤ 4`; S2 and A1 supply both at the
parameters of `Subgraph.Blocks.Uniform`.
-/

open QuantumQueryComplexity Finset
open scoped Matrix MatrixOrder ComplexOrder

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open Host

/-! ## Helpers -/

section Helpers

/-- **The query commutator of a product**: `Q⁺ (P F) − (P F) Q = (Q⁺ P − P Q) F + P (Q F − F Q)`. -/
theorem phaseComm_mul_eq {κ Y X : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]
    (readY : Y → κ → Bool) (readX : X → κ → Bool) (P : Matrix Y X ℂ) (F : Matrix X X ℂ) (e : κ) :
    phaseComm readY readX (P * F) e
      = phaseComm readY readX P e * F
        + P * (readPhase readX e * F - F * readPhase readX e) := by
  simp only [phaseComm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- The sets of at most one element of `C` are among `∅` and the singletons. -/
private theorem filter_card_le_one_subset {α : Type*} [DecidableEq α] (C : Finset α) :
    C.powerset.filter (fun S => S.card ≤ 1) ⊆ C.powersetCard 0 ∪ C.powersetCard 1 := by
  intro S hS
  rw [mem_filter, mem_powerset] at hS
  rw [mem_union, mem_powersetCard, mem_powersetCard]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS.2 with h | h
  · exact Or.inl ⟨hS.1, h⟩
  · exact Or.inr ⟨hS.1, h⟩

/-- There are at most `|C| + 1` sets of at most one element of `C`. -/
theorem card_filter_card_le_one_le {α : Type*} [DecidableEq α] (C : Finset α) :
    (C.powerset.filter (fun S => S.card ≤ 1)).card ≤ C.card + 1 := by
  calc (C.powerset.filter (fun S => S.card ≤ 1)).card
      ≤ (C.powersetCard 0 ∪ C.powersetCard 1).card := card_le_card (filter_card_le_one_subset C)
    _ ≤ (C.powersetCard 0).card + (C.powersetCard 1).card := card_union_le _ _
    _ = C.card + 1 := by rw [card_powersetCard, card_powersetCard]; simp [add_comm]

/-- A nonnegative sum over the sets of at most one element of `C` is at most the term of `∅` plus
the terms of the singletons. -/
theorem sum_filter_card_le_one_le {α : Type*} [DecidableEq α] (C : Finset α)
    (φ : Finset α → ℝ) (hφ : ∀ S, 0 ≤ φ S) :
    ∑ S ∈ C.powerset.filter (fun S => S.card ≤ 1), φ S ≤ φ ∅ + ∑ i ∈ C, φ {i} := by
  calc ∑ S ∈ C.powerset.filter (fun S => S.card ≤ 1), φ S
      ≤ ∑ S ∈ C.powersetCard 0 ∪ C.powersetCard 1, φ S :=
        sum_le_sum_of_subset_of_nonneg (filter_card_le_one_subset C) fun S _ _ => hφ S
    _ ≤ ∑ S ∈ C.powersetCard 0, φ S + ∑ S ∈ C.powersetCard 1, φ S := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun S _ => hφ S)
    _ = φ ∅ + ∑ i ∈ C, φ {i} := by
        rw [powersetCard_zero, sum_singleton, powersetCard_one, sum_map]
        rfl

end Helpers

/-! ## The comparison map -/

section Map

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]
  (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-- **The resolvent of the stars of a vertex set** `U`: `F_U = (I + B_U/R)⁻¹` with
`B_U = ∑_j vertWeight U j · Dⱼ`. -/
noncomputable def vertRes (R : ℝ) (U : Finset W) :
    Matrix (negDist T H hE q).Supp (negDist T H hE q).Supp ℂ :=
  resolvent R ((negDist T H hE q).varOp (T.vertWeight U))

/-- **The affine comparison map of a copy** `Φ_C = P_C F_C`, with the local map of degree one and
the resolvent of the stars of the vertices of `C`. -/
noncomputable def affMap (R : ℝ) (C : T.Copy H) :
    Matrix (posDist T H hE q C).Supp (negDist T H hE q).Supp ℂ :=
  localMap T H hE q C 1 * vertRes T H hE q R (T.verts C.1)

/-- **The affine comparison map** `Υ = (Φ_C)_C` stacked over the copies. -/
noncomputable def affUpsilon [Nonempty (T.Copy H)] (R : ℝ) :
    Matrix (posMix T H hE q).Supp (negDist T H hE q).Supp ℂ :=
  stackMap T H hE q (affMap T H hE q R)

variable {T H hE q}

/-- The phase of a query on the negative input register is the library's `phaseOp`. -/
theorem readPhase_eq_phaseOp (e : ι) :
    readPhase (fun x : (negDist T H hE q).Supp => x.1) e = (negDist T H hE q).phaseOp e :=
  rfl

theorem vertRes_mulVec_ket {R : ℝ} (hR : 0 < R) (U : Finset W) :
    vertRes T H hE q R U *ᵥ (negDist T H hE q).ket = (negDist T H hE q).ket :=
  FinDist.resolvent_varOp_mulVec_ket hR (T.vertWeight_nonneg U)

/-- **Constant preservation** (`hΥ` of the finder): `Υ|μ⟩ = |ν⟩` for `R > 0` and `m ≥ 2`. -/
theorem affUpsilon_mulVec_ket [Nonempty (T.Copy H)] (hm : 2 ≤ H.edgeFinset.card) {R : ℝ}
    (hR : 0 < R) :
    affUpsilon T H hE q R *ᵥ (negDist T H hE q).ket = (posMix T H hE q).ket := by
  have h := stackMap_localMap_mulVec_ket T H hE q (d := 1) (by omega)
    (fun C => vertRes T H hE q R (T.verts C.1)) (fun C => vertRes_mulVec_ket hR _) 1
  simp only [pow_one] at h
  exact h

/-! ## Operator bounds -/

/-- `F_U` contracts the Hilbert norm. -/
theorem jNormSq_vertRes_mul_le {R : ℝ} (hR : 0 < R) (U : Finset W)
    (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (vertRes T H hE q R U * f) ≤ jNormSq f :=
  FinDist.jNormSq_resolvent_mul_le hR (T.vertWeight_nonneg U) f

/-- `F_U` contracts the infinity norm. -/
theorem infNormSq_vertRes_mul_le {R : ℝ} (hR : 0 < R) (U : Finset W)
    (f : JVec (negDist T H hE q).Supp A) :
    (negDist T H hE q).infNormSq (vertRes T H hE q R U * f) ≤ (negDist T H hE q).infNormSq f :=
  FinDist.infNormSq_resolvent_mul_le hR (T.vertWeight_nonneg U) f

/-- The iterated differences contract the Hilbert norm. -/
theorem jNormSq_condDiffs_mul_le (L : List ι) (g : JVec (negDist T H hE q).Supp A) :
    jNormSq (condDiffs T H hE q L * g) ≤ jNormSq g := by
  induction L with
  | nil => rw [condDiffs_nil, Matrix.one_mul]
  | cons i L ih =>
    rw [condDiffs_cons, Matrix.mul_assoc]
    exact ((negDist T H hE q).jNormSq_condDiff_mul_le i _).trans ih

/-- `‖Kₑ f‖² ≤ 4p ‖f‖²`. -/
theorem jNormSq_recordComm_le' (e : ι) (f : JVec (negDist T H hE q).Supp A) :
    jNormSq ((negDist T H hE q).recordComm e * f) ≤ 4 * q.p * jNormSq f :=
  jNormSq_mul_le_smul ((subCB T H hE q).recordComm_sq_le e) f

/-- `‖[Dᵢ, Kₑ] f‖² ≤ 4p² ‖f‖²` for `i ≠ e`. -/
theorem jNormSq_condDiff_recordComm_le' {i e : ι} (hie : i ≠ e)
    (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (((negDist T H hE q).condDiff i * (negDist T H hE q).recordComm e
        - (negDist T H hE q).recordComm e * (negDist T H hE q).condDiff i) * f)
      ≤ 4 * q.p ^ 2 * jNormSq f :=
  jNormSq_mul_le_smul ((subCB T H hE q).condDiff_comm_recordComm_sq_le hie) f

/-- `‖[Qₑ, F_U] f‖² ≤ 16p/R² ‖f‖²`, since a slot has at most two endpoints in `U`. -/
theorem jNormSq_phase_vertRes_le {R : ℝ} (hR : 0 < R) (U : Finset W) (e : ι)
    (f : JVec (negDist T H hE q).Supp A) :
    jNormSq ((readPhase (fun x : (negDist T H hE q).Supp => x.1) e * vertRes T H hE q R U
        - vertRes T H hE q R U * readPhase (fun x : (negDist T H hE q).Supp => x.1) e) * f)
      ≤ 16 * q.p / R ^ 2 * jNormSq f := by
  have h := jNormSq_mul_le_smul
    ((subCB T H hE q).phaseOp_comm_resolvent_sq_le hR (T.vertWeight_nonneg U) e) f
  have hw := T.vertWeight_le_two U e
  have hw0 := T.vertWeight_nonneg U e
  have hp := q.pos
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (jNormSq_nonneg f))
  change 4 * T.vertWeight U e ^ 2 * q.p / R ^ 2 ≤ 16 * q.p / R ^ 2
  gcongr
  nlinarith

/-- **The local map of degree one**: with `r_C ≤ 4`,
`‖P_C g‖² ≤ 4(m + 1)(‖g‖² + p⁻¹ ∑_{i ∈ C} ‖Dᵢ g‖²)`. -/
theorem jNormSq_localMap_one_mul_le (hm : 2 ≤ H.edgeFinset.card) (C : T.Copy H)
    (hr : rC T H hE q C ≤ 4) (g : JVec (negDist T H hE q).Supp A) :
    jNormSq (localMap T H hE q C 1 * g)
      ≤ 4 * ((H.edgeFinset.card : ℝ) + 1)
        * (jNormSq g + 1 / q.p * ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i * g)) := by
  have hp := q.pos
  have hr0 := (rC_pos T H hE q C).le
  have h := jNormSq_localMap_mul_le T H hE q C (d := 1) (by omega) (fun S => S.toList)
    (fun S _ => ⟨S.nodup_toList, S.toList_toFinset⟩) g
  have hcard : ((C.1.powerset.filter fun S => S.card ≤ 1).card : ℝ)
      ≤ (H.edgeFinset.card : ℝ) + 1 := by
    have := card_filter_card_le_one_le C.1
    rw [card_of_mem_slotCopies C.2] at this
    exact_mod_cast this
  have hsum := sum_filter_card_le_one_le C.1
    (fun S => rC T H hE q C / q.p ^ S.card * jNormSq (condDiffs T H hE q S.toList * g))
    (fun S => mul_nonneg (div_nonneg hr0 (pow_nonneg hp.le _)) (jNormSq_nonneg _))
  simp only [card_empty, pow_zero, div_one, toList_empty, condDiffs_nil, Matrix.one_mul,
    card_singleton, pow_one, toList_singleton, condDiffs_cons, Matrix.mul_one] at hsum
  have hS0 : 0 ≤ ∑ S ∈ C.1.powerset.filter (fun S => S.card ≤ 1),
      rC T H hE q C / q.p ^ S.card * jNormSq (condDiffs T H hE q S.toList * g) :=
    sum_nonneg fun S _ => mul_nonneg (div_nonneg hr0 (pow_nonneg hp.le _)) (jNormSq_nonneg _)
  have hD0 : 0 ≤ ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i * g) :=
    sum_nonneg fun i _ => jNormSq_nonneg _
  have hb : rC T H hE q C * jNormSq g
        + ∑ i ∈ C.1, rC T H hE q C / q.p * jNormSq ((negDist T H hE q).condDiff i * g)
      ≤ 4 * (jNormSq g + 1 / q.p * ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i * g)) := by
    rw [← mul_sum, mul_add, div_eq_mul_one_div, mul_assoc]
    have h1 : rC T H hE q C * jNormSq g ≤ 4 * jNormSq g :=
      mul_le_mul_of_nonneg_right hr (jNormSq_nonneg g)
    have h2 : rC T H hE q C * (1 / q.p * ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i * g))
        ≤ 4 * (1 / q.p * ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i * g)) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    linarith
  calc jNormSq (localMap T H hE q C 1 * g)
      ≤ ((C.1.powerset.filter fun S => S.card ≤ 1).card : ℝ)
          * ∑ S ∈ C.1.powerset.filter (fun S => S.card ≤ 1),
            rC T H hE q C / q.p ^ S.card * jNormSq (condDiffs T H hE q S.toList * g) := h
    _ ≤ ((H.edgeFinset.card : ℝ) + 1)
          * (4 * (jNormSq g + 1 / q.p * ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i * g))) :=
        mul_le_mul hcard (hsum.trans hb) hS0 (by positivity)
    _ = _ := by ring

/-- **The local map of degree one in operator form**: `‖P_C g‖² ≤ 4(m + 1)² p⁻¹ ‖g‖²`. -/
theorem jNormSq_localMap_one_mul_le_div (hm : 2 ≤ H.edgeFinset.card) (C : T.Copy H)
    (hr : rC T H hE q C ≤ 4) (g : JVec (negDist T H hE q).Supp A) :
    jNormSq (localMap T H hE q C 1 * g)
      ≤ 4 * ((H.edgeFinset.card : ℝ) + 1) ^ 2 / q.p * jNormSq g := by
  have hp := q.pos
  have hp1 : q.p ≤ 1 := q.le_half.trans (by norm_num)
  have h := jNormSq_localMap_one_mul_le hm C hr g
  have hsum : ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i * g)
      ≤ H.edgeFinset.card * jNormSq g := by
    calc ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i * g) ≤ ∑ _i ∈ C.1, jNormSq g :=
          sum_le_sum fun i _ => (negDist T H hE q).jNormSq_condDiff_mul_le i g
      _ = _ := by rw [sum_const, card_of_mem_slotCopies C.2, nsmul_eq_mul]
  have hg := jNormSq_nonneg g
  have hm0 : (0 : ℝ) ≤ H.edgeFinset.card := Nat.cast_nonneg _
  have key : jNormSq g + 1 / q.p * ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i * g)
      ≤ ((H.edgeFinset.card : ℝ) + 1) / q.p * jNormSq g := by
    have e1 : 1 / q.p * ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i * g)
        ≤ 1 / q.p * (H.edgeFinset.card * jNormSq g) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have e2 : jNormSq g ≤ 1 / q.p * jNormSq g := by
      rw [one_div, le_inv_mul_iff₀ hp]
      nlinarith
    have e3 : ((H.edgeFinset.card : ℝ) + 1) / q.p * jNormSq g
        = 1 / q.p * jNormSq g + 1 / q.p * (H.edgeFinset.card * jNormSq g) := by ring
    linarith
  calc jNormSq (localMap T H hE q C 1 * g)
      ≤ 4 * ((H.edgeFinset.card : ℝ) + 1)
        * (jNormSq g + 1 / q.p * ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i * g)) := h
    _ ≤ 4 * ((H.edgeFinset.card : ℝ) + 1) * (((H.edgeFinset.card : ℝ) + 1) / q.p * jNormSq g) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-! ## One copy -/

/-- **A copy containing the query** (`e ∈ C`):
`‖g_C‖² ≤ (32m/p) ∑_{i ∈ C ∖ e} ‖Dᵢ F_C f‖² + (128(m + 1)²/R²) ‖f‖²`. -/
theorem jNormSq_phaseComm_affMap_of_mem (hm : 2 ≤ H.edgeFinset.card) {R : ℝ} (hR : 0 < R)
    (C : T.Copy H) (hr : rC T H hE q C ≤ 4) {e : ι} (he : e ∈ C.1)
    (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
        (fun x : (negDist T H hE q).Supp => x.1) (affMap T H hE q R C) e * f)
      ≤ 32 * H.edgeFinset.card / q.p * ∑ i ∈ C.1.erase e,
          jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R (T.verts C.1) * f))
        + 128 * ((H.edgeFinset.card : ℝ) + 1) ^ 2 / R ^ 2 * jNormSq f := by
  have hp := q.pos
  rw [affMap, phaseComm_mul_eq, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  refine (Quadratic.jNormSq_add_le_two _ _).trans ?_
  have h1 := jNormSq_phaseComm_localMap_mul_le T H hE q C 1 he (fun S => S.toList)
    (fun S _ => ⟨S.nodup_toList, S.toList_toFinset⟩) (vertRes T H hE q R (T.verts C.1) * f)
  rw [powersetCard_one, sum_map] at h1
  simp only [Function.Embedding.coeFn_mk, toList_singleton, condDiffs_cons, condDiffs_nil,
    Matrix.mul_one, Nat.choose_one_right, pow_one] at h1
  have h2 := jNormSq_localMap_one_mul_le_div hm C hr
    ((readPhase (fun x : (negDist T H hE q).Supp => x.1) e * vertRes T H hE q R (T.verts C.1)
      - vertRes T H hE q R (T.verts C.1)
        * readPhase (fun x : (negDist T H hE q).Supp => x.1) e) * f)
  have h3 := jNormSq_phase_vertRes_le hR (T.verts C.1) e f
  have hm1 : ((H.edgeFinset.card - 1 : ℕ) : ℝ) ≤ H.edgeFinset.card := by
    exact_mod_cast Nat.sub_le _ _
  set S := ∑ i ∈ C.1.erase e,
    jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R (T.verts C.1) * f))
  have hS : 0 ≤ S := sum_nonneg fun i _ => jNormSq_nonneg _
  have hr0 := (rC_pos T H hE q C).le
  have e1 : 4 * ((H.edgeFinset.card - 1 : ℕ) : ℝ) * (rC T H hE q C / q.p) * S
      ≤ 16 * H.edgeFinset.card / q.p * S := by
    have : 4 * ((H.edgeFinset.card - 1 : ℕ) : ℝ) * (rC T H hE q C / q.p)
        ≤ 16 * H.edgeFinset.card / q.p := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hp]
      have := mul_le_mul hm1 hr hr0 (Nat.cast_nonneg _)
      nlinarith
    exact mul_le_mul_of_nonneg_right this hS
  have e2 : 4 * ((H.edgeFinset.card : ℝ) + 1) ^ 2 / q.p * (16 * q.p / R ^ 2 * jNormSq f)
      = 64 * ((H.edgeFinset.card : ℝ) + 1) ^ 2 / R ^ 2 * jNormSq f := by
    field_simp
    ring
  have e3 := mul_le_mul_of_nonneg_left h3 (by positivity :
    (0 : ℝ) ≤ 4 * ((H.edgeFinset.card : ℝ) + 1) ^ 2 / q.p)
  calc _ ≤ 2 * (16 * H.edgeFinset.card / q.p * S)
        + 2 * (64 * ((H.edgeFinset.card : ℝ) + 1) ^ 2 / R ^ 2 * jNormSq f) :=
        add_le_add (mul_le_mul_of_nonneg_left (h1.trans e1) (by norm_num))
          (mul_le_mul_of_nonneg_left (h2.trans (e3.trans e2.le)) (by norm_num))
    _ = _ := by ring

/-- **The commutator term off the copy**: for `i ≠ e`, with `q_C = [Qₑ, F_U] f`,
`‖Dᵢ q_C‖² ≤ (4/R²)(32p ‖Dᵢ F_U f‖² + 36p² ‖f‖² + 256 p² w²_max b ‖f‖∞²)`. -/
theorem jNormSq_condDiff_q_le {U : Finset W} {wmax : ℝ} {G : (ι → Bool) → Prop}
    [DecidablePred G] {b d : ℝ}
    (hI : Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) wmax G b d) {R : ℝ}
    (hR : 1 ≤ R) {i e : ι} (hie : i ≠ e) (f : JVec (negDist T H hE q).Supp A) :
    jNormSq ((negDist T H hE q).condDiff i
        * ((readPhase (fun x : (negDist T H hE q).Supp => x.1) e * vertRes T H hE q R U
          - vertRes T H hE q R U * readPhase (fun x : (negDist T H hE q).Supp => x.1) e) * f))
      ≤ 4 / R ^ 2 * (32 * q.p * jNormSq ((negDist T H hE q).condDiff i
            * (vertRes T H hE q R U * f))
          + 36 * q.p ^ 2 * jNormSq f
          + 256 * q.p ^ 2 * wmax ^ 2 * b * (negDist T H hE q).infNormSq f) := by
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hb0 := hI.b_nonneg
  have hW0 := hI.wmax_nonneg
  have hcomm : readPhase (fun x : (negDist T H hE q).Supp => x.1) e * vertRes T H hE q R U
        - vertRes T H hE q R U * readPhase (fun x : (negDist T H hE q).Supp => x.1) e
      = ((T.vertWeight U e / R : ℝ) : ℂ) • (vertRes T H hE q R U
          * (negDist T H hE q).recordComm e * vertRes T H hE q R U) := by
    rw [readPhase_eq_phaseOp]
    exact (negDist T H hE q).phaseOp_comm_resolvent hR0 (T.vertWeight_nonneg U) e
  rw [hcomm, Matrix.smul_mul, Matrix.mul_smul, jNormSq_smul, Complex.normSq_ofReal,
    Matrix.mul_assoc, Matrix.mul_assoc]
  -- the move estimate on `Kₑ F f`
  have hmove : jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R U
        * ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f))))
      ≤ 4 * jNormSq (vertRes T H hE q R U * ((negDist T H hE q).condDiff i
          * ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f))))
        + q.p / R * jNormSq ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f))
        + 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (negDist T H hE q).infNormSq
            ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f)) :=
    (subCB T H hE q).lemma_4_6 (T.vertWeight U) hI.weight_nonneg hI.sum_weight_le
      i G hI.prob_le (hI.interact_le i) hI.d_nonneg hI.d_le hI.p_mul_d_le hR _
  have hZ := jNormSq_vertRes_mul_le hR0 U ((negDist T H hE q).condDiff i
    * ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f)))
  have hsplit : (negDist T H hE q).condDiff i
        * ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f))
      = (negDist T H hE q).recordComm e
          * ((negDist T H hE q).condDiff i * (vertRes T H hE q R U * f))
        + ((negDist T H hE q).condDiff i * (negDist T H hE q).recordComm e
          - (negDist T H hE q).recordComm e * (negDist T H hE q).condDiff i)
          * (vertRes T H hE q R U * f) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  have hW : jNormSq ((negDist T H hE q).condDiff i
        * ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f)))
      ≤ 2 * (4 * q.p * jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R U * f)))
        + 2 * (4 * q.p ^ 2 * jNormSq f) := by
    rw [hsplit]
    refine (Quadratic.jNormSq_add_le_two _ _).trans ?_
    have h3 := jNormSq_recordComm_le' (T := T) (H := H) (hE := hE) (q := q) e
      ((negDist T H hE q).condDiff i * (vertRes T H hE q R U * f))
    have h4 := jNormSq_condDiff_recordComm_le' (T := T) (H := H) (hE := hE) (q := q) hie
      (vertRes T H hE q R U * f)
    have h5 := jNormSq_vertRes_mul_le hR0 U f
    have h6 : 4 * q.p ^ 2 * jNormSq (vertRes T H hE q R U * f) ≤ 4 * q.p ^ 2 * jNormSq f :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    linarith
  have hH : jNormSq ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f))
      ≤ 4 * q.p * jNormSq f :=
    (jNormSq_recordComm_le' e _).trans
      (mul_le_mul_of_nonneg_left (jNormSq_vertRes_mul_le hR0 U f) (by positivity))
  have hHi : (negDist T H hE q).infNormSq
        ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f))
      ≤ 4 * (negDist T H hE q).infNormSq f :=
    ((subCB T H hE q).infNormSq_recordComm_mul_le e _).trans
      (mul_le_mul_of_nonneg_left (infNormSq_vertRes_mul_le hR0 U f) (by norm_num))
  have hw2 : (T.vertWeight U e / R) * (T.vertWeight U e / R) ≤ 4 / R ^ 2 := by
    have hw := T.vertWeight_le_two U e
    have hw0 := T.vertWeight_nonneg U e
    rw [div_mul_div_comm, ← sq R, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hN := jNormSq_nonneg f
  have hI0 := (negDist T H hE q).infNormSq_nonneg f
  have hX := jNormSq_nonneg ((negDist T H hE q).condDiff i * (vertRes T H hE q R U * f))
  have hpR : q.p / R * (4 * q.p * jNormSq f) ≤ 4 * q.p ^ 2 * jNormSq f := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg q.p) hN) (sub_nonneg.mpr hR)]
  have hiR : 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (negDist T H hE q).infNormSq
        ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f))
      ≤ 256 * q.p ^ 2 * wmax ^ 2 * b * (negDist T H hE q).infNormSq f := by
    have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
    calc 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (negDist T H hE q).infNormSq
          ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f))
        ≤ 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (4 * (negDist T H hE q).infNormSq f) :=
          mul_le_mul_of_nonneg_left hHi (by positivity)
      _ ≤ 64 * q.p ^ 2 * wmax ^ 2 * b * (4 * (negDist T H hE q).infNormSq f) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) hR2) (by positivity)
      _ = _ := by ring
  have hpH : q.p / R * jNormSq ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f))
      ≤ q.p / R * (4 * q.p * jNormSq f) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have hY : jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R U
        * ((negDist T H hE q).recordComm e * (vertRes T H hE q R U * f))))
      ≤ 32 * q.p * jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R U * f))
        + 36 * q.p ^ 2 * jNormSq f
        + 256 * q.p ^ 2 * wmax ^ 2 * b * (negDist T H hE q).infNormSq f := by
    linarith
  exact mul_le_mul hw2 hY (jNormSq_nonneg _) (by positivity)

/-- **A copy not containing the query** (`e ∉ C`): with the interaction bound of the stars of
`V(C)`, `‖g_C‖² ≤ (640m(m + 1)p/R²) ‖f‖² + (512(m + 1)/R²) ∑_{i ∈ C} ‖Dᵢ F_C f‖²
+ 4096 m(m + 1) w²_max b ‖f‖∞²`. -/
theorem jNormSq_phaseComm_affMap_of_not_mem (hm : 2 ≤ H.edgeFinset.card) {wmax : ℝ}
    {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ} (C : T.Copy H)
    (hI : Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight (T.verts C.1)) wmax G b d)
    (hr : rC T H hE q C ≤ 4) {R : ℝ} (hR : 1 ≤ R) {e : ι} (he : e ∉ C.1)
    (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
        (fun x : (negDist T H hE q).Supp => x.1) (affMap T H hE q R C) e * f)
      ≤ 640 * H.edgeFinset.card * ((H.edgeFinset.card : ℝ) + 1) * q.p / R ^ 2 * jNormSq f
        + 512 * ((H.edgeFinset.card : ℝ) + 1) / R ^ 2 * ∑ i ∈ C.1,
            jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R (T.verts C.1) * f))
        + 4096 * H.edgeFinset.card * ((H.edgeFinset.card : ℝ) + 1) * wmax ^ 2 * b
          * (negDist T H hE q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hb0 := hI.b_nonneg
  rw [affMap, phaseComm_mul_eq, phaseComm_localMap_of_not_mem T H hE q C 1 he, Matrix.zero_mul,
    zero_add, Matrix.mul_assoc]
  have hloc := jNormSq_localMap_one_mul_le hm C hr
    ((readPhase (fun x : (negDist T H hE q).Supp => x.1) e * vertRes T H hE q R (T.verts C.1)
      - vertRes T H hE q R (T.verts C.1)
        * readPhase (fun x : (negDist T H hE q).Supp => x.1) e) * f)
  have hq := jNormSq_phase_vertRes_le hR0 (T.verts C.1) e f
  have hDi := sum_le_sum fun i (hi : i ∈ C.1) =>
    jNormSq_condDiff_q_le hI hR (ne_of_mem_of_not_mem hi he) f
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const,
    card_of_mem_slotCopies C.2, nsmul_eq_mul, nsmul_eq_mul] at hDi
  have hm0 : (2 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast hm
  have hX : 0 ≤ ∑ i ∈ C.1,
      jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R (T.verts C.1) * f)) :=
    sum_nonneg fun i _ => jNormSq_nonneg _
  have hN := jNormSq_nonneg f
  have hI0 := (negDist T H hE q).infNormSq_nonneg f
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hp1 : q.p ≤ 1 := q.le_half.trans (by norm_num)
  generalize ∑ i ∈ C.1,
      jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R (T.verts C.1) * f)) = X
    at hDi hX ⊢
  generalize ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i
      * ((readPhase (fun x : (negDist T H hE q).Supp => x.1) e * vertRes T H hE q R (T.verts C.1)
        - vertRes T H hE q R (T.verts C.1)
          * readPhase (fun x : (negDist T H hE q).Supp => x.1) e) * f)) = Y at hDi hloc
  generalize jNormSq ((readPhase (fun x : (negDist T H hE q).Supp => x.1) e
        * vertRes T H hE q R (T.verts C.1) - vertRes T H hE q R (T.verts C.1)
          * readPhase (fun x : (negDist T H hE q).Supp => x.1) e) * f) = Z at hq hloc
  generalize jNormSq (localMap T H hE q C 1 * ((readPhase (fun x : (negDist T H hE q).Supp => x.1)
      e * vertRes T H hE q R (T.verts C.1) - vertRes T H hE q R (T.verts C.1)
        * readPhase (fun x : (negDist T H hE q).Supp => x.1) e) * f)) = P at hloc ⊢
  generalize jNormSq f = N at hN hq hDi ⊢
  generalize (negDist T H hE q).infNormSq f = I at hI0 hDi ⊢
  generalize (H.edgeFinset.card : ℝ) = m at hm0 hDi hloc ⊢
  -- `p⁻¹ Y ≤ (128/R²) X + (144 m p/R²) N + 1024 m w² b I`
  have hdiv : 1 / q.p * Y ≤ 128 / R ^ 2 * X + 144 * m * q.p / R ^ 2 * N
      + 1024 * m * wmax ^ 2 * b * I := by
    have h1 := mul_le_mul_of_nonneg_left hDi (by positivity : (0 : ℝ) ≤ 1 / q.p)
    have e1 : 1 / q.p * (4 / R ^ 2 * (32 * q.p * X + m * (36 * q.p ^ 2 * N)
        + m * (256 * q.p ^ 2 * wmax ^ 2 * b * I)))
        = 128 / R ^ 2 * X + 144 * m * q.p / R ^ 2 * N
          + 1024 * m * q.p * wmax ^ 2 * b / R ^ 2 * I := by
      field_simp
      ring
    have e2 : 1024 * m * q.p * wmax ^ 2 * b / R ^ 2 * I ≤ 1024 * m * wmax ^ 2 * b * I := by
      refine mul_le_mul_of_nonneg_right ?_ hI0
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ 1024 * m * wmax ^ 2 * b := by positivity
      nlinarith [mul_le_mul hp1 hR2 (by positivity) (by positivity : (0 : ℝ) ≤ 1)]
    linarith
  have hsum : Z + 1 / q.p * Y ≤ 160 * m * q.p / R ^ 2 * N + 128 / R ^ 2 * X
      + 1024 * m * wmax ^ 2 * b * I := by
    have : 16 * q.p / R ^ 2 * N ≤ 16 * m * q.p / R ^ 2 * N := by
      refine mul_le_mul_of_nonneg_right ?_ hN
      rw [div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    have e : 160 * m * q.p / R ^ 2 * N
        = 16 * m * q.p / R ^ 2 * N + 144 * m * q.p / R ^ 2 * N := by ring
    linarith
  calc P ≤ 4 * (m + 1) * (Z + 1 / q.p * Y) := hloc
    _ ≤ 4 * (m + 1) * (160 * m * q.p / R ^ 2 * N + 128 / R ^ 2 * X
        + 1024 * m * wmax ^ 2 * b * I) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- **Copies away from the query contribute nothing**: if `e ∉ C` and no endpoint of `e` is a
vertex of `C` (`w_C(e) = 0`), then `Q⁺ₑΦ_C = Φ_CQₑ`. -/
theorem phaseComm_affMap_eq_zero {R : ℝ} (hR : 0 < R) (C : T.Copy H) {e : ι} (he : e ∉ C.1)
    (hw : T.vertWeight (T.verts C.1) e = 0) :
    phaseComm (fun y : (posDist T H hE q C).Supp => y.1) (fun x : (negDist T H hE q).Supp => x.1)
      (affMap T H hE q R C) e = 0 := by
  rw [affMap, phaseComm_mul_eq, phaseComm_localMap_of_not_mem T H hE q C 1 he, Matrix.zero_mul,
    zero_add, vertRes, readPhase_eq_phaseOp,
    (negDist T H hE q).phaseOp_comm_resolvent hR (T.vertWeight_nonneg _) e, hw]
  simp

/-! ## Move, order and block -/

/-- `B_{U} ⪯ B_{U'}` for `U ⊆ U'`. -/
theorem varOp_vertWeight_le {U U' : Finset W} (h : U ⊆ U') :
    (negDist T H hE q).varOp (T.vertWeight U) ≤ (negDist T H hE q).varOp (T.vertWeight U') := by
  rw [Matrix.le_iff]
  have e : (negDist T H hE q).varOp (T.vertWeight U') - (negDist T H hE q).varOp (T.vertWeight U)
      = (negDist T H hE q).varOp (fun j => T.vertWeight U' j - T.vertWeight U j) := by
    unfold FinDist.varOp
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_sub, sub_smul]
  rw [e]
  exact FinDist.varOp_posSemidef fun j => sub_nonneg.2 (T.vertWeight_mono h j)

/-- **(order)**: `‖F_U Dᵢ f‖² ≤ Re⟨Dᵢ f, F_w Dᵢ f⟩` for `w ∈ U`. -/
theorem jNormSq_vertRes_condDiff_le {R : ℝ} (hR : 0 < R) {U : Finset W} {w : W} (hw : w ∈ U)
    (i : ι) (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (vertRes T H hE q R U * ((negDist T H hE q).condDiff i * f))
      ≤ (jInner ((negDist T H hE q).condDiff i * f)
          (vertRes T H hE q R {w} * ((negDist T H hE q).condDiff i * f))).re := by
  have hH := FinDist.varOp_posSemidef (ρ := negDist T H hE q) (T.vertWeight_nonneg U)
  have hH1 := FinDist.varOp_posSemidef (ρ := negDist T H hE q) (T.vertWeight_nonneg {w})
  apply jNormSq_mul_le
  unfold vertRes
  rw [(resolvent_isHermitian hR hH).eq]
  exact (resolvent_sq_le hR hH).trans
    (resolvent_le_resolvent hR hH1 (varOp_vertWeight_le (singleton_subset_iff.2 hw)))

/-- The star quadratic forms are nonnegative. -/
theorem jInner_vertRes_nonneg {R : ℝ} (hR : 0 < R) (U : Finset W)
    (g : JVec (negDist T H hE q).Supp A) :
    0 ≤ (jInner g (vertRes T H hE q R U * g)).re :=
  jInner_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr
    (resolvent_posDef hR (FinDist.varOp_posSemidef (T.vertWeight_nonneg U))).posSemidef) g

/-- **Move and order**: with the interaction bound of the stars of `U` and `w ∈ U`,
`‖Dᵢ F_U f‖² ≤ 4 Re⟨Dᵢ f, F_w Dᵢ f⟩ + (p/R) ‖f‖² + (64p² w²_max b/R²) ‖f‖∞²`. -/
theorem jNormSq_condDiff_vertRes_le {U : Finset W} {wmax : ℝ} {G : (ι → Bool) → Prop}
    [DecidablePred G] {b d : ℝ}
    (hI : Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) wmax G b d) {R : ℝ}
    (hR : 1 ≤ R) {w : W} (hw : w ∈ U) (i : ι) (f : JVec (negDist T H hE q).Supp A) :
    jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R U * f))
      ≤ 4 * (jInner ((negDist T H hE q).condDiff i * f)
          (vertRes T H hE q R {w} * ((negDist T H hE q).condDiff i * f))).re
        + q.p / R * jNormSq f
        + 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (negDist T H hE q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hmove := (subCB T H hE q).lemma_4_6 (T.vertWeight U) hI.weight_nonneg hI.sum_weight_le
    i G hI.prob_le (hI.interact_le i) hI.d_nonneg hI.d_le hI.p_mul_d_le hR f
  have hord := jNormSq_vertRes_condDiff_le (T := T) (H := H) (hE := hE) (q := q) hR0 hw i f
  change jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R U * f))
      ≤ 4 * jNormSq (vertRes T H hE q R U * ((negDist T H hE q).condDiff i * f))
        + q.p / R * jNormSq f
        + 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (negDist T H hE q).infNormSq f at hmove
  linarith

/-- **Block**: with the interaction bound of the star of `w`,
`∑_{j ∈ star w} Re⟨Dⱼ f, F_w Dⱼ f⟩ ≤ 3R ‖f‖² + (16 p² w³_max b/R²) ‖f‖∞²`. -/
theorem sum_star_jInner_le {w : W} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G]
    {b d : ℝ}
    (hI : Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight {w}) wmax G b d) {R : ℝ}
    (hR : 1 ≤ R) (f : JVec (negDist T H hE q).Supp A) :
    ∑ j ∈ T.star w, (jInner ((negDist T H hE q).condDiff j * f)
        (vertRes T H hE q R {w} * ((negDist T H hE q).condDiff j * f))).re
      ≤ 3 * R * jNormSq f
        + 16 * q.p ^ 2 * wmax ^ 3 * b / R ^ 2 * (negDist T H hE q).infNormSq f := by
  have h := sum_re_jInner_condDiff_resolvent_le hI hR f
  simp only [vertWeight_singleton, ite_mul, one_mul, zero_mul] at h
  rw [← sum_filter, filter_mem_eq_inter, univ_inter] at h
  exact h

end Map

/-! ## Counting the copies through a vertex set -/

section Counting

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

/-- **Maps whose image contains a set**: at most `v^{|X|} |W|^{v − |X|}` maps `V → W` have `X` in
their image (choose a preimage of each point of `X`; the map is then free off those preimages). -/
theorem card_filter_image_superset_le (X : Finset W) :
    (univ.filter fun g : V → W => X ⊆ univ.image g).card
      ≤ Fintype.card V ^ X.card * Fintype.card W ^ (Fintype.card V - X.card) := by
  have hfib : ∀ σ : X → V, (univ.filter fun g : V → W => ∀ x : X, g (σ x) = x).card
      ≤ Fintype.card W ^ (Fintype.card V - X.card) := by
    intro σ
    by_cases hσ : Function.Injective σ
    · have hs : (univ.image σ).card = X.card := by
        rw [card_image_of_injective _ hσ, card_univ, Fintype.card_coe]
      calc (univ.filter fun g : V → W => ∀ x : X, g (σ x) = x).card
          ≤ (univ : Finset ({u // u ∉ univ.image σ} → W)).card := by
            refine card_le_card_of_injOn (fun g u => g u.1) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
            intro g hg g' hg' h
            funext u
            by_cases hu : u ∈ univ.image σ
            · obtain ⟨x, -, rfl⟩ := mem_image.1 hu
              rw [(mem_filter.1 (mem_coe.1 hg)).2 x, (mem_filter.1 (mem_coe.1 hg')).2 x]
            · exact congrFun h ⟨u, hu⟩
        _ = Fintype.card W ^ (Fintype.card V - X.card) := by
            rw [card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe, hs]
    · have h0 : (univ.filter fun g : V → W => ∀ x : X, g (σ x) = x) = ∅ := by
        refine filter_eq_empty_iff.2 fun g _ hg => hσ fun x y hxy => Subtype.ext ?_
        rw [← hg x, ← hg y, hxy]
      rw [h0, card_empty]
      exact Nat.zero_le _
  calc (univ.filter fun g : V → W => X ⊆ univ.image g).card
      ≤ (univ.biUnion fun σ : X → V =>
          univ.filter fun g : V → W => ∀ x : X, g (σ x) = x).card := by
        refine card_le_card fun g hg => ?_
        have hX := (mem_filter.1 hg).2
        have hpre : ∀ x : X, ∃ u, g u = x := fun x => by
          obtain ⟨u, -, hu⟩ := mem_image.1 (hX x.2)
          exact ⟨u, hu⟩
        exact mem_biUnion.2 ⟨fun x => (hpre x).choose, mem_univ _,
          mem_filter.2 ⟨mem_univ _, fun x => (hpre x).choose_spec⟩⟩
    _ ≤ ∑ σ : X → V, (univ.filter fun g : V → W => ∀ x : X, g (σ x) = x).card := card_biUnion_le
    _ ≤ ∑ _σ : X → V, Fintype.card W ^ (Fintype.card V - X.card) := sum_le_sum fun σ _ => hfib σ
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, smul_eq_mul]

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The vertices of a labelling's slot copy lie in the labelling's image. -/
theorem verts_pull_copyOf_subset (f : V ↪ W) :
    T.verts (T.pull (copyOf H f)) ⊆ univ.image f := fun w hw => by
  obtain ⟨i, hi, hwi⟩ := T.mem_verts.1 hw
  obtain ⟨e', -, he'⟩ := mem_copyOf.1 (T.mem_pull.1 hi)
  rw [← he'] at hwi
  obtain ⟨u, -, rfl⟩ := Sym2.mem_map.1 hwi
  exact mem_image_of_mem f (mem_univ u)

/-- **The copies through a vertex set**, counted by their labellings: at most
`v^{|X|} |W|^{v − |X|}` copies have `X` among their vertices. -/
theorem card_copies_superset_le (X : Finset W) :
    (univ.filter fun C : T.Copy H => X ⊆ T.verts C.1).card
      ≤ Fintype.card V ^ X.card * Fintype.card W ^ (Fintype.card V - X.card) := by
  have hlab : ∀ C : T.Copy H, ∃ f ∈ labelings H T.top, T.pull (copyOf H f) = C.1 :=
    fun C => mem_slotCopies.1 C.2
  refine (card_le_card_of_injOn (fun C => ⇑(hlab C).choose) ?_ ?_).trans
    (card_filter_image_superset_le X)
  · intro C hC
    have hC' := (mem_filter.1 (mem_coe.1 hC)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, hC'.trans ?_⟩)
    calc T.verts C.1 = T.verts (T.pull (copyOf H (hlab C).choose)) := by
          rw [(hlab C).choose_spec.2]
      _ ⊆ _ := verts_pull_copyOf_subset T H _
  · intro C _ C' _ h
    have h' : (hlab C).choose = (hlab C').choose := DFunLike.coe_injective h
    apply Subtype.ext
    calc C.1 = T.pull (copyOf H (hlab C).choose) := (hlab C).choose_spec.2.symm
      _ = T.pull (copyOf H (hlab C').choose) := by rw [h']
      _ = C'.1 := (hlab C').choose_spec.2

/-- **The copies through a vertex set** (the plan's counting estimate): the number of copies of
`H` with `X` among their vertices, times `n^{|X|}`, is at most `(2v)^v n^v`. -/
theorem card_copies_superset_mul_le (X : Finset W) :
    (univ.filter fun C : T.Copy H => X ⊆ T.verts C.1).card * n ^ X.card
      ≤ (2 * Fintype.card V) ^ Fintype.card V * n ^ Fintype.card V := by
  by_cases hX : X.card ≤ Fintype.card V
  · have h1 := card_copies_superset_le T H X
    have hW : Fintype.card W ^ (Fintype.card V - X.card) ≤ (2 * n) ^ (Fintype.card V - X.card) :=
      Nat.pow_le_pow_left T.card_vert_le _
    have hv : Fintype.card V ^ X.card * 2 ^ (Fintype.card V - X.card)
        ≤ (2 * Fintype.card V) ^ Fintype.card V := by
      rw [mul_pow]
      rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
      · rw [h0] at hX ⊢
        rw [Nat.le_zero.1 hX]
        simp
      · calc Fintype.card V ^ X.card * 2 ^ (Fintype.card V - X.card)
            ≤ Fintype.card V ^ Fintype.card V * 2 ^ Fintype.card V :=
              Nat.mul_le_mul (Nat.pow_le_pow_right hpos hX)
                (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
          _ = _ := mul_comm _ _
    calc (univ.filter fun C : T.Copy H => X ⊆ T.verts C.1).card * n ^ X.card
        ≤ Fintype.card V ^ X.card * (2 * n) ^ (Fintype.card V - X.card) * n ^ X.card :=
          Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ hW))
      _ = Fintype.card V ^ X.card * 2 ^ (Fintype.card V - X.card)
          * (n ^ (Fintype.card V - X.card) * n ^ X.card) := by rw [mul_pow]; ring
      _ = Fintype.card V ^ X.card * 2 ^ (Fintype.card V - X.card) * n ^ Fintype.card V := by
          rw [← pow_add, Nat.sub_add_cancel hX]
      _ ≤ _ := Nat.mul_le_mul_right _ hv
  · have h0 : (univ.filter fun C : T.Copy H => X ⊆ T.verts C.1) = ∅ :=
      filter_eq_empty_iff.2 fun C _ hC => hX ((card_le_card hC).trans (T.card_verts_le C.2))
    rw [h0, card_empty, zero_mul]
    exact Nat.zero_le _

/-- **The copies through a vertex set**, real form: if `k ≤ |X|` and `n ≥ 1`, at most
`(2v)^v n^v / n^k` copies have `X` among their vertices. -/
theorem card_copies_superset_le_div (hn : 1 ≤ n) (X : Finset W) {k : ℕ} (hk : k ≤ X.card) :
    ((univ.filter fun C : T.Copy H => X ⊆ T.verts C.1).card : ℝ)
      ≤ (2 * Fintype.card V : ℝ) ^ Fintype.card V * (n : ℝ) ^ Fintype.card V / (n : ℝ) ^ k := by
  have h := card_copies_superset_mul_le T H X
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)]
  calc ((univ.filter fun C : T.Copy H => X ⊆ T.verts C.1).card : ℝ) * (n : ℝ) ^ k
      ≤ ((univ.filter fun C : T.Copy H => X ⊆ T.verts C.1).card : ℝ) * (n : ℝ) ^ X.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn' hk) (Nat.cast_nonneg _)
    _ ≤ _ := by exact_mod_cast h

/-! ### The vertices of one and two slots -/

theorem mem_verts_singleton {i : ι} {w : W} : w ∈ T.verts {i} ↔ w ∈ T.ends i := by
  rw [T.mem_verts]
  simp

/-- A slot has two vertices. -/
theorem card_verts_singleton (i : ι) : (T.verts {i}).card = 2 := by
  have key : ∀ z : Sym2 W, ¬ z.IsDiag → (univ.filter fun w => w ∈ z).card = 2 := by
    intro z
    induction z using Sym2.ind with
    | h a b =>
      intro hz
      have hab : a ≠ b := fun h => hz (Sym2.mk_isDiag_iff.2 h)
      have : (univ.filter fun w => w ∈ s(a, b)) = {a, b} := by
        ext w
        simp [Sym2.mem_iff]
      rw [this, card_pair hab]
  have hv : T.verts {i} = univ.filter fun w => w ∈ T.ends i := by
    ext w
    rw [mem_verts_singleton, mem_filter]
    simp
  rw [hv]
  exact key _ (T.not_isDiag i)

theorem verts_pair (e i : ι) : T.verts {e, i} = T.verts {e} ∪ T.verts {i} := by
  ext w
  simp only [T.mem_verts, mem_union, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]

theorem verts_mono {C C' : Finset ι} (h : C ⊆ C') : T.verts C ⊆ T.verts C' := fun w hw => by
  obtain ⟨i, hi, hwi⟩ := T.mem_verts.1 hw
  exact T.mem_verts.2 ⟨i, h hi, hwi⟩

/-- Two distinct slots span at least three vertices. -/
theorem three_le_card_verts_union {e i : ι} (h : i ≠ e) :
    3 ≤ (T.verts {e} ∪ T.verts {i}).card := by
  have hne : ¬ T.verts {i} ⊆ T.verts {e} := by
    intro hsub
    have heq : T.verts {i} = T.verts {e} :=
      eq_of_subset_of_card_le hsub (by rw [card_verts_singleton, card_verts_singleton])
    refine h (T.ends_injective (Sym2.ext fun w => ?_))
    rw [← mem_verts_singleton, heq, mem_verts_singleton]
  have hss : T.verts {e} ⊂ T.verts {e} ∪ T.verts {i} := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun h' => hne ?_⟩
    rw [h']
    exact subset_union_right
  have := card_lt_card hss
  rw [card_verts_singleton] at this
  omega

/-- Two slots without a common vertex span four vertices. -/
theorem four_le_card_verts_union {e i : ι} (h : Disjoint (T.verts {e}) (T.verts {i})) :
    4 ≤ (T.verts {e} ∪ T.verts {i}).card := by
  rw [card_union_eq_card_add_card.2 h, card_verts_singleton, card_verts_singleton]

theorem two_le_card_insert_verts (w : W) (i : ι) : 2 ≤ (insert w (T.verts {i})).card :=
  (card_verts_singleton T i).symm.le.trans (card_le_card (subset_insert _ _))

theorem three_le_card_insert_verts {w : W} {i : ι} (hw : w ∉ T.verts {i}) :
    3 ≤ (insert w (T.verts {i})).card := by
  rw [card_insert_of_notMem hw, card_verts_singleton]

/-! ### Anchors -/

/-- **The anchor of a slot** `i` for the query `e`: a vertex of `i` that is also a vertex of `e`
if there is one, any vertex of `i` otherwise. The move estimate for `i` is taken at the star
of its anchor (`F_C ⪯ F_{anchor}`), so that the slots meeting `e` are charged to the two stars
of `e`, and every slot to one star. -/
noncomputable def anchor (e i : ι) : W :=
  if h : ∃ w ∈ T.verts {e}, w ∈ T.verts {i} then h.choose else (T.ends i).out.1

theorem anchor_mem (e i : ι) : anchor T e i ∈ T.verts {i} := by
  unfold anchor
  split_ifs with h
  · exact h.choose_spec.2
  · exact (mem_verts_singleton T).2 (Sym2.out_fst_mem _)

theorem anchor_mem_star (e i : ι) : i ∈ T.star (anchor T e i) :=
  T.mem_star.2 ((mem_verts_singleton T).1 (anchor_mem T e i))

theorem anchor_mem_of_not_disjoint {e i : ι} (h : ¬ Disjoint (T.verts {e}) (T.verts {i})) :
    anchor T e i ∈ T.verts {e} := by
  have h' := not_disjoint_iff.1 h
  unfold anchor
  split_ifs
  exact h'.choose_spec.1

theorem anchor_mem_verts {C : Finset ι} {e i : ι} (hi : i ∈ C) : anchor T e i ∈ T.verts C :=
  verts_mono T (singleton_subset_iff.2 hi) (anchor_mem T e i)

/-- **Charging to anchors**: a nonnegative sum over slots whose anchors lie in `E` is at most the
sum over `w ∈ E` of the star sums at `w`. -/
theorem sum_anchor_le (e : ι) (s : Finset ι) (E : Finset W) (hs : ∀ i ∈ s, anchor T e i ∈ E)
    (Z : W → ι → ℝ) (hZ : ∀ w j, 0 ≤ Z w j) :
    ∑ i ∈ s, Z (anchor T e i) i ≤ ∑ w ∈ E, ∑ j ∈ T.star w, Z w j := by
  rw [← sum_fiberwise_of_maps_to hs]
  refine sum_le_sum fun w _ => ?_
  calc ∑ i ∈ s with anchor T e i = w, Z (anchor T e i) i
      = ∑ i ∈ s with anchor T e i = w, Z w i :=
        sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
    _ ≤ ∑ j ∈ T.star w, Z w j := by
        refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun j _ _ => hZ w j
        rw [← (mem_filter.1 hi).2]
        exact anchor_mem_star T e i

/-- **Weighted charging**: if `cnt i ≤ c₁` for every slot and `cnt i ≤ c₂` for the slots without a
vertex of `e`, and every star sum is at most `B`, then
`∑ᵢ cnt i · Z (anchor i) i ≤ (2c₁ + 2n c₂) B`. -/
theorem sum_mul_anchor_le (e : ι) (cnt : ι → ℝ) {c₁ c₂ B : ℝ} (hcnt : ∀ i, 0 ≤ cnt i)
    (h₁ : ∀ i, cnt i ≤ c₁) (h₂ : ∀ i, Disjoint (T.verts {e}) (T.verts {i}) → cnt i ≤ c₂)
    (hc₂ : 0 ≤ c₂) (hB : 0 ≤ B) (Z : W → ι → ℝ) (hZ : ∀ w j, 0 ≤ Z w j)
    (hS : ∀ w, ∑ j ∈ T.star w, Z w j ≤ B) :
    ∑ i, cnt i * Z (anchor T e i) i ≤ (2 * c₁ + 2 * n * c₂) * B := by
  rw [← sum_filter_not_add_sum_filter univ fun i => Disjoint (T.verts {e}) (T.verts {i})]
  have hc₁ : 0 ≤ c₁ := (hcnt e).trans (h₁ e)
  have hA : ∑ i ∈ univ.filter (fun i => ¬ Disjoint (T.verts {e}) (T.verts {i})),
      cnt i * Z (anchor T e i) i ≤ 2 * c₁ * B := by
    calc _ ≤ ∑ i ∈ univ.filter (fun i => ¬ Disjoint (T.verts {e}) (T.verts {i})),
          c₁ * Z (anchor T e i) i :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h₁ i) (hZ _ _)
      _ = c₁ * ∑ i ∈ univ.filter (fun i => ¬ Disjoint (T.verts {e}) (T.verts {i})),
          Z (anchor T e i) i := by rw [mul_sum]
      _ ≤ c₁ * ∑ w ∈ T.verts {e}, ∑ j ∈ T.star w, Z w j :=
          mul_le_mul_of_nonneg_left (sum_anchor_le T e _ _
            (fun i hi => anchor_mem_of_not_disjoint T (mem_filter.1 hi).2) Z hZ) hc₁
      _ ≤ c₁ * ∑ _w ∈ T.verts {e}, B := mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => hS w) hc₁
      _ = 2 * c₁ * B := by rw [sum_const, card_verts_singleton, nsmul_eq_mul]; push_cast; ring
  have hB' : ∑ i ∈ univ.filter (fun i => Disjoint (T.verts {e}) (T.verts {i})),
      cnt i * Z (anchor T e i) i ≤ 2 * n * c₂ * B := by
    calc _ ≤ ∑ i ∈ univ.filter (fun i => Disjoint (T.verts {e}) (T.verts {i})),
          c₂ * Z (anchor T e i) i :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h₂ i (mem_filter.1 hi).2) (hZ _ _)
      _ = c₂ * ∑ i ∈ univ.filter (fun i => Disjoint (T.verts {e}) (T.verts {i})),
          Z (anchor T e i) i := by rw [mul_sum]
      _ ≤ c₂ * ∑ w ∈ (univ : Finset W), ∑ j ∈ T.star w, Z w j :=
          mul_le_mul_of_nonneg_left (sum_anchor_le T e _ _ (fun i _ => mem_univ _) Z hZ) hc₂
      _ ≤ c₂ * ∑ _w ∈ (univ : Finset W), B :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => hS w) hc₂
      _ = c₂ * (Fintype.card W * B) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ c₂ * ((2 * n : ℝ) * B) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hB) hc₂
          exact_mod_cast T.card_vert_le
      _ = 2 * n * c₂ * B := by ring
  calc _ ≤ 2 * c₁ * B + 2 * n * c₂ * B := add_le_add hA hB'
    _ = _ := by ring

/-- **Swapping a family sum**: `∑_C [P C] (a ∑_{i ∈ s C} Y i + c)
= a ∑ᵢ #{C : P C, i ∈ s C} Y i + #{C : P C} c`. -/
theorem sum_ite_sum_eq {κ : Type} [Fintype κ] (P : κ → Prop) [DecidablePred P]
    (s : κ → Finset ι) (a c : ℝ) (Y : ι → ℝ) :
    ∑ C, (if P C then a * ∑ i ∈ s C, Y i + c else 0)
      = a * ∑ i, ((univ.filter fun C => P C ∧ i ∈ s C).card : ℝ) * Y i
        + ((univ.filter P).card : ℝ) * c := by
  rw [← sum_filter, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  congr 2
  calc ∑ C ∈ univ.filter P, ∑ i ∈ s C, Y i
      = ∑ C ∈ univ.filter P, ∑ i, if i ∈ s C then Y i else 0 := by
        refine sum_congr rfl fun C _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = ∑ i, ∑ C ∈ univ.filter P, if i ∈ s C then Y i else 0 := sum_comm
    _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]

end Counting

/-! ## The query bound -/

section QueryBound

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]
  (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-- **The star form** `S_w(j) = Re⟨Dⱼ f, F_w Dⱼ f⟩` of the slot `j` at the vertex `w`. -/
noncomputable def starForm (R : ℝ) (f : JVec (negDist T H hE q).Supp A) (w : W) (j : ι) : ℝ :=
  (jInner ((negDist T H hE q).condDiff j * f)
    (vertRes T H hE q R {w} * ((negDist T H hE q).condDiff j * f))).re

/-- The constant of the affine estimate, `2^{19} (m + 1)²`. -/
noncomputable def affConst : ℝ := 2 ^ 19 * ((H.edgeFinset.card : ℝ) + 1) ^ 2

/-- The bound `(2v)^v n^v` of the counting estimate (`card_copies_superset_mul_le`). -/
noncomputable def copyBound (V : Type) [Fintype V] (n : ℕ) : ℝ :=
  (2 * Fintype.card V : ℝ) ^ Fintype.card V * (n : ℝ) ^ Fintype.card V

variable {T H hE q}

theorem starForm_nonneg {R : ℝ} (hR : 0 < R) (f : JVec (negDist T H hE q).Supp A) (w : W)
    (j : ι) : 0 ≤ starForm T H hE q R f w j :=
  jInner_vertRes_nonneg hR {w} _

theorem affConst_pos : 0 < affConst H := by
  unfold affConst
  positivity

theorem copyBound_nonneg (V : Type) [Fintype V] (n : ℕ) : 0 ≤ copyBound V n := by
  unfold copyBound
  positivity

/-- **Move and order** in the form used in the sums:
`‖Dᵢ F_U f‖² ≤ 4 S_w(i) + (p/R) ‖f‖² + 64 p w²_max b ‖f‖∞²` for `w ∈ U`. -/
theorem jNormSq_condDiff_vertRes_le' {U : Finset W} {wmax : ℝ} {G : (ι → Bool) → Prop}
    [DecidablePred G] {b d : ℝ}
    (hI : Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) wmax G b d) {R : ℝ}
    (hR : 1 ≤ R) {w : W} (hw : w ∈ U) (i : ι) (f : JVec (negDist T H hE q).Supp A) :
    jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R U * f))
      ≤ 4 * starForm T H hE q R f w i
        + (q.p / R * jNormSq f + 64 * q.p * wmax ^ 2 * b * (negDist T H hE q).infNormSq f) := by
  have h := jNormSq_condDiff_vertRes_le hI hR hw i f
  have hp := q.pos
  have hp1 : q.p ≤ 1 := q.le_half.trans (by norm_num)
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hb := hI.b_nonneg
  have hc : 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 ≤ 64 * q.p * wmax ^ 2 * b := by
    rw [div_le_iff₀ (by positivity)]
    have h0 : 0 ≤ 64 * q.p * wmax ^ 2 * b := by positivity
    have h1 : q.p ≤ R ^ 2 := hp1.trans hR2
    calc 64 * q.p ^ 2 * wmax ^ 2 * b = 64 * q.p * wmax ^ 2 * b * q.p := by ring
      _ ≤ 64 * q.p * wmax ^ 2 * b * R ^ 2 := mul_le_mul_of_nonneg_left h1 h0
  have hc' := mul_le_mul_of_nonneg_right hc ((negDist T H hE q).infNormSq_nonneg f)
  unfold starForm
  linarith

/-- **A copy containing the query**, charged to the anchors:
`‖g_C‖² ≤ (128m/p) ∑_{i ∈ C ∖ e} S_{a(i)}(i) + (160(m + 1)²/R) ‖f‖² + 2048 m² w²_max b ‖f‖∞²`. -/
theorem jNormSq_phaseComm_affMap_le_of_mem (hm : 2 ≤ H.edgeFinset.card) {R : ℝ} (hR : 1 ≤ R)
    {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ} (C : T.Copy H)
    (hI : Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight (T.verts C.1)) wmax G b d)
    (hr : rC T H hE q C ≤ 4) {e : ι} (he : e ∈ C.1) (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
        (fun x : (negDist T H hE q).Supp => x.1) (affMap T H hE q R C) e * f)
      ≤ 128 * H.edgeFinset.card / q.p
          * ∑ i ∈ C.1.erase e, starForm T H hE q R f (anchor T e i) i
        + (160 * ((H.edgeFinset.card : ℝ) + 1) ^ 2 / R * jNormSq f
          + 2048 * (H.edgeFinset.card : ℝ) ^ 2 * wmax ^ 2 * b
            * (negDist T H hE q).infNormSq f) := by
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hb := hI.b_nonneg
  have h := jNormSq_phaseComm_affMap_of_mem hm hR0 C hr he f
  have hsum := sum_le_sum fun i (hi : i ∈ C.1.erase e) =>
    jNormSq_condDiff_vertRes_le' hI hR (anchor_mem_verts T (e := e) (mem_of_mem_erase hi)) i f
  rw [sum_add_distrib, ← mul_sum, sum_const, card_erase_of_mem he, card_of_mem_slotCopies C.2,
    nsmul_eq_mul] at hsum
  have hm' : ((H.edgeFinset.card - 1 : ℕ) : ℝ) ≤ H.edgeFinset.card := by
    exact_mod_cast Nat.sub_le _ _
  have hm'0 : (0 : ℝ) ≤ ((H.edgeFinset.card - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm2 : (2 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast hm
  have hN := jNormSq_nonneg f
  have hI0 := (negDist T H hE q).infNormSq_nonneg f
  generalize ((H.edgeFinset.card - 1 : ℕ) : ℝ) = m' at hsum hm' hm'0
  generalize (H.edgeFinset.card : ℝ) = m at hsum hm' hm2 h ⊢
  generalize ∑ i ∈ C.1.erase e, starForm T H hE q R f (anchor T e i) i = Z at hsum ⊢
  generalize ∑ i ∈ C.1.erase e, jNormSq ((negDist T H hE q).condDiff i
    * (vertRes T H hE q R (T.verts C.1) * f)) = X at hsum h
  generalize jNormSq f = N at hsum h hN ⊢
  generalize (negDist T H hE q).infNormSq f = I at hsum h hI0 ⊢
  generalize jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
    (fun x : (negDist T H hE q).Supp => x.1) (affMap T H hE q R C) e * f) = g at h ⊢
  have hm0 : 0 ≤ m := by linarith
  have e1 : 32 * m * m' / R * N ≤ 32 * m * m / R * N := by gcongr
  have e2 : 2048 * m * m' * wmax ^ 2 * b * I ≤ 2048 * m ^ 2 * wmax ^ 2 * b * I := by
    have hmm : m * m' ≤ m * m := mul_le_mul_of_nonneg_left hm' hm0
    calc 2048 * m * m' * wmax ^ 2 * b * I = 2048 * (m * m') * (wmax ^ 2 * b * I) := by ring
      _ ≤ 2048 * (m * m) * (wmax ^ 2 * b * I) := by gcongr
      _ = 2048 * m ^ 2 * wmax ^ 2 * b * I := by ring
  have e3 : 128 * (m + 1) ^ 2 / R ^ 2 * N ≤ 128 * (m + 1) ^ 2 / R * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN
    exact div_le_div_of_nonneg_left (by positivity) hR0 (by nlinarith)
  have e4 : 32 * m * m / R * N + 128 * (m + 1) ^ 2 / R * N ≤ 160 * (m + 1) ^ 2 / R * N := by
    have : 32 * m * m / R * N + 128 * (m + 1) ^ 2 / R * N
        = (32 * m * m + 128 * (m + 1) ^ 2) / R * N := by ring
    rw [this]
    gcongr
    nlinarith
  calc g ≤ 32 * m / q.p * X + 128 * (m + 1) ^ 2 / R ^ 2 * N := h
    _ ≤ 32 * m / q.p * (4 * Z + m' * (q.p / R * N + 64 * q.p * wmax ^ 2 * b * I))
        + 128 * (m + 1) ^ 2 / R ^ 2 * N := by gcongr
    _ = 128 * m / q.p * Z + (32 * m * m' / R * N + 2048 * m * m' * wmax ^ 2 * b * I
        + 128 * (m + 1) ^ 2 / R ^ 2 * N) := by
        field_simp
        ring
    _ ≤ _ := by linarith

/-- **A copy not containing the query**, charged to the anchors:
`‖g_C‖² ≤ (2048(m + 1)/R²) ∑_{i ∈ C} S_{a(i)}(i) + (1152 m(m + 1) p/R²) ‖f‖²
+ 36864 m(m + 1) w²_max b ‖f‖∞²`. -/
theorem jNormSq_phaseComm_affMap_le_of_not_mem (hm : 2 ≤ H.edgeFinset.card) {R : ℝ}
    (hR : 1 ≤ R) {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ} (C : T.Copy H)
    (hI : Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight (T.verts C.1)) wmax G b d)
    (hr : rC T H hE q C ≤ 4) {e : ι} (he : e ∉ C.1) (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
        (fun x : (negDist T H hE q).Supp => x.1) (affMap T H hE q R C) e * f)
      ≤ 2048 * ((H.edgeFinset.card : ℝ) + 1) / R ^ 2
          * ∑ i ∈ C.1, starForm T H hE q R f (anchor T e i) i
        + (1152 * H.edgeFinset.card * ((H.edgeFinset.card : ℝ) + 1) * q.p / R ^ 2 * jNormSq f
          + 36864 * H.edgeFinset.card * ((H.edgeFinset.card : ℝ) + 1) * wmax ^ 2 * b
            * (negDist T H hE q).infNormSq f) := by
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hp1 : q.p ≤ 1 := q.le_half.trans (by norm_num)
  have hb := hI.b_nonneg
  have h := jNormSq_phaseComm_affMap_of_not_mem hm C hI hr hR he f
  have hsum := sum_le_sum fun i (hi : i ∈ C.1) =>
    jNormSq_condDiff_vertRes_le' hI hR (anchor_mem_verts T (e := e) hi) i f
  rw [sum_add_distrib, ← mul_sum, sum_const, card_of_mem_slotCopies C.2, nsmul_eq_mul] at hsum
  have hm2 : (2 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast hm
  have hN := jNormSq_nonneg f
  have hI0 := (negDist T H hE q).infNormSq_nonneg f
  generalize (H.edgeFinset.card : ℝ) = m at hsum hm2 h ⊢
  generalize ∑ i ∈ C.1, starForm T H hE q R f (anchor T e i) i = Z at hsum ⊢
  generalize ∑ i ∈ C.1, jNormSq ((negDist T H hE q).condDiff i
    * (vertRes T H hE q R (T.verts C.1) * f)) = X at hsum h
  generalize jNormSq f = N at hsum h hN ⊢
  generalize (negDist T H hE q).infNormSq f = I at hsum h hI0 ⊢
  generalize jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
    (fun x : (negDist T H hE q).Supp => x.1) (affMap T H hE q R C) e * f) = g at h ⊢
  have hm0 : 0 ≤ m := by linarith
  have hR2 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have e1 : 512 * m * (m + 1) * q.p / R ^ 3 * N ≤ 512 * m * (m + 1) * q.p / R ^ 2 * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hR2
  have e2 : 32768 * m * (m + 1) * q.p / R ^ 2 * wmax ^ 2 * b * I
      ≤ 32768 * m * (m + 1) * wmax ^ 2 * b * I := by
    have hpR : q.p / R ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hp1.trans (one_le_pow₀ hR)
    have : 32768 * m * (m + 1) * q.p / R ^ 2 * wmax ^ 2 * b * I
        = 32768 * m * (m + 1) * wmax ^ 2 * b * I * (q.p / R ^ 2) := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hpR
  calc g ≤ 640 * m * (m + 1) * q.p / R ^ 2 * N + 512 * (m + 1) / R ^ 2 * X
        + 4096 * m * (m + 1) * wmax ^ 2 * b * I := h
    _ ≤ 640 * m * (m + 1) * q.p / R ^ 2 * N
        + 512 * (m + 1) / R ^ 2 * (4 * Z + m * (q.p / R * N + 64 * q.p * wmax ^ 2 * b * I))
        + 4096 * m * (m + 1) * wmax ^ 2 * b * I := by gcongr
    _ = 2048 * (m + 1) / R ^ 2 * Z + (640 * m * (m + 1) * q.p / R ^ 2 * N
        + 512 * m * (m + 1) * q.p / R ^ 3 * N
        + 32768 * m * (m + 1) * q.p / R ^ 2 * wmax ^ 2 * b * I
        + 4096 * m * (m + 1) * wmax ^ 2 * b * I) := by
        field_simp
        ring
    _ ≤ _ := by linear_combination e1 + e2

/-- The coefficients of the affine estimate are at most `2^{19} (m + 1)²`. -/
theorem affine_coeff_le {m : ℝ} (hm : 0 ≤ m) :
    1536 * m ≤ 2 ^ 19 * (m + 1) ^ 2
      ∧ 160 * (m + 1) ^ 2 + 49152 * (m + 1) ≤ 2 ^ 19 * (m + 1) ^ 2
      ∧ 2304 * m * (m + 1) ≤ 2 ^ 19 * (m + 1) ^ 2
      ∧ 8192 * m + 2048 * m ^ 2 + 262144 * (m + 1) + 73728 * m * (m + 1)
        ≤ 2 ^ 19 * (m + 1) ^ 2 :=
  ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The final arithmetic of the affine estimate. -/
theorem affine_arith {m p R n wmax b N I Λ ZA ZB nA nB : ℝ} (hm : 0 ≤ m) (hp : 0 < p)
    (hp1 : p ≤ 1) (hR : 1 ≤ R) (hn : 1 ≤ n) (hw : 1 ≤ wmax) (hb : 0 ≤ b) (hN : 0 ≤ N)
    (hI : 0 ≤ I) (hΛ : 0 ≤ Λ)
    (hZA : ZA ≤ (2 * (Λ / n ^ 3) + 2 * n * (Λ / n ^ 4)) * (3 * R * N + 16 * p * wmax ^ 3 * b * I))
    (hZB : ZB ≤ (2 * (2 * Λ / n ^ 2) + 2 * n * (2 * Λ / n ^ 3))
      * (3 * R * N + 16 * p * wmax ^ 3 * b * I))
    (hA : nA ≤ Λ / n ^ 2) (hB : nB ≤ 2 * Λ / n) :
    128 * m / p * ZA + nA * (160 * (m + 1) ^ 2 / R * N + 2048 * m ^ 2 * wmax ^ 2 * b * I)
      + (2048 * (m + 1) / R ^ 2 * ZB
        + nB * (1152 * m * (m + 1) * p / R ^ 2 * N + 36864 * m * (m + 1) * wmax ^ 2 * b * I))
      ≤ 2 ^ 19 * (m + 1) ^ 2 * Λ * (R / (p * n ^ 3) + 1 / (R * n ^ 2) + p / (R ^ 2 * n)) * N
        + 2 ^ 19 * (m + 1) ^ 2 * Λ * wmax ^ 3 * b * I := by
  have hR0 : 0 < R := by linarith
  have hn0 : 0 < n := by linarith
  have hw0 : 0 ≤ wmax := by linarith
  have hn1 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have hn3 : 1 ≤ n ^ 3 := one_le_pow₀ hn
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hw23 : wmax ^ 2 ≤ wmax ^ 3 := pow_le_pow_right₀ hw (by norm_num)
  set KN1 := Λ * (R / (p * n ^ 3)) * N with hKN1
  set KN2 := Λ * (1 / (R * n ^ 2)) * N with hKN2
  set KN3 := Λ * (p / (R ^ 2 * n)) * N with hKN3
  set KI := Λ * wmax ^ 3 * b * I with hKI
  have hK1 : 0 ≤ KN1 := by positivity
  have hK2 : 0 ≤ KN2 := by positivity
  have hK3 : 0 ≤ KN3 := by positivity
  have hK4 : 0 ≤ KI := by positivity
  have hB0' : 0 ≤ 3 * R * N + 16 * p * wmax ^ 3 * b * I := by positivity
  -- the first family: copies through the query
  have t1 : 128 * m / p * ZA ≤ 1536 * m * KN1 + 8192 * m * KI := by
    have h1 : 128 * m / p * ZA ≤ 128 * m / p * ((2 * (Λ / n ^ 3) + 2 * n * (Λ / n ^ 4))
        * (3 * R * N + 16 * p * wmax ^ 3 * b * I)) :=
      mul_le_mul_of_nonneg_left hZA (by positivity)
    have h2 : 128 * m / p * ((2 * (Λ / n ^ 3) + 2 * n * (Λ / n ^ 4))
        * (3 * R * N + 16 * p * wmax ^ 3 * b * I))
        = 1536 * m * KN1 + 8192 * m * (KI / n ^ 3) := by
      rw [hKN1, hKI]
      field_simp
      ring
    have h3 : KI / n ^ 3 ≤ KI := div_le_self hK4 hn3
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 8192 * m)
    linarith
  have t2 : nA * (160 * (m + 1) ^ 2 / R * N + 2048 * m ^ 2 * wmax ^ 2 * b * I)
      ≤ 160 * (m + 1) ^ 2 * KN2 + 2048 * m ^ 2 * KI := by
    have h1 : nA * (160 * (m + 1) ^ 2 / R * N + 2048 * m ^ 2 * wmax ^ 2 * b * I)
        ≤ Λ / n ^ 2 * (160 * (m + 1) ^ 2 / R * N + 2048 * m ^ 2 * wmax ^ 2 * b * I) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have h2 : Λ / n ^ 2 * (160 * (m + 1) ^ 2 / R * N + 2048 * m ^ 2 * wmax ^ 2 * b * I)
        = 160 * (m + 1) ^ 2 * KN2 + 2048 * m ^ 2 * (Λ * wmax ^ 2 * b * I / n ^ 2) := by
      rw [hKN2]
      field_simp
      try ring
    have h3 : Λ * wmax ^ 2 * b * I / n ^ 2 ≤ KI := by
      calc Λ * wmax ^ 2 * b * I / n ^ 2 ≤ Λ * wmax ^ 2 * b * I := div_le_self (by positivity) hn1
        _ ≤ KI := by rw [hKI]; gcongr
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2048 * m ^ 2)
    linarith
  have t3 : 2048 * (m + 1) / R ^ 2 * ZB ≤ 49152 * (m + 1) * KN2 + 262144 * (m + 1) * KI := by
    have h1 : 2048 * (m + 1) / R ^ 2 * ZB ≤ 2048 * (m + 1) / R ^ 2
        * ((2 * (2 * Λ / n ^ 2) + 2 * n * (2 * Λ / n ^ 3))
          * (3 * R * N + 16 * p * wmax ^ 3 * b * I)) :=
      mul_le_mul_of_nonneg_left hZB (by positivity)
    have h2 : 2048 * (m + 1) / R ^ 2 * ((2 * (2 * Λ / n ^ 2) + 2 * n * (2 * Λ / n ^ 3))
          * (3 * R * N + 16 * p * wmax ^ 3 * b * I))
        = 49152 * (m + 1) * KN2 + 262144 * (m + 1) * (KI * (p / (R ^ 2 * n ^ 2))) := by
      rw [hKN2, hKI]
      field_simp
      ring
    have h3 : KI * (p / (R ^ 2 * n ^ 2)) ≤ KI := by
      refine mul_le_of_le_one_right hK4 ?_
      rw [div_le_one (by positivity)]
      exact hp1.trans (one_le_mul_of_one_le_of_one_le hR2 hn1)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 262144 * (m + 1))
    linarith
  have t4 : nB * (1152 * m * (m + 1) * p / R ^ 2 * N + 36864 * m * (m + 1) * wmax ^ 2 * b * I)
      ≤ 2304 * m * (m + 1) * KN3 + 73728 * m * (m + 1) * KI := by
    have h1 : nB * (1152 * m * (m + 1) * p / R ^ 2 * N + 36864 * m * (m + 1) * wmax ^ 2 * b * I)
        ≤ 2 * Λ / n
          * (1152 * m * (m + 1) * p / R ^ 2 * N + 36864 * m * (m + 1) * wmax ^ 2 * b * I) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    have h2 : 2 * Λ / n
          * (1152 * m * (m + 1) * p / R ^ 2 * N + 36864 * m * (m + 1) * wmax ^ 2 * b * I)
        = 2304 * m * (m + 1) * KN3 + 73728 * m * (m + 1) * (Λ * wmax ^ 2 * b * I / n) := by
      rw [hKN3]
      field_simp
      ring
    have h3 : Λ * wmax ^ 2 * b * I / n ≤ KI := by
      calc Λ * wmax ^ 2 * b * I / n ≤ Λ * wmax ^ 2 * b * I := div_le_self (by positivity) hn
        _ ≤ KI := by rw [hKI]; gcongr
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 73728 * m * (m + 1))
    linarith
  have hrhs : 2 ^ 19 * (m + 1) ^ 2 * Λ * (R / (p * n ^ 3) + 1 / (R * n ^ 2) + p / (R ^ 2 * n)) * N
        + 2 ^ 19 * (m + 1) ^ 2 * Λ * wmax ^ 3 * b * I
      = 2 ^ 19 * (m + 1) ^ 2 * (KN1 + KN2 + KN3) + 2 ^ 19 * (m + 1) ^ 2 * KI := by
    rw [hKN1, hKN2, hKN3, hKI]
    ring
  rw [hrhs]
  obtain ⟨q1, q2, q3, q4⟩ := affine_coeff_le hm
  have c1 := mul_le_mul_of_nonneg_right q1 hK1
  have c2 := mul_le_mul_of_nonneg_right q2 hK2
  have c3 := mul_le_mul_of_nonneg_right q3 hK3
  have c4 := mul_le_mul_of_nonneg_right q4 hK4
  linear_combination t1 + t2 + t3 + t4 + c1 + c2 + c3 + c4

/-- The copies through a vertex set, in the form of the sums: at most `copyBound V n / n^k` for
`k ≤ |X|`. -/
theorem card_copies_superset_le_copyBound (hn : 1 ≤ n) (X : Finset W) {k : ℕ} (hk : k ≤ X.card) :
    ((univ.filter fun C : T.Copy H => X ⊆ T.verts C.1).card : ℝ) ≤ copyBound V n / (n : ℝ) ^ k :=
  card_copies_superset_le_div T H hn X hk

/-- **The affine estimate, summed over the copies.** With the interaction bounds of the stars of
every vertex set of at most `v` vertices (the same `w_max ≥ 1`, `G`, `b`, `d`), `r_C ≤ 4`,
`R ≥ 1`, `m ≥ 2` and `n ≥ 1`, for every query `e` and joint vector `f`,
`∑_C ‖(Q⁺ₑΦ_C − Φ_CQₑ) f‖² ≤ κ Λ (R/(p n³) + 1/(R n²) + p/(R² n)) ‖f‖² + κ Λ w³_max b ‖f‖∞²`
with `κ = affConst H = 2^{19}(m + 1)²` and `Λ = copyBound V n = (2v)^v n^v`.

The copies through `e` (family A) are charged by `jNormSq_phaseComm_affMap_le_of_mem`, those
off `e` with a vertex of `e` (family B) by `jNormSq_phaseComm_affMap_le_of_not_mem`, and the rest
vanish (`phaseComm_affMap_eq_zero`). Swapping the sums (`sum_ite_sum_eq`), a slot `i` lies in at
most `Λ/n³` copies of A (`Λ/n⁴` if it has no vertex of `e`) and in at most `2Λ/n²` copies of B
(`2Λ/n³`), `|A| ≤ Λ/n²`, `|B| ≤ 2Λ/n` (`card_copies_superset_le_copyBound`), and the anchored star
forms are charged to the two stars of `e` and to all `≤ 2n` stars (`sum_mul_anchor_le`), each
star sum being at most `3R ‖f‖² + 16 p w³_max b ‖f‖∞²` (`sum_star_jInner_le`); `affine_arith`
collects the terms. -/
theorem sum_jNormSq_phaseComm_affMap_le (hm : 2 ≤ H.edgeFinset.card) (hn : 1 ≤ n) {R : ℝ}
    (hR : 1 ≤ R) {wmax : ℝ} (hw : 1 ≤ wmax) {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}
    (hI : ∀ U : Finset W, U.card ≤ Fintype.card V →
      Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) wmax G b d)
    (hr : ∀ C, rC T H hE q C ≤ 4) (e : ι) (f : JVec (negDist T H hE q).Supp A) :
    ∑ C : T.Copy H, jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
        (fun x : (negDist T H hE q).Supp => x.1) (affMap T H hE q R C) e * f)
      ≤ affConst H * copyBound V n
          * (R / (q.p * n ^ 3) + 1 / (R * n ^ 2) + q.p / (R ^ 2 * n)) * jNormSq f
        + affConst H * copyBound V n * wmax ^ 3 * b * (negDist T H hE q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hp1 : q.p ≤ 1 := q.le_half.trans (by norm_num)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hv : 1 ≤ Fintype.card V := by
    obtain ⟨x, -⟩ := hE
    induction x using Sym2.ind with
    | h u _ => exact Fintype.card_pos_iff.2 ⟨u⟩
  have hb : 0 ≤ b := (hI ∅ (by simp)).b_nonneg
  have hΛ := copyBound_nonneg V n
  have hN := jNormSq_nonneg f
  have hI0 := (negDist T H hE q).infNormSq_nonneg f
  -- the per-copy bound
  have hper : ∀ C : T.Copy H, jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
        (fun x : (negDist T H hE q).Supp => x.1) (affMap T H hE q R C) e * f)
      ≤ (if e ∈ C.1 then 128 * (H.edgeFinset.card : ℝ) / q.p
            * ∑ i ∈ C.1.erase e, starForm T H hE q R f (anchor T e i) i
          + (160 * ((H.edgeFinset.card : ℝ) + 1) ^ 2 / R * jNormSq f
            + 2048 * (H.edgeFinset.card : ℝ) ^ 2 * wmax ^ 2 * b * (negDist T H hE q).infNormSq f)
          else 0)
        + (if e ∉ C.1 ∧ ∃ w ∈ T.verts {e}, w ∈ T.verts C.1 then
            2048 * ((H.edgeFinset.card : ℝ) + 1) / R ^ 2
              * ∑ i ∈ C.1, starForm T H hE q R f (anchor T e i) i
            + (1152 * (H.edgeFinset.card : ℝ) * ((H.edgeFinset.card : ℝ) + 1) * q.p / R ^ 2
                * jNormSq f
              + 36864 * (H.edgeFinset.card : ℝ) * ((H.edgeFinset.card : ℝ) + 1) * wmax ^ 2 * b
                * (negDist T H hE q).infNormSq f)
          else 0) := by
    intro C
    have hIC := hI _ (T.card_verts_le C.2)
    by_cases he : e ∈ C.1
    · rw [ite_eq_left he, ite_eq_right (fun h => h.1 he), add_zero]
      exact jNormSq_phaseComm_affMap_le_of_mem hm hR C hIC (hr C) he f
    · rw [ite_eq_right he, zero_add]
      by_cases hh : ∃ w ∈ T.verts {e}, w ∈ T.verts C.1
      · rw [ite_eq_left ⟨he, hh⟩]
        exact jNormSq_phaseComm_affMap_le_of_not_mem hm hR C hIC (hr C) he f
      · rw [ite_eq_right (fun h => hh h.2)]
        have hw0 : T.vertWeight (T.verts C.1) e = 0 := by
          unfold vertWeight
          rw [Nat.cast_eq_zero, card_eq_zero]
          exact filter_eq_empty_iff.2 fun w hw hwe => hh ⟨w, (mem_verts_singleton T).2 hwe, hw⟩
        rw [phaseComm_affMap_eq_zero hR0 C he hw0, Matrix.zero_mul]
        simp [jNormSq, qNormSq]
  have hsum := sum_le_sum fun C (_ : C ∈ (univ : Finset (T.Copy H))) => hper C
  rw [sum_add_distrib] at hsum
  have hsA := sum_ite_sum_eq (fun C : T.Copy H => e ∈ C.1) (fun C => C.1.erase e)
    (128 * (H.edgeFinset.card : ℝ) / q.p)
    (160 * ((H.edgeFinset.card : ℝ) + 1) ^ 2 / R * jNormSq f
      + 2048 * (H.edgeFinset.card : ℝ) ^ 2 * wmax ^ 2 * b * (negDist T H hE q).infNormSq f)
    (fun i => starForm T H hE q R f (anchor T e i) i)
  have hsB := sum_ite_sum_eq
    (fun C : T.Copy H => e ∉ C.1 ∧ ∃ w ∈ T.verts {e}, w ∈ T.verts C.1) (fun C => C.1)
    (2048 * ((H.edgeFinset.card : ℝ) + 1) / R ^ 2)
    (1152 * (H.edgeFinset.card : ℝ) * ((H.edgeFinset.card : ℝ) + 1) * q.p / R ^ 2 * jNormSq f
      + 36864 * (H.edgeFinset.card : ℝ) * ((H.edgeFinset.card : ℝ) + 1) * wmax ^ 2 * b
        * (negDist T H hE q).infNormSq f)
    (fun i => starForm T H hE q R f (anchor T e i) i)
  beta_reduce at hsA hsB
  rw [hsA, hsB] at hsum
  -- the star sums
  have hS : ∀ w, ∑ j ∈ T.star w, starForm T H hE q R f w j
      ≤ 3 * R * jNormSq f + 16 * q.p * wmax ^ 3 * b * (negDist T H hE q).infNormSq f := by
    intro w
    have h1 := sum_star_jInner_le (hI {w} (by rw [card_singleton]; exact hv)) hR f
    have hw0 : 0 ≤ wmax := by linarith
    have h2 : 16 * q.p ^ 2 * wmax ^ 3 * b / R ^ 2 ≤ 16 * q.p * wmax ^ 3 * b := by
      rw [div_le_iff₀ (by positivity)]
      have h0 : 0 ≤ 16 * q.p * wmax ^ 3 * b := by positivity
      calc 16 * q.p ^ 2 * wmax ^ 3 * b = 16 * q.p * wmax ^ 3 * b * q.p := by ring
        _ ≤ 16 * q.p * wmax ^ 3 * b * R ^ 2 :=
          mul_le_mul_of_nonneg_left (hp1.trans (one_le_pow₀ hR)) h0
    have h3 := mul_le_mul_of_nonneg_right h2 hI0
    unfold starForm
    linarith
  have hB0 : 0 ≤ 3 * R * jNormSq f + 16 * q.p * wmax ^ 3 * b * (negDist T H hE q).infNormSq f := by
    have hw0 : 0 ≤ wmax := by linarith
    positivity
  -- family A
  have hA1 : ∀ i, ((univ.filter fun C : T.Copy H => e ∈ C.1 ∧ i ∈ C.1.erase e).card : ℝ)
      ≤ copyBound V n / (n : ℝ) ^ 3 := by
    intro i
    by_cases hie : i = e
    · subst hie
      have h0 : (univ.filter fun C : T.Copy H => i ∈ C.1 ∧ i ∈ C.1.erase i) = ∅ :=
        filter_eq_empty_iff.2 fun C _ hC => by simp at hC
      rw [h0, card_empty, Nat.cast_zero]
      positivity
    · refine le_trans (Nat.cast_le.2 (card_le_card fun C hC => ?_))
        (card_copies_superset_le_copyBound hn _ (three_le_card_verts_union T hie))
      obtain ⟨heC, hiC⟩ := (mem_filter.1 hC).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← verts_pair]
      exact verts_mono T (insert_subset heC (singleton_subset_iff.2 (mem_of_mem_erase hiC)))
  have hA2 : ∀ i, Disjoint (T.verts {e}) (T.verts {i}) →
      ((univ.filter fun C : T.Copy H => e ∈ C.1 ∧ i ∈ C.1.erase e).card : ℝ)
        ≤ copyBound V n / (n : ℝ) ^ 4 := by
    intro i hdis
    refine le_trans (Nat.cast_le.2 (card_le_card fun C hC => ?_))
      (card_copies_superset_le_copyBound hn _ (four_le_card_verts_union T hdis))
    obtain ⟨heC, hiC⟩ := (mem_filter.1 hC).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← verts_pair]
    exact verts_mono T (insert_subset heC (singleton_subset_iff.2 (mem_of_mem_erase hiC)))
  have hZA := sum_mul_anchor_le T e _ (fun i => Nat.cast_nonneg _) hA1 hA2 (by positivity) hB0
    (fun w j => starForm T H hE q R f w j) (fun w j => starForm_nonneg hR0 f w j) hS
  -- family B
  have hBsub : ∀ (i : ι) (k : ℕ),
      (∀ w ∈ T.verts {e}, k ≤ (insert w (T.verts {i})).card) →
      ((univ.filter fun C : T.Copy H =>
          (e ∉ C.1 ∧ ∃ w ∈ T.verts {e}, w ∈ T.verts C.1) ∧ i ∈ C.1).card : ℝ)
        ≤ 2 * copyBound V n / (n : ℝ) ^ k := by
    intro i k hk
    have hsub : (univ.filter fun C : T.Copy H =>
          (e ∉ C.1 ∧ ∃ w ∈ T.verts {e}, w ∈ T.verts C.1) ∧ i ∈ C.1)
        ⊆ (T.verts {e}).biUnion fun w =>
          univ.filter fun C : T.Copy H => insert w (T.verts {i}) ⊆ T.verts C.1 := by
      intro C hC
      obtain ⟨⟨-, w, hw, hwC⟩, hiC⟩ := (mem_filter.1 hC).2
      exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨mem_univ _,
        insert_subset hwC (verts_mono T (singleton_subset_iff.2 hiC))⟩⟩
    calc ((univ.filter fun C : T.Copy H =>
          (e ∉ C.1 ∧ ∃ w ∈ T.verts {e}, w ∈ T.verts C.1) ∧ i ∈ C.1).card : ℝ)
        ≤ (((T.verts {e}).biUnion fun w =>
            univ.filter fun C : T.Copy H => insert w (T.verts {i}) ⊆ T.verts C.1).card : ℝ) :=
          Nat.cast_le.2 (card_le_card hsub)
      _ ≤ ∑ w ∈ T.verts {e},
            ((univ.filter fun C : T.Copy H => insert w (T.verts {i}) ⊆ T.verts C.1).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _w ∈ T.verts {e}, copyBound V n / (n : ℝ) ^ k :=
          sum_le_sum fun w hw => card_copies_superset_le_copyBound hn _ (hk w hw)
      _ = 2 * copyBound V n / (n : ℝ) ^ k := by
          rw [sum_const, card_verts_singleton, nsmul_eq_mul]
          push_cast
          ring
  have hZB := sum_mul_anchor_le T e _ (fun i => Nat.cast_nonneg _)
    (fun i => hBsub i 2 fun w _ => two_le_card_insert_verts T w i)
    (fun i hdis => hBsub i 3 fun w hw =>
      three_le_card_insert_verts T (disjoint_left.1 hdis hw)) (by positivity) hB0
    (fun w j => starForm T H hE q R f w j) (fun w j => starForm_nonneg hR0 f w j) hS
  -- the family sizes
  have hnA : ((univ.filter fun C : T.Copy H => e ∈ C.1).card : ℝ)
      ≤ copyBound V n / (n : ℝ) ^ 2 := by
    refine le_trans (Nat.cast_le.2 (card_le_card fun C hC => ?_))
      (card_copies_superset_le_copyBound hn (T.verts {e}) (card_verts_singleton T e).symm.le)
    exact mem_filter.2 ⟨mem_univ _,
      verts_mono T (singleton_subset_iff.2 (mem_filter.1 hC).2)⟩
  have hnB : ((univ.filter fun C : T.Copy H =>
        e ∉ C.1 ∧ ∃ w ∈ T.verts {e}, w ∈ T.verts C.1).card : ℝ)
      ≤ 2 * copyBound V n / n := by
    have hsub : (univ.filter fun C : T.Copy H => e ∉ C.1 ∧ ∃ w ∈ T.verts {e}, w ∈ T.verts C.1)
        ⊆ (T.verts {e}).biUnion fun w =>
          univ.filter fun C : T.Copy H => ({w} : Finset W) ⊆ T.verts C.1 := by
      intro C hC
      obtain ⟨-, w, hw, hwC⟩ := (mem_filter.1 hC).2
      exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨mem_univ _, singleton_subset_iff.2 hwC⟩⟩
    calc ((univ.filter fun C : T.Copy H =>
          e ∉ C.1 ∧ ∃ w ∈ T.verts {e}, w ∈ T.verts C.1).card : ℝ)
        ≤ (((T.verts {e}).biUnion fun w =>
            univ.filter fun C : T.Copy H => ({w} : Finset W) ⊆ T.verts C.1).card : ℝ) :=
          Nat.cast_le.2 (card_le_card hsub)
      _ ≤ ∑ w ∈ T.verts {e},
            ((univ.filter fun C : T.Copy H => ({w} : Finset W) ⊆ T.verts C.1).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _w ∈ T.verts {e}, copyBound V n / (n : ℝ) ^ 1 :=
          sum_le_sum fun w _ => card_copies_superset_le_copyBound hn _ (card_singleton w).symm.le
      _ = 2 * copyBound V n / n := by
          rw [sum_const, card_verts_singleton, nsmul_eq_mul, pow_one]
          push_cast
          ring
  refine hsum.trans ?_
  unfold affConst
  exact affine_arith (Nat.cast_nonneg _) hp hp1 hR hn' hw hb hN hI0 hΛ hZA hZB hnA hnB

/-- **The comparison bound of the affine map** on every finite workspace (the per-query bound
`sum_jNormSq_phaseComm_affMap_le` divided by the number `M` of copies). -/
theorem affine_compBound [Nonempty (T.Copy H)] (hm : 2 ≤ H.edgeFinset.card) (hn : 1 ≤ n)
    {R : ℝ} (hR : 1 ≤ R) {wmax : ℝ} (hw : 1 ≤ wmax) {G : (ι → Bool) → Prop} [DecidablePred G]
    {b d : ℝ}
    (hI : ∀ U : Finset W, U.card ≤ Fintype.card V →
      Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) wmax G b d)
    (hr : ∀ C, rC T H hE q C ≤ 4) (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
      (affUpsilon T H hE q R)
      (fun _ => (Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n
        * (R / (q.p * n ^ 3) + 1 / (R * n ^ 2) + q.p / (R ^ 2 * n))))
      (fun _ => (Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n * wmax ^ 3 * b))
      Y :=
  compBound_stackMap T H hE q _ fun e f => by
    have h := sum_jNormSq_phaseComm_affMap_le hm hn hR hw hI hr e f
    have hM : 0 ≤ (Fintype.card (T.Copy H) : ℝ)⁻¹ := by positivity
    calc (Fintype.card (T.Copy H) : ℝ)⁻¹ * ∑ C : T.Copy H,
          jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
            (fun x : (negDist T H hE q).Supp => x.1) (affMap T H hE q R C) e * f)
        ≤ (Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n
            * (R / (q.p * n ^ 3) + 1 / (R * n ^ 2) + q.p / (R ^ 2 * n)) * jNormSq f
          + affConst H * copyBound V n * wmax ^ 3 * b * (negDist T H hE q).infNormSq f) :=
          mul_le_mul_of_nonneg_left h hM
      _ = _ := by ring

/-- **The promised bound of the affine map** (A2, steps 1–3 with the finder of S5): under the
hypotheses of `affine_compBound`, every algorithm deciding, with error at most `1/3` in `t` XOR
queries, whether a promised input of the host contains a copy of `H` satisfies
`(3/2)·2^{−v} ≤ (192(v + 2)t + v²) √(M⁻¹ κ Λ (R/(p n³) + 1/(R n²) + p/(R² n) + n² w³_max b))`,
`M` the number of copies, `κ = affConst H`, `Λ = copyBound V n`. -/
theorem affine_promised_bound [Nonempty (T.Copy H)] (hm : 2 ≤ H.edgeFinset.card) (hn : 1 ≤ n)
    {R : ℝ} (hR : 1 ≤ R) {wmax : ℝ} (hw : 1 ≤ wmax) {G : (ι → Bool) → Prop} [DecidablePred G]
    {b d : ℝ}
    (hI : ∀ U : Finset W, U.card ≤ Fintype.card V →
      Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) wmax G b d)
    (hr : ∀ C, rC T H hE q C ≤ 4) {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * Real.sqrt ((Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n
          * (R / (q.p * n ^ 3) + 1 / (R * n ^ 2) + q.p / (R ^ 2 * n) + n ^ 2 * wmax ^ 3 * b))) := by
  have := Host.nonempty_slot (T := T) hE
  have hR0 : 0 < R := by linarith
  have hp := q.pos
  have hb : 0 ≤ b := (hI ∅ (by simp)).b_nonneg
  have hw0 : 0 ≤ wmax := by linarith
  have hκ := affConst_pos (H := H)
  have hΛ := copyBound_nonneg V n
  have hα : 0 ≤ (Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n
      * (R / (q.p * n ^ 3) + 1 / (R * n ^ 2) + q.p / (R ^ 2 * n))) := by positivity
  have hβ : 0 ≤ (Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n * wmax ^ 3 * b) := by
    positivity
  have h := promised_finding_bound_of_forall T H hE q (affUpsilon T H hE q R)
    (affUpsilon_mulVec_ket hm hR0) (fun _ => hα) (fun _ => hβ)
    (fun Y _ _ => affine_compBound hm hn hR hw hI hr Y) A t hA
  rw [ciSup_const, sum_const, card_univ, nsmul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  have hι : (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast T.card_slot_le
  have hβ' := mul_le_mul_of_nonneg_right hι hβ
  calc (Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n
        * (R / (q.p * n ^ 3) + 1 / (R * n ^ 2) + q.p / (R ^ 2 * n)))
      + (Fintype.card ι : ℝ)
        * ((Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n * wmax ^ 3 * b))
      ≤ (Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n
        * (R / (q.p * n ^ 3) + 1 / (R * n ^ 2) + q.p / (R ^ 2 * n)))
      + (n : ℝ) ^ 2
        * ((Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n * wmax ^ 3 * b)) := by
        linarith
    _ = _ := by ring

end QueryBound

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
