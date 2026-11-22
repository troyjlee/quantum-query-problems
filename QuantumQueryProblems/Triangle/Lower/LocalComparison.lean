import QuantumQueryProblems.Triangle.Lower.Distributions
import QuantumQueryComplexity.Quantum.Records.ReadPhase
import QuantumQueryComplexity.Quantum.Transfer.Sector

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The four-input comparison map (Lemma 5.3)

The local comparison of Cornelissen–Gilani–Zhou [CGZ, Section 5.1].  For a candidate `T` and
`y` in the support of `μ_T`, the map `T_T` combines the workspace vectors at four negative inputs:
`y^∅` (all three edges of `T` removed) and `y^{i}` (only the edge `i` of `T` kept):

  `(T_T f)ʸ = ∑_{i ∈ T} f^{y^{i}} − 2 f^{y^∅}`   (5.7).

The resulting joint vector carries the probability weights of `μ_T` (`fourMap`,
`wvec_fourMap_mul`).  The positive joint vectors `f₀^(T)` and `f_i^(T)` (`fZero`, `fOne`) have
workspace vectors `f^{y^∅}` and `f^{y^{i}}`.  Then `T_T f = f₀ + ∑ᵢ (fᵢ − f₀)`, and (5.8) gives

  `‖f₀‖² ≤ r_T ‖f‖²`,   `‖fᵢ − f₀‖² ≤ (r_T / p) ‖Dᵢ f‖²`   (5.9),

where `Dᵢ` is the conditional difference of `μ₋` (`FinDist.condDiff`).  Constants are explicit
in terms of `r_T`, which is at most `9` under the density condition (`rT_le`).

## Main results (Lemma 5.3)

* `fourMap_mulVec_ket` — `T_T|μ₋⟩ = |μ_T⟩`.
* `jNormSq_fourMap_mul_le` — **(5.10)**: `‖T_T f‖² ≤ 4 r_T (‖f‖² + (1/p) ∑_{i∈T} ‖Dᵢ f‖²)`.
* `jNormSq_fourMap_mul_le_div` — **(5.11)**: `‖T_T f‖² ≤ (16 r_T / p) ‖f‖²`.
* `phaseComm_fourMap_of_not_mem` — `Q⁺ₑT_T = T_TQ⁻ₑ` for `e ∉ T`.
* `phaseComm_fourMap_mul_of_mem` — **(5.12)**: `(Q⁺ₑT_T − T_TQ⁻ₑ) f = −2 ∑_{i∈T∖e} (fᵢ − f₀)`.
* `jNormSq_phaseComm_fourMap_mul_le` — **(5.13)**:
  `‖(Q⁺ₑT_T − T_TQ⁻ₑ) f‖² ≤ (8 r_T / p) ∑_{i∈T∖e} ‖Dᵢ f‖²`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-- The positive joint vector `f₀^(T)`, with workspace vector `f^{y^∅}` at `y`. -/
noncomputable def fZero (T : Tri G) (f : JVec (negDist G q).Supp A) :
    JVec (posDist G q T).Supp A :=
  (posDist G q T).ofWvec fun y => (negDist G q).wvecAt f (setT G T ∅ y.1)

/-- The positive joint vector `f_i^(T)`, with workspace vector `f^{y^{i}}` at `y`. -/
noncomputable def fOne (T : Tri G) (i : Coord G) (f : JVec (negDist G q).Supp A) :
    JVec (posDist G q T).Supp A :=
  (posDist G q T).ofWvec fun y => (negDist G q).wvecAt f (setT G T {i} y.1)

/-- **The four-input map** `T_T : X → Y_T` (5.7), as a matrix between the input registers:
the entry at `(y, x)` is `√μ_T(y) / √μ₋(x)` times `1` if `x = y^{i}` for an edge `i` of `T`,
times `−2` if `x = y^∅`, and `0` otherwise. -/
noncomputable def fourMap (T : Tri G) : Matrix (posDist G q T).Supp (negDist G q).Supp ℂ :=
  fun y x =>
    ((Real.sqrt ((posDist G q T).mass y) / Real.sqrt ((negDist G q).mass x) : ℝ) : ℂ) *
      ((∑ i ∈ triEdges G T, if x.1 = setT G T {i} y.1 then 1 else 0)
        - 2 * if x.1 = setT G T ∅ y.1 then 1 else 0)

/-! ### Private helpers

The generic facts about weighted vectors come from the library (`FinDist.wvec_add`, …,
`jNormSq_finsetSum_le`, `FinDist.jNormSq_condDiff_mul_le`, `FinDist.wvec_readPhase_mul`). -/

section SetT

private lemma setT_of_mem {T : Tri G} {i : Coord G} (hi : i ∈ triEdges G T)
    (U : Finset (Coord G)) (x : Coord G → Bool) : setT G T U x i = decide (i ∈ U) := by
  simp [setT, hi]

private lemma setT_of_not_mem {T : Tri G} {i : Coord G} (hi : i ∉ triEdges G T)
    (U : Finset (Coord G)) (x : Coord G → Bool) : setT G T U x i = x i := by
  simp [setT, hi]

private lemma present_of_uniqueTri {T : Tri G} {y : Coord G → Bool} (hy : UniqueTri G T y) :
    Present G T y :=
  (hy T).mpr rfl

private lemma setT_triEdges_setT (T : Tri G) (U : Finset (Coord G)) (y : Coord G → Bool) :
    setT G T (triEdges G T) (setT G T U y) = setT G T (triEdges G T) y := by
  funext i
  by_cases hi : i ∈ triEdges G T <;> simp [setT, hi]

private lemma setT_triEdges_of_present {T : Tri G} {y : Coord G → Bool} (hy : Present G T y) :
    setT G T (triEdges G T) y = y := by
  funext i
  by_cases hi : i ∈ triEdges G T <;> simp [setT, hi, hy i]

private lemma eq_of_setT_empty_eq {T : Tri G} {y y' : Coord G → Bool} (hy : UniqueTri G T y)
    (hy' : UniqueTri G T y') (h : setT G T ∅ y = setT G T ∅ y') : y = y' := by
  rw [← setT_triEdges_of_present G (present_of_uniqueTri G hy), ← setT_triEdges_setT G T ∅ y,
    h, setT_triEdges_setT, setT_triEdges_of_present G (present_of_uniqueTri G hy')]

private lemma update_setT_empty {T : Tri G} {i : Coord G} (hi : i ∈ triEdges G T)
    (y : Coord G → Bool) : Function.update (setT G T ∅ y) i true = setT G T {i} y := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [setT, hi]
  · rw [Function.update_of_ne hj]
    by_cases hjT : j ∈ triEdges G T <;> simp [setT, hjT, hj]

private lemma singleton_ssubset_triEdges (T : Tri G) {i : Coord G} (hi : i ∈ triEdges G T) :
    {i} ⊂ triEdges G T := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hi, fun h => ?_⟩
  have := card_triEdges G T
  rw [← h, Finset.card_singleton] at this
  norm_num at this

private lemma empty_ssubset_triEdges (T : Tri G) : (∅ : Finset (Coord G)) ⊂ triEdges G T :=
  Finset.empty_ssubset.mpr (triEdges_nonempty G T)

private lemma free_setT_empty (T : Tri G) {y : Coord G → Bool} (hy : UniqueTri G T y)
    {i : Coord G} (hi : i ∈ triEdges G T) : (negCB G q).Free i (setT G T ∅ y) := by
  unfold CondBern.Free
  rw [update_setT_empty G hi, ← CondBern.mass_pos_iff]
  exact mass_pos_negDist_setT G q T hy (singleton_ssubset_triEdges G T hi)

private lemma uniq {T : Tri G} (y : (posDist G q T).Supp) : UniqueTri G T y.1 :=
  (mass_pos_posDist_iff G q T y.1).mp y.2

/-- The negative input `y^∅`, as a support point of `μ₋`. -/
private noncomputable def emptyPt (T : Tri G) (y : (posDist G q T).Supp) :
    (negDist G q).Supp :=
  ⟨setT G T ∅ y.1, mass_pos_negDist_setT G q T (uniq G q y) (empty_ssubset_triEdges G T)⟩

private lemma emptyPt_coe (T : Tri G) (y : (posDist G q T).Supp) :
    (emptyPt G q T y).1 = setT G T ∅ y.1 := rfl

private lemma emptyPt_injective (T : Tri G) : Function.Injective (emptyPt G q T) := by
  intro y y' h
  exact Subtype.ext (eq_of_setT_empty_eq G (uniq G q y) (uniq G q y')
    (by rw [← emptyPt_coe, ← emptyPt_coe, h]))

end SetT

/-- **(5.7)**: `T_T` combines the workspace vectors at the four inputs `y^{i}` and `y^∅`. -/
theorem wvec_fourMap_mul (T : Tri G) (f : JVec (negDist G q).Supp A)
    (y : (posDist G q T).Supp) :
    (posDist G q T).wvec (fourMap G q T * f) y
      = ∑ i ∈ triEdges G T, (negDist G q).wvecAt f (setT G T {i} y.1)
        - (2 : ℂ) • (negDist G q).wvecAt f (setT G T ∅ y.1) := by
  have hν : (Real.sqrt ((posDist G q T).mass y) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr y.2).ne'
  funext a
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← FinDist.sum_ite_mul_wvec]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [FinDist.wvec, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hμ : (Real.sqrt ((negDist G q).mass x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr x.2).ne'
  simp only [fourMap]
  rw [← Finset.sum_mul]
  push_cast
  field_simp

/-- `T_T f = f₀ + ∑_{i∈T} (fᵢ − f₀)`. -/
theorem fourMap_mul_eq (T : Tri G) (f : JVec (negDist G q).Supp A) :
    fourMap G q T * f = fZero G q T f + ∑ i ∈ triEdges G T, (fOne G q T i f - fZero G q T f) := by
  refine FinDist.eq_of_wvec (posDist G q T) fun y => ?_
  rw [wvec_fourMap_mul, FinDist.wvec_add, FinDist.wvec_sum]
  simp only [FinDist.wvec_sub, fZero, fOne, FinDist.wvec_ofWvec]
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_triEdges]
  module

/-- **(5.9), first part**: `‖f₀^(T)‖² ≤ r_T ‖f‖²`. -/
theorem jNormSq_fZero_le (T : Tri G) (f : JVec (negDist G q).Supp A) :
    jNormSq (fZero G q T f) ≤ rT G q T * jNormSq f := by
  set g : (negDist G q).Supp → ℝ :=
    fun x => (negDist G q).mass x * qNormSq ((negDist G q).wvec f x) with hg
  have key : ∀ y : (posDist G q T).Supp,
      (posDist G q T).mass y * qNormSq ((posDist G q T).wvec (fZero G q T f) y)
        = rT G q T * g (emptyPt G q T y) := by
    intro y
    rw [hg]
    dsimp only
    rw [fZero, FinDist.wvec_ofWvec, posDist_mass_eq G q T (uniq G q y), ← FinDist.wvecAt_coe,
      emptyPt_coe, mul_assoc]
  rw [FinDist.jNormSq_eq_sum_wvec, FinDist.jNormSq_eq_sum_wvec, Finset.sum_congr rfl
    fun y _ => key y, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_comp_le_sum_of_injective (emptyPt_injective G q T) g
    fun x => mul_nonneg ((negDist G q).mass_nonneg _) (qNormSq_nonneg _)) (rT_pos G q T).le

/-- **(5.9), second part**: `‖f_i^(T) − f₀^(T)‖² ≤ (r_T / p) ‖Dᵢ f‖²` for an edge `i` of `T`. -/
theorem jNormSq_fOne_sub_fZero_le (T : Tri G) {i : Coord G} (hi : i ∈ triEdges G T)
    (f : JVec (negDist G q).Supp A) :
    jNormSq (fOne G q T i f - fZero G q T f)
      ≤ rT G q T / q.p * jNormSq ((negDist G q).condDiff i * f) := by
  have hp := q.pos
  set g : (negDist G q).Supp → ℝ := fun x =>
    if x.1 i = false ∧ (negCB G q).Free i x.1 then
      q.p * (negDist G q).mass x *
        qNormSq ((negDist G q).wvecAt f (Function.update x.1 i true) - (negDist G q).wvec f x)
    else 0 with hg
  have hD : jNormSq ((negDist G q).condDiff i * f) = ∑ x, g x :=
    CondBern.jNormSq_condDiff_mul_eq (negCB G q) i f
  have key : ∀ y : (posDist G q T).Supp, (posDist G q T).mass y
      * qNormSq ((posDist G q T).wvec (fOne G q T i f - fZero G q T f) y)
        = rT G q T / q.p * g (emptyPt G q T y) := by
    intro y
    have hy := uniq G q y
    rw [hg]
    dsimp only
    rw [ite_eq_left ⟨by rw [emptyPt_coe, setT_of_mem G hi]; rfl,
      by rw [emptyPt_coe]; exact free_setT_empty G q T hy hi⟩, FinDist.wvec_sub, fOne, fZero,
      FinDist.wvec_ofWvec, FinDist.wvec_ofWvec, posDist_mass_eq G q T hy,
      ← FinDist.wvecAt_coe, emptyPt_coe, update_setT_empty G hi]
    field_simp
  rw [hD, FinDist.jNormSq_eq_sum_wvec, Finset.sum_congr rfl fun y _ => key y, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_comp_le_sum_of_injective (emptyPt_injective G q T) g
    fun x => ?_) (div_nonneg (rT_pos G q T).le hp.le)
  rw [hg]
  dsimp only
  split_ifs
  · exact mul_nonneg (mul_nonneg hp.le ((negDist G q).mass_nonneg _)) (qNormSq_nonneg _)
  · exact le_rfl

/-- **Lemma 5.3, initial states**: `T_T|μ₋⟩ = |μ_T⟩`. -/
theorem fourMap_mulVec_ket (T : Tri G) :
    fourMap G q T *ᵥ (negDist G q).ket = (posDist G q T).ket := by
  funext y
  have hy := uniq G q y
  have hcoef : ∀ x : (negDist G q).Supp,
      fourMap G q T y x * (negDist G q).ket x
        = ((Real.sqrt ((posDist G q T).mass y) : ℝ) : ℂ) *
          ((∑ i ∈ triEdges G T, if x.1 = setT G T {i} y.1 then 1 else 0)
            - 2 * if x.1 = setT G T ∅ y.1 then 1 else 0) := by
    intro x
    have hμ : (Real.sqrt ((negDist G q).mass x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr x.2).ne'
    simp only [fourMap, FinDist.ket]
    push_cast
    field_simp
  simp only [Matrix.mulVec, dotProduct, hcoef]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.mul_sum,
    Finset.sum_congr rfl fun i hi => FinDist.sum_ite_eq_one (negDist G q)
      (mass_pos_negDist_setT G q T hy (singleton_ssubset_triEdges G T hi)),
    FinDist.sum_ite_eq_one (negDist G q)
      (mass_pos_negDist_setT G q T hy (empty_ssubset_triEdges G T)),
    Finset.sum_const, card_triEdges, FinDist.ket]
  norm_num

/-- **(5.10)**: `‖T_T f‖² ≤ 4 r_T (‖f‖² + (1/p) ∑_{i∈T} ‖Dᵢ f‖²)`. -/
theorem jNormSq_fourMap_mul_le (T : Tri G) (f : JVec (negDist G q).Supp A) :
    jNormSq (fourMap G q T * f)
      ≤ 4 * rT G q T * (jNormSq f
          + 1 / q.p * ∑ i ∈ triEdges G T, jNormSq ((negDist G q).condDiff i * f)) := by
  rw [fourMap_mul_eq]
  have key := jNormSq_add_finsetSum_le (fZero G q T f) (triEdges G T)
    (fun i => fOne G q T i f - fZero G q T f)
  rw [card_triEdges] at key
  have h0 := jNormSq_fZero_le G q T f
  have h1 : ∑ i ∈ triEdges G T, jNormSq (fOne G q T i f - fZero G q T f)
      ≤ rT G q T / q.p * ∑ i ∈ triEdges G T, jNormSq ((negDist G q).condDiff i * f) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => jNormSq_fOne_sub_fZero_le G q T hi f
  refine key.trans ?_
  rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num]
  calc (4 : ℝ) * (jNormSq (fZero G q T f)
          + ∑ i ∈ triEdges G T, jNormSq (fOne G q T i f - fZero G q T f))
      ≤ 4 * (rT G q T * jNormSq f
          + rT G q T / q.p * ∑ i ∈ triEdges G T, jNormSq ((negDist G q).condDiff i * f)) := by
        gcongr
    _ = _ := by ring

/-- **(5.11)**: `‖T_T f‖² ≤ (16 r_T / p) ‖f‖²`. -/
theorem jNormSq_fourMap_mul_le_div (T : Tri G) (f : JVec (negDist G q).Supp A) :
    jNormSq (fourMap G q T * f) ≤ 16 * rT G q T / q.p * jNormSq f := by
  have h := jNormSq_fourMap_mul_le G q T f
  have hD : ∑ i ∈ triEdges G T, jNormSq ((negDist G q).condDiff i * f) ≤ 3 * jNormSq f := by
    calc _ ≤ ∑ i ∈ triEdges G T, jNormSq f :=
          Finset.sum_le_sum fun i _ => FinDist.jNormSq_condDiff_mul_le _ i f
      _ = 3 * jNormSq f := by rw [Finset.sum_const, card_triEdges, nsmul_eq_mul]; norm_num
  have hp := q.pos
  have hr := rT_pos G q T
  have hf := jNormSq_nonneg f
  have hinv : 2 ≤ 1 / q.p := by rw [le_div_iff₀ hp]; linarith [q.le_half]
  refine h.trans ?_
  calc 4 * rT G q T * (jNormSq f
          + 1 / q.p * ∑ i ∈ triEdges G T, jNormSq ((negDist G q).condDiff i * f))
      ≤ 4 * rT G q T * (jNormSq f + 1 / q.p * (3 * jNormSq f)) := by gcongr
    _ ≤ 16 * rT G q T / q.p * jNormSq f := by
      have e : 16 * rT G q T / q.p * jNormSq f = 4 * rT G q T * (jNormSq f
          + 1 / q.p * (3 * jNormSq f)) + 4 * rT G q T * jNormSq f * (1 / q.p - 1) := by
        field_simp
        ring
      rw [e]
      have h4 : 0 ≤ 4 * rT G q T * jNormSq f := mul_nonneg (by linarith) hf
      have h5 : 0 ≤ 1 / q.p - 1 := by linarith
      have : 0 ≤ 4 * rT G q T * jNormSq f * (1 / q.p - 1) := mul_nonneg h4 h5
      linarith

/-- **Lemma 5.3, `e ∉ T`**: the four inputs agree at `e`, so `Q⁺ₑT_T = T_TQ⁻ₑ`. -/
theorem phaseComm_fourMap_of_not_mem (T : Tri G) {e : Coord G} (he : e ∉ triEdges G T) :
    phaseComm (fun y : (posDist G q T).Supp => y.1) (fun x : (negDist G q).Supp => x.1)
      (fourMap G q T) e = 0 := by
  ext y x
  simp only [phaseComm, readPhase, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.zero_apply]
  by_cases h : y.1 e = x.1 e
  · simp only [h]
    ring
  · have h1 : ∀ i ∈ triEdges G T, x.1 ≠ setT G T {i} y.1 := fun i _ hx =>
      h (by rw [hx, setT_of_not_mem G he])
    have h2 : x.1 ≠ setT G T ∅ y.1 := fun hx => h (by rw [hx, setT_of_not_mem G he])
    have h0 : fourMap G q T y x = 0 := by
      simp only [fourMap]
      rw [Finset.sum_eq_zero fun i hi => ite_eq_right (h1 i hi), ite_eq_right h2]
      simp
    rw [h0]
    ring

/-- **(5.12)**: for an edge `e` of `T`, `(Q⁺ₑT_T − T_TQ⁻ₑ) f = −2 ∑_{i∈T∖e} (fᵢ − f₀)`. -/
theorem phaseComm_fourMap_mul_of_mem (T : Tri G) {e : Coord G} (he : e ∈ triEdges G T)
    (f : JVec (negDist G q).Supp A) :
    phaseComm (fun y : (posDist G q T).Supp => y.1) (fun x : (negDist G q).Supp => x.1)
        (fourMap G q T) e * f
      = (-2 : ℂ) • ∑ i ∈ (triEdges G T).erase e, (fOne G q T i f - fZero G q T f) := by
  have hcard : ((triEdges G T).erase e).card = 2 := by
    rw [Finset.card_erase_of_mem he, card_triEdges]
  refine FinDist.eq_of_wvec (posDist G q T) fun y => ?_
  have hye : y.1 e = true := present_of_uniqueTri G (uniq G q y) e he
  rw [phaseComm, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, FinDist.wvec_sub,
    FinDist.wvec_readPhase_mul, wvec_fourMap_mul, wvec_fourMap_mul, FinDist.wvec_smul,
    FinDist.wvec_sum]
  simp only [FinDist.wvecAt_readPhase_mul, FinDist.wvec_sub, fOne, fZero, FinDist.wvec_ofWvec, hye,
    setT_of_mem G he]
  rw [← Finset.add_sum_erase _ _ he, ← Finset.add_sum_erase _ _ he]
  have hsum : ∑ x ∈ (triEdges G T).erase e,
      (if decide (e ∈ ({x} : Finset (Coord G))) = true then (-1 : ℂ) else 1)
        • (negDist G q).wvecAt f (setT G T {x} y.1)
      = ∑ x ∈ (triEdges G T).erase e, (negDist G q).wvecAt f (setT G T {x} y.1) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [ite_eq_right (by
      rw [decide_eq_true_eq, Finset.mem_singleton]
      exact fun h => Finset.ne_of_mem_erase hx h.symm), one_smul]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, hcard]
  simp only [Finset.mem_singleton_self, decide_true, Finset.notMem_empty, decide_false,
    Bool.false_eq_true, ↓reduceIte, one_smul]
  module

/-- **(5.13)**: `‖(Q⁺ₑT_T − T_TQ⁻ₑ) f‖² ≤ (8 r_T / p) ∑_{i∈T∖e} ‖Dᵢ f‖²`. -/
theorem jNormSq_phaseComm_fourMap_mul_le (T : Tri G) {e : Coord G} (he : e ∈ triEdges G T)
    (f : JVec (negDist G q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist G q T).Supp => y.1)
        (fun x : (negDist G q).Supp => x.1) (fourMap G q T) e * f)
      ≤ 8 * rT G q T / q.p
          * ∑ i ∈ (triEdges G T).erase e, jNormSq ((negDist G q).condDiff i * f) := by
  have hcard : ((triEdges G T).erase e).card = 2 := by
    rw [Finset.card_erase_of_mem he, card_triEdges]
  rw [phaseComm_fourMap_mul_of_mem G q T he f, jNormSq_smul]
  have h1 := jNormSq_finsetSum_le ((triEdges G T).erase e) fun i => fOne G q T i f - fZero G q T f
  rw [hcard] at h1
  have h2 : ∑ i ∈ (triEdges G T).erase e, jNormSq (fOne G q T i f - fZero G q T f)
      ≤ rT G q T / q.p * ∑ i ∈ (triEdges G T).erase e, jNormSq ((negDist G q).condDiff i * f) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      jNormSq_fOne_sub_fZero_le G q T (Finset.mem_of_mem_erase hi) f
  have h4 : Complex.normSq (-2) = 4 := by norm_num [Complex.normSq_apply]
  rw [h4]
  calc 4 * jNormSq (∑ i ∈ (triEdges G T).erase e, (fOne G q T i f - fZero G q T f))
      ≤ 4 * (2 * (rT G q T / q.p
          * ∑ i ∈ (triEdges G T).erase e, jNormSq ((negDist G q).condDiff i * f))) := by
        push_cast at h1
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

end QuantumQueryProblems.Triangle.Lower
