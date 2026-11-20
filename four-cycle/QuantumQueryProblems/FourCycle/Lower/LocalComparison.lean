import QuantumQueryProblems.FourCycle.Lower.Distributions
import QuantumQueryComplexity.Quantum.Transfer.Sector

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The five-point local comparison map (Lemma `local`)

The local comparison of the paper's Section 2 ("A local comparison map", Lemma `lem:local`).
For a rectangle `C` and `y` in the support of `μ_C`, write `z` for the coordinates of `y` outside
`C`; these lie in `G_C`. The map `T_C` combines the workspace vectors at five negative inputs:
`(z, ∅)` (all four edges of `C` removed, `setC n C ∅ y`) and `(z, {i})` (only the edge `i` of
`C` kept, `setC n C {i} y`):

  `(T_C f)(z) = f₀ + ∑_{i ∈ C} (fᵢ − f₀) = ∑_{i ∈ C} fᵢ − 3 f₀`.

The resulting joint vector carries the probability weights of `μ_C` (`fiveMap`,
`wvec_fiveMap_mul`). The positive joint vectors `f₀` and `fᵢ` (`fZero`, `fOne`) have workspace
vectors `f(z, ∅)` and `f(z, {i})`, so `T_C f = f₀ + ∑ᵢ (fᵢ − f₀)` (`fiveMap_mul_eq`). The mass
identity `μ_C(z, C) = r_C μ(z, ∅)` (`posDist_mass_eq`) and the conditional-variance formula for
`‖Dᵢ f‖²` (`CondBern.jNormSq_condDiff_mul_eq`) give

  `E_{μ_C} ‖f₀‖² ≤ r_C ‖f‖²`,   `E_{μ_C} ‖fᵢ − f₀‖² ≤ (r_C / p) ‖Dᵢ f‖²`,

where `Dᵢ` is the conditional difference of `μ` (`FinDist.condDiff`). Norms are those of the
library's weighted coordinates (`jNormSq`), so they are taken under the law of the corresponding
input. All constants are explicit in terms of `r_C` (`rC`), which is at most `17` in the
parameter range of the lower bound (`rC_le`); the paper hides them in `≲`.

## Main results (Lemma `local`)

* `fiveMap_mulVec_ket` — constant preservation: `T_C|μ⟩ = |μ_C⟩`.
* `jNormSq_fiveMap_mul_le` — **(local)**, conditional-variance form:
  `‖T_C f‖² ≤ 5 r_C (‖f‖² + (1/p) ∑_{i∈C} ‖Dᵢ f‖²)`.
* `jNormSq_fiveMap_mul_le_div` — **(local)**, operator form: `‖T_C f‖² ≤ (25 r_C / p) ‖f‖²`.
* `phaseComm_fiveMap_of_not_mem` — `Q⁺ₑT_C = T_CQₑ` for `e ∉ C`: the local query discrepancy
  vanishes.
* `phaseComm_fiveMap_mul_of_mem` — for `e ∈ C`,
  `(Q⁺ₑT_C − T_CQₑ) f = −2 ∑_{i∈C∖e} (fᵢ − f₀)`.
* `jNormSq_phaseComm_fiveMap_mul_le` — **(localphase)**:
  `‖(Q⁺ₑT_C − T_CQₑ) f‖² ≤ (12 r_C / p) ∑_{i∈C∖e} ‖Dᵢ f‖²`.
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity
open scoped Matrix

variable (n : ℕ) (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-- The positive joint vector `f₀` for the rectangle `C`, with workspace vector `f(z, ∅)` at
`y = (z, C)`. -/
noncomputable def fZero (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A) :
    JVec (posDist n q C).Supp A :=
  (posDist n q C).ofWvec fun y => (negDist n q).wvecAt f (setC n C ∅ y.1)

/-- The positive joint vector `fᵢ` for the rectangle `C`, with workspace vector `f(z, {i})` at
`y = (z, C)`. -/
noncomputable def fOne (C : Rect (Fin n) (Fin n)) (i : Fin n × Fin n)
    (f : JVec (negDist n q).Supp A) : JVec (posDist n q C).Supp A :=
  (posDist n q C).ofWvec fun y => (negDist n q).wvecAt f (setC n C {i} y.1)

/-- **The five-point map** `T_C : X → Y_C`, as a matrix between the input registers: the entry
at `(y, x)` is `√μ_C(y) / √μ(x)` times `1` if `x = (z, {i})` for an edge `i` of `C`, times `−3`
if `x = (z, ∅)`, and `0` otherwise (where `z` is the outside part of `y`). -/
noncomputable def fiveMap (C : Rect (Fin n) (Fin n)) :
    Matrix (posDist n q C).Supp (negDist n q).Supp ℂ :=
  fun y x =>
    ((Real.sqrt ((posDist n q C).mass y) / Real.sqrt ((negDist n q).mass x) : ℝ) : ℂ) *
      ((∑ i ∈ C.edges, if x.1 = setC n C {i} y.1 then 1 else 0)
        - 3 * if x.1 = setC n C ∅ y.1 then 1 else 0)

/-! ### Private helpers -/

section Helpers

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

private lemma wvec_add'' (ρ : FinDist Ω) (f g : JVec ρ.Supp A) (x : ρ.Supp) :
    ρ.wvec (f + g) x = ρ.wvec f x + ρ.wvec g x := by
  funext a
  simp [FinDist.wvec, mul_add]

private lemma wvec_sub'' (ρ : FinDist Ω) (f g : JVec ρ.Supp A) (x : ρ.Supp) :
    ρ.wvec (f - g) x = ρ.wvec f x - ρ.wvec g x := by
  funext a
  simp [FinDist.wvec, mul_sub]

private lemma wvec_smul'' (ρ : FinDist Ω) (c : ℂ) (f : JVec ρ.Supp A) (x : ρ.Supp) :
    ρ.wvec (c • f) x = c • ρ.wvec f x := by
  funext a
  simp only [FinDist.wvec, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma wvec_sum'' (ρ : FinDist Ω) {β : Type*} (s : Finset β) (f : β → JVec ρ.Supp A)
    (x : ρ.Supp) : ρ.wvec (∑ i ∈ s, f i) x = ∑ i ∈ s, ρ.wvec (f i) x := by
  funext a
  simp [FinDist.wvec, Finset.mul_sum, Matrix.sum_apply]

private lemma wvec_diagonal_mul (ρ : FinDist Ω) (d : ρ.Supp → ℂ) (f : JVec ρ.Supp A)
    (x : ρ.Supp) : ρ.wvec (Matrix.diagonal d * f) x = d x • ρ.wvec f x := by
  funext a
  simp only [FinDist.wvec, Pi.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  ring

private lemma eq_of_wvec (ρ : FinDist Ω) {f g : JVec ρ.Supp A}
    (h : ∀ x, ρ.wvec f x = ρ.wvec g x) : f = g := by
  rw [← ρ.ofWvec_wvec f, ← ρ.ofWvec_wvec g]
  congr 1
  funext x
  exact h x

private lemma sum_ite_mul_wvec (ρ : FinDist Ω) (f : JVec ρ.Supp A) (z : Ω) (a : A) :
    ∑ x : ρ.Supp, (if x.1 = z then (1 : ℂ) else 0) * ρ.wvec f x a = ρ.wvecAt f z a := by
  by_cases h : 0 < ρ.mass z
  · rw [Finset.sum_eq_single ⟨z, h⟩, FinDist.wvecAt, dite_eq_left h, ite_eq_left rfl, one_mul]
    · intro x _ hx
      rw [ite_eq_right (fun h' => hx (Subtype.ext h')), zero_mul]
    · simp
  · rw [FinDist.wvecAt, dite_eq_right h]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right (fun h' => h (by rw [← h']; exact x.2)), zero_mul]

private lemma sum_ite_eq_one (ρ : FinDist Ω) {z : Ω} (hz : 0 < ρ.mass z) :
    ∑ x : ρ.Supp, (if x.1 = z then (1 : ℂ) else 0) = 1 := by
  rw [Finset.sum_eq_single ⟨z, hz⟩ (fun x _ hx => ite_eq_right fun h => hx (Subtype.ext h))
    (by simp)]
  exact ite_eq_left rfl

private lemma wvec_readPhase_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : FinDist (ι → Bool)) (e : ι) (f : JVec ρ.Supp A) (x : ρ.Supp) :
    ρ.wvec (readPhase (fun x : ρ.Supp => x.1) e * f) x
      = (if x.1 e then (-1 : ℂ) else 1) • ρ.wvec f x := by
  rw [readPhase, wvec_diagonal_mul]

private lemma wvecAt_readPhase_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : FinDist (ι → Bool)) (e : ι) (f : JVec ρ.Supp A) (z : ι → Bool) :
    ρ.wvecAt (readPhase (fun x : ρ.Supp => x.1) e * f) z
      = (if z e then (-1 : ℂ) else 1) • ρ.wvecAt f z := by
  by_cases h : 0 < ρ.mass z
  · rw [FinDist.wvecAt, FinDist.wvecAt, dite_eq_left h, dite_eq_left h, wvec_readPhase_mul]
  · rw [FinDist.wvecAt, FinDist.wvecAt, dite_eq_right h, dite_eq_right h, smul_zero]

private lemma sum_le_sum_of_injective {α β : Type*} [Fintype α] [Fintype β] {φ : α → β}
    (hφ : Function.Injective φ) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ a, g (φ a) ≤ ∑ b, g b := by
  classical
  rw [← Finset.sum_image (fun a _ b _ h => hφ h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hg b

private lemma normSq_sum_le {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    Complex.normSq (∑ k ∈ s, z k) ≤ s.card * ∑ k ∈ s, Complex.normSq (z k) := by
  rw [Complex.normSq_eq_norm_sq]
  calc ‖∑ k ∈ s, z k‖ ^ 2 ≤ (∑ k ∈ s, ‖z k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ s.card * ∑ k ∈ s, ‖z k‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun k => ‖z k‖)
    _ = _ := by simp [Complex.normSq_eq_norm_sq]

private lemma jNormSq_sum_le {X : Type} [Fintype X] {ι : Type*} (s : Finset ι)
    (g : ι → JVec X A) : jNormSq (∑ k ∈ s, g k) ≤ s.card * ∑ k ∈ s, jNormSq (g k) := by
  simp only [jNormSq, qNormSq_def, Matrix.sum_apply]
  calc ∑ x, ∑ a, Complex.normSq (∑ k ∈ s, g k x a)
      ≤ ∑ x, ∑ a, s.card * ∑ k ∈ s, Complex.normSq (g k x a) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => normSq_sum_le s _
    _ = s.card * ∑ k ∈ s, ∑ x, ∑ a, Complex.normSq (g k x a) := by
        simp only [← Finset.mul_sum]
        congr 1
        calc ∑ x, ∑ a, ∑ k ∈ s, Complex.normSq (g k x a)
            = ∑ x, ∑ k ∈ s, ∑ a, Complex.normSq (g k x a) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = _ := Finset.sum_comm

private lemma jNormSq_add_sum_le {X : Type} [Fintype X] {ι : Type*} (a : JVec X A)
    (s : Finset ι) (h : ι → JVec X A) :
    jNormSq (a + ∑ i ∈ s, h i) ≤ (s.card + 1) * (jNormSq a + ∑ i ∈ s, jNormSq (h i)) := by
  have e1 : a + ∑ i ∈ s, h i = ∑ k : Option s, Option.elim k a (fun i => h i) := by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, Finset.sum_coe_sort s h]
  have e2 : jNormSq a + ∑ i ∈ s, jNormSq (h i)
      = ∑ k : Option s, jNormSq (Option.elim k a (fun i => h i)) := by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [Finset.sum_coe_sort s (fun i => jNormSq (h i))]
  rw [e1, e2]
  have := jNormSq_sum_le (Finset.univ : Finset (Option s)) fun k => Option.elim k a (fun i => h i)
  simpa [Finset.card_univ, Fintype.card_option] using this

private lemma jNormSq_smul'' {X : Type} [Fintype X] (c : ℂ) (f : JVec X A) :
    jNormSq (c • f) = Complex.normSq c * jNormSq f := by
  unfold jNormSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => qNormSq_smul c (f x)

open scoped MatrixOrder in
private lemma jNormSq_condDiff_mul_le {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] (ρ : FinDist (ι → σ)) (i : ι) (f : JVec ρ.Supp A) :
    jNormSq (ρ.condDiff i * f) ≤ jNormSq f := by
  have h : (ρ.condDiff i)ᴴ * ρ.condDiff i ≤ ((1 : ℝ) : ℂ) • (1 : Matrix ρ.Supp ρ.Supp ℂ) := by
    rw [(ρ.condDiff_isHermitian i).eq, ρ.condDiff_mul_self, Complex.ofReal_one, one_smul]
    exact ρ.condDiff_le_one i
  simpa using jNormSq_mul_le_smul h f

end Helpers

section SetC

private lemma setC_of_mem {C : Rect (Fin n) (Fin n)} {i : Fin n × Fin n} (hi : i ∈ C.edges)
    (U : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) : setC n C U x i = decide (i ∈ U) := by
  simp [setC, hi]

private lemma setC_of_not_mem {C : Rect (Fin n) (Fin n)} {i : Fin n × Fin n} (hi : i ∉ C.edges)
    (U : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) : setC n C U x i = x i := by
  simp [setC, hi]

private lemma present_of_uniqueRect {C : Rect (Fin n) (Fin n)} {y : Fin n × Fin n → Bool}
    (hy : UniqueRect n C y) : C.Present y :=
  (hy C).mpr rfl

private lemma setC_edges_setC (C : Rect (Fin n) (Fin n)) (U : Finset (Fin n × Fin n))
    (y : Fin n × Fin n → Bool) : setC n C C.edges (setC n C U y) = setC n C C.edges y := by
  funext i
  by_cases hi : i ∈ C.edges <;> simp [setC, hi]

private lemma setC_edges_of_present {C : Rect (Fin n) (Fin n)} {y : Fin n × Fin n → Bool}
    (hy : C.Present y) : setC n C C.edges y = y := by
  funext i
  by_cases hi : i ∈ C.edges
  · simp [setC, hi, hy i hi]
  · simp [setC, hi]

private lemma eq_of_setC_empty_eq {C : Rect (Fin n) (Fin n)} {y y' : Fin n × Fin n → Bool}
    (hy : UniqueRect n C y) (hy' : UniqueRect n C y') (h : setC n C ∅ y = setC n C ∅ y') :
    y = y' := by
  rw [← setC_edges_of_present n (present_of_uniqueRect n hy), ← setC_edges_setC n C ∅ y,
    h, setC_edges_setC, setC_edges_of_present n (present_of_uniqueRect n hy')]

private lemma update_setC_empty {C : Rect (Fin n) (Fin n)} {i : Fin n × Fin n}
    (hi : i ∈ C.edges) (y : Fin n × Fin n → Bool) :
    Function.update (setC n C ∅ y) i true = setC n C {i} y := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [setC, hi]
  · rw [Function.update_of_ne hj]
    by_cases hjC : j ∈ C.edges <;> simp [setC, hjC, hj]

private lemma singleton_ssubset_edges (C : Rect (Fin n) (Fin n)) {i : Fin n × Fin n}
    (hi : i ∈ C.edges) : {i} ⊂ C.edges := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hi, fun h => ?_⟩
  have := Rect.card_edges C
  rw [← h, Finset.card_singleton] at this
  norm_num at this

private lemma empty_ssubset_edges (C : Rect (Fin n) (Fin n)) :
    (∅ : Finset (Fin n × Fin n)) ⊂ C.edges :=
  Finset.empty_ssubset.mpr (Finset.card_pos.mp (by rw [Rect.card_edges]; norm_num))

private lemma free_setC_empty (C : Rect (Fin n) (Fin n)) {y : Fin n × Fin n → Bool}
    (hy : UniqueRect n C y) {i : Fin n × Fin n} (hi : i ∈ C.edges) :
    (negCB n q).Free i (setC n C ∅ y) := by
  unfold CondBern.Free
  rw [update_setC_empty n hi, ← CondBern.mass_pos_iff]
  exact mass_pos_negDist_setC n q C hy (singleton_ssubset_edges n C hi)

private lemma uniq {C : Rect (Fin n) (Fin n)} (y : (posDist n q C).Supp) : UniqueRect n C y.1 :=
  (mass_pos_posDist_iff n q C y.1).mp y.2

/-- The negative input `(z, ∅)`, as a support point of `μ`. -/
private noncomputable def emptyPt (C : Rect (Fin n) (Fin n)) (y : (posDist n q C).Supp) :
    (negDist n q).Supp :=
  ⟨setC n C ∅ y.1, mass_pos_negDist_setC n q C (uniq n q y) (empty_ssubset_edges n C)⟩

private lemma emptyPt_coe (C : Rect (Fin n) (Fin n)) (y : (posDist n q C).Supp) :
    (emptyPt n q C y).1 = setC n C ∅ y.1 := rfl

private lemma emptyPt_injective (C : Rect (Fin n) (Fin n)) :
    Function.Injective (emptyPt n q C) := by
  intro y y' h
  exact Subtype.ext (eq_of_setC_empty_eq n (uniq n q y) (uniq n q y')
    (by rw [← emptyPt_coe, ← emptyPt_coe, h]))

end SetC

/-- **The map `T_C`**: it combines the workspace vectors at the five inputs `(z, {i})` and
`(z, ∅)`, `(T_C f)(z) = ∑_{i∈C} f(z, {i}) − 3 f(z, ∅)`. -/
theorem wvec_fiveMap_mul (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A)
    (y : (posDist n q C).Supp) :
    (posDist n q C).wvec (fiveMap n q C * f) y
      = ∑ i ∈ C.edges, (negDist n q).wvecAt f (setC n C {i} y.1)
        - (3 : ℂ) • (negDist n q).wvecAt f (setC n C ∅ y.1) := by
  have hν : (Real.sqrt ((posDist n q C).mass y) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr y.2).ne'
  funext a
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_ite_mul_wvec]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [FinDist.wvec, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hμ : (Real.sqrt ((negDist n q).mass x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr x.2).ne'
  simp only [fiveMap]
  rw [← Finset.sum_mul]
  push_cast
  field_simp

/-- `T_C f = f₀ + ∑_{i∈C} (fᵢ − f₀)`. -/
theorem fiveMap_mul_eq (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A) :
    fiveMap n q C * f = fZero n q C f + ∑ i ∈ C.edges, (fOne n q C i f - fZero n q C f) := by
  refine eq_of_wvec (posDist n q C) fun y => ?_
  rw [wvec_fiveMap_mul, wvec_add'', wvec_sum'']
  simp only [wvec_sub'', fZero, fOne, FinDist.wvec_ofWvec]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Rect.card_edges]
  module

/-- **Lemma `local`, first estimate of the proof**: `E_{μ_C} ‖f₀‖² ≤ r_C ‖f‖²`. -/
theorem jNormSq_fZero_le (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A) :
    jNormSq (fZero n q C f) ≤ rC n q C * jNormSq f := by
  set g : (negDist n q).Supp → ℝ :=
    fun x => (negDist n q).mass x * qNormSq ((negDist n q).wvec f x) with hg
  have key : ∀ y : (posDist n q C).Supp,
      (posDist n q C).mass y * qNormSq ((posDist n q C).wvec (fZero n q C f) y)
        = rC n q C * g (emptyPt n q C y) := by
    intro y
    rw [hg]
    dsimp only
    rw [fZero, FinDist.wvec_ofWvec, posDist_mass_eq n q C (uniq n q y), ← FinDist.wvecAt_coe,
      emptyPt_coe, mul_assoc]
  rw [FinDist.jNormSq_eq_sum_wvec, FinDist.jNormSq_eq_sum_wvec, Finset.sum_congr rfl
    fun y _ => key y, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_injective (emptyPt_injective n q C) g
    fun x => mul_nonneg ((negDist n q).mass_nonneg _) (qNormSq_nonneg _)) (rC_pos n q C).le

/-- **Lemma `local`, second estimate of the proof**: `E_{μ_C} ‖fᵢ − f₀‖² ≤ (r_C / p) ‖Dᵢ f‖²`
for an edge `i` of `C`. -/
theorem jNormSq_fOne_sub_fZero_le (C : Rect (Fin n) (Fin n)) {i : Fin n × Fin n}
    (hi : i ∈ C.edges) (f : JVec (negDist n q).Supp A) :
    jNormSq (fOne n q C i f - fZero n q C f)
      ≤ rC n q C / q.p * jNormSq ((negDist n q).condDiff i * f) := by
  have hp := q.pos
  set g : (negDist n q).Supp → ℝ := fun x =>
    if x.1 i = false ∧ (negCB n q).Free i x.1 then
      q.p * (negDist n q).mass x *
        qNormSq ((negDist n q).wvecAt f (Function.update x.1 i true) - (negDist n q).wvec f x)
    else 0 with hg
  have hD : jNormSq ((negDist n q).condDiff i * f) = ∑ x, g x :=
    CondBern.jNormSq_condDiff_mul_eq (negCB n q) i f
  have key : ∀ y : (posDist n q C).Supp, (posDist n q C).mass y
      * qNormSq ((posDist n q C).wvec (fOne n q C i f - fZero n q C f) y)
        = rC n q C / q.p * g (emptyPt n q C y) := by
    intro y
    have hy := uniq n q y
    rw [hg]
    dsimp only
    rw [ite_eq_left ⟨by rw [emptyPt_coe, setC_of_mem n hi]; rfl,
      by rw [emptyPt_coe]; exact free_setC_empty n q C hy hi⟩, wvec_sub'', fOne, fZero,
      FinDist.wvec_ofWvec, FinDist.wvec_ofWvec, posDist_mass_eq n q C hy,
      ← FinDist.wvecAt_coe, emptyPt_coe, update_setC_empty n hi]
    field_simp
  rw [hD, FinDist.jNormSq_eq_sum_wvec, Finset.sum_congr rfl fun y _ => key y, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_injective (emptyPt_injective n q C) g
    fun x => ?_) (div_nonneg (rC_pos n q C).le hp.le)
  rw [hg]
  dsimp only
  split_ifs
  · exact mul_nonneg (mul_nonneg hp.le ((negDist n q).mass_nonneg _)) (qNormSq_nonneg _)
  · exact le_rfl

/-- **Lemma `local`, constant preservation**: `T_C|μ⟩ = |μ_C⟩`. -/
theorem fiveMap_mulVec_ket (C : Rect (Fin n) (Fin n)) :
    fiveMap n q C *ᵥ (negDist n q).ket = (posDist n q C).ket := by
  funext y
  have hy := uniq n q y
  have hcoef : ∀ x : (negDist n q).Supp,
      fiveMap n q C y x * (negDist n q).ket x
        = ((Real.sqrt ((posDist n q C).mass y) : ℝ) : ℂ) *
          ((∑ i ∈ C.edges, if x.1 = setC n C {i} y.1 then 1 else 0)
            - 3 * if x.1 = setC n C ∅ y.1 then 1 else 0) := by
    intro x
    have hμ : (Real.sqrt ((negDist n q).mass x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr x.2).ne'
    simp only [fiveMap, FinDist.ket]
    push_cast
    field_simp
  simp only [Matrix.mulVec, dotProduct, hcoef]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.mul_sum,
    Finset.sum_congr rfl fun i hi => sum_ite_eq_one (negDist n q)
      (mass_pos_negDist_setC n q C hy (singleton_ssubset_edges n C hi)),
    sum_ite_eq_one (negDist n q) (mass_pos_negDist_setC n q C hy (empty_ssubset_edges n C)),
    Finset.sum_const, Rect.card_edges, FinDist.ket]
  norm_num

/-- **(local)**, conditional-variance form:
`‖T_C f‖² ≤ 5 r_C (‖f‖² + (1/p) ∑_{i∈C} ‖Dᵢ f‖²)`. -/
theorem jNormSq_fiveMap_mul_le (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A) :
    jNormSq (fiveMap n q C * f)
      ≤ 5 * rC n q C * (jNormSq f
          + 1 / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * f)) := by
  rw [fiveMap_mul_eq]
  have key := jNormSq_add_sum_le (fZero n q C f) C.edges
    (fun i => fOne n q C i f - fZero n q C f)
  rw [Rect.card_edges] at key
  have h0 := jNormSq_fZero_le n q C f
  have h1 : ∑ i ∈ C.edges, jNormSq (fOne n q C i f - fZero n q C f)
      ≤ rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * f) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => jNormSq_fOne_sub_fZero_le n q C hi f
  refine key.trans ?_
  rw [show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num]
  calc (5 : ℝ) * (jNormSq (fZero n q C f)
          + ∑ i ∈ C.edges, jNormSq (fOne n q C i f - fZero n q C f))
      ≤ 5 * (rC n q C * jNormSq f
          + rC n q C / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * f)) := by
        gcongr
    _ = _ := by ring

/-- **(local)**, operator form: `‖T_C f‖² ≤ (25 r_C / p) ‖f‖²`. -/
theorem jNormSq_fiveMap_mul_le_div (C : Rect (Fin n) (Fin n)) (f : JVec (negDist n q).Supp A) :
    jNormSq (fiveMap n q C * f) ≤ 25 * rC n q C / q.p * jNormSq f := by
  have h := jNormSq_fiveMap_mul_le n q C f
  have hD : ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * f) ≤ 4 * jNormSq f := by
    calc _ ≤ ∑ i ∈ C.edges, jNormSq f :=
          Finset.sum_le_sum fun i _ => jNormSq_condDiff_mul_le _ i f
      _ = 4 * jNormSq f := by rw [Finset.sum_const, Rect.card_edges, nsmul_eq_mul]; norm_num
  have hp := q.pos
  have hr := rC_pos n q C
  have hf := jNormSq_nonneg f
  have hinv : 2 ≤ 1 / q.p := by rw [le_div_iff₀ hp]; linarith [q.le_half]
  refine h.trans ?_
  calc 5 * rC n q C * (jNormSq f
          + 1 / q.p * ∑ i ∈ C.edges, jNormSq ((negDist n q).condDiff i * f))
      ≤ 5 * rC n q C * (jNormSq f + 1 / q.p * (4 * jNormSq f)) := by gcongr
    _ ≤ 25 * rC n q C / q.p * jNormSq f := by
      have e : 25 * rC n q C / q.p * jNormSq f = 5 * rC n q C * (jNormSq f
          + 1 / q.p * (4 * jNormSq f)) + 5 * rC n q C * jNormSq f * (1 / q.p - 1) := by
        field_simp
        ring
      rw [e]
      have h4 : 0 ≤ 5 * rC n q C * jNormSq f := mul_nonneg (by linarith) hf
      have h5 : 0 ≤ 1 / q.p - 1 := by linarith
      have : 0 ≤ 5 * rC n q C * jNormSq f * (1 / q.p - 1) := mul_nonneg h4 h5
      linarith

/-- **Lemma `local`, `e ∉ C`**: the five inputs agree at `e`, so `Q⁺ₑT_C = T_CQₑ` and the local
query discrepancy vanishes. -/
theorem phaseComm_fiveMap_of_not_mem (C : Rect (Fin n) (Fin n)) {e : Fin n × Fin n}
    (he : e ∉ C.edges) :
    phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
      (fiveMap n q C) e = 0 := by
  ext y x
  simp only [phaseComm, readPhase, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.zero_apply]
  by_cases h : y.1 e = x.1 e
  · simp only [h]
    ring
  · have h1 : ∀ i ∈ C.edges, x.1 ≠ setC n C {i} y.1 := fun i _ hx =>
      h (by rw [hx, setC_of_not_mem n he])
    have h2 : x.1 ≠ setC n C ∅ y.1 := fun hx => h (by rw [hx, setC_of_not_mem n he])
    have h0 : fiveMap n q C y x = 0 := by
      simp only [fiveMap]
      rw [Finset.sum_eq_zero fun i hi => ite_eq_right (h1 i hi), ite_eq_right h2]
      simp
    rw [h0]
    ring

/-- **Lemma `local`, the phase difference**: for an edge `e` of `C`,
`(Q⁺ₑT_C − T_CQₑ) f = −2 ∑_{i∈C∖e} (fᵢ − f₀)`. -/
theorem phaseComm_fiveMap_mul_of_mem (C : Rect (Fin n) (Fin n)) {e : Fin n × Fin n}
    (he : e ∈ C.edges) (f : JVec (negDist n q).Supp A) :
    phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
        (fiveMap n q C) e * f
      = (-2 : ℂ) • ∑ i ∈ C.edges.erase e, (fOne n q C i f - fZero n q C f) := by
  have hcard : (C.edges.erase e).card = 3 := by
    rw [Finset.card_erase_of_mem he, Rect.card_edges]
  refine eq_of_wvec (posDist n q C) fun y => ?_
  have hye : y.1 e = true := present_of_uniqueRect n (uniq n q y) e he
  rw [phaseComm, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, wvec_sub'',
    wvec_readPhase_mul, wvec_fiveMap_mul, wvec_fiveMap_mul, wvec_smul'', wvec_sum'']
  simp only [wvecAt_readPhase_mul, wvec_sub'', fOne, fZero, FinDist.wvec_ofWvec, hye,
    setC_of_mem n he]
  rw [← Finset.add_sum_erase _ _ he, ← Finset.add_sum_erase _ _ he]
  have hsum : ∑ x ∈ C.edges.erase e,
      (if decide (e ∈ ({x} : Finset (Fin n × Fin n))) = true then (-1 : ℂ) else 1)
        • (negDist n q).wvecAt f (setC n C {x} y.1)
      = ∑ x ∈ C.edges.erase e, (negDist n q).wvecAt f (setC n C {x} y.1) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [ite_eq_right (by
      rw [decide_eq_true_eq, Finset.mem_singleton]
      exact fun h => Finset.ne_of_mem_erase hx h.symm), one_smul]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, hcard]
  simp only [Finset.mem_singleton_self, decide_true, Finset.notMem_empty, decide_false,
    Bool.false_eq_true, ↓reduceIte, one_smul]
  module

/-- **(localphase)**: for an edge `e` of `C`,
`‖(Q⁺ₑT_C − T_CQₑ) f‖² ≤ (12 r_C / p) ∑_{i∈C∖e} ‖Dᵢ f‖²`. -/
theorem jNormSq_phaseComm_fiveMap_mul_le (C : Rect (Fin n) (Fin n)) {e : Fin n × Fin n}
    (he : e ∈ C.edges) (f : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (fiveMap n q C) e * f)
      ≤ 12 * rC n q C / q.p
          * ∑ i ∈ C.edges.erase e, jNormSq ((negDist n q).condDiff i * f) := by
  have hcard : (C.edges.erase e).card = 3 := by
    rw [Finset.card_erase_of_mem he, Rect.card_edges]
  rw [phaseComm_fiveMap_mul_of_mem n q C he f, jNormSq_smul'']
  have h1 := jNormSq_sum_le (C.edges.erase e) fun i => fOne n q C i f - fZero n q C f
  rw [hcard] at h1
  have h2 : ∑ i ∈ C.edges.erase e, jNormSq (fOne n q C i f - fZero n q C f)
      ≤ rC n q C / q.p * ∑ i ∈ C.edges.erase e, jNormSq ((negDist n q).condDiff i * f) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      jNormSq_fOne_sub_fZero_le n q C (Finset.mem_of_mem_erase hi) f
  have h4 : Complex.normSq (-2) = 4 := by norm_num [Complex.normSq_apply]
  rw [h4]
  calc 4 * jNormSq (∑ i ∈ C.edges.erase e, (fOne n q C i f - fZero n q C f))
      ≤ 4 * (3 * (rC n q C / q.p
          * ∑ i ∈ C.edges.erase e, jNormSq ((negDist n q).condDiff i * f))) := by
        push_cast at h1
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

end QuantumQueryProblems.FourCycle
