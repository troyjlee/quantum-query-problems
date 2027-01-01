import QuantumQueryComplexity.Quantum.Records.Interaction

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The non-product indicator and Lemma 4.3 for it

Milestone E3 of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`, first part: a public copy of the
non-product indicator of the pinned QuantumQueryComplexity library (private `CondBern.NonProd`
in `QuantumQueryComplexity.Quantum.Records.Interaction`, pin `194b3f5`), and Lemma 4.3 of
Cornelissen–Gilani–Zhou (CGZ) with it in place of the interaction indicator
`Aᵢⱼ = CondBern.Interact`. Nothing here is specific to a pattern: `μ : CondBern ι` is any
conditioned Bernoulli law. `Quadratic.Pivot` builds Lemma 4.6 and the hypothesis `PivotBound`
on it; its docstring records why the endpoint plan needs them.

**The indicator.** For coordinates `i ≠ j` and a string `x`, the `{i, j}`-fibre of `x` is the four
strings `fibrePt i j x a b` (`xᵢ = a`, `xⱼ = b`, the other coordinates from `x`). `NonProd μ i j x`
says that the allowed settings of the fibre are exactly `{00, 10, 01}`: both single insertions
`fibrePt i j x true false` and `fibrePt i j x false true` avoid the forbidden sets, and the double
insertion `fibrePt i j x true true` does not. This is the three-setting event `Λᵢⱼ` of the working
notes (`cyclic-patterns.tex`, page "An estimate from occupied pivotal edges"). It depends only on
the coordinates outside `{i, j}` (`nonProd_congr`), is symmetric (`nonProd_comm`), and implies
`Aᵢⱼ` (`interact_of_nonProd`). The converse fails: `Aᵢⱼ` asks only for a forbidden set through
`i` and `j` that is one elsewhere, whether or not the single insertions are allowed; the driver
`Test/EndpointPivot.lean` checks a three-coordinate law where `A₀₁` holds and `N₀₁` does not.

## Main results

Write `Dₖ = μ.dist.condDiff k`, `[Dᵢ, Dⱼ] = μ.diffComm i j` and `Nᵢⱼ = nonProdOp μ i j`, the
diagonal operator of `NonProd μ i j`.

* `nonProdOp` is a Hermitian projection between `0` and `1` (`nonProdOp_isHermitian`,
  `nonProdOp_mul_self`, `nonProdOp_nonneg`, `nonProdOp_le_one`), symmetric in `i ≠ j`
  (`nonProdOp_comm`), that commutes with `Dᵢ` and `Dⱼ` (`commute_nonProdOp_condDiff_left`,
  `_right`) and lies below `Aᵢⱼ` (`nonProdOp_mul_interactOp`: `Nᵢⱼ Aᵢⱼ = Nᵢⱼ`).
* **The commutator lives on the non-product fibres**: `Nᵢⱼ [Dᵢ, Dⱼ] = [Dᵢ, Dⱼ] = [Dᵢ, Dⱼ] Nᵢⱼ`
  (`nonProdOp_mul_diffComm`, `diffComm_mul_nonProdOp`).
* **Lemma 4.3 with `Nᵢⱼ`** (`lemma_4_3_nonProd`), for `i ≠ j`:
  (4.17) `[Dᵢ,Dⱼ]†[Dᵢ,Dⱼ] ≤ p² Nᵢⱼ`;
  (4.18) `[Dᵢ,Dⱼ]†[Dᵢ,Dⱼ] ≤ p²(1+p)((NᵢⱼDᵢ)†NᵢⱼDᵢ + (NᵢⱼDⱼ)†NᵢⱼDⱼ)`;
  (4.19) `DᵢDⱼ + DⱼDᵢ ≥ −p Nᵢⱼ(Dᵢ + Dⱼ)`;
  (4.20) `‖([Dᵢ,Dⱼ]f)ˣ‖² ≤ 4p² Nᵢⱼ(x) ‖f‖∞²` at every support point, on every finite workspace.
  Each is at least as strong as the library's form (`CondBern.lemma_4_3`), since `Aᵢⱼ − Nᵢⱼ` is a
  diagonal projection commuting with `Dᵢ` and `Dⱼ` (this comparison is not needed, and not
  formalized here).

## Proofs

As in the library. Downward closure leaves a fibre one of the allowed patterns `{}`, `{00}`,
`{00, 10}`, `{00, 01}`, `{00, 10, 01}`, `{00, 10, 01, 11}` (`fibre_pattern`); an operator identity
is checked at each point of each pattern with the two-point formulas for `Dᵢ` and `Dⱼ`
(`CondBern.wvec_condDiff_mul`). The library's sum-of-squares identities behind (4.17)–(4.19)
(`key_17`, `key_18`, `key_19`, private there) have correction terms in `Aᵢⱼ − Nᵢⱼ`; with `Nᵢⱼ` in
place of `Aᵢⱼ` those terms vanish and the identities hold with the remaining terms, fibre by fibre
(`key_17`, `key_18`, `key_19` here). (4.20) is the library's bound at the non-product points, where
`Aᵢⱼ = 1`, and zero elsewhere, where the commutator vanishes (`wvecAt_comm_eq_zero`).

**Provenance (decision E-D1 of the plan).** `fibrePt` and its lemmas, `NonProd`, `nonProdOp`,
`interact_of_nonProd`, the workspace-vector helpers, `avoids_fibrePt_mono`, `fibre_pattern`,
`ext_fibrePt` and `wvecAt_comm_eq_zero` are copies of the library's private `fpt`, `NonProd`,
`nonProdOp`, `interact_of_nonProd`, `wvecAt_*`, `avoids_fpt_mono`, `fibre_pattern`, `ext_fpt` and
`wvecAt_comm_eq_zero`, with `fpt` renamed `fibrePt`. The library is not changed.
-/

namespace QuantumQueryProblems.FourCycle.Quadratic

open QuantumQueryComplexity
open scoped Matrix MatrixOrder ComplexOrder
open Matrix

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]

/-! ## Two-coordinate fibres -/

/-- **The point of the `{i, j}`-fibre of `w`** with `xᵢ = a` and `xⱼ = b` (the library's private
`fpt`). -/
def fibrePt (i j : ι) (w : ι → Bool) (a b : Bool) : ι → Bool :=
  Function.update (Function.update w i a) j b

section Fibre

variable {i j : ι}

theorem fibrePt_apply_left (hij : i ≠ j) (w : ι → Bool) (a b : Bool) :
    fibrePt i j w a b i = a := by
  simp [fibrePt, hij]

theorem fibrePt_apply_right (w : ι → Bool) (a b : Bool) : fibrePt i j w a b j = b := by
  simp [fibrePt]

theorem fibrePt_apply_of_ne {k : ι} (hki : k ≠ i) (hkj : k ≠ j) (w : ι → Bool) (a b : Bool) :
    fibrePt i j w a b k = w k := by
  simp [fibrePt, hki, hkj]

private lemma update_fibrePt_left (hij : i ≠ j) (w : ι → Bool) (a b c : Bool) :
    Function.update (fibrePt i j w a b) i c = fibrePt i j w c b := by
  funext k
  simp only [fibrePt, Function.update_apply]
  split_ifs <;> simp_all

private lemma update_fibrePt_right (w : ι → Bool) (a b c : Bool) :
    Function.update (fibrePt i j w a b) j c = fibrePt i j w a c := by
  simp [fibrePt]

/-- The fibre of a fibre point is the fibre. -/
theorem fibrePt_fibrePt (w : ι → Bool) (a b c d : Bool) :
    fibrePt i j (fibrePt i j w a b) c d = fibrePt i j w c d := by
  funext k
  simp only [fibrePt, Function.update_apply]
  split_ifs <;> rfl

/-- A string is the point of its own fibre at its own values. -/
theorem fibrePt_self (w : ι → Bool) : fibrePt i j w (w i) (w j) = w := by
  funext k
  simp only [fibrePt, Function.update_apply]
  split_ifs with h1 h2 <;> subst_vars <;> rfl

/-- Strings that agree outside `{i, j}` have the same fibre. -/
theorem fibrePt_congr {x y : ι → Bool} (h : ∀ k, k ≠ i → k ≠ j → x k = y k) (a b : Bool) :
    fibrePt i j x a b = fibrePt i j y a b := by
  funext k
  simp only [fibrePt, Function.update_apply]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact h k h2 h1

/-- Exchanging the roles of `i` and `j`. -/
theorem fibrePt_swap (hij : i ≠ j) (w : ι → Bool) (a b : Bool) :
    fibrePt j i w b a = fibrePt i j w a b := by
  funext k
  simp only [fibrePt, Function.update_apply]
  split_ifs <;> simp_all

end Fibre

/-! ## The non-product indicator -/

section Indicator

variable (μ : CondBern ι)

/-- **The non-product indicator** `Nᵢⱼ` (the library's private `CondBern.NonProd`; the notes'
`Λᵢⱼ`): the `{i, j}`-fibre of `x` has allowed settings exactly `{00, 10, 01}`, that is, both
single insertions avoid the forbidden sets and the double insertion does not. -/
def NonProd (i j : ι) (x : ι → Bool) : Prop :=
  Avoids μ.forbidden (fibrePt i j x true false) ∧ Avoids μ.forbidden (fibrePt i j x false true) ∧
    ¬ Avoids μ.forbidden (fibrePt i j x true true)

instance (i j : ι) : DecidablePred (NonProd μ i j) := fun _ => by
  unfold NonProd; infer_instance

/-- **The diagonal operator of the non-product fibres** on the input register. -/
noncomputable def nonProdOp (i j : ι) : Matrix μ.dist.Supp μ.dist.Supp ℂ :=
  Matrix.diagonal fun x => if NonProd μ i j x.1 then 1 else 0

variable {μ}

/-- `Nᵢⱼ` depends only on the coordinates outside `{i, j}`. -/
theorem nonProd_congr {i j : ι} {x y : ι → Bool} (h : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    NonProd μ i j x ↔ NonProd μ i j y := by
  simp only [NonProd, fibrePt_congr h]

/-- `Nᵢⱼ` is constant on each fibre. -/
theorem nonProd_fibrePt {i j : ι} (w : ι → Bool) (a b : Bool) :
    NonProd μ i j (fibrePt i j w a b) ↔ NonProd μ i j w := by
  simp only [NonProd, fibrePt_fibrePt]

/-- `Nᵢⱼ = Nⱼᵢ`. -/
theorem nonProd_comm {i j : ι} (hij : i ≠ j) (x : ι → Bool) :
    NonProd μ i j x ↔ NonProd μ j i x := by
  simp only [NonProd, fibrePt_swap hij]
  tauto

/-- **The non-product case is an interaction** (the library's private `interact_of_nonProd`): some
forbidden set contains `i` and `j` and is one elsewhere in `x`. -/
theorem interact_of_nonProd {i j : ι} (hij : i ≠ j) {x : ι → Bool} (h : NonProd μ i j x) :
    μ.Interact i j x := by
  obtain ⟨h10, h01, h11⟩ := h
  simp only [Avoids, not_forall, not_exists, not_and, Bool.not_eq_false] at h11
  obtain ⟨C, hC, hCone⟩ := h11
  refine ⟨C, hC, ?_, ?_, fun k hk hki hkj => ?_⟩
  · obtain ⟨k, hk, hk0⟩ := h01 C hC
    by_cases hki : k = i
    · exact hki ▸ hk
    · by_cases hkj : k = j
      · rw [hkj, fibrePt_apply_right] at hk0
        exact absurd hk0 (by simp)
      · rw [fibrePt_apply_of_ne hki hkj] at hk0
        have := hCone k hk
        rw [fibrePt_apply_of_ne hki hkj] at this
        exact absurd hk0 (by simp [this])
  · obtain ⟨k, hk, hk0⟩ := h10 C hC
    by_cases hkj : k = j
    · exact hkj ▸ hk
    · by_cases hki : k = i
      · rw [hki, fibrePt_apply_left hij] at hk0
        exact absurd hk0 (by simp)
      · rw [fibrePt_apply_of_ne hki hkj] at hk0
        have := hCone k hk
        rw [fibrePt_apply_of_ne hki hkj] at this
        exact absurd hk0 (by simp [this])
  · have := hCone k hk
    rwa [fibrePt_apply_of_ne hki hkj] at this

variable (μ)

theorem nonProdOp_isHermitian (i j : ι) : (nonProdOp μ i j).IsHermitian := by
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem nonProdOp_mul_self (i j : ι) : nonProdOp μ i j * nonProdOp μ i j = nonProdOp μ i j := by
  rw [nonProdOp, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

theorem nonProdOp_nonneg (i j : ι) : 0 ≤ nonProdOp μ i j := by
  rw [Matrix.nonneg_iff_posSemidef, nonProdOp, Matrix.posSemidef_diagonal_iff]
  intro x
  split_ifs <;> simp

theorem nonProdOp_le_one (i j : ι) : nonProdOp μ i j ≤ 1 := by
  rw [Matrix.le_iff, nonProdOp, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.posSemidef_diagonal_iff]
  intro x
  split_ifs <;> simp

/-- `[Nᵢⱼ, Dᵢ] = 0`. -/
theorem commute_nonProdOp_condDiff_left (i j : ι) :
    Commute (nonProdOp μ i j) (μ.dist.condDiff i) := by
  refine (μ.dist.commute_condDiff_diagonal i fun x y h => ?_).symm
  have : NonProd μ i j x.1 ↔ NonProd μ i j y.1 := nonProd_congr fun k hki _ => h k hki
  simp only [this]

/-- `[Nᵢⱼ, Dⱼ] = 0`. -/
theorem commute_nonProdOp_condDiff_right (i j : ι) :
    Commute (nonProdOp μ i j) (μ.dist.condDiff j) := by
  refine (μ.dist.commute_condDiff_diagonal j fun x y h => ?_).symm
  have : NonProd μ i j x.1 ↔ NonProd μ i j y.1 := nonProd_congr fun k _ hkj => h k hkj
  simp only [this]

/-- `Nᵢⱼ = Nⱼᵢ` as operators, for `i ≠ j`. -/
theorem nonProdOp_comm {i j : ι} (hij : i ≠ j) : nonProdOp μ i j = nonProdOp μ j i := by
  unfold nonProdOp
  congr 1
  funext x
  by_cases h : NonProd μ i j x.1
  · rw [ite_eq_left h, ite_eq_left ((nonProd_comm hij _).mp h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((nonProd_comm hij _).mpr h')]

/-- `Nᵢⱼ ≤ Aᵢⱼ` as diagonal projections: `Nᵢⱼ Aᵢⱼ = Nᵢⱼ`. -/
theorem nonProdOp_mul_interactOp {i j : ι} (hij : i ≠ j) :
    nonProdOp μ i j * μ.interactOp i j = nonProdOp μ i j := by
  rw [nonProdOp, CondBern.interactOp, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases h : NonProd μ i j x.1
  · simp [h, interact_of_nonProd hij h]
  · simp [h]

end Indicator

/-! ## Workspace vectors on a fibre -/

section Workspace

variable (μ : CondBern ι) {i j : ι}

private lemma wvecAt_of_not_avoids (f : JVec μ.dist.Supp A) {y : ι → Bool}
    (hy : ¬ Avoids μ.forbidden y) : μ.dist.wvecAt f y = 0 := by
  unfold FinDist.wvecAt
  rw [dite_eq_right (fun h => absurd ((μ.mass_pos_iff y).mp h) hy)]

private lemma wvecAt_add (f g : JVec μ.dist.Supp A) (y : ι → Bool) :
    μ.dist.wvecAt (f + g) y = μ.dist.wvecAt f y + μ.dist.wvecAt g y := by
  unfold FinDist.wvecAt
  split_ifs
  · exact smul_add _ _ _
  · simp

private lemma wvecAt_sub (f g : JVec μ.dist.Supp A) (y : ι → Bool) :
    μ.dist.wvecAt (f - g) y = μ.dist.wvecAt f y - μ.dist.wvecAt g y := by
  unfold FinDist.wvecAt
  split_ifs
  · exact smul_sub _ _ _
  · simp

private lemma wvecAt_smul (c : ℂ) (f : JVec μ.dist.Supp A) (y : ι → Bool) :
    μ.dist.wvecAt (c • f) y = c • μ.dist.wvecAt f y := by
  unfold FinDist.wvecAt
  split_ifs with h
  · exact smul_comm ((Real.sqrt (μ.dist.mass y))⁻¹ : ℂ) c (f ⟨y, h⟩)
  · simp

private lemma wvecAt_condDiff_mul (k : ι) (f : JVec μ.dist.Supp A) (y : ι → Bool) :
    μ.dist.wvecAt (μ.dist.condDiff k * f) y =
      if Avoids μ.forbidden y ∧ Avoids μ.forbidden (Function.update y k true) then
        ((if y k then 1 - μ.p else μ.p : ℝ) : ℂ) •
          (μ.dist.wvecAt f y - μ.dist.wvecAt f (Function.update y k (!y k)))
      else 0 := by
  by_cases hy : Avoids μ.forbidden y
  · have hm : 0 < μ.dist.mass y := (μ.mass_pos_iff y).mpr hy
    have h1 := μ.dist.wvecAt_coe (μ.dist.condDiff k * f) ⟨y, hm⟩
    have h2 := μ.dist.wvecAt_coe f ⟨y, hm⟩
    simp only at h1 h2
    rw [h1, μ.wvec_condDiff_mul k f ⟨y, hm⟩, h2]
    simp only [CondBern.Free, hy, true_and]
  · rw [wvecAt_of_not_avoids μ _ hy, ite_eq_right (fun h => hy h.1)]

private lemma wvecAt_condDiff_left (hij : i ≠ j) (f : JVec μ.dist.Supp A) (w : ι → Bool)
    (a b : Bool) :
    μ.dist.wvecAt (μ.dist.condDiff i * f) (fibrePt i j w a b) =
      if Avoids μ.forbidden (fibrePt i j w a b) ∧ Avoids μ.forbidden (fibrePt i j w true b) then
        ((if a then 1 - μ.p else μ.p : ℝ) : ℂ) •
          (μ.dist.wvecAt f (fibrePt i j w a b) - μ.dist.wvecAt f (fibrePt i j w (!a) b))
      else 0 := by
  rw [wvecAt_condDiff_mul, fibrePt_apply_left hij, update_fibrePt_left hij,
    update_fibrePt_left hij]

private lemma wvecAt_condDiff_right (f : JVec μ.dist.Supp A) (w : ι → Bool) (a b : Bool) :
    μ.dist.wvecAt (μ.dist.condDiff j * f) (fibrePt i j w a b) =
      if Avoids μ.forbidden (fibrePt i j w a b) ∧ Avoids μ.forbidden (fibrePt i j w a true) then
        ((if b then 1 - μ.p else μ.p : ℝ) : ℂ) •
          (μ.dist.wvecAt f (fibrePt i j w a b) - μ.dist.wvecAt f (fibrePt i j w a (!b)))
      else 0 := by
  rw [wvecAt_condDiff_mul, fibrePt_apply_right, update_fibrePt_right, update_fibrePt_right]

private lemma wvecAt_diagonal_mul (d : μ.dist.Supp → ℂ) (f : JVec μ.dist.Supp A) (y : ι → Bool)
    (c : ℂ) (hd : ∀ h : 0 < μ.dist.mass y, d ⟨y, h⟩ = c) :
    μ.dist.wvecAt (Matrix.diagonal d * f) y = c • μ.dist.wvecAt f y := by
  unfold FinDist.wvecAt
  split_ifs with h
  · rw [← hd h]
    funext a
    simp only [FinDist.wvec, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_mul]
    ring
  · simp

private lemma wvecAt_nonProdOp_mul (f : JVec μ.dist.Supp A) (w : ι → Bool) (a b : Bool) :
    μ.dist.wvecAt (nonProdOp μ i j * f) (fibrePt i j w a b) =
      (if NonProd μ i j w then 1 else 0 : ℂ) • μ.dist.wvecAt f (fibrePt i j w a b) := by
  refine wvecAt_diagonal_mul μ _ f _ _ fun _ => ?_
  simp only [nonProd_fibrePt]

private lemma avoids_fibrePt_mono (hij : i ≠ j) {w : ι → Bool} {a b a' b' : Bool}
    (h : Avoids μ.forbidden (fibrePt i j w a b)) (ha : a' = true → a = true)
    (hb : b' = true → b = true) : Avoids μ.forbidden (fibrePt i j w a' b') := by
  refine Avoids.mono h fun k hk => ?_
  by_cases hkj : k = j
  · subst hkj
    rw [fibrePt_apply_right] at hk ⊢
    exact hb hk
  by_cases hki : k = i
  · subst hki
    rw [fibrePt_apply_left hij] at hk ⊢
    exact ha hk
  rw [fibrePt_apply_of_ne hki hkj] at hk ⊢
  exact hk

/-- The five allowed patterns of a fibre, and the empty one. -/
private lemma fibre_pattern (hij : i ≠ j) (w : ι → Bool) :
    (Avoids μ.forbidden (fibrePt i j w false false) ∧
      Avoids μ.forbidden (fibrePt i j w true false) ∧
      Avoids μ.forbidden (fibrePt i j w false true) ∧
      Avoids μ.forbidden (fibrePt i j w true true)) ∨
    (Avoids μ.forbidden (fibrePt i j w false false) ∧
      Avoids μ.forbidden (fibrePt i j w true false) ∧
      Avoids μ.forbidden (fibrePt i j w false true) ∧
      ¬ Avoids μ.forbidden (fibrePt i j w true true)) ∨
    (Avoids μ.forbidden (fibrePt i j w false false) ∧
      Avoids μ.forbidden (fibrePt i j w true false) ∧
      ¬ Avoids μ.forbidden (fibrePt i j w false true) ∧
      ¬ Avoids μ.forbidden (fibrePt i j w true true)) ∨
    (Avoids μ.forbidden (fibrePt i j w false false) ∧
      ¬ Avoids μ.forbidden (fibrePt i j w true false) ∧
      Avoids μ.forbidden (fibrePt i j w false true) ∧
      ¬ Avoids μ.forbidden (fibrePt i j w true true)) ∨
    (Avoids μ.forbidden (fibrePt i j w false false) ∧
      ¬ Avoids μ.forbidden (fibrePt i j w true false) ∧
      ¬ Avoids μ.forbidden (fibrePt i j w false true) ∧
      ¬ Avoids μ.forbidden (fibrePt i j w true true)) ∨
    (¬ Avoids μ.forbidden (fibrePt i j w false false) ∧
      ¬ Avoids μ.forbidden (fibrePt i j w true false) ∧
      ¬ Avoids μ.forbidden (fibrePt i j w false true) ∧
      ¬ Avoids μ.forbidden (fibrePt i j w true true)) := by
  have m : ∀ {a b a' b' : Bool}, Avoids μ.forbidden (fibrePt i j w a b) →
      (a' = true → a = true) → (b' = true → b = true) →
        Avoids μ.forbidden (fibrePt i j w a' b') :=
    fun h ha hb => avoids_fibrePt_mono μ hij h ha hb
  by_cases h11 : Avoids μ.forbidden (fibrePt i j w true true)
  · exact Or.inl ⟨m h11 (by simp) (by simp), m h11 (by simp) (by simp),
      m h11 (by simp) (by simp), h11⟩
  by_cases h10 : Avoids μ.forbidden (fibrePt i j w true false) <;>
    by_cases h01 : Avoids μ.forbidden (fibrePt i j w false true)
  · exact Or.inr (Or.inl ⟨m h10 (by simp) (by simp), h10, h01, h11⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m h10 (by simp) (by simp), h10, h01, h11⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m h01 (by simp) (by simp), h10, h01, h11⟩)))
  · by_cases h00 : Avoids μ.forbidden (fibrePt i j w false false)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h00, h10, h01, h11⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h00, h10, h01, h11⟩))))

/-- Matrices on the input register agree if they agree on every fibre point. -/
private lemma ext_fibrePt {M M' : Matrix μ.dist.Supp μ.dist.Supp ℂ}
    (h : ∀ (f : JVec μ.dist.Supp μ.dist.Supp) (w : ι → Bool) (a b : Bool),
      μ.dist.wvecAt (M * f) (fibrePt i j w a b) = μ.dist.wvecAt (M' * f) (fibrePt i j w a b)) :
    M = M' := by
  have key : ∀ x : μ.dist.Supp, μ.dist.wvec M x = μ.dist.wvec M' x := by
    intro x
    have := h 1 x.1 (x.1 i) (x.1 j)
    rw [fibrePt_self, Matrix.mul_one, Matrix.mul_one] at this
    rwa [μ.dist.wvecAt_coe, μ.dist.wvecAt_coe] at this
  rw [← μ.dist.ofWvec_wvec M, ← μ.dist.ofWvec_wvec M']
  exact congrArg _ (funext key)

end Workspace

/-! ## The sum-of-squares identities with `Nᵢⱼ` -/

section Keys

variable (μ : CondBern ι) {i j : ι}

set_option hygiene false in
/-- Verify an identity at a fibre point `fibrePt i j w a b` by splitting into the allowed patterns
of the fibre and the position `(a, b)`, and evaluating every operator with the two-point formulas
(the library's `fibre_bash`, without its split on `Aᵢⱼ`, which no identity here mentions). -/
local macro "fibre_bash" : tactic => `(tactic| (
  rcases fibre_pattern μ hij w with ⟨h00, h10, h01, h11⟩ | ⟨h00, h10, h01, h11⟩ |
    ⟨h00, h10, h01, h11⟩ | ⟨h00, h10, h01, h11⟩ | ⟨h00, h10, h01, h11⟩ | ⟨h00, h10, h01, h11⟩ <;>
  cases a <;> cases b <;>
  first
  | exact absurd hy h00 | exact absurd hy h10 | exact absurd hy h01 | exact absurd hy h11
  | exact (hN ⟨h10, h01, h11⟩).elim
  | (simp only [wvecAt_condDiff_left μ hij, wvecAt_condDiff_right μ (i := i) (j := j),
      wvecAt_nonProdOp_mul μ, NonProd, h00, h10, h01, h11,
      Bool.not_true, Bool.not_false, and_self, and_true, true_and, and_false, false_and,
      not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_add]
     module)))

/-- The sum-of-squares form of (4.17) with `N = Nᵢⱼ` and `S = Dᵢ + Dⱼ`:
`p²N − [Dᵢ,Dⱼ]†[Dᵢ,Dⱼ] = p²((1 − S)N)†((1 − S)N)`. -/
private lemma key_17 (hij : i ≠ j) :
    ((μ.p ^ 2 : ℝ) : ℂ) • nonProdOp μ i j
      - (μ.dist.condDiff j * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.condDiff j)
        * (μ.dist.condDiff i * μ.dist.condDiff j - μ.dist.condDiff j * μ.dist.condDiff i)
    = ((μ.p ^ 2 : ℝ) : ℂ) • ((nonProdOp μ i j * (1 - μ.dist.condDiff i - μ.dist.condDiff j))
          * ((1 - μ.dist.condDiff i - μ.dist.condDiff j) * nonProdOp μ i j)) := by
  refine ext_fibrePt μ (i := i) (j := j) fun f w a b => ?_
  by_cases hy : Avoids μ.forbidden (fibrePt i j w a b)
  swap
  · rw [wvecAt_of_not_avoids μ _ hy, wvecAt_of_not_avoids μ _ hy]
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, wvecAt_sub, wvecAt_smul]
  fibre_bash

/-- The sum-of-squares form of (4.18) with `N = Nᵢⱼ`, with `X = (pDᵢ + DᵢDⱼ)N`. -/
private lemma key_18 (hij : i ≠ j) :
    ((μ.p ^ 2 * (1 + μ.p) : ℝ) : ℂ) •
        ((μ.dist.condDiff i * nonProdOp μ i j) * (nonProdOp μ i j * μ.dist.condDiff i)
          + (μ.dist.condDiff j * nonProdOp μ i j) * (nonProdOp μ i j * μ.dist.condDiff j))
      - (μ.dist.condDiff j * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.condDiff j)
        * (μ.dist.condDiff i * μ.dist.condDiff j - μ.dist.condDiff j * μ.dist.condDiff i)
    = ((μ.p : ℝ) : ℂ) •
        ((nonProdOp μ i j * (((μ.p : ℝ) : ℂ) • μ.dist.condDiff i
            + μ.dist.condDiff j * μ.dist.condDiff i))
          * ((((μ.p : ℝ) : ℂ) • μ.dist.condDiff i + μ.dist.condDiff i * μ.dist.condDiff j)
            * nonProdOp μ i j)) := by
  refine ext_fibrePt μ (i := i) (j := j) fun f w a b => ?_
  by_cases hy : Avoids μ.forbidden (fibrePt i j w a b)
  swap
  · rw [wvecAt_of_not_avoids μ _ hy, wvecAt_of_not_avoids μ _ hy]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_sub,
    Matrix.mul_add, Matrix.mul_smul, wvecAt_sub, wvecAt_add, wvecAt_smul]
  fibre_bash

/-- The sum-of-squares form of `p` times (4.19) with `N = Nᵢⱼ`; off the non-product fibres
`DᵢDⱼ + DⱼDᵢ` is `2(DⱼDᵢ(1 − N))†(DⱼDᵢ(1 − N))`. -/
private lemma key_19 (hij : i ≠ j) :
    ((μ.p : ℝ) : ℂ) • (μ.dist.condDiff i * μ.dist.condDiff j + μ.dist.condDiff j * μ.dist.condDiff i
      + ((μ.p : ℝ) : ℂ) • (nonProdOp μ i j * (μ.dist.condDiff i + μ.dist.condDiff j)))
    = (nonProdOp μ i j * (((μ.p : ℝ) : ℂ) • μ.dist.condDiff i
            + μ.dist.condDiff j * μ.dist.condDiff i))
          * ((((μ.p : ℝ) : ℂ) • μ.dist.condDiff i + μ.dist.condDiff i * μ.dist.condDiff j)
            * nonProdOp μ i j)
      + ((μ.p : ℝ) : ℂ) • ((2 : ℂ) • (((1 - nonProdOp μ i j)
            * (μ.dist.condDiff i * μ.dist.condDiff j))
          * (μ.dist.condDiff j * μ.dist.condDiff i * (1 - nonProdOp μ i j)))) := by
  refine ext_fibrePt μ (i := i) (j := j) fun f w a b => ?_
  by_cases hy : Avoids μ.forbidden (fibrePt i j w a b)
  swap
  · rw [wvecAt_of_not_avoids μ _ hy, wvecAt_of_not_avoids μ _ hy]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, wvecAt_sub, wvecAt_add,
    wvecAt_smul]
  fibre_bash

/-- Off the non-product fibres `Dᵢ` and `Dⱼ` commute (the library's private
`wvecAt_comm_eq_zero`). -/
private lemma wvecAt_comm_eq_zero (hij : i ≠ j) (f : JVec μ.dist.Supp A) (w : ι → Bool)
    (a b : Bool) (hN : ¬ NonProd μ i j w) :
    μ.dist.wvecAt ((μ.dist.condDiff i * μ.dist.condDiff j
      - μ.dist.condDiff j * μ.dist.condDiff i) * f) (fibrePt i j w a b) = 0 := by
  by_cases hy : Avoids μ.forbidden (fibrePt i j w a b)
  swap
  · exact wvecAt_of_not_avoids μ _ hy
  simp only [Matrix.sub_mul, Matrix.mul_assoc, wvecAt_sub]
  fibre_bash

end Keys

/-! ## Lemma 4.3 with the non-product indicator -/

section Lemma43

variable (μ : CondBern ι) {i j : ι}

/-- **The commutator lives on the non-product fibres**: `Nᵢⱼ [Dᵢ, Dⱼ] = [Dᵢ, Dⱼ]`. -/
theorem nonProdOp_mul_diffComm (hij : i ≠ j) :
    nonProdOp μ i j * μ.diffComm i j = μ.diffComm i j := by
  refine ext_fibrePt μ (i := i) (j := j) fun f w a b => ?_
  rw [Matrix.mul_assoc, wvecAt_nonProdOp_mul]
  by_cases hN : NonProd μ i j w
  · rw [ite_eq_left hN, one_smul]
  · rw [ite_eq_right hN, zero_smul, CondBern.diffComm]
    exact (wvecAt_comm_eq_zero μ hij f w a b hN).symm

/-- `[Dᵢ, Dⱼ] Nᵢⱼ = [Dᵢ, Dⱼ]`, as `Nᵢⱼ` commutes with `Dᵢ` and `Dⱼ`. -/
theorem diffComm_mul_nonProdOp (hij : i ≠ j) :
    μ.diffComm i j * nonProdOp μ i j = μ.diffComm i j := by
  have hi := commute_nonProdOp_condDiff_left μ i j
  have hj := commute_nonProdOp_condDiff_right μ i j
  have hc : Commute (nonProdOp μ i j) (μ.diffComm i j) := by
    unfold CondBern.diffComm
    exact (hi.mul_right hj).sub_right (hj.mul_right hi)
  rw [← hc.eq, nonProdOp_mul_diffComm μ hij]

/-- **(4.17) with `Nᵢⱼ`**: `[Dᵢ, Dⱼ]†[Dᵢ, Dⱼ] ≤ p² Nᵢⱼ`. -/
theorem diffComm_sq_le_nonProdOp (hij : i ≠ j) :
    (μ.diffComm i j)ᴴ * μ.diffComm i j ≤ ((μ.p ^ 2 : ℝ) : ℂ) • nonProdOp μ i j := by
  have hD := (μ.dist.condDiff_isHermitian i).eq
  have hD' := (μ.dist.condDiff_isHermitian j).eq
  have hN := (nonProdOp_isHermitian μ i j).eq
  rw [Matrix.le_iff, CondBern.diffComm, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    hD, hD', key_17 μ hij]
  have hp : (0 : ℂ) ≤ ((μ.p ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by positivity)
  refine PosSemidef.smul ?_ hp
  have h := posSemidef_conjTranspose_mul_self
      ((1 - μ.dist.condDiff i - μ.dist.condDiff j) * nonProdOp μ i j)
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_sub, conjTranspose_one, hD, hD',
    hN] at h
  exact h

/-- **(4.18) with `Nᵢⱼ`**: `[Dᵢ, Dⱼ]†[Dᵢ, Dⱼ] ≤ p²(1 + p)((NᵢⱼDᵢ)†NᵢⱼDᵢ + (NᵢⱼDⱼ)†NᵢⱼDⱼ)`. -/
theorem diffComm_sq_le_nonProd_condDiff (hij : i ≠ j) :
    (μ.diffComm i j)ᴴ * μ.diffComm i j ≤ ((μ.p ^ 2 * (1 + μ.p) : ℝ) : ℂ) •
      ((nonProdOp μ i j * μ.dist.condDiff i)ᴴ * (nonProdOp μ i j * μ.dist.condDiff i)
        + (nonProdOp μ i j * μ.dist.condDiff j)ᴴ * (nonProdOp μ i j * μ.dist.condDiff j)) := by
  have hD := (μ.dist.condDiff_isHermitian i).eq
  have hD' := (μ.dist.condDiff_isHermitian j).eq
  have hN := (nonProdOp_isHermitian μ i j).eq
  rw [Matrix.le_iff, CondBern.diffComm]
  simp only [conjTranspose_sub, conjTranspose_mul, hD, hD', hN]
  rw [key_18 μ hij]
  have hp : (0 : ℂ) ≤ ((μ.p : ℝ) : ℂ) := Complex.zero_le_real.mpr μ.p_pos.le
  have hs : star ((μ.p : ℝ) : ℂ) = ((μ.p : ℝ) : ℂ) := Complex.conj_ofReal _
  refine PosSemidef.smul ?_ hp
  have h := posSemidef_conjTranspose_mul_self ((((μ.p : ℝ) : ℂ) • μ.dist.condDiff i
      + μ.dist.condDiff i * μ.dist.condDiff j) * nonProdOp μ i j)
  rw [conjTranspose_mul, conjTranspose_add, conjTranspose_smul, conjTranspose_mul, hD, hD', hN,
    hs] at h
  exact h

/-- **(4.19) with `Nᵢⱼ`**: `DᵢDⱼ + DⱼDᵢ ≥ −p Nᵢⱼ(Dᵢ + Dⱼ)`. -/
theorem anticomm_ge_nonProd (hij : i ≠ j) :
    -(((μ.p : ℝ) : ℂ) • (nonProdOp μ i j * (μ.dist.condDiff i + μ.dist.condDiff j)))
      ≤ μ.dist.condDiff i * μ.dist.condDiff j + μ.dist.condDiff j * μ.dist.condDiff i := by
  have hD := (μ.dist.condDiff_isHermitian i).eq
  have hD' := (μ.dist.condDiff_isHermitian j).eq
  have hN := (nonProdOp_isHermitian μ i j).eq
  have hp : (0 : ℂ) ≤ ((μ.p : ℝ) : ℂ) := Complex.zero_le_real.mpr μ.p_pos.le
  rw [Matrix.le_iff, sub_neg_eq_add]
  have key : (((μ.p : ℝ) : ℂ) • (μ.dist.condDiff i * μ.dist.condDiff j
      + μ.dist.condDiff j * μ.dist.condDiff i
      + ((μ.p : ℝ) : ℂ) • (nonProdOp μ i j
        * (μ.dist.condDiff i + μ.dist.condDiff j)))).PosSemidef := by
    rw [key_19 μ hij]
    have hs : star ((μ.p : ℝ) : ℂ) = ((μ.p : ℝ) : ℂ) := Complex.conj_ofReal _
    refine PosSemidef.add ?_ (PosSemidef.smul (PosSemidef.smul ?_ zero_le_two) hp)
    · have h := posSemidef_conjTranspose_mul_self ((((μ.p : ℝ) : ℂ) • μ.dist.condDiff i
          + μ.dist.condDiff i * μ.dist.condDiff j) * nonProdOp μ i j)
      rw [conjTranspose_mul, conjTranspose_add, conjTranspose_smul, conjTranspose_mul, hD, hD',
        hN, hs] at h
      exact h
    · have h := posSemidef_conjTranspose_mul_self
        (μ.dist.condDiff j * μ.dist.condDiff i * (1 - nonProdOp μ i j))
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hD, hD',
        hN] at h
      exact h
  have hinv : (0 : ℂ) ≤ ((μ.p⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr μ.p_pos.le)
  have e : μ.dist.condDiff i * μ.dist.condDiff j + μ.dist.condDiff j * μ.dist.condDiff i
      + ((μ.p : ℝ) : ℂ) • (nonProdOp μ i j * (μ.dist.condDiff i + μ.dist.condDiff j))
      = ((μ.p⁻¹ : ℝ) : ℂ) • (((μ.p : ℝ) : ℂ) • (μ.dist.condDiff i * μ.dist.condDiff j
        + μ.dist.condDiff j * μ.dist.condDiff i
        + ((μ.p : ℝ) : ℂ) • (nonProdOp μ i j * (μ.dist.condDiff i + μ.dist.condDiff j)))) := by
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ μ.p_pos.ne', Complex.ofReal_one, one_smul]
  rw [e]
  exact key.smul hinv

/-- **(4.20) with `Nᵢⱼ`**: `‖([Dᵢ, Dⱼ] f)ˣ‖² ≤ 4p² Nᵢⱼ(x) ‖f‖∞²` at every support point, on every
finite workspace. -/
theorem qNormSq_wvec_diffComm_le_nonProd (hij : i ≠ j) (f : JVec μ.dist.Supp A)
    (x : μ.dist.Supp) :
    qNormSq (μ.dist.wvec (μ.diffComm i j * f) x)
      ≤ 4 * μ.p ^ 2 * (if NonProd μ i j x.1 then 1 else 0) * μ.dist.infNormSq f := by
  classical
  by_cases hN : NonProd μ i j x.1
  · have h := μ.qNormSq_wvec_diffComm_le hij f x
    rw [ite_eq_left (interact_of_nonProd hij hN)] at h
    rwa [ite_eq_left hN]
  · have h := wvecAt_comm_eq_zero μ hij f x.1 (x.1 i) (x.1 j) hN
    rw [fibrePt_self, FinDist.wvecAt_coe] at h
    rw [CondBern.diffComm, h, qNormSq_zero, ite_eq_right hN, mul_zero, zero_mul]

/-- **Lemma 4.3 with the non-product indicator.** For conditioned Bernoulli bits and distinct
coordinates `i`, `j`, with `Nᵢⱼ = nonProdOp μ i j` in place of the library's `Aᵢⱼ`:

* (4.17) `[Dᵢ,Dⱼ]†[Dᵢ,Dⱼ] ≤ p² Nᵢⱼ`;
* (4.18) `[Dᵢ,Dⱼ]†[Dᵢ,Dⱼ] ≤ p²(1 + p) ((NᵢⱼDᵢ)†(NᵢⱼDᵢ) + (NᵢⱼDⱼ)†(NᵢⱼDⱼ))`;
* (4.19) `DᵢDⱼ + DⱼDᵢ ≥ −p Nᵢⱼ(Dᵢ + Dⱼ)`;
* (4.20) `‖([Dᵢ,Dⱼ]f)ˣ‖² ≤ 4p² Nᵢⱼ(x) ‖f‖∞²` at every support point `x`, for joint vectors on
  every finite workspace. -/
theorem lemma_4_3_nonProd (hij : i ≠ j) :
    (μ.diffComm i j)ᴴ * μ.diffComm i j ≤ ((μ.p ^ 2 : ℝ) : ℂ) • nonProdOp μ i j ∧
    (μ.diffComm i j)ᴴ * μ.diffComm i j ≤ ((μ.p ^ 2 * (1 + μ.p) : ℝ) : ℂ) •
      ((nonProdOp μ i j * μ.dist.condDiff i)ᴴ * (nonProdOp μ i j * μ.dist.condDiff i)
        + (nonProdOp μ i j * μ.dist.condDiff j)ᴴ * (nonProdOp μ i j * μ.dist.condDiff j)) ∧
    -(((μ.p : ℝ) : ℂ) • (nonProdOp μ i j * (μ.dist.condDiff i + μ.dist.condDiff j)))
      ≤ μ.dist.condDiff i * μ.dist.condDiff j + μ.dist.condDiff j * μ.dist.condDiff i ∧
    (∀ (A : Type) [Fintype A] (f : JVec μ.dist.Supp A) (x : μ.dist.Supp),
      qNormSq (μ.dist.wvec (μ.diffComm i j * f) x)
        ≤ 4 * μ.p ^ 2 * (if NonProd μ i j x.1 then 1 else 0) * μ.dist.infNormSq f) :=
  ⟨diffComm_sq_le_nonProdOp μ hij, diffComm_sq_le_nonProd_condDiff μ hij, anticomm_ge_nonProd μ hij,
    fun _ _ f x => qNormSq_wvec_diffComm_le_nonProd μ hij f x⟩

end Lemma43

end QuantumQueryProblems.FourCycle.Quadratic
