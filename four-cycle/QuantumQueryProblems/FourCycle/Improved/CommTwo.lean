import QuantumQueryProblems.FourCycle.Improved.CommSums

/-!
# The corrected difference `Zᵢ = Dᵢ − Xᵢ` (Milestone 6)

The second-order commutator estimates of the manuscript's Section 5 (Lemma lem:two and
Lemma lem:secondcomm) run through the corrected difference `Zᵢ = Dᵢ − Xᵢ`, where `Xᵢ` is
multiplication by the input bit `xᵢ`. On a free two-point fibre of the coordinate `i` the
operator `Zᵢ` squares to `p` times the identity, and it vanishes on a forced fibre:

`Zᵢ² = p · Pᵢ`, where `Pᵢ` is the diagonal indicator of the free inputs at `i`.

Consequently `‖Zᵢ g‖² ≤ p ‖g‖²` on every finite workspace (Lemma lem:two, first display),
which is the input to the two-difference commutator bound. This file develops that
machinery for a general conditional-Bernoulli structure `μ : CondBern ι`.

## Main results

* `jNormSq_zOp_mul_le` — `‖Zᵢ g‖² ≤ p ‖g‖²` (via `zOp_sq` and the order lifting
  `FinDist.jInner_le_of_le`).
* `jNormSq_bitMul_mul_le`, `infNormSq_bitMul_mul_le` — the bit multiplication `Xᵢ` is a
  contraction for both norms.
* `condDiff_bitMul_comm` — `Dᵢ` commutes with `Xⱼ` for `i ≠ j`.
* `jNormSq_condDiff_sub_zOp_self_le` — `‖[D_j, Z_j] g‖² ≤ 4p ‖g‖²`.
* `jNormSq_condDiff_sub_zOp_le` — `‖[D_k, Z_j] g‖² ≤ p² ‖Λ_{kj} g‖²` for `k ≠ j`
  (Lemma lem:two, second display).
* `re_jInner_varOp_zOp_le` — the energy estimate eq:Zenergy:
  `⟨Z_j g, H Z_j g⟩ ≤ 2p⟨g, Hg⟩ + (8p·w_max + 2p²d)‖g‖² + 2p²·w_max·b·‖g‖∞²`.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity
open scoped Matrix MatrixOrder ComplexOrder

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- **The bit multiplication operator** `Xᵢ`: the diagonal matrix `(Xᵢ f)(x) = xᵢ f(x)`. -/
noncomputable def bitMul (μ : CondBern ι) (i : ι) :
    Matrix μ.dist.Supp μ.dist.Supp ℂ :=
  Matrix.diagonal (fun x : μ.dist.Supp => ((if x.1 i then (1 : ℝ) else 0 : ℝ) : ℂ))

/-- **The free projection** `Pᵢ`: the diagonal indicator of the inputs at which `i` is free. -/
noncomputable def freeProj (μ : CondBern ι) (i : ι) :
    Matrix μ.dist.Supp μ.dist.Supp ℂ :=
  Matrix.diagonal (fun x : μ.dist.Supp => ((if μ.Free i x.1 then (1 : ℝ) else 0 : ℝ) : ℂ))

/-- **The corrected difference** `Zᵢ = Dᵢ − Xᵢ` (manuscript §5, Lemma lem:two). -/
noncomputable def zOp (μ : CondBern ι) (i : ι) :
    Matrix μ.dist.Supp μ.dist.Supp ℂ :=
  μ.dist.condDiff i - bitMul μ i

/-- A real diagonal matrix is hermitian. -/
private lemma isHermitian_diagonal_real {X : Type} [Fintype X] [DecidableEq X] (r : X → ℝ) :
    (Matrix.diagonal (fun x => (r x : ℂ)) : Matrix X X ℂ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Complex.star_def]
  by_cases h : x = y
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- `Xᵢ` is hermitian. -/
theorem bitMul_isHermitian (μ : CondBern ι) (i : ι) : (bitMul μ i).IsHermitian :=
  isHermitian_diagonal_real (fun x : μ.dist.Supp => if x.1 i then (1 : ℝ) else 0)

/-- `Pᵢ` is hermitian. -/
theorem freeProj_isHermitian (μ : CondBern ι) (i : ι) : (freeProj μ i).IsHermitian :=
  isHermitian_diagonal_real (fun x : μ.dist.Supp => if μ.Free i x.1 then (1 : ℝ) else 0)

/-- `Zᵢ` is hermitian. -/
theorem zOp_isHermitian (μ : CondBern ι) (i : ι) : (zOp μ i).IsHermitian :=
  (μ.dist.condDiff_isHermitian i).sub (bitMul_isHermitian μ i)

/-! ### Fibre helpers (library privates reproved) -/

private lemma agreeOff_update' (i : ι) (x : ι → Bool) (b : Bool) :
    AgreeOff i x (Function.update x i b) := fun _ hk =>
  (Function.update_of_ne hk _ _).symm

private lemma eq_update_of_agreeOff' {i : ι} {x y : ι → Bool} (h : AgreeOff i x y) :
    y = Function.update x i (y i) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · rw [Function.update_of_ne hk, h k hk]

private lemma update_eq_update_of_agreeOff' {i : ι} {x y : ι → Bool} (h : AgreeOff i x y)
    (b : Bool) : Function.update x i b = Function.update y i b := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Function.update_of_ne hk, h k hk]

/-- The entries of `Zᵢ = Dᵢ − Xᵢ`. -/
private lemma zOp_apply (μ : CondBern ι) (i : ι) (x y : μ.dist.Supp) :
    zOp μ i x y = (if x = y then (1 : ℂ) - (if x.1 i then (1 : ℂ) else 0) else 0)
      - μ.dist.condExp i x y := by
  simp only [zOp, FinDist.condDiff, Matrix.sub_apply, Matrix.one_apply, bitMul,
    Matrix.diagonal_apply]
  split_ifs <;> push_cast <;> ring

/-- On a forced fibre the whole row of `Zᵢ` vanishes. -/
theorem zOp_apply_of_not_free {μ : CondBern ι} {i : ι} {x : μ.dist.Supp}
    (hx : ¬ μ.Free i x.1) (z : μ.dist.Supp) : zOp μ i x z = 0 := by
  have hxi : x.1 i = false := by
    by_contra h
    exact hx (μ.free_of_true x (by simpa using h))
  rw [zOp_apply, CondBern.condExp_apply_eq μ i x z, ite_eq_right hx]
  by_cases hAz : AgreeOff i x.1 z.1
  · rw [ite_eq_left hAz]
    by_cases hxz : x = z
    · rw [ite_eq_left hxz, ite_eq_left hxz, hxi]
      simp
    · rw [ite_eq_right hxz, ite_eq_right hxz, sub_zero]
  · rw [ite_eq_right hAz]
    have hxn : x ≠ z := by
      intro he; subst he; exact hAz (AgreeOff.refl i x.1)
    rw [ite_eq_right hxn, sub_zero]

/-- The entries of `Zᵢ` between two points of a common free fibre. -/
private lemma zOp_apply_free (μ : CondBern ι) (i : ι) {x z : μ.dist.Supp}
    (hx : μ.Free i x.1) (h : AgreeOff i x.1 z.1) :
    zOp μ i x z = (if x = z then (1 : ℂ) - (if x.1 i then (1 : ℂ) else 0) else 0)
      - ((Real.sqrt (μ.bitWeight (x.1 i) * μ.bitWeight (z.1 i)) : ℝ) : ℂ) := by
  rw [zOp_apply, CondBern.condExp_apply_eq μ i x z, ite_eq_left h, ite_eq_left hx]

/-- **The square of the corrected difference** (manuscript §5, Lemma lem:two):
`Zᵢ² = p · Pᵢ`, where `Pᵢ` is the diagonal indicator of the inputs at which `i` is free.
On a free two-point fibre `Zᵢ` is the reflection `[[p, −√(p(1−p))], [−√(p(1−p)), −p]]`
in the square-root weighted coordinates, whose square is `p` times the identity;
on a forced fibre `Zᵢ` vanishes rowwise. -/
theorem zOp_mul_zOp (μ : CondBern ι) (i : ι) :
    zOp μ i * zOp μ i = ((μ.p : ℝ) : ℂ) • freeProj μ i := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxy : AgreeOff i x.1 y.1
  · by_cases hx : μ.Free i x.1
    · -- the free two-point fibre through `x`
      have hyF : μ.Free i y.1 := (μ.free_congr hxy).mp hx
      have hav : Avoids μ.forbidden (Function.update x.1 i false) :=
        Avoids.mono hx fun k hk => by
          by_cases hki : k = i
          · subst hki; simp at hk
          · rw [Function.update_of_ne hki]
            rwa [Function.update_of_ne hki] at hk
      have ha : 0 < μ.dist.mass (Function.update x.1 i false) :=
        (μ.mass_pos_iff _).mpr hav
      have hbp : 0 < μ.dist.mass (Function.update x.1 i true) := (μ.mass_pos_iff _).mpr hx
      obtain ⟨a, ha'⟩ : ∃ a : μ.dist.Supp, a.1 = Function.update x.1 i false :=
        ⟨⟨_, ha⟩, rfl⟩
      obtain ⟨b, hb'⟩ : ∃ b : μ.dist.Supp, b.1 = Function.update x.1 i true :=
        ⟨⟨_, hbp⟩, rfl⟩
      have hai : a.1 i = false := by rw [ha']; exact Function.update_self _ _ _
      have hbi : b.1 i = true := by rw [hb']; exact Function.update_self _ _ _
      have hax : AgreeOff i x.1 a.1 := by rw [ha']; exact agreeOff_update' i x.1 false
      have hbx : AgreeOff i x.1 b.1 := by rw [hb']; exact agreeOff_update' i x.1 true
      have hay : AgreeOff i a.1 y.1 := hax.symm.trans hxy
      have hby : AgreeOff i b.1 y.1 := hbx.symm.trans hxy
      have haF : μ.Free i a.1 := (μ.free_congr hax).mp hx
      have hbF : μ.Free i b.1 := (μ.free_congr hbx).mp hx
      have hab : a ≠ b := by
        intro he; subst he; rw [hbi] at hai; simp at hai
      -- every summand outside the two fibre points vanishes
      have hside : ∀ z : μ.dist.Supp, z ≠ a → z ≠ b →
          zOp μ i x z * zOp μ i z y = 0 := by
        intro z hza hzb
        have hA : ¬ AgreeOff i x.1 z.1 := by
          intro hAz
          have hz1 : z.1 = Function.update x.1 i (z.1 i) := eq_update_of_agreeOff' hAz
          cases hzi : z.1 i
          · exact hza (Subtype.ext (by rw [hz1, hzi, ha']))
          · exact hzb (Subtype.ext (by rw [hz1, hzi, hb']))
        have hZ : zOp μ i x z = 0 := by
          rw [zOp_apply, CondBern.condExp_apply_eq μ i x z, ite_eq_right hA]
          have hxn : x ≠ z := by
            intro he; subst he; exact hA (AgreeOff.refl i x.1)
          rw [ite_eq_right hxn, sub_zero]
        rw [hZ, zero_mul]
      rw [Fintype.sum_eq_add a b hab]
      · -- the two remaining terms
        have hw : μ.bitWeight false = 1 - μ.p ∧ μ.bitWeight true = μ.p := by
          simp [CondBern.bitWeight]
        have hq : (0 : ℝ) ≤ 1 - μ.p := by linarith [μ.p_le_half]
        have Za : zOp μ i a a = ((μ.p : ℝ) : ℂ) := by
          have h := zOp_apply_free μ i haF (AgreeOff.refl i a.1)
          rw [hai, hw.1, Real.sqrt_mul_self hq, ite_eq_left (rfl : a = a),
            ite_eq_right (show ¬(false = true) by simp)] at h
          rw [h]; push_cast; ring
        have Zb : zOp μ i b b = -((μ.p : ℝ) : ℂ) := by
          have h := zOp_apply_free μ i hbF (AgreeOff.refl i b.1)
          rw [hbi, hw.2, Real.sqrt_mul_self μ.p_pos.le, ite_eq_left (rfl : b = b),
            ite_eq_left (rfl : true = true)] at h
          rw [h]; ring
        have Zab : zOp μ i a b = -((Real.sqrt (μ.p * (1 - μ.p)) : ℝ) : ℂ) := by
          have h := zOp_apply_free μ i haF (hax.symm.trans hbx)
          rw [hai, hbi, hw.1, hw.2, ite_eq_right hab] at h
          rw [h, show (1 - μ.p) * μ.p = μ.p * (1 - μ.p) by ring, zero_sub]
        have Zba : zOp μ i b a = -((Real.sqrt (μ.p * (1 - μ.p)) : ℝ) : ℂ) := by
          have h := zOp_apply_free μ i hbF (hbx.symm.trans hax)
          rw [hbi, hai, hw.2, hw.1, ite_eq_right (Ne.symm hab)] at h
          rw [h, zero_sub]
        have hR : (((μ.p : ℝ) : ℂ) • freeProj μ i) x y
            = if x = y then ((μ.p : ℝ) : ℂ) else 0 := by
          rw [Matrix.smul_apply, freeProj, Matrix.diagonal_apply, ite_eq_left hx]
          by_cases h : x = y <;> simp [h]
        rw [hR]
        have hxa : x = a ∨ x = b := by
          cases hxi : x.1 i
          · exact Or.inl (Subtype.ext
              (by rw [ha', ← hxi, Function.update_eq_self]))
          · exact Or.inr (Subtype.ext
              (by rw [hb', ← hxi, Function.update_eq_self]))
        have hya : y = a ∨ y = b := by
          cases hyi : y.1 i
          · exact Or.inl (Subtype.ext (by
              rw [ha', update_eq_update_of_agreeOff' hxy false, ← hyi,
                Function.update_eq_self]))
          · exact Or.inr (Subtype.ext (by
              rw [hb', update_eq_update_of_agreeOff' hxy true, ← hyi,
                Function.update_eq_self]))
        rcases hxa with hxa | hxb <;> rcases hya with hya | hyb
        · rw [hxa, hya, Za, Zab, Zba, ite_eq_left rfl]
          have hs : ((Real.sqrt (μ.p * (1 - μ.p)) : ℝ) : ℂ)
              * ((Real.sqrt (μ.p * (1 - μ.p)) : ℝ) : ℂ)
              = ((μ.p * (1 - μ.p) : ℝ) : ℂ) := by
            push_cast
            exact_mod_cast Real.mul_self_sqrt (mul_nonneg μ.p_pos.le hq)
          simp only [neg_mul_neg]
          rw [hs]; push_cast; ring
        · rw [hxa, hyb, Za, Zab, Zb, ite_eq_right hab]; ring
        · rw [hxb, hya, Zba, Za, Zb, ite_eq_right (Ne.symm hab)]; ring
        · rw [hxb, hyb, Zba, Zab, Zb, ite_eq_left rfl]
          have hs : ((Real.sqrt (μ.p * (1 - μ.p)) : ℝ) : ℂ)
              * ((Real.sqrt (μ.p * (1 - μ.p)) : ℝ) : ℂ)
              = ((μ.p * (1 - μ.p) : ℝ) : ℂ) := by
            push_cast
            exact_mod_cast Real.mul_self_sqrt (mul_nonneg μ.p_pos.le hq)
          simp only [neg_mul_neg]
          rw [hs]; push_cast; ring
      · exact fun z hz => hside z hz.1 hz.2
    · -- forced fibre: the row of `x` vanishes
      rw [Finset.sum_eq_zero fun z _ => by
        rw [zOp_apply_of_not_free hx z, zero_mul]]
      rw [Matrix.smul_apply, smul_eq_mul, freeProj, Matrix.diagonal_apply, ite_eq_right hx]
      split_ifs <;> push_cast <;> ring
  · -- different fibres: every summand vanishes and `x ≠ y`
    have hxy' : x ≠ y := fun he => hxy (he ▸ AgreeOff.refl i x.1)
    rw [Finset.sum_eq_zero fun z _ => by
      by_cases hAz : AgreeOff i z.1 y.1
      · have hA2 : ¬ AgreeOff i x.1 z.1 := fun h => hxy (h.trans hAz)
        have hxn : x ≠ z := fun he => hA2 (by subst he; exact AgreeOff.refl i x.1)
        rw [zOp_apply μ i x z, CondBern.condExp_apply_eq μ i x z, ite_eq_right hA2,
          ite_eq_right hxn, sub_zero, zero_mul]
      · have hzn : z ≠ y := fun he => hAz (by rw [he]; exact AgreeOff.refl i y.1)
        rw [zOp_apply μ i z y, CondBern.condExp_apply_eq μ i z y, ite_eq_right hAz,
          ite_eq_right hzn, sub_zero, mul_zero]]
    rw [Matrix.smul_apply, freeProj, Matrix.diagonal_apply, ite_eq_right hxy']
    ring

/-- `I − Pᵢ` is positive semidefinite: `Pᵢ` is a diagonal projection. -/
theorem one_sub_freeProj_posSemidef (μ : CondBern ι) (i : ι) :
    (1 - freeProj μ i).PosSemidef := by
  rw [freeProj, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  intro x
  split_ifs <;> simp

/-- The free projection satisfies `Pᵢ ≤ I`. -/
theorem freeProj_le_one (μ : CondBern ι) (i : ι) : freeProj μ i ≤ 1 :=
  Matrix.le_iff.mpr (one_sub_freeProj_posSemidef μ i)

/-- **Operator bound for the corrected difference**: `Zᵢ† Zᵢ ≤ p · I`. -/
theorem zOp_sq_le (μ : CondBern ι) (i : ι) :
    (zOp μ i)ᴴ * zOp μ i ≤ ((μ.p : ℝ) : ℂ) • 1 := by
  rw [Matrix.le_iff, (zOp_isHermitian μ i).eq, zOp_mul_zOp, ← smul_sub]
  exact (one_sub_freeProj_posSemidef μ i).smul (Complex.zero_le_real.mpr μ.p_pos.le)

/-- **Lemma lem:two, first display**: `‖Zᵢ g‖² ≤ p ‖g‖²` on every finite workspace. -/
theorem jNormSq_zOp_mul_le (μ : CondBern ι) (i : ι) (g : JVec μ.dist.Supp A) :
    jNormSq (zOp μ i * g) ≤ μ.p * jNormSq g :=
  jNormSq_mul_le_smul (zOp_sq_le μ i) g

/-! ## Helpers for Milestone 6, part 2

Private copies of lemmas that earlier files keep private, with general index types. -/

/-- `jInner` is homogeneous in the second argument. (Copy of `Partial.lean`'s private lemma.) -/
private lemma jInner_smul_right' (c : ℂ) {X : Type} [Fintype X] [DecidableEq X]
    (f g : JVec X A) :
    jInner f (c • g) = c * jInner f g := by
  simp only [jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The real part of a real multiple. (Copy of `Partial.lean`'s private lemma.) -/
private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The quadratic form of the interaction projection: `⟨g, Λ_{ij} g⟩.re = ‖Λ_{ij} g‖²`. -/
private lemma re_jInner_interactOp_mul (μ : CondBern ι) (i j : ι) (g : JVec μ.dist.Supp A) :
    (jInner g (μ.interactOp i j * g)).re = jNormSq (μ.interactOp i j * g) := by
  have hL : (μ.interactOp i j)ᴴ = μ.interactOp i j := (μ.interactOp_isHermitian i j).eq
  have e1 : jInner g (μ.interactOp i j * g) = jInner (μ.interactOp i j * g) g := by
    rw [jInner_mul_right, hL]
  have e2 : jInner (μ.interactOp i j * g) (μ.interactOp i j * g)
      = jInner (μ.interactOp i j * g) g := by
    rw [jInner_mul_right, hL, ← Matrix.mul_assoc, μ.interactOp_mul_self i j]
  calc (jInner g (μ.interactOp i j * g)).re = (jInner (μ.interactOp i j * g) g).re := by rw [e1]
    _ = (jInner (μ.interactOp i j * g) (μ.interactOp i j * g)).re := by rw [e2]
    _ = jNormSq (μ.interactOp i j * g) := by rw [jInner_self, Complex.ofReal_re]

/-- The pointwise parallelogram bound. (Copy of the library's private lemma.) -/
private lemma qNormSq_add_le_two' (u v : A → ℂ) :
    qNormSq (u + v) ≤ 2 * qNormSq u + 2 * qNormSq v := by
  classical
  have h := sqrt_qNormSq_add_le u v
  have hu := Real.sq_sqrt (qNormSq_nonneg u)
  have hv := Real.sq_sqrt (qNormSq_nonneg v)
  have huv := Real.sq_sqrt (qNormSq_nonneg (u + v))
  have h0 := Real.sqrt_nonneg (qNormSq (u + v))
  have h2 := mul_self_le_mul_self h0 h
  nlinarith [sq_nonneg (√(qNormSq u) - √(qNormSq v))]

/-- `‖f + g‖² ≤ 2‖f‖² + 2‖g‖²`. (Copy of the library's private lemma.) -/
private lemma jNormSq_add_le_two' {X : Type} [Fintype X] (f g : JVec X A) :
    jNormSq (f + g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  unfold jNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => qNormSq_add_le_two' (f x) (g x)

/-- Negation preserves the squared norm. -/
private lemma jNormSq_neg_eq {X : Type} [Fintype X] (f : JVec X A) : jNormSq (-f) = jNormSq f := by
  unfold jNormSq
  exact Finset.sum_congr rfl fun x _ => by
    simp [qNormSq, Complex.normSq_neg]

/-- `‖f − g‖² ≤ 2‖f‖² + 2‖g‖²`. -/
private lemma jNormSq_sub_le_two' {X : Type} [Fintype X] (f g : JVec X A) :
    jNormSq (f - g) ≤ 2 * jNormSq f + 2 * jNormSq g := by
  have h1 := jNormSq_add_le_two' f (-g)
  rw [jNormSq_neg_eq] at h1
  rwa [sub_eq_add_neg]

/-! ### The bit multiplication operator as a contraction -/

/-- The rows of `Xᵢ`: multiplication by the bit `xᵢ` acts entrywise. -/
private lemma bitMul_mul_apply (μ : CondBern ι) (i : ι) (g : JVec μ.dist.Supp A)
    (x : μ.dist.Supp) :
    (bitMul μ i * g) x = ((if x.1 i then (1 : ℝ) else 0 : ℝ) : ℂ) • g x := by
  funext a
  simp [bitMul, Matrix.diagonal_mul]

/-- **`Xᵢ` is an `L²`-contraction**: `‖Xᵢ g‖² ≤ ‖g‖²`. -/
theorem jNormSq_bitMul_mul_le (μ : CondBern ι) (i : ι) (g : JVec μ.dist.Supp A) :
    jNormSq (bitMul μ i * g) ≤ jNormSq g := by
  have hnorm : ∀ x : μ.dist.Supp, Complex.normSq ((if x.1 i then (1 : ℝ) else 0 : ℝ) : ℂ) ≤ 1 :=
    fun x => by by_cases h : x.1 i <;> simp [h]
  have e : ∀ x : μ.dist.Supp, qNormSq ((bitMul μ i * g) x)
      = Complex.normSq ((if x.1 i then (1 : ℝ) else 0 : ℝ) : ℂ) * qNormSq (g x) :=
    fun x => by rw [bitMul_mul_apply μ i g x, qNormSq_smul]
  unfold jNormSq
  refine Finset.sum_le_sum fun x _ => ?_
  rw [e x]
  have h := mul_le_mul_of_nonneg_right (hnorm x) (qNormSq_nonneg (g x))
  linarith

/-- **`Xᵢ` is a supremum contraction**: `‖Xᵢ g‖∞² ≤ ‖g‖∞²`. -/
theorem infNormSq_bitMul_mul_le (μ : CondBern ι) (i : ι) (g : JVec μ.dist.Supp A) :
    μ.dist.infNormSq (bitMul μ i * g) ≤ μ.dist.infNormSq g := by
  refine FinDist.infNormSq_le (ρ := μ.dist) (fun x => ?_)
  have e : μ.dist.wvec (bitMul μ i * g) x
      = ((if x.1 i then (1 : ℝ) else 0 : ℝ) : ℂ) • μ.dist.wvec g x := by
    simp only [FinDist.wvec, bitMul_mul_apply μ i g x]
    exact smul_comm _ _ _
  have hnorm : Complex.normSq ((if x.1 i then (1 : ℝ) else 0 : ℝ) : ℂ) ≤ 1 := by
    by_cases h : x.1 i <;> simp [h]
  rw [e, qNormSq_smul]
  have h1 := mul_le_mul_of_nonneg_right hnorm (qNormSq_nonneg (μ.dist.wvec g x))
  have h2 := μ.dist.qNormSq_wvec_le_infNormSq g x
  linarith

/-! ### Commutation of the differences with the bit multiplication -/

/-- **`Dᵢ` commutes with `Xⱼ` for `i ≠ j`**: conditioning at `i` leaves slot `j` fixed, so the
diagonal operator of the bit `xⱼ` is constant on the `i`-fibres. -/
theorem condDiff_bitMul_comm (μ : CondBern ι) {i j : ι} (hij : i ≠ j) :
    μ.dist.condDiff i * bitMul μ j = bitMul μ j * μ.dist.condDiff i := by
  have h := FinDist.commute_condDiff_diagonal (ρ := μ.dist) (i := i)
    (d := fun x : μ.dist.Supp => ((if x.1 j then (1 : ℝ) else 0 : ℝ) : ℂ))
    (fun x y hxy => by rw [hxy j (Ne.symm hij)])
  exact h.eq

/-- **The `Z`-commutator at distinct slots is the difference commutator**: for `k ≠ j`,
`[D_k, Z_j] = [D_k, D_j]`, since `D_k` commutes with `X_j`. -/
theorem condDiff_sub_zOp (μ : CondBern ι) {k j : ι} (hkj : k ≠ j) :
    μ.dist.condDiff k * zOp μ j - zOp μ j * μ.dist.condDiff k = μ.diffComm k j := by
  have h2 : μ.dist.condDiff k * bitMul μ j - bitMul μ j * μ.dist.condDiff k = 0 := by
    rw [condDiff_bitMul_comm μ hkj, sub_self]
  have hr : μ.dist.condDiff k * (μ.dist.condDiff j - bitMul μ j)
        - (μ.dist.condDiff j - bitMul μ j) * μ.dist.condDiff k
      = (μ.dist.condDiff k * μ.dist.condDiff j - μ.dist.condDiff j * μ.dist.condDiff k)
        - (μ.dist.condDiff k * bitMul μ j - bitMul μ j * μ.dist.condDiff k) := by
    noncomm_ring
  unfold zOp CondBern.diffComm
  rw [hr, h2, sub_zero]

/-- **The self-commutator of `Z`**: `[D_j, Z_j] = [X_j, Z_j]`, since `D_j = Z_j + X_j` and
`[Z_j, Z_j] = 0` is a ring identity. -/
theorem condDiff_sub_zOp_self (μ : CondBern ι) (j : ι) :
    μ.dist.condDiff j * zOp μ j - zOp μ j * μ.dist.condDiff j
      = bitMul μ j * zOp μ j - zOp μ j * bitMul μ j := by
  unfold zOp
  noncomm_ring

/-! ### The two commutator bounds of Lemma lem:two -/

/-- **The self-commutator bound**: `‖[D_j, Z_j] g‖² ≤ 4p‖g‖²`, since `[D_j, Z_j] = [X_j, Z_j]`
combines the contractions `‖X_j h‖² ≤ ‖h‖²` and `‖Z_j h‖² ≤ p‖h‖²`. -/
theorem jNormSq_condDiff_sub_zOp_self_le (μ : CondBern ι) (j : ι) (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.condDiff j * zOp μ j - zOp μ j * μ.dist.condDiff j) * g)
      ≤ 4 * μ.p * jNormSq g := by
  have e : (μ.dist.condDiff j * zOp μ j - zOp μ j * μ.dist.condDiff j) * g
      = bitMul μ j * (zOp μ j * g) - zOp μ j * (bitMul μ j * g) := by
    rw [condDiff_sub_zOp_self μ j, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have ha : jNormSq (bitMul μ j * (zOp μ j * g)) ≤ μ.p * jNormSq g :=
    (jNormSq_bitMul_mul_le μ j (zOp μ j * g)).trans (jNormSq_zOp_mul_le μ j g)
  have hb : jNormSq (zOp μ j * (bitMul μ j * g)) ≤ μ.p * jNormSq g :=
    (jNormSq_zOp_mul_le μ j (bitMul μ j * g)).trans
      (mul_le_mul_of_nonneg_left (jNormSq_bitMul_mul_le μ j g) μ.p_pos.le)
  rw [e]
  calc jNormSq (bitMul μ j * (zOp μ j * g) - zOp μ j * (bitMul μ j * g))
      ≤ 2 * jNormSq (bitMul μ j * (zOp μ j * g))
          + 2 * jNormSq (zOp μ j * (bitMul μ j * g)) :=
        jNormSq_sub_le_two' _ _
    _ ≤ 2 * (μ.p * jNormSq g) + 2 * (μ.p * jNormSq g) :=
        add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
          (mul_le_mul_of_nonneg_left hb (by norm_num))
    _ = 4 * μ.p * jNormSq g := by ring

/-- The interaction projection is symmetric in `i` and `j`. (Copy of `CommSums.lean`'s private
lemma.) -/
private lemma interactOp_symm' (μ : CondBern ι) (i j : ι) :
    μ.interactOp i j = μ.interactOp j i := by
  unfold CondBern.interactOp
  congr 1
  funext x
  exact if_congr (μ.interact_comm i j x.1) rfl rfl

/-- **The off-diagonal commutator bound** (Lemma lem:two, second display): for `k ≠ j`,
`‖[D_k, Z_j] g‖² ≤ p² ‖Λ_{kj} g‖²`, since `[D_k, Z_j] = [D_k, D_j]` and the difference
commutator is localized by the interaction projection. -/
theorem jNormSq_condDiff_sub_zOp_le (μ : CondBern ι) {k j : ι} (hkj : k ≠ j)
    (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.condDiff k * zOp μ j - zOp μ j * μ.dist.condDiff k) * g)
      ≤ μ.p ^ 2 * jNormSq (μ.interactOp k j * g) := by
  have e : (μ.dist.condDiff k * zOp μ j - zOp μ j * μ.dist.condDiff k) * g
      = μ.diffComm k j * g := by
    rw [condDiff_sub_zOp μ hkj]
  rw [e]
  have h := jNormSq_mul_le (CondBern.diffComm_sq_le_interactOp μ hkj) g
  rw [Matrix.smul_mul, jInner_smul_right', re_ofReal_mul, re_jInner_interactOp_mul] at h
  exact h

/-! ### The energy estimate for the corrected difference (eq:Zenergy) -/

/-- Proof component for eq:Zenergy: the per-slot identity
`D_ℓ (Z_j g) = Z_j (D_ℓ g) + [D_ℓ, Z_j] g`, a pure ring fact. -/
private lemma condDiff_mul_zOp (μ : CondBern ι) (j ℓ : ι) (g : JVec μ.dist.Supp A) :
    μ.dist.condDiff ℓ * (zOp μ j * g)
      = zOp μ j * (μ.dist.condDiff ℓ * g)
        + (μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g := by
  calc μ.dist.condDiff ℓ * (zOp μ j * g)
      = (μ.dist.condDiff ℓ * zOp μ j) * g := (Matrix.mul_assoc _ _ _).symm
    _ = ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ)
          + zOp μ j * μ.dist.condDiff ℓ) * g := by rw [sub_add_cancel]
    _ = (μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g
          + (zOp μ j * μ.dist.condDiff ℓ) * g := Matrix.add_mul _ _ _
    _ = zOp μ j * (μ.dist.condDiff ℓ * g)
          + (μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g := by
        rw [Matrix.mul_assoc, add_comm]

/-- Proof component for eq:Zenergy: summing the parallelogram identity over the weight vector
gives the energy of `Z_j g` in terms of the energy of `g` and the commutator sum. -/
private lemma sum_jNormSq_condDiff_zOp_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (j : ι) (g : JVec μ.dist.Supp A) :
    ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * (zOp μ j * g))
      ≤ 2 * μ.p * ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * g)
        + 2 * ∑ ℓ, w ℓ * jNormSq
            ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g) := by
  have hℓ : ∀ ℓ : ι, w ℓ * jNormSq (μ.dist.condDiff ℓ * (zOp μ j * g))
      ≤ 2 * μ.p * (w ℓ * jNormSq (μ.dist.condDiff ℓ * g))
        + 2 * (w ℓ * jNormSq
            ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)) := by
    intro ℓ
    have h1 : jNormSq (μ.dist.condDiff ℓ * (zOp μ j * g))
        ≤ 2 * (μ.p * jNormSq (μ.dist.condDiff ℓ * g))
          + 2 * jNormSq
            ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g) := by
      have hpar := jNormSq_add_le_two' (zOp μ j * (μ.dist.condDiff ℓ * g))
        ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)
      have hz := jNormSq_zOp_mul_le μ j (μ.dist.condDiff ℓ * g)
      rw [condDiff_mul_zOp μ j ℓ g]
      exact hpar.trans (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num)) le_rfl)
    calc w ℓ * jNormSq (μ.dist.condDiff ℓ * (zOp μ j * g))
        ≤ w ℓ * (2 * (μ.p * jNormSq (μ.dist.condDiff ℓ * g))
          + 2 * jNormSq ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)) :=
          mul_le_mul_of_nonneg_left h1 (hw ℓ)
      _ = 2 * μ.p * (w ℓ * jNormSq (μ.dist.condDiff ℓ * g))
          + 2 * (w ℓ * jNormSq
              ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)) := by
          ring
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun ℓ _ => hℓ ℓ
  simp only [Finset.sum_add_distrib] at h1
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
  exact h1

/-- Proof component for eq:Zenergy: the off-diagonal part of the commutator sum is localized by
the interaction projections and bounded by the good-event estimate (the manuscript's
eq:localized, applied at `i = j`). -/
private lemma sum_erase_jNormSq_condDiff_sub_zOp_le (μ : CondBern ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {wmax : ℝ} (hW : ∑ i, w i ≤ wmax) (j : ι) (G : (ι → Bool) → Prop)
    [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ k ∈ Finset.univ.erase j, w k * (if μ.Interact j k x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) :
    ∑ ℓ ∈ Finset.univ.erase j, w ℓ * jNormSq
        ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)
      ≤ μ.p ^ 2 * (d * jNormSq g + wmax * b * μ.dist.infNormSq g) := by
  have hℓ : ∀ ℓ ∈ Finset.univ.erase j, w ℓ * jNormSq
      ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)
      ≤ μ.p ^ 2 * (w ℓ * jNormSq (μ.interactOp j ℓ * g)) := by
    intro ℓ hℓj
    calc w ℓ * jNormSq
          ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)
        ≤ w ℓ * (μ.p ^ 2 * jNormSq (μ.interactOp ℓ j * g)) :=
          mul_le_mul_of_nonneg_left
            (jNormSq_condDiff_sub_zOp_le μ (Finset.ne_of_mem_erase hℓj) g) (hw ℓ)
      _ = μ.p ^ 2 * (w ℓ * jNormSq (μ.interactOp j ℓ * g)) := by
          rw [interactOp_symm' μ ℓ j]; ring
  have h2 := sum_jNormSq_interactOp_le μ w hw hW j G hb hd hd0 g
  calc ∑ ℓ ∈ Finset.univ.erase j, w ℓ * jNormSq
        ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)
      ≤ ∑ ℓ ∈ Finset.univ.erase j, μ.p ^ 2 * (w ℓ * jNormSq (μ.interactOp j ℓ * g)) :=
        Finset.sum_le_sum hℓ
    _ = μ.p ^ 2 * ∑ ℓ ∈ Finset.univ.erase j, w ℓ * jNormSq (μ.interactOp j ℓ * g) := by
        rw [Finset.mul_sum]
    _ ≤ μ.p ^ 2 * (d * jNormSq g + wmax * b * μ.dist.infNormSq g) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg μ.p)

/-- **The energy estimate for the corrected difference** (manuscript eq:Zenergy). Let
`H = ∑_j w_j D_j` with `w_j ≥ 0` and `∑_j w_j ≤ w_max`. If, on a good event `G` failing with
`μ`-probability at most `b`, the weighted interaction of `j` with the other coordinates is at
most `d`, then the `H`-energy of `Z_j g` is at most `2p` times the `H`-energy of `g`, plus
norm, degree, and rare-event error terms:
`⟨Z_j g, H Z_j g⟩ ≤ 2p⟨g, Hg⟩ + (8p·w_max + 2p²d)‖g‖² + 2p²·w_max·b·‖g‖∞²`. -/
theorem re_jInner_varOp_zOp_le (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {wmax : ℝ}
    (hW : ∑ i, w i ≤ wmax) (j : ι) (G : (ι → Bool) → Prop) [DecidablePred G] {b d : ℝ}
    (hb : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b)
    (hd : ∀ x : μ.dist.Supp, G x.1 →
      ∑ k ∈ Finset.univ.erase j, w k * (if μ.Interact j k x.1 then 1 else 0) ≤ d)
    (hd0 : 0 ≤ d) (g : JVec μ.dist.Supp A) :
    (jInner (zOp μ j * g) (μ.dist.varOp w * (zOp μ j * g))).re
      ≤ 2 * μ.p * (jInner g (μ.dist.varOp w * g)).re
        + (8 * μ.p * wmax + 2 * μ.p ^ 2 * d) * jNormSq g
        + 2 * μ.p ^ 2 * wmax * b * μ.dist.infNormSq g := by
  -- the two energy expansions
  have hEZ : (jInner (zOp μ j * g) (μ.dist.varOp w * (zOp μ j * g))).re
      = ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * (zOp μ j * g)) :=
    FinDist.jInner_varOp_mul μ.dist w (zOp μ j * g)
  have hE : (jInner g (μ.dist.varOp w * g)).re
      = ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * g) :=
    FinDist.jInner_varOp_mul μ.dist w g
  -- split the commutator sum into the self and off-diagonal parts
  have hsplit : ∑ ℓ, w ℓ * jNormSq
      ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)
      = w j * jNormSq ((μ.dist.condDiff j * zOp μ j - zOp μ j * μ.dist.condDiff j) * g)
        + ∑ ℓ ∈ Finset.univ.erase j, w ℓ * jNormSq
            ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
  -- the self term
  have hself : w j * jNormSq ((μ.dist.condDiff j * zOp μ j - zOp μ j * μ.dist.condDiff j) * g)
      ≤ 4 * μ.p * wmax * jNormSq g := by
    have hwj : w j ≤ wmax :=
      (Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ j)).trans hW
    have h1 := jNormSq_condDiff_sub_zOp_self_le μ j g
    have h2 : w j * (4 * μ.p * jNormSq g) ≤ wmax * (4 * μ.p * jNormSq g) :=
      mul_le_mul_of_nonneg_right hwj
        (mul_nonneg (mul_nonneg (by norm_num) μ.p_pos.le) (jNormSq_nonneg g))
    calc w j * jNormSq ((μ.dist.condDiff j * zOp μ j - zOp μ j * μ.dist.condDiff j) * g)
        ≤ w j * (4 * μ.p * jNormSq g) := mul_le_mul_of_nonneg_left h1 (hw j)
      _ ≤ wmax * (4 * μ.p * jNormSq g) := h2
      _ = 4 * μ.p * wmax * jNormSq g := by ring
  -- the off-diagonal term
  have hoff := sum_erase_jNormSq_condDiff_sub_zOp_le μ w hw hW j G hb hd hd0 g
  -- the summed parallelogram bound
  have hsum := sum_jNormSq_condDiff_zOp_le μ w hw j g
  rw [hEZ]
  calc ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * (zOp μ j * g))
      ≤ 2 * μ.p * ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * g)
          + 2 * ∑ ℓ, w ℓ * jNormSq
              ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g) := hsum
    _ = 2 * μ.p * ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * g)
          + 2 * (w j * jNormSq ((μ.dist.condDiff j * zOp μ j - zOp μ j * μ.dist.condDiff j) * g)
            + ∑ ℓ ∈ Finset.univ.erase j, w ℓ * jNormSq
                ((μ.dist.condDiff ℓ * zOp μ j - zOp μ j * μ.dist.condDiff ℓ) * g)) := by
        rw [hsplit]
    _ ≤ 2 * μ.p * ∑ ℓ, w ℓ * jNormSq (μ.dist.condDiff ℓ * g)
          + 2 * (4 * μ.p * wmax * jNormSq g
            + μ.p ^ 2 * (d * jNormSq g + wmax * b * μ.dist.infNormSq g)) := by
        refine add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (add_le_add hself hoff) (by norm_num))
    _ = 2 * μ.p * (jInner g (μ.dist.varOp w * g)).re
          + (8 * μ.p * wmax + 2 * μ.p ^ 2 * d) * jNormSq g
          + 2 * μ.p ^ 2 * wmax * b * μ.dist.infNormSq g := by
        rw [← hE]; ring

/-- Negation preserves the pointwise squared norm. -/
private lemma qNormSq_neg' {X : Type} [Fintype X] [DecidableEq X] (u : X → ℂ) :
    qNormSq (-u) = qNormSq u := by
  simp [qNormSq, Complex.normSq_neg]

/-- **The corrected difference is a supremum quasi-contraction**: `‖Z_j g‖∞² ≤ 10‖g‖∞²`
(the manuscript's `‖Z_j g‖∞ ≤ 3‖g‖∞`, squared, with the constant loosened to fit the
parallelogram form: `‖D_j g‖∞² ≤ 4‖g‖∞²`, `‖X_j g‖∞² ≤ ‖g‖∞²`). -/
theorem infNormSq_zOp_mul_le (μ : CondBern ι) (j : ι) (g : JVec μ.dist.Supp A) :
    μ.dist.infNormSq (zOp μ j * g) ≤ 10 * μ.dist.infNormSq g := by
  refine FinDist.infNormSq_le (ρ := μ.dist) (fun x => ?_)
  have e : μ.dist.wvec (zOp μ j * g) x
      = μ.dist.wvec (μ.dist.condDiff j * g) x - μ.dist.wvec (bitMul μ j * g) x := by
    unfold zOp
    rw [Matrix.sub_mul, FinDist.wvec_sub]
  have hA : qNormSq (μ.dist.wvec (μ.dist.condDiff j * g) x) ≤ 4 * μ.dist.infNormSq g :=
    (μ.dist.qNormSq_wvec_le_infNormSq (μ.dist.condDiff j * g) x).trans
      (μ.dist.infNormSq_condDiff_mul_le j g)
  have hB : qNormSq (μ.dist.wvec (bitMul μ j * g) x) ≤ μ.dist.infNormSq g :=
    (μ.dist.qNormSq_wvec_le_infNormSq (bitMul μ j * g) x).trans (infNormSq_bitMul_mul_le μ j g)
  calc qNormSq (μ.dist.wvec (zOp μ j * g) x)
      ≤ 2 * qNormSq (μ.dist.wvec (μ.dist.condDiff j * g) x)
          + 2 * qNormSq (μ.dist.wvec (bitMul μ j * g) x) := by
        rw [e, sub_eq_add_neg]
        have h := qNormSq_add_le_two' (μ.dist.wvec (μ.dist.condDiff j * g) x)
          (-(μ.dist.wvec (bitMul μ j * g) x))
        rw [qNormSq_neg'] at h
        exact h
    _ ≤ 2 * (4 * μ.dist.infNormSq g) + 2 * (μ.dist.infNormSq g) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
          (mul_le_mul_of_nonneg_left hB (by norm_num))
    _ = 10 * μ.dist.infNormSq g := by ring

/-- **The commutator split** (manuscript eq:splitcomm): for square matrices,
`[H, MN] = [H,M]·N + [H,N]·M + [M,[H,N]]`. Specialized to `M = D_j`, `N = D_i` and
`H = ∑ w_k D_k` (so `A_i = [H, D_i]`), this is the algebraic identity behind Lemma
lem:secondcomm. A pure ring fact. -/
theorem splitComm_mul_mul {X : Type} [Fintype X] [DecidableEq X] (H M N : Matrix X X ℂ) :
    H * (M * N) - (M * N) * H
      = (H * M - M * H) * N + (H * N - N * H) * M
        + (M * (H * N - N * H) - (H * N - N * H) * M) := by
  noncomm_ring

end QuantumQueryProblems.FourCycle.Improved
