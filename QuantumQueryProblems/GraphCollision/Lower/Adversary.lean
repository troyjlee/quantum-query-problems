import QuantumQueryProblems.GraphCollision.Lower.Planting
import Mathlib.Analysis.CStarAlgebra.Matrix

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The adversary matrix and its numerator (Lemma 6.4)

[CGKLPZ26, Section 6.1]. Besides the planting map `B`, the adversary matrix has two corrections:

* **the additive correction** `C` (`corrC e`): `(Cf)_{a,ℓ,S,T} = f_{S, T ∪ {ℓ}}`;
* **the multiplicative correction** `D` (`weightD k`): diagonal, `d_{S,T} = k/(k + |S| + |T|)`.

Stacking the blocks of the incident pairs (`stackRows`), (6.4) defines

    Γ̃ = (B + C) D     (`tildeGamma`),     Γ = U⁺ Γ̃ (U⁻)ᵀ     (`adversaryGamma`).

`Γ̃` is written in the bases and `Γ` in input coordinates: its rows are the positive inputs
`Σ e, PosSupp e` (read by `posRead`, positive for graph collision on `G_q`) and its columns the
negative inputs (`negRead`), as in Lemma 2.10. Distinct rows are distinct inputs
(`posRead_injective`), so the rows are the union of the positive supports.

Both corrections preserve the image under `B` of the coordinate `e∅` indexed by `S = T = ∅`:
`C` annihilates `e∅` (`C e∅ = 0`), while `D` fixes it (`D e∅ = e∅`), so `Γ̃ e∅ = B e∅`.
Also `‖D‖ ≤ 1`. Since `U⁺` and `U⁻` are orthogonal, `‖Γ‖ = ‖Γ̃‖`.

**Lemma 6.4:** `‖Γ‖ = ‖Γ̃‖ ≥ √(q³ r r̄)`. The vector `B e∅` has the coefficient
`√p r̄^{q/2} = √(r r̄)` at each of the `q³` positive coordinates `(a, ℓ, ∅, ∅)`, and no other
nonzero coefficient.

Norms are `L²` operator norms.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The additive correction**, block `e = (a, ℓ)` [CGKLPZ26, Section 6.1]:
`(Cf)_{a,ℓ,S,T} = f_{S, T ∪ {ℓ}}`. -/
def corrC (e : IncEdge F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i => if i.1.1 = j.1.1 ∧ i.1.2 = insert e.1.2 j.1.2 then 1 else 0

variable (F) in
/-- **The multiplicative correction** [CGKLPZ26, Section 6.1]: the diagonal weights
`d_{S,T} = k/(k + |S| + |T|)`. -/
def weightD (k : ℕ) : Matrix (NegIdx F) (NegIdx F) ℝ :=
  diagonal fun i => (k : ℝ) / (k + i.1.1.card + i.1.2.card)

/-- The blocks of the incident pairs, stacked into one matrix with rows `Σ e, PosIdx e`. -/
def stackRows (M : ∀ e : IncEdge F, Matrix (PosIdx e) (NegIdx F) ℝ) :
    Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  Matrix.of fun j i => M j.1 j.2 i

variable (F) in
/-- **`Γ̃ = (B + C) D`** [CGKLPZ26, (6.4)], in the point and line bases. -/
def tildeGamma (r p : ℝ) (k : ℕ) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  (stackRows (plantB r p) + stackRows corrC) * weightD F k

variable (F) in
/-- **The adversary matrix `Γ = U⁺ Γ̃ (U⁻)ᵀ`** [CGKLPZ26, (6.4)], in input coordinates: rows are
positive inputs, columns negative inputs. -/
def adversaryGamma (r p : ℝ) (k : ℕ) : Matrix (Σ e : IncEdge F, PosSupp e) (NegSupp F) ℝ :=
  Upos F r p * tildeGamma F r p k * (Uneg F r p)ᵀ

/-- The input of a row of `Γ`. -/
def posRead (y : Σ e : IncEdge F, PosSupp e) : IncVertex F → Bool := y.2.1

/-- The input of a column of `Γ`. -/
def negRead (x : NegSupp F) : IncVertex F → Bool := x.1

variable (F) in
/-- **The coordinate `e∅`**, indexed by `S = T = ∅`. -/
def emptyIdx : NegIdx F := ⟨(∅, ∅), by simp⟩

/-! ## Rows and columns -/

/-- Every row of `Γ` is a positive input of graph collision on `G_q`. -/
theorem graphCollision_posRead (y : Σ e : IncEdge F, PosSupp e) :
    graphCollision (incGraph F) (posRead y) = true :=
  (graphCollision_eq_true_iff _).2 y.2.2.hasCollision

/-- Every column of `Γ` is a negative input of graph collision on `G_q`. -/
theorem graphCollision_negRead (x : NegSupp F) :
    graphCollision (incGraph F) (negRead x) = false :=
  Bool.eq_false_iff.2 fun h => x.2 ((graphCollision_eq_true_iff _).1 h)

/-- **The rows are the union of the positive supports**: distinct rows are distinct inputs. -/
theorem posRead_injective : Function.Injective (posRead (F := F)) := by
  rintro ⟨e, y, hy⟩ ⟨e', y', hy'⟩ h
  simp only [posRead] at h
  subst h
  obtain rfl := hy.eq hy'
  rfl

/-! ## The corrections and the coordinate `e∅` -/

/-- A row of a stacked matrix times a vector is the row of its block. -/
private lemma stackRows_mulVec (M : ∀ e : IncEdge F, Matrix (PosIdx e) (NegIdx F) ℝ)
    (v : NegIdx F → ℝ) (j : Σ e : IncEdge F, PosIdx e) :
    (stackRows M *ᵥ v) j = (M j.1 *ᵥ v) j.2 :=
  rfl

/-- **`C e∅ = 0`** [CGKLPZ26, Section 6.1]. -/
theorem corrC_mulVec_single_empty (e : IncEdge F) :
    corrC e *ᵥ Pi.single (emptyIdx F) 1 = 0 := by
  ext j
  simp only [corrC, emptyIdx, mulVec_single_one, col_apply, of_apply, Pi.zero_apply]
  exact ite_eq_right_iff.2 fun h => (insert_ne_empty _ _ h.2.symm).elim

/-- **`D e∅ = e∅`** [CGKLPZ26, Section 6.1], for `k ≥ 1`. -/
theorem weightD_mulVec_single_empty {k : ℕ} (hk : 0 < k) :
    weightD F k *ᵥ Pi.single (emptyIdx F) 1 = Pi.single (emptyIdx F) 1 := by
  ext i
  rw [weightD, mulVec_diagonal]
  by_cases h : i = emptyIdx F
  · subst h
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp [emptyIdx, hk']
  · simp [h]

/-- **`Γ̃ e∅ = B e∅`** [CGKLPZ26, Section 6.1], for `k ≥ 1`. -/
theorem tildeGamma_mulVec_single_empty (r p : ℝ) {k : ℕ} (hk : 0 < k) :
    tildeGamma F r p k *ᵥ Pi.single (emptyIdx F) 1 =
      stackRows (plantB r p) *ᵥ Pi.single (emptyIdx F) 1 := by
  rw [tildeGamma, ← mulVec_mulVec, weightD_mulVec_single_empty hk, add_mulVec]
  ext j
  rw [Pi.add_apply, stackRows_mulVec corrC, corrC_mulVec_single_empty, Pi.zero_apply, add_zero]

/-- **`‖D‖ ≤ 1`** [CGKLPZ26, Section 6.1]. -/
theorem norm_weightD_le_one (k : ℕ) : ‖weightD F k‖ ≤ 1 := by
  rw [weightD, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  refine div_le_one_of_le₀ ?_ (by positivity)
  have h1 : (0 : ℝ) ≤ i.1.1.card := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ i.1.2.card := Nat.cast_nonneg _
  linarith

/-! ## Lemma 6.4 -/

/-- The identity matrix has `L²` operator norm at most one. -/
private lemma norm_one_matrix_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

/-- An isometry (`Uᵀ U = 1`) has `L²` operator norm at most one. -/
private lemma norm_le_one_of_transpose_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℝ} (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [conjTranspose_eq_transpose_of_trivial, hU] at h
  nlinarith [norm_one_matrix_le (n := n), norm_nonneg U]

/-- `‖A M B‖ ≤ ‖M‖` when `A` and `B` have `L²` operator norm at most one. -/
private lemma norm_mul_mul_le {l m n o : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype o]
    [DecidableEq m] [DecidableEq n] [DecidableEq o] {A : Matrix l m ℝ} {M : Matrix m n ℝ}
    {B : Matrix n o ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A * M * B‖ ≤ ‖M‖ :=
  calc ‖A * M * B‖ ≤ ‖A * M‖ * ‖B‖ := l2_opNorm_mul _ _
    _ ≤ ‖A‖ * ‖M‖ * ‖B‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ 1 * ‖M‖ * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- Conjugating by orthogonal matrices preserves the `L²` operator norm: `‖A M Bᵀ‖ = ‖M‖`. -/
private lemma norm_mul_mul_transpose_eq {l m n o : Type*} [Fintype l] [Fintype m] [Fintype n]
    [Fintype o] [DecidableEq l] [DecidableEq m] [DecidableEq n] [DecidableEq o]
    {A : Matrix l m ℝ} {B : Matrix o n ℝ} (hA : Aᵀ * A = 1) (hA' : A * Aᵀ = 1)
    (hB : Bᵀ * B = 1) (hB' : B * Bᵀ = 1) (M : Matrix m n ℝ) : ‖A * M * Bᵀ‖ = ‖M‖ := by
  have h1 : ‖A‖ ≤ 1 := norm_le_one_of_transpose_mul hA
  have h2 : ‖Aᵀ‖ ≤ 1 := norm_le_one_of_transpose_mul (by rw [transpose_transpose]; exact hA')
  have h3 : ‖B‖ ≤ 1 := norm_le_one_of_transpose_mul hB
  have h4 : ‖Bᵀ‖ ≤ 1 := norm_le_one_of_transpose_mul (by rw [transpose_transpose]; exact hB')
  have hM : M = Aᵀ * (A * M * Bᵀ) * B := by
    simp only [← Matrix.mul_assoc, hA, Matrix.one_mul]
    rw [Matrix.mul_assoc, hB, Matrix.mul_one]
  refine le_antisymm (norm_mul_mul_le h1 h4) ?_
  conv_lhs => rw [hM]
  exact norm_mul_mul_le h2 h3

/-- **`‖Γ‖ = ‖Γ̃‖`** [CGKLPZ26, Section 6.1]: `U⁺` and `U⁻` are orthogonal. -/
theorem norm_adversaryGamma {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) : ‖adversaryGamma F r p k‖ = ‖tildeGamma F r p k‖ :=
  norm_mul_mul_transpose_eq (Upos_transpose_mul hr0 hr1 hp0 hp1)
    (Upos_mul_transpose hr0 hr1 hp0 hp1) (Uneg_transpose_mul hr0 hr1 hp0 hp1)
    (Uneg_mul_transpose hr0 hr1 hp0 hp1) _

/-- The positive index `(∅, ∅)` of an incident pair. -/
private def emptyPosIdx (e : IncEdge F) : PosIdx e := ⟨(∅, ∅), by simp⟩

/-- **The column `e∅` of the planting map**: `√p r̄^{q/2}` at `(∅, ∅)` and zero elsewhere. -/
private lemma plantB_emptyIdx (r p : ℝ) (e : IncEdge F) (j : PosIdx e) :
    plantB r p e j (emptyIdx F) =
      if j = emptyPosIdx e then √p * √(1 - r) ^ Fintype.card F else 0 := by
  obtain ⟨⟨S, T⟩, hj⟩ := j
  have h2 : ¬ ((∅ : Finset (F × F)) = insert e.1.1 S ∧ (∅ : Finset (F × F)) = T) :=
    fun h => insert_ne_empty _ _ h.1.symm
  simp only [plantB, emptyIdx, emptyPosIdx, of_apply, h2, ite_false, mul_zero, add_zero,
    Subtype.mk.injEq, Prod.mk.injEq]
  by_cases hS : S = ∅
  · by_cases hT : T = ∅
    · subst hS hT
      simp [zF, lineNbhd, card_linesThrough]
    · simp [hT, subset_empty]
  · simp [hS, Ne.symm hS]

/-- **Lemma 6.4, the numerator bound** [CGKLPZ26]: `‖Γ̃‖ ≥ √(q³ r r̄)`, under the balance
identity `p r̄^{q−1} = r` and `k ≥ 1`. Besides these it needs only `r < 1` and `0 < p`: it reads
one column of `Γ̃` and does not use the orthogonality of the bases. -/
theorem sqrt_le_norm_tildeGamma {r p : ℝ} (hr1 : r < 1) (hp0 : 0 < p)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) {k : ℕ} (hk : 0 < k) :
    √((Fintype.card F : ℝ) ^ 3 * r * (1 - r)) ≤ ‖tildeGamma F r p k‖ := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hc : (√p * √(1 - r) ^ Fintype.card F) ^ 2 = r * (1 - r) := by
    rw [mul_pow, ← pow_mul, pow_mul', Real.sq_sqrt hp0.le,
      Real.sq_sqrt (by linarith), ← Nat.sub_add_cancel hq, pow_succ, ← mul_assoc, hbal]
  have h := l2_opNorm_mulVec (tildeGamma F r p k) (EuclideanSpace.single (emptyIdx F) 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  rw [EuclideanSpace.norm_eq]
  congr 1
  change _ = ∑ j, ‖(tildeGamma F r p k *ᵥ Pi.single (emptyIdx F) 1) j‖ ^ 2
  have hrow (e : IncEdge F) : ∑ j : PosIdx e,
      ‖(stackRows (plantB r p) *ᵥ Pi.single (emptyIdx F) 1) ⟨e, j⟩‖ ^ 2 = r * (1 - r) := by
    simp_rw [stackRows_mulVec, mulVec_single_one, col_apply, plantB_emptyIdx]
    rw [Finset.sum_eq_single (emptyPosIdx e)]
    · simp only [ite_true, Real.norm_eq_abs, sq_abs, hc]
    · intro j _ hj
      simp [hj]
    · simp
  rw [tildeGamma_mulVec_single_empty r p hk, Fintype.sum_sigma, Finset.sum_congr rfl
    fun e _ => hrow e, Finset.sum_const, Finset.card_univ, card_incEdge, nsmul_eq_mul]
  push_cast
  ring

/-- **Lemma 6.4** [CGKLPZ26], for the adversary matrix: `‖Γ‖ ≥ √(q³ r r̄)`. -/
theorem sqrt_le_norm_adversaryGamma {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) {k : ℕ} (hk : 0 < k) :
    √((Fintype.card F : ℝ) ^ 3 * r * (1 - r)) ≤ ‖adversaryGamma F r p k‖ := by
  rw [norm_adversaryGamma hr0 hr1 hp0 hp1]
  exact sqrt_le_norm_tildeGamma hr1 hp0 hbal hk

end

end QuantumQueryProblems.GraphCollision.Lower
