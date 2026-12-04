import QuantumQueryComplexity.Quantum.LowerBound.Rect
import QuantumQueryComplexity.Quantum.Plurality

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact counting and support recovery

[AL, Theorem 27 and Lemma 28]. Inputs are Boolean strings `x : U → Bool` on a finite set `U` of
`N` coordinates, read by the library's native value oracle; `|x|` is the Hamming weight (`hw`)
and `ones x` the support. Both results are proved here with the general adversary bound, for
explicit adversary matrices, rather than through the cited results:

* **Theorem 27** [NW99, Corollary 1.2]: deciding `|x| = k + 1` versus `|x| = k − 1`, with
  `1 ≤ k` and `2k + 1 ≤ N`, takes `√(Nk)/102` queries at error `1/3` (`theorem_27`).
* **Lemma 28** (optimality of Grover search [BBHT98]): on inputs with `|x| = k`, outputting the
  support takes `√(Nk)/278` queries at error `1/3` (`lemma_28`), for `1 ≤ k ≤ N/2`.

The paper states Lemma 28 for every `k`; it fails at `k = N`, where the support is known without
queries, and the range `k ≤ N/2` suffices for [AL, Theorem 29].

**The counting matrix** (`countGamma`): rows are the `(k+1)`-subsets, columns the
`(k−1)`-subsets, with entry `1` when the column is contained in the row. Each row has
`binom(k+1, 2)` and each column `binom(N−k+1, 2)` nonzero entries, so the uniform vectors give
`‖Γ‖ ≥ √(binom(k+1,2) binom(N−k+1,2))` (`countGamma_norm_ge`). The entries kept by the mask of
a coordinate `u` have `u ∈ S \ T`; there are `k` of them in each row and `N − k` in each column,
so `‖Γ ∘ Δ_u‖ ≤ √(k(N−k))` (`countGamma_mask_le`). The ratio is `√((k+1)(N−k+1))/2`.

**The Johnson matrix** (`johnsonGamma`): on the `k`-subsets, entry `1` when the two subsets
differ by exchanging one element. It is `k(N−k)`-regular, so `‖Γ‖ ≥ k(N−k)`
(`johnsonGamma_norm_ge`), and the mask of `u` joins the subsets containing `u` to those not
containing it with degrees `N − k` and `k`, so `‖Γ ∘ Δ_u‖ ≤ √(k(N−k))`
(`johnsonGamma_mask_le`). The output is the subset itself, a function with `|O|` large; the
library's general-output bound (`Plurality.lean`, constant `7/1376`) applies.

These matrices are also used directly, through readings that query one bit at a time
(`Transfer.lean`), in the minimum-cut lower bounds.

## Main definitions

* `hw x`, `ones x`, `ind S`.
* `Sub U j`: the `j`-subsets of `U`; `subRead j`: their indicator strings.
* `countGamma U k`, `johnsonGamma U k`.
-/

namespace QuantumQueryProblems.MinimumCut.Lower

open Finset QuantumQueryComplexity
open scoped Matrix Matrix.Norms.L2Operator

variable {U : Type} [Fintype U] [DecidableEq U]

/-- The support `{u | x u = true}` of a Boolean string. -/
def ones (x : U → Bool) : Finset U := univ.filter fun u => x u = true

/-- **The Hamming weight** `|x|`. -/
def hw (x : U → Bool) : ℕ := (ones x).card

/-- The indicator string of a set. -/
def ind (S : Finset U) : U → Bool := fun u => decide (u ∈ S)

/-- The `j`-subsets of `U`, i.e. the supports of the strings of weight `j`. -/
abbrev Sub (U : Type) [Fintype U] [DecidableEq U] (j : ℕ) := {S : Finset U // S.card = j}

/-- The indicator strings of the `j`-subsets. -/
def subRead (j : ℕ) : Sub U j → U → Bool := fun S => ind S.1

private lemma dotProduct_mulVec_eq_sum_rect {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) :
    x ⬝ᵥ A *ᵥ y = ∑ i, ∑ j, x i * A i j * y j := by
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- **A weighted Schur test**: if `B² ≤ F·G` entrywise for nonnegative `F`, `G` whose row sums
(of `F`) are at most `α` and column sums (of `G`) at most `β`, then `‖B‖ ≤ √(αβ)`. -/
theorem schur_test {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B F G : Matrix m n ℝ) (hF : ∀ i j, 0 ≤ F i j) (hG : ∀ i j, 0 ≤ G i j)
    (hFG : ∀ i j, B i j ^ 2 ≤ F i j * G i j) {α β : ℝ}
    (hrow : ∀ i, ∑ j, F i j ≤ α) (hcol : ∀ j, ∑ i, G i j ≤ β) :
    ‖B‖ ≤ √(α * β) := by
  refine l2_opNorm_le_of_forall_dotProduct_rect B (Real.sqrt_nonneg _) fun x y => ?_
  rw [dotProduct_mulVec_eq_sum_rect]
  set Z := ∑ p : m × n, |x p.1 * B p.1 p.2 * y p.2| with hZ
  have h1 : |∑ i, ∑ j, x i * B i j * y j| ≤ Z := by
    rw [hZ, Fintype.sum_prod_type]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  have hP : ∑ p : m × n, F p.1 p.2 * x p.1 ^ 2 ≤ α * (x ⬝ᵥ x) := by
    rw [Fintype.sum_prod_type, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    calc (∑ j, F i j) * x i ^ 2 ≤ α * x i ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
      _ = α * (x i * x i) := by ring
  have hQ : ∑ p : m × n, G p.1 p.2 * y p.2 ^ 2 ≤ β * (y ⬝ᵥ y) := by
    rw [Fintype.sum_prod_type_right, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    calc (∑ i, G i j) * y j ^ 2 ≤ β * y j ^ 2 :=
          mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
      _ = β * (y j * y j) := by ring
  have hP0 : 0 ≤ ∑ p : m × n, F p.1 p.2 * x p.1 ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hF _ _) (sq_nonneg _)
  have hQ0 : 0 ≤ ∑ p : m × n, G p.1 p.2 * y p.2 ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hG _ _) (sq_nonneg _)
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun p : m × n => |x p.1 * B p.1 p.2 * y p.2|)
    (f := fun p => F p.1 p.2 * x p.1 ^ 2) (g := fun p => G p.1 p.2 * y p.2 ^ 2)
    (fun p _ => mul_nonneg (hF _ _) (sq_nonneg _))
    (fun p _ => mul_nonneg (hG _ _) (sq_nonneg _))
    (fun p _ => by
      rw [sq_abs]
      calc (x p.1 * B p.1 p.2 * y p.2) ^ 2 = B p.1 p.2 ^ 2 * (x p.1 ^ 2 * y p.2 ^ 2) := by ring
        _ ≤ (F p.1 p.2 * G p.1 p.2) * (x p.1 ^ 2 * y p.2 ^ 2) :=
          mul_le_mul_of_nonneg_right (hFG _ _) (by positivity)
        _ = _ := by ring)
  have hZ2 : Z ^ 2 ≤ (α * β) * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
    calc Z ^ 2 ≤ (∑ p : m × n, F p.1 p.2 * x p.1 ^ 2) * ∑ p : m × n, G p.1 p.2 * y p.2 ^ 2 :=
          hCS
      _ ≤ (α * (x ⬝ᵥ x)) * (β * (y ⬝ᵥ y)) := mul_le_mul hP hQ hQ0 (hP0.trans hP)
      _ = _ := by ring
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc |∑ i, ∑ j, x i * B i j * y j| ≤ Z := h1
    _ = √(Z ^ 2) := (Real.sqrt_sq hZ0).symm
    _ ≤ √((α * β) * ((x ⬝ᵥ x) * (y ⬝ᵥ y))) := Real.sqrt_le_sqrt hZ2
    _ = √(α * β) * √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := by
      rw [Real.sqrt_mul' _ (mul_nonneg (dotProduct_self_nonneg x) (dotProduct_self_nonneg y)),
        Real.sqrt_mul (dotProduct_self_nonneg x), mul_assoc]

private lemma ones_ind (S : Finset U) : ones (ind S) = S := by
  ext u; simp [ones, ind]

private lemma hw_ind (S : Finset U) : hw (ind S) = S.card := by rw [hw, ones_ind]

private lemma ind_injective : Function.Injective (ind : Finset U → U → Bool) := fun S T h => by
  rw [← ones_ind S, ← ones_ind T, h]

private lemma sum_sub_boole (j : ℕ) (P : Finset U → Prop) [DecidablePred P] :
    ∑ T : Sub U j, (if P T.1 then (1 : ℝ) else 0) = ((univ.powersetCard j).filter P).card := by
  rw [← Finset.sum_boole]
  exact (Finset.sum_subtype (p := fun S : Finset U => S.card = j) (univ.powersetCard j)
    (fun x => by simp [mem_powersetCard]) (fun x => if P x then (1 : ℝ) else 0)).symm

private lemma row_count (j : ℕ) (S : Finset U) :
    ∑ T : Sub U j, (if T.1 ⊆ S then (1 : ℝ) else 0) = (S.card.choose j : ℝ) := by
  rw [sum_sub_boole j (· ⊆ S)]
  have : (univ.powersetCard j).filter (· ⊆ S) = S.powersetCard j := by
    ext T; simp [mem_powersetCard, and_comm]
  rw [this, card_powersetCard]

private lemma col_count (j : ℕ) (T : Finset U) (hT : T.card ≤ j) :
    ∑ S : Sub U j, (if T ⊆ S.1 then (1 : ℝ) else 0)
      = ((Fintype.card U - T.card).choose (j - T.card) : ℝ) := by
  rw [sum_sub_boole j (T ⊆ ·), card_filter_powersetCard_subset T univ j (subset_univ T) hT,
    card_univ]

/-! ## Exact counting -/

/-- **The counting adversary matrix**: entry `1` at `(S, T)` when the `(k−1)`-subset `T` is
contained in the `(k+1)`-subset `S`. -/
def countGamma (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) :
    Matrix (Sub U (k + 1)) (Sub U (k - 1)) ℝ :=
  Matrix.of fun S T => if T.1 ⊆ S.1 then 1 else 0

/-- **The norm of the counting matrix**: `‖Γ‖ ≥ √(binom(k+1, 2) binom(N−k+1, 2))`, from its row
and column counts. -/
theorem countGamma_norm_ge {k : ℕ} (hk : 1 ≤ k) (hkN : k + 1 ≤ Fintype.card U) :
    √(((k + 1).choose 2 : ℝ) * ((Fintype.card U - k + 1).choose 2 : ℝ)) ≤ ‖countGamma U k‖ := by
  set Γ := countGamma U k with hΓ
  set a : ℝ := ((k + 1).choose 2 : ℝ) with ha
  set b : ℝ := ((Fintype.card U - k + 1).choose 2 : ℝ) with hb
  set R : ℝ := (Fintype.card (Sub U (k + 1)) : ℝ) with hR
  set C : ℝ := (Fintype.card (Sub U (k - 1)) : ℝ) with hC
  have hRpos : 0 < R := by
    rw [hR, Fintype.card_finset_len]; exact_mod_cast Nat.choose_pos hkN
  have hCpos : 0 < C := by
    rw [hC, Fintype.card_finset_len]; exact_mod_cast Nat.choose_pos (by omega)
  have hrow : ∀ S : Sub U (k + 1), ∑ T : Sub U (k - 1), Γ S T = a := by
    intro S
    have h := row_count (k - 1) S.1
    simp only [hΓ, countGamma, Matrix.of_apply]
    rw [h, S.2, ha, Nat.choose_symm_of_eq_add (by omega : k + 1 = k - 1 + 2)]
  have hcol : ∀ T : Sub U (k - 1), ∑ S : Sub U (k + 1), Γ S T = b := by
    intro T
    have h := col_count (k + 1) T.1 (by rw [T.2]; omega)
    simp only [hΓ, countGamma, Matrix.of_apply]
    rw [h, T.2, hb, show Fintype.card U - (k - 1) = Fintype.card U - k + 1 by omega,
      show k + 1 - (k - 1) = 2 by omega]
  have hER : ∑ S, ∑ T, Γ S T = R * a := by
    simp only [hrow, Finset.sum_const, card_univ, nsmul_eq_mul, hR]
  have hEC : ∑ S, ∑ T, Γ S T = C * b := by
    rw [show ∑ S, ∑ T, Γ S T = ∑ T, ∑ S, Γ S T from Finset.sum_comm]
    simp only [hcol, Finset.sum_const, card_univ, nsmul_eq_mul, hC]
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hE0 : 0 ≤ ∑ S, ∑ T, Γ S T := by rw [hER]; positivity
  have hbil := abs_dotProduct_mulVec_le_rect Γ (fun _ => (1 : ℝ)) (fun _ => 1)
  rw [dotProduct_mulVec_eq_sum_rect] at hbil
  simp only [one_mul, mul_one] at hbil
  have h1 : (fun _ => (1 : ℝ)) ⬝ᵥ (fun _ : Sub U (k + 1) => (1 : ℝ)) = R := by
    simp [dotProduct, hR]
  have h2 : (fun _ => (1 : ℝ)) ⬝ᵥ (fun _ : Sub U (k - 1) => (1 : ℝ)) = C := by
    simp [dotProduct, hC]
  rw [h1, h2, abs_of_nonneg hE0] at hbil
  have key : √(a * b) * (√R * √C) = ∑ S, ∑ T, Γ S T := by
    rw [← Real.sqrt_mul hRpos.le C, ← Real.sqrt_mul (mul_nonneg ha0 hb0)]
    have : a * b * (R * C) = (∑ S, ∑ T, Γ S T) * (∑ S, ∑ T, Γ S T) := by
      calc a * b * (R * C) = (R * a) * (C * b) := by ring
        _ = _ := by rw [← hER, ← hEC]
    rw [this, Real.sqrt_mul_self hE0]
  have hpos : 0 < √R * √C := mul_pos (Real.sqrt_pos.mpr hRpos) (Real.sqrt_pos.mpr hCpos)
  refine le_of_mul_le_mul_right ?_ hpos
  rw [key, ← mul_assoc]
  exact hbil

/-- **The masked norms of the counting matrix**: `‖Γ ∘ Δ_u‖ ≤ √(k(N−k))` for every coordinate
`u`. -/
theorem countGamma_mask_le {k : ℕ} (hk : 1 ≤ k) (u : U) :
    ‖countGamma U k ⊙ rectDOn (subRead (k + 1)) (subRead (k - 1)) u‖
      ≤ √((k : ℝ) * (Fintype.card U - k)) := by
  set B := countGamma U k ⊙ rectDOn (subRead (k + 1)) (subRead (k - 1)) u with hBdef
  have hB : ∀ S T, B S T = if T.1 ⊆ S.1 ∧ u ∈ S.1 ∧ u ∉ T.1 then 1 else 0 := by
    intro S T
    simp only [hBdef, Matrix.hadamard_apply, countGamma, rectDOn, subRead, ind, Matrix.of_apply]
    by_cases h1 : T.1 ⊆ S.1
    · by_cases h2 : u ∈ S.1 <;> by_cases h3 : u ∈ T.1
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · exact absurd (h1 h3) h2
      · simp [h1, h2, h3]
    · simp [h1]
  by_cases hkN : k ≤ Fintype.card U
  swap
  · have : IsEmpty (Sub U (k + 1)) :=
      ⟨fun S => by have := S.1.card_le_univ; rw [S.2] at this; omega⟩
    have hB0 : B = 0 := Matrix.ext fun S => isEmptyElim S
    rw [hB0, norm_zero]
    exact Real.sqrt_nonneg _
  have hB0 : ∀ S T, 0 ≤ B S T := fun S T => by rw [hB S T]; split_ifs <;> norm_num
  refine schur_test B B B hB0 hB0 (fun S T => le_of_eq (sq _)) (fun S => ?_) (fun T => ?_)
  · by_cases huS : u ∈ S.1
    · have h : ∀ T : Sub U (k - 1), B S T = if T.1 ⊆ S.1.erase u then 1 else 0 := by
        intro T
        rw [hB]
        simp [subset_erase, huS]
      rw [Finset.sum_congr rfl fun T _ => h T, row_count, card_erase_of_mem huS, S.2,
        Nat.add_sub_cancel, Nat.choose_symm_of_eq_add (by omega : k = k - 1 + 1),
        Nat.choose_one_right]
    · have h : ∀ T, B S T = 0 := fun T => by rw [hB]; simp [huS]
      simp [h]
  · by_cases huT : u ∈ T.1
    · have h : ∀ S, B S T = 0 := fun S => by rw [hB]; simp [huT]
      simp only [h, Finset.sum_const_zero, sub_nonneg]
      exact_mod_cast hkN
    · have h : ∀ S : Sub U (k + 1), B S T = if insert u T.1 ⊆ S.1 then 1 else 0 := by
        intro S
        rw [hB]
        simp [insert_subset_iff, huT, and_comm]
      have hc : (insert u T.1).card = k := by rw [card_insert_of_notMem huT, T.2]; omega
      rw [Finset.sum_congr rfl fun S _ => h S, col_count (k + 1) (insert u T.1) (by omega), hc,
        show k + 1 - k = 1 by omega, Nat.choose_one_right, Nat.cast_sub hkN]

/-- **Theorem 27** [AL; NW99, Corollary 1.2]: for `1 ≤ k` and `2k + 1 ≤ N`, every algorithm, on
every finite workspace, that decides `|x| = k + 1` versus `|x| = k − 1` with error at most `1/3`
in `q` queries has `√(Nk)/102 ≤ q`. -/
theorem theorem_27 {k : ℕ} (hk : 1 ≤ k) (hN : 2 * k + 1 ≤ Fintype.card U)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg U Bool Bool W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun x : {x : U → Bool // hw x = k + 1 ∨ hw x = k - 1} => x.1)
      (fun x => decide (hw x.1 = k + 1)) (1 / 3)) :
    √((Fintype.card U : ℝ) * k) / 102 ≤ q := by
  set readY := subRead (U := U) (k + 1) with hreadY
  set readX := subRead (U := U) (k - 1) with hreadX
  have hcomp : ComputesWithErrorOn A q (Sum.elim readY readX)
      (Sum.elim (fun _ => true) (fun _ => false) : Sub U (k + 1) ⊕ Sub U (k - 1) → Bool)
      (1 / 3) := by
    rintro (S | S)
    · have h := hA ⟨ind S.1, Or.inl (by rw [hw_ind, S.2])⟩
      simpa [hw_ind, S.2, readY, subRead] using h
    · have h := hA ⟨ind S.1, Or.inr (by rw [hw_ind, S.2])⟩
      have hne : k - 1 ≠ k + 1 := by omega
      simpa [hw_ind, S.2, readX, subRead, hne] using h
  have hne : ∀ y x, readY y ≠ readX x := fun y x h => by
    have := congrArg Finset.card (ind_injective h)
    rw [y.2, x.2] at this
    omega
  set n : ℝ := (Fintype.card U : ℝ) with hn
  set K : ℝ := (k : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast hk
  have hnK : 2 * K + 1 ≤ n := by rw [hn, hK]; exact_mod_cast hN
  set c := √(K * (n - K)) with hc_def
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hadv := norm_div_le_advPMOn_rect readY readX hne (countGamma U k) hc
    (fun i => countGamma_mask_le hk i)
  have hs : √((1 : ℝ) / 3 * (1 - 1 / 3)) ≤ 17 / 36 := by
    calc √((1 : ℝ) / 3 * (1 - 1 / 3))
        ≤ √((17 / 36 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 17 / 36 := Real.sqrt_sq (by norm_num)
  have hb := advPMOn_le_of_computes_bool (by norm_num) (by norm_num) (by linarith [hs]) hcomp
  have h0 : 0 ≤ ‖countGamma U k‖ / c := div_nonneg (norm_nonneg _) hc.le
  have hq : (1 / 36 : ℝ) * (‖countGamma U k‖ / c) ≤ q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (h0.trans hadv)]
  set a : ℝ := ((k + 1).choose 2 : ℝ) with ha
  set b : ℝ := ((Fintype.card U - k + 1).choose 2 : ℝ) with hb_def
  have hnorm : √(a * b) ≤ ‖countGamma U k‖ := countGamma_norm_ge hk (by omega)
  have ha' : a = (K + 1) * K / 2 := by
    rw [ha, Nat.cast_choose_two]
    push_cast
    ring
  have hb' : b = (n - K + 1) * (n - K) / 2 := by
    rw [hb_def, Nat.cast_choose_two]
    push_cast [Nat.cast_sub (show k ≤ Fintype.card U by omega)]
    ring
  have hab : 0 ≤ a * b := by rw [ha', hb']; nlinarith
  have key : 36 * (c * √(n * K)) ≤ 102 * √(a * b) := by
    have hL : 0 ≤ 36 * (c * √(n * K)) := by positivity
    have hR : 0 ≤ 102 * √(a * b) := by positivity
    refine (pow_le_pow_iff_left₀ hL hR two_ne_zero).mp ?_
    have inner : 1296 * n * K ≤ 2601 * (K + 1) * (n - K + 1) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K) (by linarith : 0 ≤ n - 2 * K - 1)]
    have hKn : 0 ≤ K * (n - K) := mul_nonneg (by linarith) (by linarith)
    calc (36 * (c * √(n * K))) ^ 2 = 1296 * c ^ 2 * √(n * K) ^ 2 := by ring
      _ = K * (n - K) * (1296 * n * K) := by
          rw [hc_def, Real.sq_sqrt hKn, Real.sq_sqrt (by nlinarith)]
          ring
      _ ≤ K * (n - K) * (2601 * (K + 1) * (n - K + 1)) := mul_le_mul_of_nonneg_left inner hKn
      _ = (102 * √(a * b)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hab, ha', hb']
          ring
  calc √(n * K) / 102 = 36 * (c * √(n * K)) / (36 * 102 * c) := by
        field_simp
    _ ≤ 102 * √(a * b) / (36 * 102 * c) := div_le_div_of_nonneg_right key (by positivity)
    _ = 1 / 36 * (√(a * b) / c) := by
        field_simp
    _ ≤ 1 / 36 * (‖countGamma U k‖ / c) := by
        gcongr
    _ ≤ q := hq

/-! ## Support recovery -/

/-- **The Johnson adversary matrix**: entry `1` at `(S, T)` when the `k`-subsets `S` and `T`
differ by exchanging one element (`|S \ T| = 1`). -/
def johnsonGamma (U : Type) [Fintype U] [DecidableEq U] (k : ℕ) : Matrix (Sub U k) (Sub U k) ℝ :=
  Matrix.of fun S T => if (S.1 \ T.1).card = 1 then 1 else 0

/-- The Johnson matrix is an adversary matrix for outputting the support: it is symmetric and
vanishes on the diagonal. -/
theorem isAdvMatrixOn_johnsonGamma (k : ℕ) :
    IsAdvMatrixOn (fun S : Sub U k => S.1) (johnsonGamma U k) := by
  refine ⟨Matrix.IsHermitian.ext fun S T => ?_, fun S T h => ?_⟩
  · simp only [johnsonGamma, Matrix.of_apply, star_trivial]
    rw [card_sdiff_comm (T.2.trans S.2.symm)]
  · simp [johnsonGamma, show S.1 = T.1 from h]

/-- **The norm of the Johnson matrix**: `‖Γ‖ ≥ k(N−k)`. -/
theorem johnsonGamma_norm_ge (k : ℕ) :
    (k : ℝ) * (Fintype.card U - k) ≤ ‖johnsonGamma U k‖ := by
  by_cases hkN : k ≤ Fintype.card U
  swap
  · have h : (Fintype.card U : ℝ) - k < 0 := by
      have : (Fintype.card U : ℝ) < k := by exact_mod_cast not_le.mp hkN
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h.le).trans (norm_nonneg _)
  set Γ := johnsonGamma U k with hΓ
  set R : ℝ := (Fintype.card (Sub U k) : ℝ) with hR
  have hRpos : 0 < R := by
    rw [hR, Fintype.card_finset_len]; exact_mod_cast Nat.choose_pos hkN
  have hdeg : ∀ S : Sub U k, (k : ℝ) * (Fintype.card U - k) ≤ ∑ T, Γ S T := by
    intro S
    have h1 : ∑ T, Γ S T
        = (((univ.powersetCard k).filter fun T => (S.1 \ T).card = 1).card : ℝ) := by
      rw [← sum_sub_boole k (fun T => (S.1 \ T).card = 1)]
      rfl
    have h2 : (k : ℝ) * (Fintype.card U - k) = ((S.1 ×ˢ S.1ᶜ).card : ℝ) := by
      rw [card_product, card_compl, S.2]
      push_cast [Nat.cast_sub hkN]
      ring
    rw [h1, h2]
    refine Nat.cast_le.mpr (card_le_card_of_injOn
      (fun p : U × U => insert p.2 (S.1.erase p.1)) (fun p hp => ?_) (fun p hp p' hp' h => ?_))
    · rw [mem_coe, mem_product, mem_compl] at hp
      have hk1 : 1 ≤ k := S.2 ▸ card_pos.mpr ⟨_, hp.1⟩
      have hne : p.2 ∉ S.1.erase p.1 := fun h => hp.2 (mem_of_mem_erase h)
      have hsd : S.1 \ insert p.2 (S.1.erase p.1) = {p.1} := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
        constructor
        · rintro ⟨hxS, hx⟩
          by_contra hx1
          exact hx (Or.inr ⟨hx1, hxS⟩)
        · rintro rfl
          exact ⟨hp.1, fun h => h.elim (fun h' => hp.2 (h' ▸ hp.1)) (fun h' => h'.1 rfl)⟩
      rw [mem_coe, mem_filter, mem_powersetCard, card_insert_of_notMem hne,
        card_erase_of_mem hp.1, S.2, hsd, card_singleton]
      exact ⟨⟨subset_univ _, by omega⟩, rfl⟩
    · rw [mem_coe, mem_product, mem_compl] at hp hp'
      simp only at h
      have e1 : p.1 = p'.1 := by
        by_contra hne
        have hm : p.1 ∈ insert p'.2 (S.1.erase p'.1) :=
          mem_insert_of_mem (mem_erase.mpr ⟨hne, hp.1⟩)
        rw [← h, mem_insert, mem_erase] at hm
        exact hm.elim (fun h' => hp.2 (h' ▸ hp.1)) (fun h' => h'.1 rfl)
      have e2 : p.2 = p'.2 := by
        have hm : p.2 ∈ insert p'.2 (S.1.erase p'.1) := h ▸ mem_insert_self _ _
        rw [mem_insert] at hm
        exact hm.resolve_right fun h' => hp.2 (mem_of_mem_erase h')
      exact Prod.ext e1 e2
  have hbil := abs_dotProduct_mulVec_le Γ (fun _ => (1 : ℝ)) (fun _ => 1)
  rw [dotProduct_mulVec_eq_sum] at hbil
  simp only [one_mul, mul_one] at hbil
  have h1 : (fun _ => (1 : ℝ)) ⬝ᵥ (fun _ : Sub U k => (1 : ℝ)) = R := by
    simp [dotProduct, hR]
  rw [h1, mul_assoc, Real.mul_self_sqrt hRpos.le] at hbil
  have hsum : R * ((k : ℝ) * (Fintype.card U - k)) ≤ ∑ S, ∑ T, Γ S T := by
    calc R * ((k : ℝ) * (Fintype.card U - k))
        = ∑ _S : Sub U k, (k : ℝ) * (Fintype.card U - k) := by
          simp [Finset.sum_const, card_univ, hR]
      _ ≤ _ := Finset.sum_le_sum fun S _ => hdeg S
  refine le_of_mul_le_mul_left ?_ hRpos
  rw [mul_comm R ‖Γ‖]
  exact hsum.trans ((le_abs_self _).trans hbil)

/-- The neighbours of `P ∋ u` in the Johnson graph that avoid `u`: at most `N − |P|`. -/
private lemma count_out (P : Finset U) {u : U} (hu : u ∈ P) {j : ℕ} (hj : P.card = j) :
    ((univ.powersetCard j).filter fun T => (P \ T).card = 1 ∧ u ∉ T).card
      ≤ Fintype.card U - j := by
  calc _ ≤ (Pᶜ.powersetCard 1).card :=
        card_le_card_of_injOn (fun T => T \ P) (fun T hT => ?_) (fun T hT T' hT' h => ?_)
    _ = _ := by rw [card_powersetCard, card_compl, Nat.choose_one_right, hj]
  · rw [mem_coe, mem_filter, mem_powersetCard] at hT
    rw [mem_coe, mem_powersetCard, card_sdiff_comm (hT.1.2.trans hj.symm)]
    exact ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, hT.2.1⟩
  · rw [mem_coe, mem_filter] at hT hT'
    have hPT : ∀ T : Finset U, (P \ T).card = 1 → u ∉ T → P \ T = {u} := fun T h1 h2 => by
      obtain ⟨a, ha⟩ := card_eq_one.mp h1
      have : u ∈ P \ T := mem_sdiff.mpr ⟨hu, h2⟩
      rw [ha, mem_singleton] at this
      rw [ha, this]
    have e := hPT T hT.2.1 hT.2.2
    have e' := hPT T' hT'.2.1 hT'.2.2
    simp only at h
    ext x
    by_cases hxP : x ∈ P
    · have h1 := Finset.ext_iff.mp e x
      have h2 := Finset.ext_iff.mp e' x
      simp only [mem_sdiff, mem_singleton, hxP, true_and] at h1 h2
      by_cases hxu : x = u
      · simp only [hxu, iff_true] at h1 h2
        exact ⟨fun h => absurd (hxu ▸ h) h1, fun h => absurd (hxu ▸ h) h2⟩
      · simp only [hxu, iff_false, not_not] at h1 h2
        exact ⟨fun _ => h2, fun _ => h1⟩
    · have h1 := Finset.ext_iff.mp h x
      simpa [mem_sdiff, hxP] using h1

/-- The neighbours of `P ∌ u` in the Johnson graph that contain `u`: at most `|P|`. -/
private lemma count_in (P : Finset U) {u : U} (hu : u ∉ P) {j : ℕ} (hj : P.card = j) :
    ((univ.powersetCard j).filter fun T => (P \ T).card = 1 ∧ u ∈ T).card ≤ j := by
  calc _ ≤ (P.powersetCard 1).card :=
        card_le_card_of_injOn (fun T => P \ T) (fun T hT => ?_) (fun T hT T' hT' h => ?_)
    _ = _ := by rw [card_powersetCard, Nat.choose_one_right, hj]
  · rw [mem_coe, mem_filter] at hT
    rw [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset, hT.2.1⟩
  · rw [mem_coe, mem_filter, mem_powersetCard] at hT hT'
    have hTP : ∀ T : Finset U, T.card = j → (P \ T).card = 1 → u ∈ T → T \ P = {u} :=
      fun T hc h1 h2 => by
        rw [card_sdiff_comm (hj.trans hc.symm)] at h1
        obtain ⟨a, ha⟩ := card_eq_one.mp h1
        have : u ∈ T \ P := mem_sdiff.mpr ⟨h2, hu⟩
        rw [ha, mem_singleton] at this
        rw [ha, this]
    have e := hTP T hT.1.2 hT.2.1 hT.2.2
    have e' := hTP T' hT'.1.2 hT'.2.1 hT'.2.2
    simp only at h
    ext x
    by_cases hxP : x ∈ P
    · have h1 := Finset.ext_iff.mp h x
      exact not_iff_not.mp (by simpa [mem_sdiff, hxP] using h1)
    · have h1 := Finset.ext_iff.mp e x
      have h2 := Finset.ext_iff.mp e' x
      simp only [mem_sdiff, mem_singleton, hxP, not_false_eq_true, and_true] at h1 h2
      rw [h1, h2]

/-- **The masked norms of the Johnson matrix**: `‖Γ ∘ Δ_u‖ ≤ √(k(N−k))` for every coordinate `u`. -/
theorem johnsonGamma_mask_le (k : ℕ) (u : U) :
    ‖johnsonGamma U k ⊙ advDOn (subRead k) u‖ ≤ √((k : ℝ) * (Fintype.card U - k)) := by
  set B := johnsonGamma U k ⊙ advDOn (subRead k) u with hBdef
  set n : ℝ := (Fintype.card U : ℝ) with hn
  have hB : ∀ S T, B S T = if (S.1 \ T.1).card = 1 ∧ ¬(u ∈ S.1 ↔ u ∈ T.1) then 1 else 0 := by
    intro S T
    simp only [hBdef, Matrix.hadamard_apply, johnsonGamma, advDOn_apply, subRead, ind,
      Matrix.of_apply]
    by_cases h1 : (S.1 \ T.1).card = 1 <;> by_cases h2 : u ∈ S.1 <;> by_cases h3 : u ∈ T.1 <;>
      simp [h1, h2, h3]
  have hkn : ∀ S : Sub U k, (k : ℝ) ≤ n := fun S => by
    have := S.1.card_le_univ
    rw [S.2] at this
    rw [hn]
    exact_mod_cast this
  have hkN : ∀ S : Sub U k, k ≤ Fintype.card U := fun S => by
    have := S.1.card_le_univ
    rwa [S.2] at this
  have hB0 : ∀ S T, 0 ≤ B S T := fun S T => by rw [hB S T]; split_ifs <;> norm_num
  set F : Matrix (Sub U k) (Sub U k) ℝ :=
    Matrix.of fun S T => B S T * (if u ∈ S.1 then 1 else (n - k) / k) with hF
  set G : Matrix (Sub U k) (Sub U k) ℝ :=
    Matrix.of fun S T => B S T * (if u ∈ S.1 then 1 else k / (n - k)) with hG
  have hF0 : ∀ S T, 0 ≤ F S T := fun S T => by
    simp only [hF, Matrix.of_apply]
    refine mul_nonneg (hB0 S T) ?_
    split_ifs
    · norm_num
    · exact div_nonneg (sub_nonneg.mpr (hkn S)) (Nat.cast_nonneg k)
  have hG0 : ∀ S T, 0 ≤ G S T := fun S T => by
    simp only [hG, Matrix.of_apply]
    refine mul_nonneg (hB0 S T) ?_
    split_ifs
    · norm_num
    · exact div_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (hkn S))
  have hFG : ∀ S T, B S T ^ 2 ≤ F S T * G S T := fun S T => by
    simp only [hF, hG, Matrix.of_apply]
    rw [hB S T]
    split_ifs with h1 h2
    · norm_num
    · have hk0 : (k : ℝ) ≠ 0 := by
        have : 0 < S.1.card := card_pos.mpr (nonempty_of_ne_empty fun h => by
          rw [h, empty_sdiff, card_empty] at h1; exact absurd h1.1 zero_ne_one)
        rw [S.2] at this
        exact_mod_cast this.ne'
      have hnk : n - k ≠ 0 := by
        have : S.1.card < Fintype.card U := card_lt_univ_of_notMem h2
        rw [S.2] at this
        have : (k : ℝ) < n := by rw [hn]; exact_mod_cast this
        linarith
      field_simp
      norm_num
    · norm_num
    · norm_num
  refine (schur_test B F G hF0 hG0 hFG (α := n - k) (β := k) (fun S => ?_)
    (fun T => ?_)).trans_eq (by rw [mul_comm])
  · by_cases huS : u ∈ S.1
    · have h : ∀ T : Sub U k, F S T = if (S.1 \ T.1).card = 1 ∧ u ∉ T.1 then 1 else 0 := by
        intro T
        simp only [hF, Matrix.of_apply, hB, huS, true_iff, ite_true, mul_one]
      rw [Finset.sum_congr rfl fun T _ => h T, sum_sub_boole k
        (fun T => (S.1 \ T).card = 1 ∧ u ∉ T)]
      have := count_out S.1 huS S.2
      calc _ ≤ ((Fintype.card U - k : ℕ) : ℝ) := by exact_mod_cast this
        _ = n - k := by rw [Nat.cast_sub (hkN S)]
    · have h : ∀ T : Sub U k,
          F S T = (if (S.1 \ T.1).card = 1 ∧ u ∈ T.1 then 1 else 0) * ((n - k) / k) := by
        intro T
        simp only [hF, Matrix.of_apply, hB, huS, false_iff, not_not, ite_false]
      rw [Finset.sum_congr rfl fun T _ => h T, ← Finset.sum_mul, sum_sub_boole k
        (fun T => (S.1 \ T).card = 1 ∧ u ∈ T)]
      have hc : ((((univ.powersetCard k).filter fun T => (S.1 \ T).card = 1 ∧ u ∈ T).card : ℕ)
          : ℝ) ≤ k := by exact_mod_cast count_in S.1 huS S.2
      have hd : 0 ≤ (n - k) / k := div_nonneg (sub_nonneg.mpr (hkn S)) (Nat.cast_nonneg k)
      calc _ ≤ (k : ℝ) * ((n - k) / k) := mul_le_mul_of_nonneg_right hc hd
        _ ≤ n - k := by
          rcases eq_or_ne (k : ℝ) 0 with hk | hk
          · rw [hk, zero_mul]
            linarith [hkn S]
          · rw [mul_div_cancel₀ _ hk]
  · by_cases huT : u ∈ T.1
    · have h : ∀ S : Sub U k,
          G S T = (if (T.1 \ S.1).card = 1 ∧ u ∉ S.1 then 1 else 0) * (k / (n - k)) := by
        intro S
        simp only [hG, Matrix.of_apply, hB, huT, iff_true]
        rw [card_sdiff_comm (S.2.trans T.2.symm)]
        by_cases huS : u ∈ S.1 <;> simp [huS]
      rw [Finset.sum_congr rfl fun S _ => h S, ← Finset.sum_mul, sum_sub_boole k
        (fun S => (T.1 \ S).card = 1 ∧ u ∉ S)]
      have hc : ((((univ.powersetCard k).filter fun S => (T.1 \ S).card = 1 ∧ u ∉ S).card : ℕ)
          : ℝ) ≤ n - k := by
        rw [← Nat.cast_sub (hkN T)]
        exact_mod_cast count_out T.1 huT T.2
      have hd : 0 ≤ (k : ℝ) / (n - k) := div_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (hkn T))
      calc _ ≤ (n - k) * ((k : ℝ) / (n - k)) := mul_le_mul_of_nonneg_right hc hd
        _ ≤ k := by
          rcases eq_or_ne (n - k) 0 with hk | hk
          · rw [hk, zero_mul]
            exact Nat.cast_nonneg k
          · rw [mul_div_cancel₀ _ hk]
    · have h : ∀ S : Sub U k, G S T = if (T.1 \ S.1).card = 1 ∧ u ∈ S.1 then 1 else 0 := by
        intro S
        simp only [hG, Matrix.of_apply, hB, huT, iff_false]
        rw [card_sdiff_comm (S.2.trans T.2.symm)]
        by_cases huS : u ∈ S.1 <;> simp [huS]
      rw [Finset.sum_congr rfl fun S _ => h S, sum_sub_boole k
        (fun S => (T.1 \ S).card = 1 ∧ u ∈ S)]
      exact_mod_cast count_in T.1 huT T.2

/-- **Lemma 28** [AL; BBHT98]: for `1 ≤ k ≤ N/2`, every algorithm, on every finite workspace,
that outputs the support of every input of weight `k` with error at most `1/3` in `q` queries
has `√(Nk)/278 ≤ q`. -/
theorem lemma_28 {k : ℕ} (hk : 1 ≤ k) (hkN : 2 * k ≤ Fintype.card U)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg U Bool (Finset U) W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun x : {x : U → Bool // hw x = k} => x.1)
      (fun x => ones x.1) (1 / 3)) :
    √((Fintype.card U : ℝ) * k) / 278 ≤ q := by
  set read := subRead (U := U) k with hread
  have hcomp : ComputesWithErrorOn A q read (fun S : Sub U k => S.1) (1 / 3) := by
    intro S
    have h := hA ⟨ind S.1, by rw [hw_ind, S.2]⟩
    simpa [ones_ind, read, subRead] using h
  have hdet : ∀ S T : Sub U k, read S = read T → S.1 = T.1 := fun S T h => ind_injective h
  set n : ℝ := (Fintype.card U : ℝ) with hn
  set K : ℝ := (k : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast hk
  have hnK : 2 * K ≤ n := by rw [hn, hK]; exact_mod_cast hkN
  have hKn : 0 < K * (n - K) := mul_pos (by linarith) (by linarith)
  set c := √(K * (n - K)) with hc_def
  have hc : 0 < c := Real.sqrt_pos.mpr hKn
  have hadv := norm_div_le_advPMOn hdet (isAdvMatrixOn_johnsonGamma k)
    (fun i => johnsonGamma_mask_le k i) hc
  have hQ := mul_advPMOn_le_qQueryOn_third_finiteOutput hdet
  have hle : (qQueryOn read (fun S : Sub U k => S.1) (1 / 3) : ℝ) ≤ q := by
    exact_mod_cast qQueryOn_le hcomp
  have hnorm : K * (n - K) ≤ ‖johnsonGamma U k‖ := johnsonGamma_norm_ge k
  have hcn : c ≤ ‖johnsonGamma U k‖ / c := by
    rw [le_div_iff₀ hc, hc_def, Real.mul_self_sqrt hKn.le]
    exact hnorm
  have key : 1376 * √(n * K) ≤ 1946 * c := by
    have hL : 0 ≤ 1376 * √(n * K) := by positivity
    have hR : 0 ≤ 1946 * c := by positivity
    refine (pow_le_pow_iff_left₀ hL hR two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), hc_def, Real.sq_sqrt hKn.le]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K) (by linarith : 0 ≤ n - 2 * K),
      mul_nonneg (by linarith : (0 : ℝ) ≤ K) (by linarith : (0 : ℝ) ≤ n)]
  calc √(n * K) / 278 = 1376 * √(n * K) / (278 * 1376) := by
        field_simp
    _ ≤ 1946 * c / (278 * 1376) := div_le_div_of_nonneg_right key (by positivity)
    _ = 7 / 1376 * c := by
        field_simp
        norm_num
    _ ≤ 7 / 1376 * (‖johnsonGamma U k‖ / c) := by gcongr
    _ ≤ 7 / 1376 * advPMOn read (fun S : Sub U k => S.1) := by gcongr
    _ ≤ q := hQ.trans hle

end QuantumQueryProblems.MinimumCut.Lower
