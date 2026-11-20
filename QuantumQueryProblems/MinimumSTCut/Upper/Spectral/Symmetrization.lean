import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.OperatorMoment
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.MeanInequalitiesPow

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Independent finite sampling and symmetrization

Each coordinate is sampled independently from a nonempty finite uniform alphabet.
Taking the alphabet to be `Fin (2^b)` includes all dyadic probabilities with
denominator dividing `2^b` and permits a different threshold per coordinate.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite Jensen for the scalar power on nonnegative inputs. -/
theorem expect_pow_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hf : ∀ w, 0 ≤ f w) (r : ℕ) :
    (𝔼 w, f w) ^ r ≤ 𝔼 w, f w ^ r := by
  have hz : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hj := (convexOn_pow r : ConvexOn ℝ _ _).map_sum_le
    (t := (univ : Finset Ω)) (w := fun _ => (Fintype.card Ω : ℝ)⁻¹) (p := f)
    (fun _ _ => by positivity) (by simp [hz]) (fun i _ => hf i)
  simpa only [Fintype.expect_eq_sum_div_card, smul_eq_mul, ← mul_sum, div_eq_inv_mul] using hj

/-- Jensen's inequality for powers of the operator norm on a finite probability space. -/
theorem norm_expect_pow_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → Matrix V V ℝ) (r : ℕ) :
    ‖𝔼 w, Z w‖ ^ r ≤ 𝔼 w, ‖Z w‖ ^ r := by
  have h : ‖𝔼 w, Z w‖ ≤ 𝔼 w, ‖Z w‖ :=
    Finset.le_expect_of_subadditive norm_zero norm_add_le
      (fun _ M => by
        rw [← NNRat.cast_smul_eq_nnqsmul ℝ, norm_smul, Real.norm_of_nonneg (by positivity),
          NNRat.smul_def])
  exact (pow_le_pow_left₀ (norm_nonneg _) h r).trans
    (expect_pow_le (fun w => ‖Z w‖) (fun _ => norm_nonneg _) r)

/-- Centering can be replaced by subtraction of an independent copy. -/
theorem centered_norm_moment_le_copy {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → Matrix V V ℝ) (r : ℕ) :
    (𝔼 w, ‖Z w - (𝔼 w', Z w')‖ ^ r) ≤
      𝔼 w, 𝔼 w', ‖Z w - Z w'‖ ^ r := by
  apply Finset.expect_le_expect
  intro w _
  simpa only [Finset.expect_sub_distrib, Fintype.expect_const] using
    norm_expect_pow_le (fun w' => Z w - Z w') r

private theorem expect_fin_two (f : Fin 2 → ℝ) :
    (𝔼 i, f i) = (f 0 + f 1) / 2 := by
  simp [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

/-- The recursive sign average is the uniform average over sign tuples. -/
theorem signAverage_ofFn_eq_expect {n : ℕ} (A : Fin n → Matrix V V ℝ)
    (f : Matrix V V ℝ → ℝ) :
    signAverage (List.ofFn A) f =
      𝔼 σ : Fin n → Fin 2, f (∑ i, if σ i = 0 then A i else -A i) := by
  induction n generalizing f with
  | zero => simp only [List.ofFn_zero, signAverage_nil, Finset.univ_eq_empty, Finset.sum_empty,
      Fintype.expect_const]
  | succ n ih =>
    let g (b : Fin 2) (σ : Fin n → Fin 2) :=
      f ((if b = 0 then A 0 else -A 0) +
        ∑ i, if σ i = 0 then A i.succ else -A i.succ)
    have he :
        (𝔼 σ : Fin (n + 1) → Fin 2, f (∑ i, if σ i = 0 then A i else -A i)) =
          𝔼 b, 𝔼 σ, g b σ := by
      rw [← Finset.expect_product', univ_product_univ]
      apply Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).symm
      intro σ
      simp [g, Fin.sum_univ_succ, Fin.tail]; rfl
    rw [he, expect_fin_two, List.ofFn_succ, signAverage_cons, ih, ih]
    simp only [g, show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true]
    congr 1
    congr 1
    · apply Finset.expect_congr rfl
      intro σ _
      simp only [add_comm]
    · apply Finset.expect_congr rfl
      intro σ _
      rw [sub_eq_add_neg, add_comm]

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

private def copyTupleEquiv (n : ℕ) :
    ((Fin n → Ω) × (Fin n → Ω)) ≃ (Fin n → Ω × Ω) where
  toFun w i := (w.1 i, w.2 i)
  invFun w := (fun i => (w i).1, fun i => (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem expect_copyTuple (n : ℕ) (f : (Fin n → Ω × Ω) → ℝ) :
    (𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω, f (fun i => (w i, z i))) =
      𝔼 w, f w := by
  rw [← Finset.expect_product', univ_product_univ]
  exact Fintype.expect_equiv (copyTupleEquiv n) _ _ (fun _ => rfl)

private def swapSigned {n : ℕ} (σ : Fin n → Fin 2) :
    (Fin n → Ω × Ω) ≃ (Fin n → Ω × Ω) :=
  Equiv.piCongrRight (fun i => if σ i = 0 then Equiv.refl _ else Equiv.prodComm _ _)

/-- Swapping the two independent copies in each negative coordinate
inserts independent Rademacher signs without changing the average. -/
theorem expect_copy_signAverage {n : ℕ} (Y : Fin n → Ω → Matrix V V ℝ)
    (f : Matrix V V ℝ → ℝ) :
    (𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω, f (∑ i, (Y i (w i) - Y i (z i)))) =
      𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω,
        signAverage (List.ofFn fun i => Y i (w i) - Y i (z i)) f := by
  let A (w : Fin n → Ω × Ω) (i : Fin n) := Y i (w i).1 - Y i (w i).2
  have he (σ : Fin n → Fin 2) :
      (𝔼 w, f (∑ i, A w i)) = 𝔼 w, f (∑ i, if σ i = 0 then A w i else -A w i) := by
    apply Fintype.expect_equiv (swapSigned σ)
    intro w
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : σ i = 0 <;>
      simp [A, swapSigned, Equiv.piCongrRight, hi, neg_sub]
  change (𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω, (fun v => f (∑ i, A v i)) (fun i => (w i, z i))) =
    𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω,
      (fun v => signAverage (List.ofFn (A v)) f) (fun i => (w i, z i))
  rw [expect_copyTuple n (fun v => f (∑ i, A v i)),
    expect_copyTuple n (fun v => signAverage (List.ofFn (A v)) f)]
  simp only [signAverage_ofFn_eq_expect]
  rw [Finset.expect_comm]
  simp_rw [← he]
  rw [Fintype.expect_const]

/-- A centered independent sum is controlled by Rademacher moments
of its coordinatewise differences from a second independent copy. -/
theorem centered_sum_moment_le_sign {n : ℕ} (Y : Fin n → Ω → Matrix V V ℝ)
    (r : ℕ) :
    (𝔼 w : Fin n → Ω, ‖(∑ i, Y i (w i)) -
        (𝔼 z : Fin n → Ω, ∑ i, Y i (z i))‖ ^ r) ≤
      𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω,
        signAverage (List.ofFn fun i => Y i (w i) - Y i (z i)) (fun A => ‖A‖ ^ r) := by
  have h := centered_norm_moment_le_copy (fun w : Fin n → Ω => ∑ i, Y i (w i)) r
  simp_rw [← Finset.sum_sub_distrib] at h
  rw [expect_copy_signAverage Y (fun A => ‖A‖ ^ r)] at h
  exact h

/-- The symmetrized variance inequality, before any rank-one assumptions. -/
theorem centered_sum_moment_le_variance {n : ℕ} (Y : Fin n → Ω → Matrix V V ℝ)
    (hY : ∀ i w, (Y i w)ᵀ = Y i w) {p : ℕ} (hp : 0 < p) :
    (𝔼 w : Fin n → Ω, ‖(∑ i, Y i (w i)) -
        (𝔼 z : Fin n → Ω, ∑ i, Y i (z i))‖ ^ (2 * p)) ≤
      (Fintype.card V : ℝ) * 𝔼 w : Fin n → Ω, 𝔼 z : Fin n → Ω,
        (2 * (p : ℝ) * ‖∑ i, (Y i (w i) - Y i (z i)) ^ 2‖) ^ p := by
  refine (centered_sum_moment_le_sign Y (2 * p)).trans ?_
  simp only [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro w _
  apply Finset.expect_le_expect
  intro z _
  have h := signAverage_norm_even_bound (List.ofFn fun i => Y i (w i) - Y i (z i))
    (fun A hA => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
      simp [hY]) hp
  simpa only [signVariance, List.map_ofFn, Function.comp_apply, List.sum_ofFn] using h

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
