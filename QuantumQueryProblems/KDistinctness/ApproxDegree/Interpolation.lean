import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Interpolation on quadratic grids

The signed Lagrange weights for evaluation at −1 split into a common
endpoint product and a factorial ratio. These exact formulas will bound
the exponential moment in the transport step.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

lemma chain_lt {w : ℕ → ℝ} {m : ℕ} (h : ∀ i, i < m → w i < w (i + 1)) :
    ∀ {i j : ℕ}, i < j → j ≤ m → w i < w j := by
  intro i j
  induction j with
  | zero => intro hij _; omega
  | succ k ih =>
    intro hij hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h' | h'
    · exact lt_trans (ih h' (by omega)) (h k (by omega))
    · subst h'
      exact h i (by omega)

section
variable {d : ℕ} {t : ℕ → ℝ}

lemma injOn_of_adj (hadj : ∀ i, i < d → t i < t (i + 1)) :
    Set.InjOn t ↑(range (d + 1)) := by
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (ne_of_lt (chain_lt hadj h (by omega)))
  · exact hne h
  · exact absurd hab.symm (ne_of_lt (chain_lt hadj h (by omega)))

end

namespace Scaling

def partialWeight (r : ℕ → ℝ) (J j : ℕ) : ℝ :=
  ∏ k ∈ (Finset.range (J + 1)).erase j, (1 + r k) / |r k - r j|

theorem left_interpolation {d : ℕ} {r : ℕ → ℝ} (ha : ∀ k < d, r k < r (k + 1))
    (_hr : ∀ k ≤ d, 0 ≤ r k) {p : ℝ[X]} (hd : p.natDegree ≤ d) :
    p.eval (-1) = ∑ j ∈ range (d + 1), p.eval (r j) * ((-1 : ℝ) ^ j * partialWeight r d j) := by
  classical
  let s := range (d + 1)
  have hinj : Set.InjOn r (s : Set ℕ) := injOn_of_adj ha
  have hdeg : p.degree < (s.card : WithBot ℕ) := by
    rw [show s.card = d + 1 from card_range _]
    exact (degree_le_natDegree (p := p)).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
  have he := congrArg (Polynomial.eval (-1 : ℝ)) (Lagrange.eq_interpolate hinj hdeg)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at he
  rw [he]
  apply sum_congr rfl
  intro j hj
  have hjd : j ≤ d := by simpa [s] using hj
  rw [eval_mul, eval_C]
  congr 1
  rw [Lagrange.basis, eval_prod]
  have hh (k : ℕ) (hk : k ∈ s.erase j) :
      (Lagrange.basisDivisor (r j) (r k)).eval (-1) =
      (if k < j then -1 else 1) * ((1 + r k) / |r k - r j|) := by
    obtain ⟨hne, hm⟩ := mem_erase.mp hk
    have hkd : k ≤ d := by simpa [s] using hm
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
    split_ifs with h
    · rw [abs_of_neg (sub_neg.mpr (chain_lt ha h hjd))]
      ring
    · rw [abs_of_pos (sub_pos.mpr (chain_lt ha (by omega) hkd)), ← neg_sub (r j) (r k), div_neg]
      ring
  rw [prod_congr rfl hh, prod_mul_distrib, partialWeight]
  congr 1
  rw [prod_ite]
  have hfilter : (s.erase j).filter (fun k => k < j) = range j := by
    ext k
    simp [s]
    omega
  simp [hfilter]

theorem partialWeight_nonneg {r : ℕ → ℝ} {J : ℕ} (hr : ∀ k ≤ J, 0 ≤ r k) (j : ℕ) :
    0 ≤ partialWeight r J j := by
  apply prod_nonneg
  intro k hk
  exact div_nonneg
    (by linarith [hr k (by have := mem_range.mp (mem_erase.mp hk).2; omega)]) (abs_nonneg _)

def idealQuad (v : ℝ) (j : ℕ) : ℝ := v * (j : ℝ) ^ 2
private abbrev fact (j : ℕ) : ℝ := (j.factorial : ℝ)

private theorem fact_zero : fact 0 = 1 := by norm_num [fact]
private theorem fact_succ (k : ℕ) : fact (k + 1) = ((k : ℝ) + 1) * fact k := by
  simp [fact, Nat.factorial_succ]

private theorem distance_prod_diag (j : ℕ) :
    ∏ k ∈ range j, |(k : ℝ) - j| = fact j := by
  have he : ∀ k ∈ range j, |(k : ℝ) - j| = ((j - k : ℕ) : ℝ) := by
    intro k hk
    have hkj := (mem_range.mp hk).le
    rw [Nat.cast_sub hkj, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hkj))]
    ring
  rw [prod_congr rfl he, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]

private theorem distance_prod {J j : ℕ} (hj : j ≤ J) :
    ∏ k ∈ (range (J + 1)).erase j, |(k : ℝ) - j| = fact j * fact (J - j) := by
  induction J generalizing j with
  | zero =>
    have hh : j = 0 := by omega
    subst j
    simp [fact]
  | succ J ih =>
    rcases eq_or_lt_of_le hj with rfl | h
    · rw [Nat.sub_self, fact_zero, mul_one, range_add_one, erase_insert
        (notMem_range_self), distance_prod_diag]
    · have hj' : j ≤ J := by omega
      have hsr : (range (J + 1 + 1)).erase j = insert (J + 1) ((range (J + 1)).erase j) := by
        rw [range_add_one, erase_insert_of_ne (by omega : J + 1 ≠ j)]
      rw [hsr, prod_insert (by simp), ih hj', show J + 1 - j = (J - j) + 1 by omega, fact_succ]
      push_cast [Nat.cast_sub hj']
      rw [abs_of_nonneg (by have := (show (j : ℝ) ≤ J by exact_mod_cast hj'); linarith)]
      ring

private theorem shifted_prod (J j : ℕ) :
    (∏ k ∈ range (J + 1), ((k : ℝ) + (j + 1 : ℕ))) * fact j = fact (J + j + 1) := by
  induction J with
  | zero => simp [fact, Nat.factorial_succ, mul_comm]
  | succ J ih =>
    rw [prod_range_succ, show J + 1 + j + 1 = (J + j + 1) + 1 by omega, fact_succ]
    push_cast at ih ⊢
    rw [mul_right_comm, ih]
    ring

private def quadDen (J j : ℕ) : ℝ := ∏ k ∈ (range (J + 1)).erase j, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|

private theorem quadDen_zero (J : ℕ) : quadDen J 0 = fact J ^ 2 := by
  have he := distance_prod (j := 0) (J := J) (Nat.zero_le _)
  simp only [Nat.cast_zero, sub_zero, fact_zero, Nat.sub_zero, one_mul] at he
  simp only [Nat.abs_cast] at he
  simp only [quadDen, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, abs_sq,
    Finset.prod_pow, he]

private theorem quadDen_pos_index {J j : ℕ} (hj : 0 < j) (hjJ : j ≤ J) :
    2 * quadDen J j = fact (J - j) * fact (J + j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let j := k + 1
  have hterm (l : ℕ) : |(l : ℝ) ^ 2 - (j : ℝ) ^ 2| = |(l : ℝ) - j| * ((l : ℝ) + j) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l : ℝ) + j)]
    ring
  have he := prod_erase_mul (range (J + 1)) (fun l : ℕ => (l : ℝ) + j)
    (show j ∈ range (J + 1) by simpa [j] using hjJ)
  have hf := shifted_prod J k
  change (∏ l ∈ range (J + 1), ((l : ℝ) + j)) * fact k = fact (J + k + 1) at hf
  rw [← he] at hf
  change 2 * quadDen J j = _
  simp only [quadDen, hterm, Finset.prod_mul_distrib, distance_prod (show j ≤ J from hjJ)]
  have hfac : fact j = (j : ℝ) * fact k := by
    dsimp [j, fact]
    rw [Nat.factorial_succ]
    push_cast
    rfl
  rw [hfac, show J + j = J + k + 1 by dsimp [j]; omega]
  linear_combination (norm := ring) fact (J - j) * hf

private def factorRatio (J j : ℕ) : ℝ := fact J ^ 2 / (fact (J - j) * fact (J + j))

private theorem ideal_weight_ratio {v : ℝ} (hv : 0 < v) {J j : ℕ} (hj : 0 < j) (hJ : j ≤ J) :
    partialWeight (idealQuad v) J j =
      2 * partialWeight (idealQuad v) J 0 / (1 + v * (j : ℝ) ^ 2) * factorRatio J j := by
  let b := idealQuad v
  let S := range (J + 1)
  let P := ∏ k ∈ S, (1 + b k)
  have hrep (l : ℕ) (hl : l ≤ J) :
      partialWeight b J l * (1 + b l) * (v ^ J * quadDen J l) = P := by
    have hmem : l ∈ S := by simpa [S] using hl
    have hden : ∏ k ∈ S.erase l, |b k - b l| = v ^ J * quadDen J l := by
      simp only [b, idealQuad, ← mul_sub, abs_mul, abs_of_pos hv,
        Finset.prod_mul_distrib, prod_const,
        card_erase_of_mem hmem, S, card_range, Nat.add_sub_cancel, quadDen]
    have hp : 0 < ∏ k ∈ S.erase l, |b k - b l| := by
      apply prod_pos
      intro k hk
      have hne : (k : ℝ) ≠ l := by exact_mod_cast (mem_erase.mp hk).1
      have hn : (k : ℝ) ^ 2 ≠ (l : ℝ) ^ 2 := by
        intro hh
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he | he
        · exact hne he
        · exact hne (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l])
      exact abs_pos.2 (sub_ne_zero.2 (mul_right_injective₀ hv.ne' |>.ne hn))
    change ((∏ k ∈ S.erase l, (1 + b k) / |b k - b l|) * (1 + b l)) * _ = _
    rw [← hden, Finset.prod_div_distrib, div_mul_eq_mul_div, div_mul_cancel₀ _ hp.ne',
      prod_erase_mul _ _ hmem]
  have h0 := hrep 0 (Nat.zero_le _)
  have h1 := hrep j hJ
  simp only [b, idealQuad, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    add_zero, mul_one, quadDen_zero] at h0
  change partialWeight (idealQuad v) J j * (1 + v * (j : ℝ) ^ 2) * (v ^ J * quadDen J j) = P at h1
  have hD := quadDen_pos_index hj hJ
  unfold factorRatio
  have hjp : 0 < 1 + v * (j : ℝ) ^ 2 := by positivity
  field_simp [hjp.ne', Nat.factorial_ne_zero]
  apply (mul_right_cancel₀ (pow_ne_zero J hv.ne') : _)
  linear_combination (norm := ring) 2 * h1 - 2 * h0 -
    partialWeight (idealQuad v) J j * (1 + v * (j : ℝ) ^ 2) * v ^ J * hD

private theorem endpoint_product {v : ℝ} (hv : 0 < v) (J : ℕ) :
    partialWeight (idealQuad v) J 0 = ∏ k ∈ range J, (1 + 1 / (v * ((k : ℝ) + 1) ^ 2)) := by
  let f := fun k : ℕ => 1 + 1 / (v * (k : ℝ) ^ 2)
  have hf0 : f 0 = 1 := by simp [f]
  have he : partialWeight (idealQuad v) J 0 = ∏ k ∈ (range (J + 1)).erase 0, f k := by
    apply prod_congr rfl
    intro k hk
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (mem_erase.mp hk).1
    have hn : 0 < v * (k : ℝ) ^ 2 := by positivity
    simp only [idealQuad, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      sub_zero, abs_of_pos hn, f, add_div, div_self hn.ne']
    ring
  rw [he, ← show (∏ k ∈ (range (J + 1)).erase 0, f k) * f 0 =
      ∏ k ∈ (range (J + 1)).erase 0, f k by
      rw [hf0, mul_one],
    prod_erase_mul _ _ (by simp), prod_range_succ', hf0, mul_one]
  simp [f]

/-- Finite form for interpolation with exponentially weighted norms. -/
theorem ideal_weight_finite {v : ℝ} (hv : 0 < v) {J j : ℕ} (hj : 0 < j) (hJ : j ≤ J) :
    partialWeight (idealQuad v) J j =
      2 * partialWeight (idealQuad v) J 0 / (1 + v * (j : ℝ) ^ 2) *
      ((J.factorial : ℝ) ^ 2 / ((J - j).factorial * ((J + j).factorial : ℝ))) :=
  ideal_weight_ratio hv hj hJ

theorem ideal_endpoint_finite {v : ℝ} (hv : 0 < v) (J : ℕ) :
    partialWeight (idealQuad v) J 0 = ∏ k ∈ range J, (1 + 1 / (v * ((k : ℝ) + 1) ^ 2)) :=
  endpoint_product hv J

end Scaling

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
