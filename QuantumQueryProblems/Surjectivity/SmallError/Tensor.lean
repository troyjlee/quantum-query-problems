import QuantumQueryProblems.Surjectivity.Basic
import QuantumQueryProblems.KDistinctness.ApproxDegree.Separation

set_option linter.style.header false

/-! # The tensor argument for the block restrictions of Section 7 -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {α I : Type} {n d D : ℕ} {v : I → α → ℝ}

/-- A coordinate on a single block. The first index chooses the block. -/
def block (v : I → α → ℝ) (p : Fin n × I) (x : Fin n → α) : ℝ :=
  v p.2 (x p.1)

variable [Fintype α]

/-- A product law applied to a separable function factors into its individual tests. -/
private theorem factor (w : α → ℝ) (g : Fin n → α → ℝ) :
    ∑ x : Fin n → α, (∏ i, w (x i)) * (∏ i, g i (x i)) =
      ∏ i, ∑ a, w a * g i a := by
  simp only [← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => α) (fun i a => w a * g i a)).symm

/-- Keep the degrees of factors already read in each block. At a constant
leaf some block is below the threshold, so its dual expectation vanishes. -/
private theorem annihilate {w : α → ℝ}
    (hw : ∀ f, Low v (D - 1) f → ∑ a, w a * f a = 0)
    {f : (Fin n → α) → ℝ} (hf : Low (block v) d f)
    (c : Fin n → ℕ) (g : Fin n → α → ℝ) (hg : ∀ i, Low v (c i) (g i))
    (hd : d + ∑ i, c i < n * D) :
    ∑ x : Fin n → α, (∏ i, w (x i)) * ((∏ i, g i (x i)) * f x) = 0 := by
  induction hf generalizing c g with
  | const d r =>
    obtain ⟨i, hi⟩ : ∃ i, c i < D := by
      by_contra! h
      have h' := sum_le_sum (s := univ) (fun i _ => h i)
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h'
      omega
    simp only [← mul_assoc, ← sum_mul]
    rw [show (∑ x : Fin n → α, (∏ i, w (x i)) * ∏ i, g i (x i)) = _ from factor w g,
      prod_eq_zero (mem_univ i) (hw _ ((hg i).mono (by omega))), zero_mul]
  | add _ _ ih ih' =>
    simp only [mul_add, sum_add_distrib]
    rw [ih c g hg hd, ih' c g hg hd, add_zero]
  | @step d f p _ ih =>
    let c' (i : Fin n) := c i + if p.1 = i then 1 else 0
    let g' (i : Fin n) (a : α) := g i a * (if p.1 = i then v p.2 a else 1)
    have hg' (i : Fin n) : Low v (c' i) (g' i) := by
      by_cases h : p.1 = i
      · simpa [c', g', h] using (hg i).mul (Low.coord v p.2)
      · simpa [c', g', h] using hg i
    have hc : ∑ i, c' i = (∑ i, c i) + 1 := by simp [c', sum_add_distrib]
    have he (x : Fin n → α) : ∏ i, g' i (x i) = (∏ i, g i (x i)) * block v p x := by
      simp only [g', prod_mul_distrib, Fintype.prod_ite_eq, block]
    have h := ih c' g' hg' (by omega)
    simp only [he, mul_assoc] at h ⊢
    exact h

omit [Fintype α] in
/-- Section 7, tensor lower bound. If accuracy 1/3 for one block requires
degree D, approximating the product to error (1/3)^n requires degree nD. -/
theorem tensor [Finite α] {f : α → ℝ} (hn : 0 < n)
    (h : ∀ e g, Low v e g → (∀ x, |g x - f x| ≤ 1 / 3) → D ≤ e)
    {p : (Fin n → α) → ℝ} (hp : Low (block v) d p)
    (ha : ∀ x, |p x - ∏ i, f (x i)| ≤ (1 / 3 : ℝ) ^ n) : n * D ≤ d := by
  classical
  let := Fintype.ofFinite α
  by_contra! hd
  have hD : 0 < D := Nat.pos_of_ne_zero (by intro h₀; simp [h₀] at hd)
  obtain ⟨w, hw, hc, ho⟩ := finite_dual (d := D - 1) v f (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (fun g hg he => by have := h _ g hg he; omega)
  let W (x : Fin n → α) := ∏ i, w (x i)
  have hm : ∑ x, |W x| = 1 := by
    simp only [W, abs_prod]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => α) (fun _ a => |w a|)]
    simp [hw]
  have hz : ∑ x, W x * p x = 0 := by
    simpa [W] using annihilate ho hp (fun _ => 0) (fun _ _ => 1)
      (fun _ => Low.const 0 1) (by simpa using hd)
  have hcorr : (1 / 3 : ℝ) ^ n < ∑ x, W x * (∏ i, f (x i)) := by
    unfold W
    rw [factor w (fun _ => f)]
    simpa using pow_lt_pow_left₀ hc (by norm_num : (0 : ℝ) ≤ 1 / 3) hn.ne'
  apply hcorr.not_ge
  calc
    _ = ∑ x, W x * ((∏ i, f (x i)) - p x) := by
      simp only [mul_sub, sum_sub_distrib, hz, sub_zero]
    _ ≤ ∑ x, |W x| * (1 / 3 : ℝ) ^ n := by
      apply sum_le_sum
      intro x _
      apply (le_abs_self _).trans
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (ha x) (abs_nonneg _)
    _ = _ := by rw [← sum_mul, hm, one_mul]

end
end QuantumQueryProblems.Surjectivity.SmallError
