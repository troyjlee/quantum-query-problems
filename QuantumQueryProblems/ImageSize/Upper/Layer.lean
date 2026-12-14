import QuantumQueryProblems.Surjectivity.SmallError.Filter

set_option linter.style.header false

/-! # Isolating a single layer on a geometric grid

The two copies of the surjectivity zero polynomial kill grid points on
opposite sides of the specified layer. Reversing the coefficient order of
one copy makes the product a polynomial. A final power controls the tail.
-/

namespace QuantumQueryProblems.ImageSize.Upper

open Real Finset Surjectivity.SmallError

noncomputable section

variable {B i n : ℕ} {A : ℝ} {f : ℝ → ℝ}

/-- Reverse an expansion, including any unused degree at the top. -/
theorem reverse_expansion (hf : Expansion n A f) :
    ∃ g, Expansion n A g ∧ (∀ y : ℝ, 0 < y → g y = y ^ n * f y⁻¹) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, |g y| ≤ A := by
  obtain ⟨I, inst, e, c, he, hc, h⟩ := hf
  refine ⟨fun y => ∑ j, c j * y ^ (n - e j),
    ⟨I, inst, fun j => n - e j, c, fun _ => Nat.sub_le _ _, hc, fun _ => rfl⟩, ?_, ?_⟩
  · intro y hy
    rw [h, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_sub₀ _ hy.ne' (he j), inv_pow]
    ring
  · intro y hy
    apply (abs_sum_le_sum_abs ..).trans
    refine le_trans (sum_le_sum ?_) hc
    intro j _
    rw [abs_mul, abs_pow, abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy.1 hy.2)

/-- Rescaling by a factor in [1,3] increases the norm by at most 3^n. -/
theorem dilate (hf : Expansion n A f) {c : ℝ} (h₀ : 0 ≤ c) (h₁ : c ≤ 3) :
    Expansion n (A * 3 ^ n) (fun y => f (y * c)) := by
  obtain ⟨I, inst, e, a, he, ha, h⟩ := hf
  refine ⟨I, inst, e, fun j => a j * c ^ e j, he, ?_, ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ 3 ^ n))
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [abs_mul, abs_pow, abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ h₀ h₁ _).trans
      (pow_le_pow_right₀ (by norm_num) (he j))) (abs_nonneg _)
  · intro y
    dsimp only
    rw [h]
    apply sum_congr rfl
    intro j _
    rw [mul_pow]
    ring

private theorem grid (B : ℕ) :
    ∃ f, Expansion (12 * B) (8 ^ (12 * B)) f ∧ f 1 = 1 ∧
      (∀ j, 0 < j → j ≤ B → f (node B j) = 0) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ 1 := by
  obtain ⟨d, f, hf, hd, h₁, hz, hu⟩ := geometric_zeros (le_refl B)
  have hr : √((2 * B : ℕ) : ℝ) ≤ 2 * √(B : ℝ) := by
    rw [sqrt_le_iff, mul_pow, sq_sqrt (by positivity)]
    push_cast
    exact ⟨by positivity, by linarith [Nat.cast_nonneg (α := ℝ) B]⟩
  have h := mul_le_mul_of_nonneg_right hr (sqrt_nonneg (B : ℝ))
  rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at h
  have hle : d ≤ 12 * B := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith
  exact ⟨f, hf.mono hle (pow_le_pow_right₀ (by norm_num) hle), h₁, hz, hu⟩

private theorem node_ratio {h : ℕ} (hh : i ≤ h) :
    node B h * (node B i)⁻¹ = node B (h-i) := by
  rw [node, node, node, ← exp_neg, ← exp_add, Nat.cast_sub hh]
  congr 1
  ring

private theorem power_tail (hB : 0 < B) {h : ℕ} (hh : B ≤ h) :
    node B h ≤ 1/2 := by
  apply (node_anti B hh).trans
  have hb : (B : ℝ) ≠ 0 := by positivity
  rw [node, div_self hb, exp_neg, one_div]
  exact (inv_le_inv₀ (exp_pos 1) (by norm_num)).mpr (by linarith [add_one_le_exp 1])

private theorem shifted_cost (B : ℕ) :
    (8 : ℝ) ^ (12 * B) * 8 ^ (12 * B) * 1 * 3 ^ (88 * B) ≤ 3 ^ (136 * B) := by
  rw [mul_one, ← pow_add, show 136 * B = (12 * B + 12 * B)*2 + 88 * B by omega,
    pow_add (3 : ℝ) _ (88 * B), mul_comm (12 * B + 12 * B) 2,
    pow_mul (3 : ℝ) 2 (12 * B + 12 * B)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (8 : ℝ) ≤ 3 ^ 2) _

private theorem tail_cost (B : ℕ) :
    (8 : ℝ) ^ (12 * B) * (1/2) ^ (64 * B) ≤ err (4 * B) := by
  rw [err, pow_mul, pow_mul (1/2 : ℝ), pow_mul (1/3 : ℝ), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

/-- An approximate indicator of a single point i in [0,B]. The error
bound holds at all nonnegative integer indices, including the far tail. -/
theorem layer (hB : 0 < B) (hi : i ≤ B) :
    ∃ q, Expansion (88 * B) (3 ^ (136 * B)) q ∧
      ∀ h, |q (node B h) - (if h = i then 1 else 0)| ≤ err (4 * B) := by
  obtain ⟨f, hf, h₁, hz, hu⟩ := grid B
  obtain ⟨g, hg, eg, bg⟩ := reverse_expansion hf
  have hm : Expansion (64 * B) 1 (fun y : ℝ => y ^ (64 * B)) := by
    simpa using Expansion.term 1 (64 * B)
  have he := (hf.mul hg).mul hm
  rw [show 12 * B + 12 * B + 64 * B = 88 * B by omega] at he
  have hi₀ : 0 < node B i := exp_pos _
  have hc : (node B i)⁻¹ ≤ 3 := by
    rw [node, exp_neg, inv_inv]
    apply le_trans _ exp_one_lt_three.le
    exact exp_le_exp.mpr ((div_le_iff₀ (by positivity : (0 : ℝ) < B)).mpr
      (by rw [one_mul]; exact_mod_cast hi))
  refine ⟨_, (dilate he (inv_pos.mpr hi₀).le hc).mono le_rfl (shifted_cost B), fun h => ?_⟩
  have hnon : 0 ≤ err (4 * B) := by unfold err; positivity
  rcases lt_trichotomy h i with hl | rfl | hr
  · have hp : 0 < node B h * (node B i)⁻¹ := mul_pos (exp_pos _) (inv_pos.mpr hi₀)
    rw [eg _ hp, mul_inv_rev, inv_inv, node_ratio hl.le,
      hz _ (by omega) (by omega), ite_eq_right hl.ne]
    simpa using hnon
  · rw [mul_inv_cancel₀ hi₀.ne', eg 1 (by norm_num)]
    simpa [h₁] using hnon
  · rw [node_ratio hr.le, ite_eq_right hr.ne', sub_zero]
    by_cases hnear : h-i ≤ B
    · rw [hz _ (by omega) hnear]
      simpa using hnon
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (node_mem B _).1]
    apply le_trans _ (tail_cost B)
    apply mul_le_mul _ (pow_le_pow_left₀ (node_mem B _).1
      (power_tail hB (by omega)) _) (pow_nonneg (node_mem B (h-i)).1 _) (by positivity)
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu _ (node_mem _ _))).trans
      (bg _ (node_mem _ _))

end
end QuantumQueryProblems.ImageSize.Upper
