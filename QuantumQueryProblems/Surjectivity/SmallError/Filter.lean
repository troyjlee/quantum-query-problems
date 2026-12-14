import QuantumQueryProblems.Surjectivity.SmallError.Geometric
import QuantumQueryProblems.Surjectivity.SmallError.Blocks

set_option linter.style.header false

/-! # A normalized polynomial for the geometric grid -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real

noncomputable section

open Upper

variable {B k : ℕ}

private theorem geometric_damping (hk : 0 < k) (hb : k ≤ B) :
    let d := Upper.order (2 * B) k
    ∃ g, Expansion d (8 ^ d) g ∧ g 1 = 1 ∧ ∀ i ≥ k, |g (node B i)| ≤ 1 / 3 := by
  intro d
  let a := (k : ℝ) / (2 * B)
  have hb' : 0 < (B : ℝ) := by exact_mod_cast hk.trans_le hb
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast (show k ≤ 2 * B by omega)
  have horder := (order_bounds hk (by omega : k ≤ 2 * B)).2.2
  have h₁ : 4 ≤ (d : ℝ) ^ 2 * a := by
    unfold a
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [Nat.cast_mul, Nat.cast_ofNat] at horder
    exact horder
  let b := cheb d (1 + a)
  have hb₁ : 5 ≤ b := by unfold b; linarith [cheb_growth d ha]
  have hpos : 0 < b := by linarith
  have hh := (Expansion.affine a 1 (by rw [abs_of_nonneg ha, abs_one]; linarith)).chebyshev d
  refine ⟨fun y => b⁻¹ * cheb d (a + 1 * y), ?_, ?_, ?_⟩
  · apply (hh.scale b⁻¹).mono le_rfl
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  · dsimp only
    rw [one_mul, add_comm a]
    exact inv_mul_cancel₀ hpos.ne'
  · intro i hi
    have hg : a ≤ 1 - node B k := node_gap hk hb
    have hx : |a + 1 * node B i| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(node_mem B i).1, node_anti B hi]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    apply (mul_le_of_le_one_right (by positivity) (cheb_unit d hx)).trans
    rw [one_div]
    exact (inv_le_inv₀ hpos (by norm_num)).mpr (by linarith)

/-- The integer outer degree budget, rounded only once. -/
def budget (B k : ℕ) : ℕ := ⌈24 * √(B : ℝ) * √(k : ℝ)⌉₊

/-- Section 8. The filter is one for zero missing labels and at most 3^(-2k)
at every other grid point. Its uncollected coefficient sum is at most 8^n
with n = ceil(24√(Bk)). -/
theorem geometric_filter (hk : 0 < k) (hb : k ≤ B) :
    let n := budget B k
    ∃ Q, Expansion n (8 ^ n) Q ∧ Q 1 = 1 ∧
      ∀ i, 0 < i → |Q (node B i)| ≤ err (2 * k) := by
  intro n
  obtain ⟨d, f, hf, hd, h₁, hz, hu⟩ := geometric_zeros hb
  obtain ⟨g, hg, hg₁, hgb⟩ := geometric_damping hk hb
  let m := Upper.order (2 * B) k
  have hdeg : d + (2 * k) * m ≤ n := by
    have he : (m : ℝ) * √(k : ℝ) ≤ 3 * √((2 * B : ℕ) : ℝ) :=
      (order_bounds hk (by omega)).2.1
    have he' := mul_le_mul_of_nonneg_right he (sqrt_nonneg (k : ℝ))
    rw [mul_assoc, ← pow_two, sq_sqrt (by positivity)] at he'
    have hroot : √((2 * B : ℕ) : ℝ) ≤ 2 * √(B : ℝ) := by
      rw [sqrt_le_iff, mul_pow, sq_sqrt (by positivity)]
      push_cast
      exact ⟨by positivity, by linarith [Nat.cast_nonneg (α := ℝ) B]⟩
    have hc : 24 * √(B : ℝ) * √(k : ℝ) ≤ (n : ℝ) := Nat.le_ceil _
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_right hroot (sqrt_nonneg (k : ℝ))]
  refine ⟨fun y => f y * g y ^ (2 * k), ?_, by simp [h₁, hg₁], ?_⟩
  · apply (hf.mul (hg.pow (2 * k))).mono hdeg
    change (8 : ℝ) ^ d * (8 ^ m) ^ (2 * k) ≤ 8 ^ n
    rw [← pow_mul, mul_comm m, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hdeg
  · intro i hi
    dsimp only
    by_cases h : i ≤ k
    · rw [hz i hi h, zero_mul, abs_zero]
      unfold err
      positivity
    rw [abs_mul, abs_pow]
    apply (mul_le_of_le_one_left (by positivity) (hu _ (node_mem B i))).trans
    exact pow_le_pow_left₀ (abs_nonneg _) (hgb i (by omega)) _

/-- The order budget dominates k and differs from 24√(Bk) by less than one. -/
theorem budget_bounds (hk : 0 < k) (hb : k ≤ B) :
    k ≤ budget B k ∧ (budget B k : ℝ) ≤ 25 * √(B : ℝ) * √(k : ℝ) := by
  have h : (k : ℝ) ≤ √(B : ℝ) * √(k : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr hb)) (sqrt_nonneg (k : ℝ))
    rwa [← pow_two, sq_sqrt (by positivity)] at hm
  constructor
  · have hc : 24 * √(B : ℝ) * √(k : ℝ) ≤ (budget B k : ℝ) := Nat.le_ceil _
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith [Nat.cast_nonneg (α := ℝ) k])
  · have hc : (budget B k : ℝ) < 24 * √(B : ℝ) * √(k : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith [show 1 ≤ (k : ℝ) by exact_mod_cast hk]

end
end QuantumQueryProblems.Surjectivity.SmallError
