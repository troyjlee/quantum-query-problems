import QuantumQueryProblems.Surjectivity.SmallError.Expansion

set_option linter.style.header false

/-! # Chebyshev factors on the geometric grid -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

open Upper

variable {B i k : ℕ}

/-- Evaluation point corresponding to i missing labels. -/
def node (B i : ℕ) : ℝ := exp (-((i : ℝ) / B))

@[simp] theorem node_zero (B : ℕ) : node B 0 = 1 := by simp [node]

/-- The grid lies in (0,1]. -/
theorem node_mem (B i : ℕ) : node B i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

/-- The grid is decreasing in the number of missing labels. -/
theorem node_anti (B : ℕ) (h : i ≤ k) : node B k ≤ node B i := by
  apply exp_le_exp.mpr
  exact neg_le_neg (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

/-- Transposing the multiplicity and the power gives the same sample. -/
theorem node_pow (B i j : ℕ) : node B i ^ j = node B j ^ i := by
  unfold node
  rw [← exp_nat_mul, ← exp_nat_mul]
  congr 1
  ring

/-- Distance to one on the initial part of the grid. -/
theorem node_gap (hi : 0 < i) (hb : i ≤ B) :
    (i : ℝ) / (2 * B) ≤ 1 - node B i := by
  have hb' : 0 < (B : ℝ) := by exact_mod_cast hi.trans_le hb
  let z := (i : ℝ) / B
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := (div_le_iff₀ hb').mpr (by rw [one_mul]; exact_mod_cast hb)
  have h : exp (-z) ≤ 1 / (z + 1) := by
    rw [exp_neg, one_div]
    exact (inv_le_inv₀ (exp_pos z) (by positivity)).mpr (add_one_le_exp z)
  have h' : 1 / (z + 1) ≤ 1 - z / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hz')]
  rw [show (i : ℝ) / (2 * B) = z / 2 by unfold z; ring]
  change z / 2 ≤ 1 - exp (-z)
  linarith

/-- The ith factor equals one at one, vanishes at the ith grid point,
and is bounded on the full unit interval. -/
theorem geometric_factor (hi : 0 < i) (hb : i ≤ B) :
    let d := order (2 * B) i
    ∃ f, Expansion d (8 ^ d) f ∧ f 1 = 1 ∧ f (node B i) = 0 ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ 1 := by
  intro d
  obtain ⟨c, hc, hc', hz⟩ := root_parameter hi (by omega : i ≤ 2 * B)
  have hb' : 0 < (B : ℝ) := by exact_mod_cast hi.trans_le hb
  have hg := node_gap hi hb
  have hg' : 0 < 1 - node B i := lt_of_lt_of_le (by positivity) hg
  let a := c * i / (1 - node B i)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 2 := by
    apply (div_le_iff₀ hg').mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    push_cast at hc'
    linarith [mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) i)]
  have hcost : |1 - a| + |a| ≤ 3 := by
    rw [abs_of_nonneg ha, ← le_sub_iff_add_le, abs_le]
    constructor <;> linarith
  refine ⟨_, (Expansion.affine (1 - a) a hcost).chebyshev d, ?_, ?_, ?_⟩
  · simp
  · have he : 1 - a + a * node B i = 1 - c * i := by
      linarith [show a * (1 - node B i) = c * i from div_mul_cancel₀ _ hg'.ne']
    change cheb d (1 - a + a * node B i) = 0
    rw [he]
    exact hz
  · intro y hy
    apply cheb_unit
    rw [abs_le]
    constructor <;> linarith [mul_nonneg ha hy.1, mul_le_of_le_one_right ha hy.2]

/-- The product of the first k geometric factors has degree O(√(Bk)).
All repeated powers are included in its coefficient budget. -/
theorem geometric_zeros (hb : k ≤ B) :
    ∃ (d : ℕ) (f : ℝ → ℝ), Expansion d (8 ^ d) f ∧
      (d : ℝ) ≤ 6 * √((2 * B : ℕ) : ℝ) * √(k : ℝ) ∧ f 1 = 1 ∧
      (∀ i, 0 < i → i ≤ k → f (node B i) = 0) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ 1 := by
  induction k with
  | zero =>
    refine ⟨0, fun _ => 1, by simpa using Expansion.const 1, by simp, rfl, ?_, by simp⟩
    intro i hi hi'
    omega
  | succ k ih =>
    obtain ⟨d, f, hf, hd, h₁, hz, hu⟩ := ih (by omega)
    obtain ⟨g, hg, hg₁, hg₀, hgu⟩ := geometric_factor (by omega : 0 < k + 1) hb
    refine ⟨d + order (2 * B) (k + 1), fun y => f y * g y, ?_, ?_,
      by simp [h₁, hg₁], ?_, ?_⟩
    · rw [pow_add]
      exact hf.mul hg
    · have h := order_cost (by omega : 0 < k + 1) (by omega : k + 1 ≤ 2 * B)
      rw [Nat.cast_succ, add_sub_cancel_right] at h
      rw [Nat.cast_add, Nat.cast_succ]
      linarith
    · intro i hi hi'
      by_cases h : i ≤ k
      · simp [hz i hi h]
      · simp [show i = k + 1 by omega, hg₀]
    · intro y hy
      rw [abs_mul]
      simpa using mul_le_mul (hu y hy) (hgu y hy) (abs_nonneg _) zero_le_one

end
end QuantumQueryProblems.Surjectivity.SmallError
