import QuantumQueryProblems.Surjectivity.Upper.SubsetDegree

set_option linter.style.header false

/-! # Applying the outer Chebyshev polynomial to approximate powers -/

namespace QuantumQueryProblems.Surjectivity.Upper

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {ι α : Type} {v : ι → α → ℝ} {y : α → ℝ} {d k : ℕ} {a δ : ℝ}

/-- A degree-d approximant to each power of y up through k, with uniform error δ. -/
def Powers (v : ι → α → ℝ) (y : α → ℝ) (d k : ℕ) (δ : ℝ) : Prop :=
  ∀ j ≤ k, ∃ f : α → ℝ, Low v d f ∧ ∀ x, |f x - y x ^ j| ≤ δ

/-- Carry out the three-term recurrence on approximations to powers.
The extra factor y^j absorbs each multiplication by y. Thus the degree
in the list indicators stays fixed throughout the recurrence. -/
theorem combine (h : Powers v y d k δ) (hδ : 0 ≤ δ) (ha : |a| ≤ 9)
    (m j : ℕ) (hmj : j + m ≤ k) :
    ∃ f : α → ℝ, Low v d f ∧ ∀ x,
      |f x - y x ^ j * cheb m (a * y x)| ≤ 20 ^ m * δ := by
  induction m using Nat.twoStepInduction generalizing j with
  | zero => simpa using h j (by omega)
  | one =>
    obtain ⟨f, hf, he⟩ := h (j + 1) (by omega)
    refine ⟨_, hf.scale a, fun x => ?_⟩
    rw [cheb_one, show a * f x - y x ^ j * (a * y x) =
      a * (f x - y x ^ (j + 1)) by ring, abs_mul, pow_one]
    exact mul_le_mul (by linarith) (he x) (abs_nonneg _) (by norm_num)
  | more m ih ih' =>
    obtain ⟨f, hf, he⟩ := ih' (j + 1) (by omega)
    obtain ⟨g, hg, he'⟩ := ih j (by omega)
    refine ⟨_, (hf.scale (2 * a)).sub hg, fun x => ?_⟩
    rw [cheb_step, show 2 * a * f x - g x -
        y x ^ j * (2 * (a * y x) * cheb (m + 1) (a * y x) - cheb m (a * y x)) =
        (2 * a) * (f x - y x ^ (j + 1) * cheb (m + 1) (a * y x)) -
          (g x - y x ^ j * cheb m (a * y x)) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have h₂ : |2 * a| ≤ 18 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    apply (add_le_add (mul_le_mul h₂ (he x) (abs_nonneg _) (by norm_num)) (he' x)).trans
    rw [pow_succ, pow_succ, pow_succ]
    linarith [show 0 ≤ (20 : ℝ) ^ m * δ by positivity]

private theorem combined_error (hk : 0 < k) :
    (20 : ℝ) ^ k * (2 * exp (-40 * k)) ≤ 1 := by
  have h₁ : (20 : ℝ) ≤ exp 19 := by linarith [add_one_le_exp 19]
  have h₂ : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  apply (mul_le_mul (pow_le_pow_left₀ (by norm_num) h₁ k)
    (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le) (by positivity) (by positivity)).trans
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_one_iff]
  linarith [show 1 ≤ (k : ℝ) by exact_mod_cast hk]

/-- Stretch of the outer polynomial. For a missing label we sample powers
of its reciprocal, moving the Chebyshev argument into the unit interval. -/
def stretch (k : ℕ) : ℝ := 1 + 8 / (k : ℝ) ^ 2

/-- The stretch lies between one and nine for all positive orders. -/
theorem stretch_bounds (hk : 0 < k) : 1 ≤ stretch k ∧ stretch k ≤ 9 := by
  have h : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  unfold stretch
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have h' : 8 / (k : ℝ) ^ 2 ≤ 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- Sample the j-th power using the generating function with parameter t.
All parameters are in [0,1] and at most 8/k. -/
theorem sampling (hk : 0 < k) (j : ℕ) (hj : j ≤ k) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * k ≤ 8 ∧ 1 - t = (stretch k)⁻¹ ^ j := by
  let b := (stretch k)⁻¹
  have h₁ := (stretch_bounds hk).1
  have h₂ : 0 < stretch k := by linarith
  have hb : 0 ≤ b := (inv_pos.mpr h₂).le
  have hb' : b ≤ 1 := inv_le_one_of_one_le₀ h₁
  have hstep : 1 - b ≤ 8 / (k : ℝ) ^ 2 := by
    have he : b * stretch k = 1 := inv_mul_cancel₀ h₂.ne'
    have h := mul_le_mul_of_nonneg_right hb' (show 0 ≤ 8 / (k : ℝ) ^ 2 by positivity)
    unfold stretch at he
    linarith
  have h (m : ℕ) : 1 - b ^ m ≤ m * (8 / (k : ℝ) ^ 2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      push_cast
      linarith [mul_le_of_le_one_left (sub_nonneg.mpr hb') (pow_le_one₀ hb hb' (n := m))]
  refine ⟨1 - b ^ j, sub_nonneg.mpr (pow_le_one₀ hb hb'), sub_le_self _ (by positivity),
    ?_, sub_sub_cancel _ _⟩
  apply (mul_le_mul_of_nonneg_right ((h j).trans (mul_le_mul_of_nonneg_right
    (show (j : ℝ) ≤ k by exact_mod_cast hj) (by positivity))) (Nat.cast_nonneg k)).trans
  exact le_of_eq (by field_simp)

/-- The normalized outer polynomial turns the sample estimates into a
Boolean approximant of error at most 1/3 without changing their degree. -/
theorem outer {N R : ℕ} (hk : 0 < k)
    (h : Powers ind (fun x : Fin N → Fin R => (stretch k)⁻¹ ^ missing x)
      d k (2 * exp (-40 * k))) :
    approxDegree N R (1 / 3) ≤ d := by
  obtain ⟨ha, ha'⟩ := stretch_bounds hk
  have ha₀ : 0 < stretch k := by linarith
  have hb : 9 ≤ cheb k (stretch k) := by
    have hg := cheb_growth k (show 0 ≤ 8 / (k : ℝ) ^ 2 by positivity)
    rw [mul_div_cancel₀ _ (by positivity : (k : ℝ) ^ 2 ≠ 0)] at hg
    unfold stretch
    linarith
  let b := cheb k (stretch k)
  have hb₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  obtain ⟨f, hf, he⟩ := combine h (by positivity)
    (show |stretch k| ≤ 9 by rw [abs_of_pos ha₀]; exact ha') k 0 (by omega)
  apply approxDegree_le (hf.scale b⁻¹)
  intro x
  have he' := (he x).trans (combined_error hk)
  rw [pow_zero, one_mul] at he'
  by_cases hx : missing x = 0
  · rw [hx, pow_zero, mul_one] at he'
    change |f x - b| ≤ 1 at he'
    rw [(missing_zero x).mp hx]
    change |b⁻¹ * f x - 1| ≤ 1 / 3
    rw [show b⁻¹ * f x - 1 = b⁻¹ * (f x - b) by field_simp,
      abs_mul, abs_of_pos (inv_pos.mpr hb₀), inv_mul_le_iff₀ hb₀]
    change 9 ≤ b at hb
    linarith
  · have hx' : surjFun x = false := Bool.eq_false_iff.mpr (mt (missing_zero x).mpr hx)
    have hu : |stretch k * (stretch k)⁻¹ ^ missing x| ≤ 1 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hx
      rw [hm, pow_succ', ← mul_assoc, mul_inv_cancel₀ ha₀.ne', one_mul,
        abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ha)
    have hfx : |f x| ≤ 2 := by
      have hsum := (abs_sub_le (f x) (cheb k (stretch k * (stretch k)⁻¹ ^ missing x)) 0)
      simp only [sub_zero] at hsum
      linarith [cheb_unit k hu]
    rw [hx']
    change |b⁻¹ * f x - 0| ≤ 1 / 3
    rw [sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hb₀), inv_mul_le_iff₀ hb₀]
    change 9 ≤ b at hb
    linarith

end
end QuantumQueryProblems.Surjectivity.Upper
