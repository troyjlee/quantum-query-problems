import QuantumQueryProblems.Surjectivity.Upper.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.style.header false

/-! # Bounded factors vanishing at prescribed positive integers -/

namespace QuantumQueryProblems.Surjectivity.Upper

open Real Finset Polynomial.Chebyshev QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {i M N : ℕ}

/-- The integer argument of the inner approximant in Section 5. -/
def arg (_ : Unit) (j : ℕ) : ℝ := j

/-- Degree chosen for a factor with threshold i in the interval [0,N]. -/
def order (N i : ℕ) : ℕ := ⌈2 * √(N : ℝ) / √(i : ℝ)⌉₊

/-- Both the degree budget and the separation needed by the factor. -/
theorem order_bounds (hi : 0 < i) (hin : i ≤ N) :
    0 < (order N i : ℝ) ∧ (order N i : ℝ) * √(i : ℝ) ≤ 3 * √(N : ℝ) ∧
      4 * (N : ℝ) ≤ (order N i : ℝ) ^ 2 * i := by
  have hn : 0 < N := lt_of_lt_of_le hi hin
  have h : 0 < √(i : ℝ) := by positivity
  have h₀ : 0 < 2 * √(N : ℝ) / √(i : ℝ) := by positivity
  have h₁ : 2 * √(N : ℝ) / √(i : ℝ) ≤ (order N i : ℝ) := Nat.le_ceil _
  have h₂ : (order N i : ℝ) < 2 * √(N : ℝ) / √(i : ℝ) + 1 :=
    Nat.ceil_lt_add_one h₀.le
  refine ⟨h₀.trans_le h₁, ?_, ?_⟩
  · have he := mul_lt_mul_of_pos_right h₂ h
    rw [add_mul, div_mul_cancel₀ _ h.ne'] at he
    linarith [sqrt_le_sqrt (show (i : ℝ) ≤ N by exact_mod_cast hin)]
  · have he := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ h).mp h₁) 2
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)] at he
    linarith

/-- A bounded affine substitution with a prescribed Chebyshev zero at i. -/
theorem root_parameter (hi : 0 < i) (hin : i ≤ N) :
    ∃ c : ℝ, 0 ≤ c ∧ c * N ≤ 2 ∧ cheb (order N i) (1 - c * i) = 0 := by
  let d := order N i
  obtain ⟨hd, _, hd'⟩ := order_bounds hi hin
  change 0 < (d : ℝ) at hd
  let θ := π / (2 * (d : ℝ))
  have h : 0 < (i : ℝ) := by positivity
  refine ⟨(1 - cos θ) / i, div_nonneg (sub_nonneg.mpr (cos_le_one θ)) h.le, ?_, ?_⟩
  · have ht : θ ≤ 2 / (d : ℝ) := by
      unfold θ
      field_simp
      linarith [pi_lt_four]
    have ht' : 0 ≤ θ := by unfold θ; positivity
    have hc : 1 - cos θ ≤ 2 / (d : ℝ) ^ 2 := by
      have he := pow_le_pow_left₀ ht' ht 2
      rw [show (2 / (d : ℝ)) ^ 2 = 2 * (2 / (d : ℝ) ^ 2) by ring] at he
      linarith [one_sub_sq_div_two_le_cos (x := θ)]
    rw [div_mul_eq_mul_div, div_le_iff₀ h]
    apply (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    change 4 * (N : ℝ) ≤ (d : ℝ) ^ 2 * i at hd'
    linarith
  · rw [div_mul_cancel₀ _ h.ne', sub_sub_cancel, cheb, T_real_cos]
    push_cast
    rw [show (d : ℝ) * θ = π / 2 by unfold θ; field_simp, cos_pi_div_two]

private theorem root_factor (hi : 0 < i) (hin : i ≤ N) :
    ∃ f : ℕ → ℝ, Low arg (order N i) f ∧ f 0 = 1 ∧ f i = 0 ∧ ∀ j ≤ N, |f j| ≤ 1 := by
  obtain ⟨c, hc, hc', hz⟩ := root_parameter hi hin
  refine ⟨fun j => cheb (order N i) (1 - c * j), ?_, by simp, hz, ?_⟩
  · exact cheb_low ((Low.const 1 1).sub ((Low.coord arg ()).scale c)) _
  · intro j hj
    apply cheb_unit
    rw [abs_le]
    have h := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ N by exact_mod_cast hj) hc
    constructor <;> linarith [show 0 ≤ c * j by positivity]

/-- The order is bounded by a telescoping increment of the square root. -/
theorem order_cost (hi : 0 < i) (hin : i ≤ N) :
    (order N i : ℝ) ≤ 6 * √(N : ℝ) * (√(i : ℝ) - √((i : ℝ) - 1)) := by
  have hi' : 1 ≤ (i : ℝ) := by exact_mod_cast hi
  have he : 1 ≤ 2 * (√(i : ℝ) - √((i : ℝ) - 1)) * √(i : ℝ) := by
    nlinarith [sq_sqrt (show 0 ≤ (i : ℝ) by positivity),
      sq_sqrt (show 0 ≤ (i : ℝ) - 1 by linarith),
      sq_nonneg (√(i : ℝ) - √((i : ℝ) - 1))]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √(i : ℝ))
  linarith [(order_bounds hi hin).2.1, mul_le_mul_of_nonneg_left he (sqrt_nonneg (N : ℝ))]

/-- Multiply the first M factors. Their costs telescope and the product
is bounded in absolute value by one on the entire integer grid. -/
theorem initial_zeros (h : M ≤ N) :
    ∃ (d : ℕ) (f : ℕ → ℝ), Low arg d f ∧ (d : ℝ) ≤ 6 * √(N : ℝ) * √(M : ℝ) ∧
      f 0 = 1 ∧ (∀ j, 0 < j → j ≤ M → f j = 0) ∧ ∀ j ≤ N, |f j| ≤ 1 := by
  induction M with
  | zero =>
    exact ⟨0, _, Low.const 0 1, by simp, rfl, by intro j hj hj'; omega, by simp⟩
  | succ m ih =>
    obtain ⟨d, f, hf, hd, h₀, hz, hb⟩ := ih (by omega)
    obtain ⟨g, hg, hg₀, hg', hgb⟩ := root_factor (by omega : 0 < m + 1) h
    refine ⟨_, _, hf.mul hg, ?_, by simp [h₀, hg₀], ?_, ?_⟩
    · have hc := order_cost (by omega : 0 < m + 1) h
      push_cast at hc ⊢
      rw [add_sub_cancel_right] at hc
      linarith
    · intro j hj hj'
      by_cases hjm : j ≤ m
      · simp [hz j hj hjm]
      · simp [show j = m + 1 by omega, hg']
    · intro j hj
      rw [abs_mul]
      simpa using mul_le_mul (hb j hj) (hgb j hj) (abs_nonneg _) zero_le_one

end
end QuantumQueryProblems.Surjectivity.Upper
