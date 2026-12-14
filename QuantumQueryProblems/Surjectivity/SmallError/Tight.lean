import QuantumQueryProblems.Surjectivity.SmallError.Interval

set_option linter.style.header false

/-! # The smaller-error extension for the approximate degree of surjectivity

Section 7, equation (7), with constants independent of the list length,
alphabet size and error. The polynomial statements use the same indicator
coordinates as the constant-error theorem.
-/

namespace QuantumQueryProblems.Surjectivity

open SmallError QuantumQueryComplexity

variable {N R k : ℕ} {ε : ℝ}

/-- Matching bounds on the grid of powers of 1/3, up to the list length. -/
theorem approxDegree_powers_tight (hR : 2 ≤ R) (hN : R ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N) :
    errorScale N R k / 2 ^ 49 ≤ (approxDegree N R ((1 / 3 : ℝ) ^ k) : ℝ) ∧
    (approxDegree N R ((1 / 3 : ℝ) ^ k) : ℝ) ≤ 2 ^ 15 * errorScale N R k :=
  ⟨discrete_lower hR hN hk hkN, discrete_upper hR hN hk hkN⟩

/-- Equation (7). The integer parameter is the floor of log base three
of the reciprocal error, capped at N. Both constants are uniform. -/
theorem approxDegree_small_error (hR : 2 ≤ R) (hN : R ≤ N) (he : 0 < ε)
    (he' : ε ≤ 1 / 3) :
    let k := errorIndex N ε
    errorScale N R k / 2 ^ 49 ≤ (approxDegree N R ε : ℝ) ∧
    (approxDegree N R ε : ℝ) ≤ 2 ^ 16 * errorScale N R k := by
  obtain ⟨hk, hkN, h₀, _⟩ := bracket (by omega : 1 ≤ N) he he'
  exact ⟨(discrete_lower hR hN hk hkN).trans
    (Nat.cast_le.mpr (approxDegree_antitone N R he.le h₀)), continuous_upper hR hN he he'⟩

/-- Each polynomial approximating the Boolean target on all valid lists
obeys the smaller-error lower bound. -/
theorem polynomial_small_error_lower (hR : 2 ≤ R) (hN : R ≤ N) (he : 0 < ε)
    (he' : ε ≤ 1 / 3) {p : MvPolynomial (Fin N × Fin R) ℝ}
    (ha : OneHotApproximatesOn p id surjFun ε) :
    errorScale N R (errorIndex N ε) / 2 ^ 49 ≤ (p.totalDegree : ℝ) := by
  apply (approxDegree_small_error hR hN he he').1.trans
  exact Nat.cast_le.mpr (Nat.sInf_le ⟨p, le_rfl, ha⟩)

/-- A polynomial in the list indicators attains the smaller-error upper bound. -/
theorem polynomial_small_error_upper (hR : 2 ≤ R) (hN : R ≤ N) (he : 0 < ε)
    (he' : ε ≤ 1 / 3) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ,
      (p.totalDegree : ℝ) ≤ 2 ^ 16 * errorScale N R (errorIndex N ε) ∧
      OneHotApproximatesOn p id surjFun ε := by
  obtain ⟨p, hp, ha⟩ := approxDegree_attained N R he.le
  exact ⟨p, (Nat.cast_le.mpr hp).trans (approxDegree_small_error hR hN he he').2, ha⟩

/-- At and below 3^(-N), including exact computation, the degree is of
order N. This statement does not evaluate a logarithm at zero. -/
theorem approxDegree_saturated (hR : 2 ≤ R) (hN : R ≤ N)
    (he : 0 ≤ ε) (he' : ε ≤ (1 / 3 : ℝ) ^ N) :
    (N : ℝ) / 2 ^ 49 ≤ (approxDegree N R ε : ℝ) ∧ approxDegree N R ε ≤ N := by
  have h := discrete_lower hR hN (by omega : 1 ≤ N) le_rfl
  refine ⟨?_, exact_bound N R he⟩
  apply le_trans _ (h.trans (Nat.cast_le.mpr (approxDegree_antitone N R he he')))
  exact div_le_div_of_nonneg_right (scale_saturates N R) (by positivity)

end QuantumQueryProblems.Surjectivity
