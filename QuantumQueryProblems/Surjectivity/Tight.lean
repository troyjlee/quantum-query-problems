import QuantumQueryProblems.Surjectivity.Lower.Main
import QuantumQueryProblems.Surjectivity.Upper.Main

set_option linter.style.header false

/-! # Approximate degree of surjectivity for every range size

The constant-error theorem of Sections 1–6, with absolute constants.
The upper witness and lower bound both refer to the full set of lists.
-/

namespace QuantumQueryProblems.Surjectivity

open QuantumQueryComplexity

variable {N R : ℕ}

/-- Uniform upper bound for the approximate degree at Boolean error 1/3. -/
theorem approxDegree_upper (hR : 2 ≤ R) (hN : R ≤ N) :
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 11 * scale N R :=
  Upper.degree_upper hR hN

/-- The upper bound supplies a real polynomial in the list indicators
of the advertised total degree, accurate on every list. -/
theorem polynomial_upper (hR : 2 ≤ R) (hN : R ≤ N) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ,
      (p.totalDegree : ℝ) ≤ 2 ^ 11 * scale N R ∧ OneHotApproximatesOn p id surjFun (1 / 3) := by
  obtain ⟨p, hp, ha⟩ := approxDegree_attained N R (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact ⟨p, (Nat.cast_le.mpr hp).trans (approxDegree_upper hR hN), ha⟩

/-- Main constant-error theorem. For every 2 ≤ R ≤ N, the minimum
degree is within absolute constant factors of R^(2/3) + √N min(N-R,R)^(1/4). -/
theorem approxDegree_tight (hR : 2 ≤ R) (hN : R ≤ N) :
    scale N R / 2 ^ 46 ≤ (approxDegree N R (1 / 3) : ℝ) ∧
    (approxDegree N R (1 / 3) : ℝ) ≤ 2 ^ 11 * scale N R :=
  ⟨approxDegree_lower hR hN, approxDegree_upper hR hN⟩

end QuantumQueryProblems.Surjectivity
