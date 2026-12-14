import QuantumQueryProblems.Surjectivity.Regimes
import QuantumQueryProblems.Surjectivity.SmallError.Regimes
import QuantumQueryProblems.Surjectivity.SmallError.Polynomial

/-! # Polynomial approximation of surjectivity on lists

For 2 ≤ R ≤ N, `approxDegree_tight` gives matching degree bounds at Boolean
error 1/3. The statements `polynomial_lower` and `polynomial_upper` apply
directly to real polynomials in the list indicators. The results
`small_alphabet`, `near_square` and `intermediate_range` give special cases.

`approxDegree_small_error` covers every 0 < ε ≤ 1/3. The power grid and
saturation statements are `approxDegree_powers_tight` and `approxDegree_saturated`.
-/
