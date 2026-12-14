import QuantumQueryProblems.ImageSize.Regimes

/-!
# Approximate degree of image-size predicates

The profile is indexed by the number of missing labels. For lists of length
at least twice the alphabet size, `profile_tight` bounds the approximate
degree above and below by constant multiples of the maximum change cost.
It covers all errors from zero through one third. `threshold_all_errors`
specializes it to a threshold, and `sqrt_threshold_tight` proves the
R^(7/8) example at length 2R.
-/
