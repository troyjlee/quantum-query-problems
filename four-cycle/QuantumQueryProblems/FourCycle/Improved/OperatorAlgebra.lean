import Std

/-!
# Noncommutative identities used by the two-difference estimates

These are algebraic identities. They give no norm bounds on the factors.
There is no assumption that the two conditional differences commute.
-/

set_option autoImplicit false

namespace QuantumQueryProblems.FourCycle.Improved

variable {A : Type} [Lean.Grind.Ring A]

/-- The order of the two terms fixes the sign convention. -/
def bracket (a b : A) : A := a * b - b * a

/-- Section 5. Expand the commutator without reversing the product of differences. -/
theorem bracket_two (h dj di : A) :
    bracket h (dj * di) =
      bracket h dj * di + bracket h di * dj + bracket dj (bracket h di) := by
  unfold bracket
  grind

/-- Section 7. Move the two differences past the query source. -/
theorem source_two (dj di k : A) :
    dj * di * k =
      k * dj * di + bracket dj k * di + bracket di k * dj +
        bracket dj (bracket di k) := by
  unfold bracket
  grind

/-- If a diagonal operator commutes with a source, one can subtract it
before estimating the commutator. -/
theorem subtract_commuting (d x k : A) (hx : x * k = k * x) :
    bracket d k = bracket (d - x) k := by
  unfold bracket
  calc
    _ = (d * k - k * d) - (x * k - k * x) := by rw [hx]; grind
    _ = _ := by grind

/-- Algebra of moving a difference through a resolvent. Here a is the
entire shifted operator I + tH and f is its two-sided inverse. -/
theorem bracket_inverse (a f d : A) (haf : a * f = 1) (hfa : f * a = 1) :
    bracket d f = f * bracket a d * f := by
  unfold bracket
  calc
    _ = (f * a) * d * f - f * d * (a * f) := by rw [hfa, haf]; grind
    _ = _ := by grind

end QuantumQueryProblems.FourCycle.Improved
