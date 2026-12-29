import Std

/-!
# Local algebra for the quadratic comparison

The queried slot is named e. The other three slots are a,b,c.
All eleven vectors are arbitrary. No global independence hypothesis is used.
The formulas here are unweighted workspace formulas. The next step is to transport
them through the probability-weighted coordinates of the query library.
-/

set_option autoImplicit false

namespace QuantumQueryProblems.FourCycle.Improved

section Additive
variable {V : Type} [Lean.Grind.IntModule V]

/-- The mixed difference at the empty set. -/
def mixed (z a b ab : V) : V := ab - a - b + z

/-- The coefficients of the empty, singleton and pair layers are 3, -2 and 1. -/
def eleven (z e a b c ea eb ec ab ac bc : V) : V :=
  let singles := e + a + b + c
  z + z + z - (singles + singles) + (ea + eb + ec + ab + ac + bc)

/-- The map reproduces a constant vector. -/
theorem eleven_constant (z : V) : eleven z z z z z z z z z z z = z := by
  unfold eleven
  grind

/-- Rewriting the eleven input values in terms of differences at the empty set. -/
theorem eleven_expansion (z e a b c ea eb ec ab ac bc : V) :
    eleven z e a b c ea eb ec ab ac bc =
      z + ((e - z) + (a - z) + (b - z) + (c - z)) +
        (mixed z e a ea + mixed z e b eb + mixed z e c ec +
          mixed z a b ab + mixed z a c ac + mixed z b c bc) := by
  unfold eleven mixed
  grind

/-- The positive query negates the whole output. The negative query changes
exactly the four vectors indexed by sets containing e. The difference is
minus twice the sum of the three mixed differences avoiding e. -/
theorem eleven_phase (z e a b c ea eb ec ab ac bc : V) :
    -eleven z e a b c ea eb ec ab ac bc -
      eleven z (-e) a b c (-ea) (-eb) (-ec) ab ac bc =
    (let s := mixed z a b ab + mixed z a c ac + mixed z b c bc;
     -(s + s)) := by
  unfold eleven mixed
  grind

end Additive

section Square
variable {K : Type} [Lean.Grind.CommRing K]

/-- On a free two-bit fiber, centering first in the first bit and then in
the second gives the product of the two centered bits times the mixed difference.
The variables x and y interpolate the two bit values. -/
theorem centered_square (p x y z a b ab : K) :
    (x - p) * (((1 - y) * (a - z) + y * (ab - b)) -
      ((1 - p) * (a - z) + p * (ab - b))) =
    (x - p) * (y - p) * (ab - a - b + z) := by
  grind

/-- Mixed variance times the unnormalized fiber mass. If the product fiber
has mass w, the empty corner has mass w(1-p)^2. The argument d can stand
for the squared norm of a mixed difference. -/
theorem mixed_mass_factor (p w d : K) :
    w * ((1 - p) * (1 - p) * (p * p) * (p * p) +
          p * (1 - p) * ((1 - p) * (1 - p)) * (p * p) +
          (1 - p) * p * (p * p) * ((1 - p) * (1 - p)) +
          p * p * ((1 - p) * (1 - p)) * ((1 - p) * (1 - p))) * d =
      (p * p) * (w * (1 - p) * (1 - p)) * d := by
  grind

end Square
end QuantumQueryProblems.FourCycle.Improved
