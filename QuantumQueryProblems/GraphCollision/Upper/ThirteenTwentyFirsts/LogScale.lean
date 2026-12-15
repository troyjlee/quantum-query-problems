import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Parameters

set_option linter.style.header false

/-!
# Linear certificate for the thirteen twenty-firsts scale

All inputs to this calculation are logarithms. The preliminary accuracy
is a maximum of six affine expressions. If it exceeds both available
quadratic tolerances, each of its six possible values supplies the
eight estimates required by the cubic fit.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace LogScale

def first (d D C s θ : ℝ) : ℝ :=
  max (θ + C) (max (d + C)
    (max ((2 * d + 2 * s + 3 * C + 2 * θ) / 3)
      (max ((2 * s + θ + (d + D + C)) / 2)
        (max ((2 * s + θ + (2 * d + C)) / 2)
          ((2 * (2 * s + θ) + (3 * d + D + 2 * s + 3 * C)) / 4)))))

structure Second (d D C s θ e h : ℝ) : Prop where
  he : 2 * s + D + e ≤ h
  dc : θ + d + C ≤ h
  cm : 2 * θ + C + (2 * e - θ) ≤ 2 * h
  hm : 2 * θ + (2 * s + D) + (2 * e - θ) ≤ 2 * h
  a : θ + D + C ≤ h
  mb : 5 * θ + 2 * (2 * e - θ) + (2 * D + 2 * s + 3 * C) ≤ 5 * h
  ae : 2 * θ + (D + C) + e ≤ 2 * h
  mb' : 8 * θ + 3 * (2 * e - θ) + (2 * D + 2 * s + 3 * C) ≤ 7 * h

theorem choice {a b m s q t e : ℝ}
    (hA : 8 * a + 5 * b ≤ 21 * t) (hB : 5 * a + 8 * b ≤ 21 * t)
    (ha : a ≤ 2 * t) (hr : 2 * t ≤ 2 * s + m) (ho : 2 * s ≤ q)
    (hnt : a + 2 * b ≤ s + 5 * t)
    (he : e ≤ first (m - a) (m - b) (m - 2 * t) s (a + s - t))
    (hc : 2 * s + q + 2 * m - (a + b) < e)
    (hs : s + 2 * m + 3 * t - 2 * (a + b) < e) :
    Second (m - a) (m - b) (m - 2 * t) s (a + s - t) e
      (2 * t + 2 * (2 * s + (m - b)) - (a + 2 * s)) := by
  simp only [first, le_max_iff] at he
  rcases he with h | h | h | h | h | h
  all_goals first | exact (by exfalso; linarith) | constructor <;> linarith

end LogScale

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
