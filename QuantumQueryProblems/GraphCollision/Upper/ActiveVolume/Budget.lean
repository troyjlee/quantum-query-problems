import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# The budget of a degree bucket at any round

Here s is the square root of the row density. The initial marked volume in units
of t² is s²m/t². The variable v bounds the surviving volume in the same units.
The charged tolerance for the gradient is proportional to the density within
the degree bucket, so the bound improves as the active set shrinks.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ActiveVolume

open Real
noncomputable section

/-- Local assumptions on a dense piece after the initial column deletion. -/
structure Scale (a b m s t : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hm : 0 < m
  hs : 0 < s
  ht : 0 < t
  small : s ≤ 1
  size : m ≤ a * b
  rows : t ^ 2 ≤ s ^ 2 * m
  high : t ^ 3 ≤ a * b * s
  dense : s * t ^ 5 ≤ a * b ^ 2
  capped : s * m * t ≤ a * b
  first : a ^ 8 * b ^ 5 ≤ t ^ 21
  second : a ^ 5 * b ^ 8 ≤ t ^ 21

def base (a b s t : ℝ) := t ^ 7 / (a ^ 2 * b ^ 2 * s ^ 3)
def cost (a b t : ℝ) := (a * b / t ^ 3) ^ ((1 : ℝ) / 3)
def scale (m s t g : ℝ) := s ^ 2 * (m / (t ^ 2 * g))
def tolerance (a b m s t g : ℝ) := scale m s t g * base a b s t
def count (a m s t g v : ℝ) := min (a * s ^ 2) (a * s ^ 2 * v / scale m s t g)

/-- Energy and tail estimates. The mixed energy and tail terms are written
without roots and denominators. -/
structure Estimates (d D C s θ η B : ℝ) : Prop where
  cutoff : θ * C ≤ η
  walk : s ^ 2 * θ * (d * D * C) ≤ η ^ 2
  diagonal : s ^ 2 * θ * (d ^ 2 * C) ≤ η ^ 2
  mixed : (s ^ 2 * θ) ^ 2 * (d ^ 3 * D * s ^ 2 * C ^ 3) ≤ η ^ 4
  tail : d * C ≤ B * η
  tailSq : d ^ 2 * s ^ 2 * C ^ 3 * θ ^ 2 ≤ B * η ^ 3

/-- The predicate, tuple search, sampling and signed test constraints. -/
structure Costs (a b s D t B η₀ : ℝ) : Prop where
  bits : B ^ 2 * s ^ 2 ≤ 1
  count : B ^ 2 * a ≤ t ^ 2
  degree : B ^ 3 * D ≤ η₀
  column : a * b * s ^ 2 * B ≤ t ^ 3
  seed : a * s * B ≤ t ^ 2
  length : 1 ≤ s * t
  floor : 1 ≤ t ^ 2 / b
  mask : t ^ 2 / b ≤ a * s / t

variable {a b m s t g v : ℝ}

private theorem logBudget {a b m s t g : ℝ}
    (small : s ≤ 0) (size : m ≤ a + b) (rows : 2 * t ≤ 2 * s + m)
    (hi : 3 * t ≤ a + b + s) (dense : s + 5 * t ≤ a + 2 * b) (cap : s + m + t ≤ a + b)
    (h₁ : 8 * a + 5 * b ≤ 21 * t) (h₂ : 5 * a + 8 * b ≤ 21 * t) (hg : 0 ≤ g) :
    let d := m - (a + g)
    let D := m - b
    let C := m - (2 * t + g)
    let θ := a + s - t
    let η₀ := 7 * t - (2 * a + 2 * b + 3 * s)
    let η := (2 * s + C) + η₀
    let B := (a + b - 3 * t) / 3
    θ + C ≤ η ∧
    2 * s + θ + (d + D + C) ≤ 2 * η ∧
    2 * s + θ + (2 * d + C) ≤ 2 * η ∧
    2 * (2 * s + θ) + (3 * d + D + 2 * s + 3 * C) ≤ 4 * η ∧
    d + C ≤ B + η ∧
    2 * d + 2 * s + 3 * C + 2 * θ ≤ B + 3 * η ∧
    2 * B + 2 * s ≤ 0 ∧
    2 * B + a ≤ 2 * t ∧
    3 * B + D ≤ η₀ ∧
    a + b + 2 * s + B ≤ 3 * t ∧
    a + s + B ≤ 2 * t ∧
    0 ≤ s + t ∧
    0 ≤ 2 * t - b ∧
    2 * t - b ≤ a + s - t := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 2000000 in
-- Normalize fourteen distinct products under logarithms in a single proof.
theorem Scale.budget (h : Scale a b m s t) (hg : 1 ≤ g) :
    Estimates (m / (a * g)) (m / b) (m / (t ^ 2 * g)) s (a * s / t)
      (tolerance a b m s t g) (cost a b t) ∧
    Costs a b s (m / b) t (cost a b t) (base a b s t) := by
  obtain ⟨ha, hb, hm, hs, ht, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  have hg' : 0 < g := zero_lt_one.trans_le hg
  have e := logBudget (a := log a) (b := log b) (m := log m)
    (s := log s) (t := log t) (g := log g)
  have aux := log_le_log (by positivity) h₀
  have size := log_le_log hm h₁
  have rows := log_le_log (by positivity) h₂
  have hi := log_le_log (by positivity) h₃
  have dense := log_le_log (by positivity) h₄
  have cap := log_le_log (by positivity) h₅
  have first := log_le_log (by positivity) h₆
  have second := log_le_log (by positivity) h₇
  simp (disch := positivity) only [log_mul, log_pow, log_one, Nat.cast_ofNat]
    at aux size rows hi dense cap first second
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, q₁₀, q₁₁, q₁₂, q₁₃, q₁₄⟩ :=
    e aux size rows hi dense cap first second (log_nonneg hg)
  unfold tolerance scale cost base
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_mul, log_div, log_pow, log_rpow,
      log_one, Nat.cast_ofNat]
  all_goals first | assumption | linarith

end
end QuantumQueryProblems.GraphCollision.Upper.ActiveVolume
