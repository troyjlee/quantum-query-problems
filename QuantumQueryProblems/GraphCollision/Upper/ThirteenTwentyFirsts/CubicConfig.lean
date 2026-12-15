import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.CubicEstimator
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Local

set_option linter.style.header false

/-!
# Numerical choices for the cubic estimator

The large powers reserve slack for exact query rounding, column removal
and the two simultaneous estimates. The number of marked rows enters
only through the same cap used by the signed high-column test.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {a b m s q t P e ε : ℝ} {k L l : ℕ}

def estimator (a b m s t P e : ℝ) (z : V → ℝ) (J : V → Finset V) : Model V where
  a := a
  r := rowCap a s P
  θ := a * s / t
  M := e ^ 2 / (a * s / t)
  H := s ^ 2 * (m / b)
  A₀ := m / b * (m / t ^ 2)
  B₀ := (m / b) ^ 2 * s ^ 2 * (m / t ^ 2) ^ 3
  h := cubicTolerance a b m s t
  Z := P ^ 405 * (s ^ 2 * (m / b))
  F := P ^ 820
  R := P ^ 2470
  K := P ^ 810
  center := z
  eligible := J

def boundary (a b m s t e : ℝ) := split (a * s / t) (e ^ 2 / (a * s / t))
  (cubicTolerance a b m s t)

omit [DecidableEq V] in
theorem Context.large_theta (c : Context G A B k P m s q t) (hk : 2470 ≤ k) (hp : 1 ≤ P) :
    P ^ 2470 ≤ A.card * s / t := by
  have ht := c.scale.ht
  have hθ := c.sample
  have hp' := zero_lt_one.trans_le hp
  rw [sampleTime,mul_comm (P ^ _),← div_div] at hθ
  have h1 : 1 ≤ 4 * P ^ 120 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hp)
  exact (pow_le_pow_right₀ hp (show 2470 ≤ k + 10 by omega)).trans
    ((one_le_div (by positivity)).mp (h1.trans hθ))

omit [DecidableEq V] in
theorem Context.cubic_bounds (c : Context G A B k P m s q t)
    (hc : Cubic (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e
      (cubicTolerance A.card B.card m s t)) (he : 0 < e) :
    Bounds (A.card * s / t) (e ^ 2 / (A.card * s / t)) (s ^ 2 * (m / B.card))
      (m / B.card * (m / t ^ 2)) ((m / B.card) ^ 2 * s ^ 2 * (m / t ^ 2) ^ 3)
      (cubicTolerance A.card B.card m s t) := by
  obtain ⟨ha,hb,hm,hs,_,ht,_⟩ := c.scale
  refine from_cubic hc (by positivity) (by positivity) hs (by positivity) he ?_
  field_simp
  simpa only [mul_comm (A.card : ℝ) (B.card : ℝ)] using c.cap

theorem Context.estimator_valid (c : Context G A B k P m s q t)
    (hc : Cubic (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e
      (cubicTolerance A.card B.card m s t)) (he : 0 < e) (hp : 128 ≤ P) (hk : 2470 ≤ k)
    {z : V → ℝ} (hz : ∀ u ∈ B, 0 ≤ z u ∧ z u ≤ P ^ 405 * (s ^ 2 * (m / B.card)) ∧
      z u ≤ A.card * s / t)
    (tail : Tail B (rowCodegree G) (boundary A.card B.card m s t e) (P ^ 810)
      (m / B.card * (m / t ^ 2)) ((m / B.card) ^ 2 * s ^ 2 * (m / t ^ 2) ^ 3))
    (J : V → Finset V) :
    (estimator A.card B.card m s t P e z J).Valid G A B := by
  have hp' : 1 ≤ P := by linarith
  obtain ⟨ha,hb,hm,hs,_,ht,_⟩ := c.scale
  refine ⟨c.sides,ha,?_,le_rfl,hz,c.cubic_bounds hc he,one_le_pow₀ hp',?_,?_,?_,tail,
    one_le_pow₀ hp',c.large_theta hk hp',?_,?_⟩
  · change 0 < rowCap A.card s P
    unfold rowCap
    positivity
  · simp only [estimator]
    positivity
  · simp only [estimator]
    gcongr
    norm_num
  · simp only [estimator]
    rw [mul_pow,← pow_mul]
  · simp only [estimator]
    positivity
  · simp only [estimator]
    have h : (10000 : ℝ) ≤ P ^ 20 := (by norm_num : (10000 : ℝ) ≤ 128 ^ 20).trans
      (pow_le_pow_left₀ (by norm_num) hp 20)
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ P ^ 810))
      (sq_nonneg (P ^ 820))) ?_
    rw [← pow_mul,← pow_add,← pow_add]

theorem Context.accuracy_of_fit (c : Context G A B k P m s q t)
    (hc : Cubic (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e
      (cubicTolerance A.card B.card m s t)) (hp : 1 ≤ P)
    (tail : Tail B (rowCodegree G) (boundary A.card B.card m s t e) (P ^ 810)
      (m / B.card * (m / t ^ 2)) ((m / B.card) ^ 2 * s ^ 2 * (m / t ^ 2) ^ 3))
    {z : V → ℝ} {J : V → Finset V} {x : V → Bool}
    (frozen : (estimator A.card B.card m s t P e z J).Frozen G A x)
    (fit : ∑ u ∈ B, (prediction G (A ∩ marked x) u - z u) ^ 2 ≤
      rowCap A.card s P * e / (P ^ 815) ^ 2) :
    (estimator A.card B.card m s t P e z J).Accuracy G A (P ^ 815) x := by
  have hs1 := c.scale.order.trans c.scale.hq1
  obtain ⟨ha,hb,hm,hs,_,ht,_⟩ := c.scale
  refine ⟨frozen,control_of_fit c.sides hc (by positivity) (by positivity) hs hs1
    le_rfl hp (pow_le_pow_right₀ hp (by decide)) (by positivity : 0 ≤ P ^ 810)
    (pow_le_pow_right₀ hp (by decide)) tail c.degrees.col
    (fun u => |prediction G (A ∩ marked x) u - z u|) ?_⟩
  simpa only [sq_abs] using fit

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
