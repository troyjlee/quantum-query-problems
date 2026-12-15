import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Piece

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Bounding the quantum cost of the piece lemma

The powers of the overhead parameter are deliberately loose. The dependence on
the target budget t is linear, uniformly in all densities and degrees.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


variable {a b n l J : ℕ} {P W m s q t σ ε R θ δ v η : ℝ}

theorem sqrt_rows (hp : 1 ≤ P) (hs : 0 < s) (ht : 0 < t) :
    Real.sqrt (a * (a * (P * s ^ 2))) ≤ P * (a * s / t) * t := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ = P * (a * s) ^ 2 := by ring
    _ ≤ P ^ 2 * (a * s) ^ 2 := by gcongr; exact le_self_pow₀ hp (by decide)
    _ = _ := by field_simp

theorem estimate_le (ha : (a : ℝ) ≤ t ^ 2) (hp : 1 ≤ P) (ht : 1 ≤ t)
    (he : 0 < ε) (he1 : ε ≤ 1)
    (hR : Real.sqrt (a * R) ≤ P * θ * t) (hv : 0 < v) (hδ : 0 < δ)
    (hv' : θ * v / δ ^ 2 ≤ 4 * P ^ 120)
    (hn : 1 + Real.log (n + 1) ≤ P) (hl : 1 + Real.log (1 / ε) ≤ P) :
    (sharpEstimateBudget n a R v δ ε : ℝ) ≤ 500001 * P ^ 123 * t := by
  have hp' := zero_lt_one.trans_le hp
  have ht' := zero_lt_one.trans_le ht
  have h1 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((le_div_iff₀ he).mpr (by simpa using he1))
  have h3 : Real.sqrt a ≤ P ^ 121 * t := by
    refine le_trans (Real.sqrt_le_iff.mpr ⟨ht'.le,ha⟩) ?_
    exact le_mul_of_one_le_left ht'.le (one_le_pow₀ hp)
  have h4 : Real.sqrt (a * R) * v / δ ^ 2 ≤ 4 * P ^ 121 * t := by
    calc
      _ ≤ P * θ * t * v / δ ^ 2 := by gcongr
      _ = (θ * v / δ ^ 2) * (P * t) := by ring
      _ ≤ 4 * P ^ 120 * (P * t) := by gcongr
      _ = _ := by ring
  unfold sharpEstimateBudget
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  calc
    _ ≤ 10 ^ 5 * (P ^ 121 * t + 4 * P ^ 121 * t) * P * P + P ^ 123 * t := by
      have h5 : 1 ≤ P ^ 123 * t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) ht
      gcongr
    _ = _ := by ring

theorem Scale.signed_row_bound (h : Scale a b m s q t σ) (hp : 0 < P) :
    a * (P * s ^ 2) * (P * (m / b)) /
      (1 / (a * s / t) * (s ^ 2 * m / b / P ^ 12) ^ 2) ≤ (P ^ 13 * t) ^ 2 := by
  have ha := h.ha
  have hb := h.hb
  have hs := h.hs
  have hm := h.hm
  have ht := h.ht
  convert mul_le_mul_of_nonneg_left h.signed_row (show 0 ≤ P ^ 26 by positivity)
    using 1 <;> field_simp

theorem Scale.signed_error_bound (h : Scale a b m s q t σ) (hp : 1 ≤ P) :
    a * s / t * errorCap a (P * s ^ 2) (signedTolerance a b m s t / P ^ 60) /
      (s ^ 2 * m / b / P ^ 12) ^ 2 ≤ 104 * t ^ 2 := by
  have ha := h.ha
  have hb := h.hb
  have hs := h.hs
  have hm := h.hm
  have ht := h.ht
  have hp' := zero_lt_one.trans_le hp
  unfold errorCap signedTolerance
  field_simp
  linarith [one_le_pow₀ hp (n := 35)]

theorem Scale.signed_cost_bound (h : Scale a b m s q t σ) (hp : 1 ≤ P)
    (ha : (a : ℝ) ≤ t ^ 2) (hb : (b : ℝ) ≤ t ^ 2) :
    signedCost a b (a * (P * s ^ 2)) (P * (m / b)) (s ^ 2 * m / b / P ^ 12)
      (a * s / t) (errorCap a (P * s ^ 2) (signedTolerance a b m s t / P ^ 60)) (1 / (a * s / t))
        ≤ 36 * P ^ 13 * t := by
  have ha' := h.ha
  have hs := h.hs
  have ht := h.ht
  have hp' := zero_lt_one.trans_le hp
  have h1 : 2 * (1 / (a * s / t)) * Real.sqrt (a * (a * (P * s ^ 2))) ≤ 2 * P * t := by
    refine (mul_le_mul_of_nonneg_left (sqrt_rows hp hs ht) (by positivity)).trans ?_
    field_simp
    exact le_rfl
  have h2 := Real.sqrt_le_iff.mpr ⟨ht.le,ha⟩
  have h3 := Real.sqrt_le_iff.mpr ⟨by positivity,h.signed_row_bound hp'⟩
  have h4 : Real.sqrt (9 * (b + a * s / t *
      errorCap a (P * s ^ 2) (signedTolerance a b m s t / P ^ 60) /
      (s ^ 2 * m / b / P ^ 12) ^ 2)) ≤ 32 * t := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [h.signed_error_bound hp]⟩
  unfold signedCost
  have hp1 := mul_le_mul_of_nonneg_right (le_self_pow₀ hp (show 13 ≠ 0 by decide)) ht.le
  have hp2 := le_mul_of_one_le_left ht.le (one_le_pow₀ hp (n := 13))
  linarith

/-- Both choices of precision have cost at most a polynomial in P times t. -/
theorem reductionBudget_le (h : Scale a b m s q t σ) (hp : 128 ≤ P) (ht : 1 ≤ t)
    (ha : (a : ℝ) ≤ t ^ 2) (hb : (b : ℝ) ≤ t ^ 2) (he : 0 < ε) (he1 : ε ≤ 1)
    (hn : 1 + Real.log (n + 1) ≤ P) (hl : 1 + Real.log (1 / ε) ≤ P) (hl' : (l : ℝ) ≤ P)
    (hθ : θ = a * s / t) (hη : η = tolerance a b m s q t) :
    (reductionBudget n a b (P * s ^ 2) (η / θ) (η ^ 2 / θ) (η / P ^ 60)
      (P * (m / b)) (s ^ 2 * m / b / P ^ 12) θ (1 / θ) ε l (readHigh a b m s q t) : ℝ) ≤
      3000000 * P ^ 123 * t := by
  have hp1 : 1 ≤ P := by linarith
  have hp' := zero_lt_one.trans_le hp1
  have ha' := h.ha
  have hs := h.hs
  have ht' := h.ht
  have he' : 0 < η := hη.symm ▸ h.tol_pos
  have hθ' : 0 < θ := by rw [hθ]; positivity
  have hr : Real.sqrt (a * (a * (P * s ^ 2))) ≤ P * θ * t := by
    rw [hθ]
    exact sqrt_rows hp1 hs ht'
  have h1 : θ * ((η / θ) ^ 2 * (η ^ 2 / θ)) / (η ^ 2 / θ / 104) ^ 2 ≤ 4 * P ^ 120 := by
    field_simp
    have := le_self_pow₀ hp1 (show 120 ≠ 0 by decide)
    have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 128 by norm_num) hp 2
    linarith [pow_le_pow_right₀ hp1 (show 2 ≤ 120 by decide)]
  have h2 : θ * (4 * (η ^ 2 / θ)) / (η / P ^ 60) ^ 2 ≤ 4 * P ^ 120 := by
    field_simp
    exact le_rfl
  have ha1 := estimate_le ha hp1 ht he he1 hr (by positivity) (by positivity) h1 hn hl
  have ha2 := estimate_le ha hp1 ht he he1 hr (by positivity) (by positivity) h2 hn hl
  unfold reductionBudget
  push_cast
  split
  next hcase =>
    rw [readHigh,decide_eq_true_eq] at hcase
    have hη' : η = signedTolerance a b m s t := hη.trans (max_eq_right hcase.le)
    have h3 : (signedTestBudget a b (a * (P * s ^ 2)) (P * (m / b))
        (s ^ 2 * m / b / P ^ 12) θ (errorCap a (P * s ^ 2) (η / P ^ 60)) (1 / θ) : ℝ) ≤
        8192 * (37 * P ^ 13 * t) := by
      unfold signedTestBudget
      refine (Nat.floor_le (by unfold signedCost; positivity)).trans ?_
      rw [hη',hθ]
      have h0 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1 (n := 13)) ht
      linarith [h.signed_cost_bound hp1 ha hb]
    have h4 : 4 * P * (8192 * (37 * P ^ 13 * t)) ≤ 1300000 * P ^ 123 * t := by
      calc
        _ = 1212416 * P ^ 14 * t := by ring
        _ ≤ _ := by gcongr <;> norm_num
    refine le_trans (add_le_add ha1 (add_le_add ha2
      (mul_le_mul (mul_le_mul_of_nonneg_left hl' (by norm_num : (0 : ℝ) ≤ 4))
        h3 (by positivity) (by positivity)))) ?_
    linarith [show 0 ≤ P ^ 123 * t by positivity]
  next =>
    linarith [show 0 ≤ P ^ 123 * t by positivity]

theorem pieceBudget_le (h : Scale a b m s q t σ) (hp : 128 ≤ P) (ht : 1 ≤ t)
    (ha : (a : ℝ) ≤ t ^ 2) (hb : (b : ℝ) ≤ t ^ 2) (he : 0 < ε) (he1 : ε ≤ 1)
    (hn : 1 + Real.log (n + 1) ≤ P) (hl : 1 + Real.log (1 / ε) ≤ P) (hl' : (l : ℝ) ≤ P) :
    (pieceBudget n a b P m s q t ε J l : ℝ) ≤ 10 ^ 23 * P ^ (J + 123) * t := by
  have hp1 : 1 ≤ P := by linarith
  have hp' := zero_lt_one.trans_le hp1
  have ht' := zero_lt_one.trans_le ht
  unfold pieceBudget
  dsimp only
  rw [Nat.cast_add]
  refine le_trans (add_le_add (Nat.floor_le (by positivity))
    (reductionBudget_le h hp ht ha hb he he1 hn hl hl' rfl rfl)) ?_
  calc
    _ ≤ 10 ^ 22 * P * P ^ (J + 7) * t + 3000000 * P ^ (J + 123) * t := by
      gcongr
      omega
    _ = 10 ^ 22 * P ^ (J + 8) * t + 3000000 * P ^ (J + 123) * t := by ring
    _ ≤ 10 ^ 22 * P ^ (J + 123) * t + 3000000 * P ^ (J + 123) * t := by gcongr; omega
    _ ≤ _ := by linarith [show 0 ≤ P ^ (J + 123) * t by positivity]

/-- The normalized cost at a rectangular query target. -/
theorem piece_rectangular {X Y : ℝ} {k : ℕ}
    (h : Scale a b m s q t σ) (hp : 128 ≤ P) (ht : 1 ≤ t)
    (ha : (a : ℝ) ≤ t ^ 2) (hb : (b : ℝ) ≤ t ^ 2) (he : 0 < ε) (he1 : ε ≤ 1)
    (hn : 1 + Real.log (n + 1) ≤ P) (hl : 1 + Real.log (1 / ε) ≤ P) (hl' : (l : ℝ) ≤ P)
    (ht' : t = P ^ k * rectCost X Y) :
    (pieceBudget n a b P m s q t ε J l : ℝ) ≤
      10 ^ 23 * P ^ (J + 123 + k) * (X ^ ((3 : ℝ) / 8) * Y ^ ((1 : ℝ) / 4)) := by
  refine (pieceBudget_le h hp ht ha hb he he1 hn hl hl').trans (le_of_eq ?_)
  rw [ht',rectCost,pow_add P (J + 123)]
  ring

/-- In the balanced case the full adaptive piece routine has the exponent 5/8. -/
theorem piece_balanced {X : ℝ} {k : ℕ}
    (h : Scale a b m s q t σ) (hp : 128 ≤ P) (ht : 1 ≤ t)
    (ha : (a : ℝ) ≤ t ^ 2) (hb : (b : ℝ) ≤ t ^ 2) (he : 0 < ε) (he1 : ε ≤ 1)
    (hn : 1 + Real.log (n + 1) ≤ P) (hl : 1 + Real.log (1 / ε) ≤ P) (hl' : (l : ℝ) ≤ P)
    (hx : 0 ≤ X) (ht' : t = P ^ k * rectCost X X) :
    (pieceBudget n a b P m s q t ε J l : ℝ) ≤
      10 ^ 23 * P ^ (J + 123 + k) * X ^ ((5 : ℝ) / 8) := by
  rw [← rectCost_balanced hx]
  exact piece_rectangular h hp ht ha hb he he1 hn hl hl' ht'

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
