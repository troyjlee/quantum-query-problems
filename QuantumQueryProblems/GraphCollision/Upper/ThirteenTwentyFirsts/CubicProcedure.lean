import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.CubicConfig

set_option linter.style.header false

/-!
# Query cost of the two-estimate cubic procedure

The rate boosts hit both sample-size factors. They cost one power of the
boost in queries. Simultaneous medians cost one additional logarithm.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {a b m s q t P e ε R : ℝ} {k L l : ℕ}

theorem Scale.sample_budget (sc : Scale a b m s q t) (hp : 1 ≤ P)
    (ht : 1 ≤ t) (hR : 1 ≤ R) :
    (samplingBudget a (rowCap a s P) (R / (a * s / t)) : ℝ) ≤ 10 ^ 7 * P * R * t := by
  have id := sc.sampling
  obtain ⟨ha,hb,hm,hs,_,ht',_⟩ := sc
  let ρ := R / (a * s / t)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hroot : Real.sqrt (256 * ρ * a * (256 * ρ * rowCap a s P)) ≤
      256 * P * R * t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    calc
      _ = 256 ^ 2 * P * R ^ 2 * (a * (a * s ^ 2) / (a * s / t) ^ 2) := by
        unfold ρ rowCap
        ring
      _ ≤ 256 ^ 2 * P ^ 2 * R ^ 2 * t ^ 2 := by
        rw [id]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_self_pow₀ hp (by decide)) (by positivity))
          (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp hR) ht
  unfold samplingBudget enumerateBudget
  refine (Nat.floor_le (by positivity)).trans ?_
  unfold ρ at hroot
  linarith only [h1,hroot]

def estimatorQuota (P t : ℝ) := ⌈P ^ 2500 * t⌉₊

omit [Fintype V] [DecidableEq V] in
theorem estimator_budget {n : ℕ} (o : Overhead n P ε 400 L l)
    (sc : Scale a b m s q t) (ht : 1 ≤ t) (z : V → ℝ) (J : V → Finset V) :
    (estimator a b m s t P e z J).totalCost P t L l ≤ estimatorQuota P t := by
  have hp := o.pos
  have h1 := o.one
  have h2 : ((2 * repeats L l + 1 : ℕ) : ℝ) ≤ 10 * P := by
    unfold repeats
    push_cast
    linarith [o.amp_le,o.levels]
  have h3 : (⌈100000 * P ^ 13 * t⌉₊ : ℝ) ≤ 100001 * P ^ 13 * t := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    linarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1 (n := 13)) ht]
  have h4 := sc.sample_budget h1 ht (one_le_pow₀ h1 (n := 2470))
  have h5 := o.amp_le
  have h6 : P ^ 14 * t ≤ P ^ 2472 * t :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by decide)) (by positivity)
  have h7 : (10 : ℝ) ^ 9 ≤ P ^ 28 := (by norm_num : (10 : ℝ) ^ 9 ≤ 128 ^ 28).trans
    (pow_le_pow_left₀ (by norm_num) o.large 28)
  rw [← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ (Nat.le_ceil _)
  simp only [Model.totalCost,Model.cost,Model.rate,estimator,scaledBudget,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  push_cast at h2
  calc
    _ ≤ 10 * P * (10 ^ 7 * P * P ^ 2470 * t) + 10 * P * (10 ^ 7 * P * P ^ 2470 * t) +
        4 * P * (100001 * P ^ 13 * t) := by gcongr
    _ ≤ 10 ^ 9 * (P ^ 2472 * t) := by linarith only [h6,show 0 ≤ P ^ 14 * t by positivity]
    _ ≤ P ^ 28 * (P ^ 2472 * t) := by gcongr
    _ = _ := by rw [← mul_assoc,← pow_add]

open Classical in
theorem Context.cubic_estimator (c : Context G A B k P m s q t)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hk : 2470 ≤ k)
    (hc : Cubic (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e
      (cubicTolerance A.card B.card m s t)) (he : 0 < e)
    {z : V → ℝ} (hz : ∀ u ∈ B, 0 ≤ z u ∧ z u ≤ P ^ 405 * (s ^ 2 * (m / B.card)) ∧
      z u ≤ A.card * s / t)
    (tail : Tail B (rowCodegree G) (boundary A.card B.card m s t e) (P ^ 810)
      (m / B.card * (m / t ^ 2)) ((m / B.card) ^ 2 * s ^ 2 * (m / t ^ 2) ^ 3))
    (J : V → Finset V) :
    Procedure (estimatorQuota P t) (ε + ε + ε)
      (fun x => Thin G A B x ∧ ((A ∩ marked x).card : ℝ) ≤ rowCap A.card s P ∧
        (¬HasCollision G x → (estimator A.card B.card m s t P e z J).Frozen G A x ∧
          ∑ u ∈ B, (prediction G (A ∩ marked x) u - z u) ^ 2 ≤
            rowCap A.card s P * e / (P ^ 815) ^ 2))
      (Finish G A (P ^ 815) (s ^ 2 * m / P ^ 10)) := by
  have d := c.estimator_valid hc he o.large hk hz tail J
  have hp := o.one
  have h1 : 4 * P ^ 815 ≤ P ^ 820 := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith [o.large] : (4 : ℝ) ≤ P)
      (by positivity : 0 ≤ P ^ 815)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hp (by decide)
  have h2 : 7 * P ^ 41 ≤ P ^ 820 := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith [o.large] : (7 : ℝ) ≤ P)
      (by positivity : 0 ≤ P ^ 41)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hp (by decide)
  have hθ := (one_le_pow₀ hp).trans (c.large_theta hk hp)
  have run := d.signed o c.scale c.one c.cols hθ h1 h2 rfl rfl rfl c.degrees.col
  refine run.weaken ?_ (fun _ _ _ => id) (estimator_budget o c.scale c.one z J) le_rfl
  exact fun _ hx => ⟨hx.1,hx.2.1,fun hn =>
    c.accuracy_of_fit hc hp tail (hx.2.2 hn).1 (hx.2.2 hn).2⟩

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
