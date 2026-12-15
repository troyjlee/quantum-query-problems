import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketRates

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# All query costs inside a dense bucket

The heavy-row test, repeated samples and energy estimation each fit the
same local quota. Together with pruning and the signed test these costs
are bounded by the single-bucket budget.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} {A B R T : Finset V}
variable {P m s t v U q ε : ℝ} {k L l : ℕ} {F F' : Bucket.Filter V} {x : V → Bool}

namespace Bucket

open Real

variable [DecidableRel G.Adj] {g a b Z η θ : ℝ}

theorem total_budget (hp : 128 ≤ P) (ht : 1 ≤ t) :
    ⌈P ^ 600 * t⌉₊ + (smallQuota P t + (smallQuota P t +
      (smallQuota P t + smallQuota P t))) ≤ quota P t := by
  have hp1 : 1 ≤ P := by linarith
  have ht' := zero_lt_one.trans_le ht
  have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1 (n := 2000)) ht
  have h₁ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ P ^ 600 * t)).le
  have h₂ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ P ^ 2000 * t)).le
  have h₃ : P ^ 600 * t ≤ P ^ 2000 * t := by gcongr; norm_num
  rw [← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ (Nat.le_ceil _)
  unfold smallQuota
  simp only [Nat.cast_add]
  calc
    _ ≤ 10 * P ^ 2000 * t := by linarith only [hh,h₁,h₂,h₃]
    _ ≤ P * P ^ 2000 * t := by gcongr; linarith
    _ = P ^ 2001 * t := by rw [pow_succ' P 2000]
    _ ≤ _ := by gcongr; norm_num

lemma energy_ratio (hp : 128 ≤ P) (he : 0 < η) (hθ : 0 < θ) :
    θ * ((2 * η / θ) ^ 2 * energy η θ P) / (energy η θ P / 104) ^ 2 ≤
      4 * P ^ 120 := by
  have hp1 : 1 ≤ P := by linarith
  have hp' := zero_lt_one.trans_le hp1
  have h104 : (104 : ℝ) ≤ P := by linarith
  calc
    _ = 4 * 104 ^ 2 / P ^ 430 := by unfold energy; field_simp; norm_num
    _ ≤ 4 * 104 ^ 2 := div_le_self (by norm_num) (one_le_pow₀ hp1)
    _ ≤ 4 * P ^ 2 := by gcongr
    _ ≤ _ := by gcongr; norm_num

namespace Frame

variable (c : Frame G A B F k P m s t g v U) (o : Overhead (Fintype.card V) P ε 400 L l)
include c o

theorem seed_budget :
    Seed.queries A.card B.card (marks A.card s P) (1 / s) (seedRate (A.card * s / t))
      (heavy P s (ActiveVolume.cost A.card B.card t)) l ≤ smallQuota P t := by
  have hp := o.pos
  have hs := c.dense.hs
  have ht := c.dense.ht
  have hz := c.cost_one
  have d := (c.dense.budget c.group).2
  have hb := (one_le_div c.dense.hb).mp d.floor
  refine repeat_bound o.large c.one ?_ ?_
    (seed_charge o.large ht c.dense.ha c.dense.hb hs c.dense.small hz d.count d.column hb)
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith [o.amp_le]
  unfold Seed.cost Seed.complementCost Seed.correctionCost
  positivity

theorem active_budget :
    (2 * Variance.repeats L l + 1) * Active.sampleBudget A.card (marks A.card s P)
      (sampleRate P (A.card * s / t)) (carried U P (ActiveVolume.cost A.card B.card t)) ≤
        smallQuota P t := by
  have hp := o.pos
  have hp1 := o.one
  have hs := c.dense.hs
  have ht := c.dense.ht
  have ha := c.dense.ha
  let Z := ActiveVolume.cost A.card B.card t
  have hz : 1 ≤ Z := c.cost_one
  have hu := c.positive
  let θ := A.card * s / t
  let R := marks A.card s P
  let ρ := sampleRate P θ
  have hθ : 0 < θ := c.theta_pos
  have hρ : 0 < ρ := by unfold ρ sampleRate; positivity
  have hR : 0 < R := by unfold R marks; positivity
  have hZ : Z * s ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,one_pow]
    exact (c.dense.budget c.group).2.bits
  have h1 : √(256 * ρ * A.card * (256 * ρ * R)) ≤ 256 * (P ^ 1401 * t) := by
    rw [show 256 * ρ * A.card * (256 * ρ * R) =
      (256 * ρ) ^ 2 * (A.card * R) by ring, sqrt_mul (by positivity),sqrt_sq (by positivity)]
    calc
      _ ≤ 256 * ρ * (P * θ * t) :=
        mul_le_mul_of_nonneg_left (sqrt_rows hp1 hs ht) (by positivity)
      _ = 256 * (P ^ 801 * t) := by unfold ρ sampleRate; field_simp
      _ ≤ _ := by gcongr; norm_num
  have h2 : 256 * ρ * R * carried U P Z ≤ 256 * (P ^ 1401 * t) := by
    calc
      _ ≤ 256 * ρ * R * (P ^ 600 * Z) :=
        mul_le_mul_of_nonneg_left (c.support_bound o.large) (by positivity)
      _ = 256 * (P ^ 1401 * t) * (Z * s) := by
        unfold R ρ sampleRate θ marks
        field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hZ
  refine repeat_bound (C := Active.charge (256 * ρ * A.card) (256 * ρ * R) (carried U P Z))
    o.large c.one ?_ ?_ ?_
  · unfold Variance.repeats
    push_cast
    linarith [o.levels,o.amp_le,o.one]
  · unfold Active.charge carried; positivity
  unfold Active.charge
  linarith only [h1,h2,show 0 ≤ P ^ 1401 * t by positivity]

theorem energy_budget :
    let η := ActiveVolume.tolerance A.card B.card m s t g
    let θ := A.card * s / t
    sharpEstimateBudget (Fintype.card V) A.card (marks A.card s P)
      ((2 * η / θ) ^ 2 * energy η θ P) (energy η θ P / 104) ε ≤ smallQuota P t := by
  have hp := o.pos
  have hp1 := o.one
  have ht := c.dense.ht
  have he := c.tol_pos
  have hθ := c.theta_pos
  have hg : 0 < energy (ActiveVolume.tolerance A.card B.card m s t g) (A.card * s / t) P := by
    unfold energy
    positivity
  have h5 : 500001 ≤ P ^ 3 :=
    (by norm_num : (500001 : ℝ) ≤ 128 ^ 3).trans (pow_le_pow_left₀ (by norm_num) o.large _)
  dsimp only
  rw [← Nat.cast_le (α := ℝ)]
  refine le_trans (estimate_le c.size o.one c.one o.error o.error_one
    (sqrt_rows o.one c.dense.hs ht) (by positivity) (by positivity)
    (energy_ratio o.large he hθ) o.log o.log_error) (le_trans ?_ (Nat.le_ceil _))
  calc
    _ ≤ P ^ 3 * P ^ 123 * t := by gcongr
    _ = P ^ 126 * t := by rw [← pow_add]
    _ ≤ _ := by gcongr; norm_num

end Frame

end Bucket

end
end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
