import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketSchedule
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.PieceCost

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Costs of the two sampling rates

For both rates we charge enumeration at the original marked-row cap.
In the second sample the support length is paid only once per sampled mark.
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

theorem repeat_bound {n : ℕ} {C : ℝ} (hp : 128 ≤ P) (ht : 1 ≤ t)
    (hn : (n : ℝ) ≤ 10 * P) (hc : 0 ≤ C) (h : C ≤ 1000 * (P ^ 1401 * t)) :
    n * ⌊8192 * (1 + C)⌋₊ ≤ smallQuota P t := by
  have hp1 : 1 ≤ P := by linarith
  have ht' := zero_lt_one.trans_le ht
  have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1 (n := 1401)) ht
  have hf := Nat.floor_le (by positivity : 0 ≤ 8192 * (1 + C))
  have hf' : (⌊8192 * (1 + C)⌋₊ : ℝ) ≤ 10 ^ 7 * (P ^ 1401 * t) := by
    linarith only [hf,h,hh]
  have h8 : 10 ^ 8 ≤ P ^ 4 :=
    (by norm_num : (10 : ℝ) ^ 8 ≤ 128 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hp 4)
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  refine le_trans ?_ (Nat.le_ceil _)
  calc
    _ ≤ 10 * P * (10 ^ 7 * (P ^ 1401 * t)) := by gcongr
    _ = 10 ^ 8 * P ^ 1402 * t := by ring
    _ ≤ P ^ 4 * P ^ 1402 * t := by gcongr
    _ = P ^ 1406 * t := by rw [← pow_add]
    _ ≤ _ := by gcongr; norm_num

lemma seed_charge (hp : 128 ≤ P) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < s) (hs' : s ≤ 1) (hz : 1 ≤ Z)
    (hza : Z ^ 2 * a ≤ t ^ 2) (hcol : a * b * s ^ 2 * Z ≤ t ^ 3) (hb' : b ≤ t ^ 2) :
    Seed.cost a b (marks a s P) (1 / s) (seedRate (a * s / t)) (heavy P s Z) ≤
      1000 * (P ^ 1401 * t) := by
  have hp1 : 1 ≤ P := by linarith
  have hp0 : 0 < P := by linarith
  have hz0 : 0 < Z := by linarith
  have hat : a ≤ t ^ 2 := (le_mul_of_one_le_left ha.le (one_le_pow₀ hz)).trans hza
  have root {x : ℝ} (hx : x ≤ P ^ 120 * t ^ 2) : √x ≤ P ^ 1401 * t := by
    refine sqrt_le_iff.mpr ⟨by positivity,hx.trans ?_⟩
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 (by decide)) (by positivity)
  let R := marks a s P
  let ρ := seedRate (a * s / t)
  have h1 : √(a * (ρ ^ 2 * R)) ≤ P ^ 1401 * t := by
    apply root
    rw [show a * (ρ ^ 2 * R) = P * t ^ 2 by unfold R ρ marks seedRate; field_simp]
    gcongr; exact le_self_pow₀ hp1 (by decide)
  have h2 : √(R * (1 / s) * (ρ ^ 2 * R * (1 / s))) ≤ P ^ 1401 * t := by
    apply root
    rw [show R * (1 / s) * (ρ ^ 2 * R * (1 / s)) = P ^ 2 * t ^ 2 by
      unfold R ρ marks seedRate; field_simp]
    gcongr; norm_num
  have h3 : √(a * 1) ≤ P ^ 1401 * t := by
    apply root
    rw [mul_one]
    exact hat.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hp1))
  have h4 : √(R * (1 / s) * (1 * (1 / s))) ≤ P ^ 1401 * t := by
    apply root
    rw [show R * (1 / s) * (1 * (1 / s)) = P * a by unfold R marks; field_simp]
    gcongr; exact le_self_pow₀ hp1 (by decide)
  have h5 : √(R * (1 / s) * (1 / heavy P s Z)) ≤ P ^ 1401 * t := by
    apply root
    have hx : s ^ 2 ≤ Z := (pow_le_one₀ hs.le hs').trans hz
    calc
      _ = P ^ 111 * (s ^ 2 * Z * a) := by unfold R marks heavy; field_simp
      _ ≤ P ^ 120 * (Z * Z * a) := by gcongr; norm_num
      _ ≤ _ := by rw [← sq]; gcongr
  have h6 : √(b * (1 + 1 / (ρ * heavy P s Z))) ≤ P ^ 1401 * t := by
    apply root
    have hP : 1 + P ^ 110 ≤ P ^ 120 := by
      have hl : 2 * P ^ 110 ≤ P ^ 111 := by rw [pow_succ' P 110]; gcongr; linarith
      linarith only [one_le_pow₀ hp1 (n := 110), hl,
        pow_le_pow_right₀ hp1 (show 111 ≤ 120 by decide)]
    calc
      _ = b + P ^ 110 * (a * b * s ^ 2 * Z / t) := by
        unfold ρ seedRate heavy; field_simp
      _ ≤ t ^ 2 + P ^ 110 * (t ^ 3 / t) := by gcongr
      _ = (1 + P ^ 110) * t ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  unfold Seed.cost Seed.complementCost Seed.correctionCost
  change √(a * (ρ ^ 2 * R)) + √(a * (ρ ^ 2 * R)) + √(R * (1 / s) * (ρ ^ 2 * R * (1 / s))) +
    (√(a * 1) + √(R * (1 / s) * (1 * (1 / s)))) +
    (√(R * (1 / s) * (1 / heavy P s Z)) + √(b * (1 + 1 / (ρ * heavy P s Z)))) ≤ _
  linarith only [h1,h2,h3,h4,h5,h6,show 0 ≤ P ^ 1401 * t by positivity]

end Bucket

end
end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
