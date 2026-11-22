import QuantumQueryProblems.MinimumSTCut.Upper.AcquisitionBudget
import QuantumQueryProblems.MinimumSTCut.Upper.BucketSamplerBudget

set_option linter.style.header false

/-!
# Public budgets for a full weighted terminal-cut sweep

A sweep contains two times the ceiling binary logarithm of the vertex count
in ratio bands, and one ceiling logarithm in degree buckets per band. The
two probabilistic operations per cell are a physical sketch and a checked
acquisition. Each acquisition cap also reserves six future peeling queries
per accepted seed. These are numerical envelopes; they do not assume that
a sequence of successful buckets is an implemented sweep.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open MinimumCut QuantumQueryComplexity Spectral

/-- Positive envelope for the public binary logarithm, including tiny inputs. -/
def sweepLog (n : ℕ) : ℕ := bandCountBase n + 1

theorem sweepLog_pos (n : ℕ) : 0 < sweepLog n := Nat.succ_pos _

/-- Failure denominator per sketch, large enough to union bound over both primitives. -/
def sweepErrorDenom (n : ℕ) : ℕ := 12 * sweepLog n ^ 2

noncomputable def sweepEta (n : ℕ) : ℝ := (sweepErrorDenom n : ℝ)⁻¹

/-- Public checked-enumeration repetition count. -/
def sweepTries (n : ℕ) : ℕ := 4 + 2 * sweepLog n

theorem sweepTries_pos (n : ℕ) : 1 ≤ sweepTries n := by unfold sweepTries; omega

theorem sweepEta_pos (n : ℕ) : 0 < sweepEta n := by
  have h := sweepLog_pos n
  unfold sweepEta sweepErrorDenom
  positivity

theorem sweepEta_le_one (n : ℕ) : sweepEta n ≤ 1 := by
  have hD : 1 ≤ sweepErrorDenom n := Nat.mul_pos (by decide) (pow_pos (sweepLog_pos n) _)
  exact (inv_le_one₀ (by exact_mod_cast hD : 0 < (sweepErrorDenom n : ℝ))).2
    (by exact_mod_cast hD)

theorem sweepTries_error_le (n : ℕ) : (1 / 2 : ℝ) ^ sweepTries n ≤ sweepEta n := by
  let L := sweepLog n
  have hp : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have h : sweepErrorDenom n ≤ 2 ^ sweepTries n := by
    change 12 * L ^ 2 ≤ 2 ^ (4 + 2 * L)
    rw [pow_add, Nat.mul_comm 2 L, pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hp _)
  change (1 / 2 : ℝ) ^ sweepTries n ≤ (sweepErrorDenom n : ℝ)⁻¹
  rw [one_div, inv_pow]
  apply inv_le_of_inv_le₀ (sweepEta_pos n)
  simpa only [sweepEta, inv_inv] using
    (show (sweepErrorDenom n : ℝ) ≤ 2 ^ sweepTries n by exact_mod_cast h)

/-- Error per ratio band, after both lists of bucket calls. -/
noncomputable def sweepRoundError (n : ℕ) : ℝ :=
  (bandCountBase n : ℝ) * (sweepEta n + (1 / 2 : ℝ) ^ sweepTries n)

theorem sweepRoundError_nonneg (n : ℕ) : 0 ≤ sweepRoundError n := by
  have h := sweepEta_pos n
  unfold sweepRoundError
  positivity

/-- Sum of all conditional failure allowances, including acquisition and sketching. -/
theorem sweep_error_le_third (n : ℕ) :
    ((2 * bandCountBase n : ℕ) : ℝ) * sweepRoundError n ≤ 1 / 3 := by
  let b := bandCountBase n
  let L := sweepLog n
  have hb : (b : ℝ) ≤ L := by exact_mod_cast Nat.le_succ b
  have hL : 0 < (L : ℝ) := by exact_mod_cast sweepLog_pos n
  have hD : (sweepErrorDenom n : ℝ) = 12 * (L : ℝ) ^ 2 := by
    unfold sweepErrorDenom L; push_cast; rfl
  have hη : sweepEta n = (12 * (L : ℝ) ^ 2)⁻¹ := by rw [sweepEta, hD]
  have hsum : sweepEta n + (1 / 2 : ℝ) ^ sweepTries n ≤ 2 * sweepEta n := by
    linarith only [sweepTries_error_le n]
  unfold sweepRoundError
  push_cast
  change 2 * (b : ℝ) * ((b : ℝ) * (sweepEta n + (1 / 2 : ℝ) ^ sweepTries n)) ≤ _
  calc
    _ ≤ 2 * (L : ℝ) * ((L : ℝ) * (2 * sweepEta n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num))
        (mul_le_mul hb hsum (add_nonneg (sweepEta_pos n).le (by positivity)) hL.le)
        (by have := sweepEta_pos n; positivity) (by positivity)
    _ = 1 / 3 := by rw [hη]; field_simp; ring

theorem sweep_failure_sum_le_third (n : ℕ) :
    (∑ _j ∈ Finset.range (2 * bandCountBase n), sweepRoundError n) ≤ 1 / 3 := by
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using sweep_error_le_third n

/-- Literal padded-sketch and verified-acquisition-plus-peel-credit query budgets per cell. -/
noncomputable def sweepSketchBudget (n K : ℕ) : ℕ :=
  bucketSketchBudget n K (n ^ 2) (sweepEta n)

def sweepAcquisitionBudget (n K : ℕ) : ℕ :=
  294919 * sweepTries n * (69 * n * (K.sqrt + 1))

noncomputable def sweepBucketBudget (n K : ℕ) : ℕ :=
  sweepSketchBudget n K + sweepAcquisitionBudget n K

noncomputable def sweepBodyBudget (n K : ℕ) : ℕ :=
  (2 * bandCountBase n) * bandCountBase n * sweepBucketBudget n K

/-- One degree scan, then either an exact full read or the sweep body. -/
noncomputable def sweepQueryBudget (n m K : ℕ) : ℕ := n + min (2 * m) (sweepBodyBudget n K)

theorem sweepQueryBudget_le_denseRead (n m K : ℕ) : sweepQueryBudget n m K ≤ n + 2 * m :=
  Nat.add_le_add_left (min_le_left _ _) _

theorem sweepBucket_lt_size {n i : ℕ} (hi : i < bandCountBase n) : 2 ^ i < n :=
  (Nat.lt_clog_iff_pow_lt (by decide)).mp hi

/-- The actual physical sketch respects its share, uniformly in every prior transcript. -/
theorem sweep_physicalSketch_le {n L : ℕ} [NeZero L] {C : Type} [Fintype C] [DecidableEq C]
    (dec : C → ℚ) (z : Fin n) (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n)
    (B : EdgeBank (Fin n)) (old : Partition (Fin n)) (h K : ℕ) (hh : h ≤ K) :
    (physicalBucketSketch (L := L) dec z d hd B old h (bucketAccuracy K h : ℚ) (sweepEta n)).budget
      ≤ sweepSketchBudget n K :=
  physicalBucketSketch_budget_uniform dec z d hd B old h K hh (sweepEta_pos n)

/-- A bucket's enumeration and full six-credit reserve are paid together. -/
theorem sweep_acquisition_with_peel_le {n K N h : ℕ} (hn : 0 < n) (hslots : N ≤ 2 * n * h)
    (hmax : h ≤ n) (hK : 1 ≤ K) :
    let t := acquisitionCap n K N h
    4 * sweepTries n * MinimumCut.Upper.enumBudget N t + t + 6 * t ≤ sweepAcquisitionBudget n K :=
  acquisition_with_peel_budget n K N h _ hn hslots hmax hK (sweepTries_pos n)

/-- Finite ledger on the rectangular public schedule, independent of adaptation. -/
theorem sweep_sum_cost_le {n K : ℕ} (cost : ℕ → ℕ → ℕ)
    (hc : ∀ j < 2 * bandCountBase n, ∀ i < bandCountBase n, cost j i ≤ sweepBucketBudget n K) :
    (∑ j ∈ Finset.range (2 * bandCountBase n), ∑ i ∈ Finset.range (bandCountBase n), cost j i)
      ≤ sweepBodyBudget n K := by
  calc
    _ ≤ ∑ _j ∈ Finset.range (2 * bandCountBase n),
            ∑ _i ∈ Finset.range (bandCountBase n), sweepBucketBudget n K :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi =>
        hc j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi)
    _ = _ := by simp [sweepBodyBudget, Nat.mul_assoc]


private theorem sweep_samplerDepth_le (n : ℕ) : samplerDepth (n ^ 2) ≤ 2 * sweepLog n := by
  let b := bandCountBase n
  have hz : n ≤ 2 ^ b := Nat.le_pow_clog (by decide) n
  have hz2 : n ^ 2 ≤ 2 ^ (2 * b) := by
    rw [Nat.mul_comm 2 b, pow_mul]
    exact Nat.pow_le_pow_left hz 2
  have hlog := (Nat.log_le_clog 2 (n ^ 2)).trans (Nat.clog_le_of_le_pow hz2)
  change Nat.log 2 (n ^ 2) + 1 ≤ 2 * (b + 1)
  omega

private theorem sweep_invAllowance (n : ℕ) :
    ⌈(samplerAllowance (n ^ 2) (sweepEta n))⁻¹⌉₊ =
        36 * sweepLog n ^ 2 * samplerDepth (n ^ 2) := by
  have he : (samplerAllowance (n ^ 2) (sweepEta n))⁻¹ =
      ((36 * sweepLog n ^ 2 * samplerDepth (n ^ 2) : ℕ) : ℝ) := by
    simp only [samplerAllowance, sweepEta, sweepErrorDenom, inv_div, div_inv_eq_mul]
    push_cast
    ring
  rw [he, Nat.ceil_natCast]

private theorem sweep_invAllowance_le (n : ℕ) :
    ⌈(samplerAllowance (n ^ 2) (sweepEta n))⁻¹⌉₊ ≤ 72 * sweepLog n ^ 3 := by
  rw [sweep_invAllowance]
  calc
    _ ≤ (36 * sweepLog n ^ 2) * (2 * sweepLog n) := Nat.mul_le_mul_left _ (sweep_samplerDepth_le n)
    _ = _ := by ring

private theorem sweep_samplerMoment_le (n : ℕ) :
    samplerMoment n (n ^ 2) (sweepEta n) ≤ 11 * sweepLog n := by
  let L := sweepLog n
  let D := ⌈(samplerAllowance (n ^ 2) (sweepEta n))⁻¹⌉₊
  have hl : 1 ≤ L := sweepLog_pos n
  have hLT : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have hd : D ≤ 2 ^ (7 + 3 * L) := by
    apply (sweep_invAllowance_le n).trans
    rw [pow_add, Nat.mul_comm 3 L, pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hLT _)
  have hn' : n ≤ 2 ^ (7 + 3 * L) := by
    apply (Nat.le_pow_clog (by decide : 1 < 2) n).trans
    apply Nat.pow_le_pow_right (by decide)
    change bandCountBase n ≤ 7 + 3 * (bandCountBase n + 1)
    omega
  have hp := Nat.clog_le_of_le_pow (max_le hn' hd)
  change Nat.clog 2 (max n D) + 1 ≤ 11 * L
  omega

private theorem sweep_sqrt_factor_le (n : ℕ) :
    (bucketSamplerFactor n (n ^ 2) (sweepEta n)).sqrt + 1 ≤ 131073 * sweepLog n ^ 2 := by
  let L := sweepLog n
  have hl : 1 ≤ L := sweepLog_pos n
  have h34 : L ^ 3 ≤ L ^ 4 := Nat.pow_le_pow_right hl (by decide)
  have h4 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L hl
  have h2 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hl
  have hp := sweep_samplerMoment_le n
  have hD := sweep_invAllowance_le n
  have hF : bucketSamplerFactor n (n ^ 2) (sweepEta n) ≤ (131072 * L ^ 2) ^ 2 := by
    unfold bucketSamplerFactor
    dsimp only
    calc
      _ ≤ 9437184 * (11 * L) * (72 * L ^ 3) + 72 * L ^ 3 + 1 := by
        apply Nat.add_le_add_right
        exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hD) hD
      _ ≤ 9437184 * (11 * L) * (72 * L ^ 3) + 72 * L ^ 4 + L ^ 4 :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 72 h34) _) h4
      _ = 7474249801 * L ^ 4 := by ring
      _ ≤ 17179869184 * L ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have hs := Nat.sqrt_le_sqrt hF
  rw [Nat.sqrt_eq'] at hs
  change _ ≤ 131073 * L ^ 2
  omega

private theorem sweepSketchBudget_poly {n : ℕ} (hn : 0 < n) (K : ℕ) :
    sweepSketchBudget n K ≤ 5102490353840 * (n * (K.sqrt + 1) * sweepLog n ^ 4) := by
  let L := sweepLog n
  let X := n * (K.sqrt + 1)
  let U := bucketSamplerFactor n (n ^ 2) (sweepEta n)
  have hl : 1 ≤ L := sweepLog_pos n
  have hx : 1 ≤ X := Nat.mul_pos hn (Nat.succ_pos _)
  have hXL : 1 ≤ X * L ^ 2 := Nat.mul_pos hx (pow_pos hl 2)
  have hinner : 3 * n * (K.sqrt + 1) * (U.sqrt + 1) + 1 ≤ 393220 * (X * L ^ 2) := by
    calc
      _ = (3 * X) * (U.sqrt + 1) + 1 := by unfold X; ring
      _ ≤ (3 * X) * (131073 * L ^ 2) + X * L ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (sweep_sqrt_factor_le n)) hXL
      _ = _ := by ring
  unfold sweepSketchBudget bucketSketchBudget
  calc
    _ ≤ 2 * ((2 * L) * (294913 * (11 * L) * (393220 * (X * L ^ 2)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (sweep_samplerDepth_le n)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (sweep_samplerMoment_le n)) hinner))
    _ = _ := by unfold X L; ring

private theorem sweepAcquisitionBudget_poly (n K : ℕ) :
    sweepAcquisitionBudget n K ≤ 122096466 * (n * (K.sqrt + 1) * sweepLog n ^ 4) := by
  let L := sweepLog n
  have hl : 1 ≤ L := sweepLog_pos n
  have ht : sweepTries n ≤ 6 * L := by change 4 + 2 * L ≤ _; omega
  have h4 : L ≤ L ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hl (show 1 ≤ 4 by decide)
  unfold sweepAcquisitionBudget
  calc
    _ ≤ 294919 * (6 * L ^ 4) * (69 * n * (K.sqrt + 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left 6 h4)))
    _ = _ := by unfold L; ring

/-- One cell, including the six future peel credits per candidate, costs a
constant times `n (⌊√K⌋+1) (1+⌈log₂ n⌉)⁴`. -/
theorem sweepBucketBudget_polylog {n : ℕ} (hn : 0 < n) (K : ℕ) :
    sweepBucketBudget n K ≤ 6000000000000 * (n * (K.sqrt + 1) * sweepLog n ^ 4) := by
  apply (Nat.add_le_add (sweepSketchBudget_poly hn K) (sweepAcquisitionBudget_poly n K)).trans
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by decide)

/-- All bands and all buckets add two logarithmic factors, independent of the weight alphabet. -/
theorem sweepBodyBudget_polylog {n : ℕ} (hn : 0 < n) (K : ℕ) :
    sweepBodyBudget n K ≤ 12000000000000 * (n * (K.sqrt + 1) * sweepLog n ^ 6) := by
  have hb : bandCountBase n ≤ sweepLog n := Nat.le_succ _
  unfold sweepBodyBudget
  calc
    _ ≤ (2 * sweepLog n) * sweepLog n * (6000000000000 * (n * (K.sqrt + 1) * sweepLog n ^ 4)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hb) (sweepBucketBudget_polylog hn K)
    _ = _ := by ring

/-- Public degree scan and the cheaper of the full read and the six-log sweep.
When the public cut upper bound is positive, the scale is exactly `n * Nat.sqrt K`. -/
theorem sweepQueryBudget_le_polylog {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) (m : ℕ) :
    sweepQueryBudget n m K ≤ n + min (2 * m) (24000000000000 * (n * K.sqrt * sweepLog n ^ 6)) := by
  have hroot : 1 ≤ K.sqrt := Nat.sqrt_pos.mpr hK
  have hs : K.sqrt + 1 ≤ 2 * K.sqrt := by omega
  apply Nat.add_le_add_left
  apply min_le_min_left
  apply (sweepBodyBudget_polylog hn K).trans
  calc
    _ ≤ 12000000000000 * (n * (2 * K.sqrt) * sweepLog n ^ 6) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs))
    _ = _ := by ring

/-- One run of the actual sketch plus the public ledger for verified acquisition,
including its peel credits. Every public degree index has height below `n`. -/
theorem sweep_physical_bucket_charge_le {n L K : ℕ} [NeZero L]
    {C : Type} [Fintype C] [DecidableEq C] (dec : C → ℚ) (z : Fin n)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) (B : EdgeBank (Fin n)) (old : Partition (Fin n))
    {i : ℕ} (hi : i < bandCountBase n) (hbig : n - 1 ≤ K) (hK : 1 ≤ K) :
    let h := 2 ^ i
    let N := Fintype.card (BucketSlot d h)
    let t := acquisitionCap n K N h
    (physicalBucketSketch (L := L) dec z d hd B old h (bucketAccuracy K h : ℚ) (sweepEta n)).budget
 + (4 * sweepTries n * MinimumCut.Upper.enumBudget N t + t + 6 * t) ≤ sweepBucketBudget n K := by
  dsimp only
  have hh := sweepBucket_lt_size hi
  apply Nat.add_le_add (sweep_physicalSketch_le dec z d hd B old _ K (by omega))
  exact sweep_acquisition_with_peel_le z.isLt.pos (bucketSlot_card_le d _) hh.le hK

/-- Real-weight form: a public integer cap up to `2nτ` gives the target
`n√(nτ)` before the six logarithms. -/
theorem sweepQueryBudget_le_weight_scale {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (m : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (hbig : (K : ℝ) ≤ 2 * (n : ℝ) * τ) :
    (sweepQueryBudget n m K : ℝ) ≤ (n : ℝ) + min (2 * (m : ℝ))
      (48000000000000 * (n : ℝ) * Real.sqrt ((n : ℝ) * τ) * (sweepLog n : ℝ) ^ 6) := by
  have hsq : (K.sqrt : ℝ) ^ 2 ≤ (K : ℝ) := by exact_mod_cast Nat.sqrt_le' K
  have hnt : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ
  have hr : (K.sqrt : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * τ) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).mp
    rw [mul_pow, Real.sq_sqrt hnt]
    nlinarith only [hsq, hbig, hnt]
  have hb : (sweepQueryBudget n m K : ℝ) ≤
      ((n + min (2 * m) (24000000000000 * (n * K.sqrt * sweepLog n ^ 6)) : ℕ) : ℝ) := by
    exact_mod_cast sweepQueryBudget_le_polylog hn hK m
  push_cast at hb
  apply hb.trans
  refine add_le_add le_rfl ?_
  apply min_le_min_left
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n))
    (pow_nonneg (Nat.cast_nonneg (sweepLog n) : 0 ≤ (sweepLog n : ℝ)) 6)
  linarith only [hp]

/-- The integer cap `n ⌈τ⌉` dominates `nτ`, is at least `n`, and is at most `2nτ`.
Thus the physical parameter and the real complexity comparison use the same public number. -/
theorem sweep_integer_weight_cap {τ : ℝ} (hτ : 1 ≤ τ) (n : ℕ) :
    n ≤ n * ⌈τ⌉₊ ∧ (n : ℝ) * τ ≤ (n * ⌈τ⌉₊ : ℕ) ∧ ((n * ⌈τ⌉₊ : ℕ) : ℝ) ≤ 2 * (n : ℝ) * τ := by
  have hc : 1 ≤ ⌈τ⌉₊ := by
    by_contra! he
    have hzero : ⌈τ⌉₊ = 0 := by omega
    have hupper := Nat.le_ceil τ
    rw [hzero, Nat.cast_zero] at hupper
    linarith
  refine ⟨Nat.le_mul_of_pos_right _ hc, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil τ) (Nat.cast_nonneg _)
  · rw [Nat.cast_mul]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ τ by linarith)
    have h2 : (⌈τ⌉₊ : ℝ) ≤ 2 * τ := by linarith
    simpa only [mul_left_comm, mul_assoc, mul_comm] using
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n : 0 ≤ (n : ℝ))

end QuantumQueryProblems.MinimumSTCut.Upper
