import QuantumQueryProblems.MinimumSTCut.Upper.BucketAccuracy
import QuantumQueryProblems.MinimumSTCut.Upper.PhysicalSketch

set_option linter.style.header false

/-! Public product certificates for the spectral degree-bucket scale. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper

open Spectral QuantumQueryComplexity MinimumCut

/-- The degree-dependent accuracy offsets the number of physical slots. -/
theorem bucketSketch_product (n K h N : ℕ)
    (hslots : N ≤ 2 * n * h) (hh : h ≤ K) :
    N * n * bucketAccuracyDenom K h ^ 2 ≤ (3 * n * (K.sqrt + 1)) ^ 2 := by
  have hden := bucketAccuracyDenom_sq_le K h
  calc
    _ ≤ (2 * n * h) * n * bucketAccuracyDenom K h ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hslots)
    _ = (2 * n ^ 2) * (h * bucketAccuracyDenom K h ^ 2) := by ring
    _ ≤ (2 * n ^ 2) * (2 * (K + h)) := Nat.mul_le_mul_left _ hden
    _ ≤ (2 * n ^ 2) * (2 * (K + K)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hh _))
    _ = 8 * n ^ 2 * K := by ring
    _ ≤ 9 * n ^ 2 * ((K.sqrt + 1) ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.lt_succ_sqrt' _).le
    _ = _ := by ring

/-- Factor out the accuracy and dimension from the literal tuned sampler cap. -/
noncomputable def bucketSamplerFactor (n N : ℕ) (η : ℝ) : ℕ :=
  let D := ⌈(samplerAllowance N η)⁻¹⌉₊
  9437184 * samplerMoment n N η * D + D + 1

theorem bucketSamplerFactor_pos (n N : ℕ) (η : ℝ) :
    0 < bucketSamplerFactor n N η := by
  unfold bucketSamplerFactor
  exact Nat.succ_pos _

private theorem ceil_bucketSampleCap_le (n K h N : ℕ) (η : ℝ)
    (hn : 0 < n) :
    ⌈(9 * (64 * (samplerMoment n N η : ℝ) / ((bucketAccuracy K h : ℚ) : ℝ) ^ 2) *
      (n : ℝ) + 1) / samplerAllowance N η⌉₊ + 1 ≤
      bucketSamplerFactor n N η * (n * bucketAccuracyDenom K h ^ 2) := by
  let δ := samplerAllowance N η
  let D := ⌈δ⁻¹⌉₊
  let p := samplerMoment n N η
  let m := bucketAccuracyDenom K h
  have hm : (0 : ℝ) < m := by exact_mod_cast bucketAccuracyDenom_pos K h
  have hε : ((bucketAccuracy K h : ℚ) : ℝ) = (1 / 128 : ℝ) / (m : ℝ) := by
    unfold bucketAccuracy sweepAccuracy m
    rw [Rat.cast_div, Rat.cast_div]
    norm_num
  have heq : 9 * (64 * (p : ℝ) / (((bucketAccuracy K h : ℚ) : ℝ) ^ 2)) *
      (n : ℝ) + 1 = (9437184 * (p : ℝ) * ((n : ℝ) * (m : ℝ) ^ 2) + 1) := by
    rw [hε]
    field_simp
    ring
  have hmN : 1 ≤ n * m ^ 2 :=
    Nat.mul_pos hn (pow_pos (bucketAccuracyDenom_pos K h) _)
  rw [heq]
  change ⌈(9437184 * (p : ℝ) * ((n : ℝ) * (m : ℝ) ^ 2) + 1) / δ⌉₊ + 1 ≤ _
  have hc : ⌈(9437184 * (p : ℝ) * ((n : ℝ) * (m : ℝ) ^ 2) + 1) / δ⌉₊ ≤
      (9437184 * p * (n * m ^ 2) + 1) * D := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hD : D + 1 ≤ (D + 1) * (n * m ^ 2) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (D + 1) hmN
  refine (Nat.add_le_add_right hc 1).trans ?_
  change (9437184 * p * (n * m ^ 2) + 1) * D + 1 ≤
    (9437184 * p * D + D + 1) * (n * m ^ 2)
  calc
    _ = (9437184 * p * D) * (n * m ^ 2) + (D + 1) := by ring
    _ ≤ (9437184 * p * D) * (n * m ^ 2) + (D + 1) * (n * m ^ 2) :=
      Nat.add_le_add_left hD _
    _ = _ := by ring

theorem bucketTunedSamplerQueryBound_le (n K h N : ℕ) (η : ℝ)
    (hn : 0 < n) (hh : h ≤ K) (hslots : N ≤ 2 * n * h) :
    tunedSamplerQueryBound n N (bucketAccuracy K h : ℚ) η ≤
      samplerDepth N * (294913 * samplerMoment n N η *
        (3 * n * (K.sqrt + 1) * ((bucketSamplerFactor n N η).sqrt + 1) + 1)) := by
  let B := 3 * n * (K.sqrt + 1)
  let U := bucketSamplerFactor n N η
  let T := ⌈(9 * (64 * (samplerMoment n N η : ℝ) / ((bucketAccuracy K h : ℚ) : ℝ) ^ 2) *
      (n : ℝ) + 1) / samplerAllowance N η⌉₊ + 1
  have hTU : T ≤ U * (n * bucketAccuracyDenom K h ^ 2) :=
    ceil_bucketSampleCap_le n K h N η hn
  have hprod : N * T ≤ (B * (U.sqrt + 1)) ^ 2 := by
    calc
      _ ≤ N * (U * (n * bucketAccuracyDenom K h ^ 2)) := Nat.mul_le_mul_left _ hTU
      _ = (N * n * bucketAccuracyDenom K h ^ 2) * U := by ring
      _ ≤ B ^ 2 * ((U.sqrt + 1) ^ 2) :=
        Nat.mul_le_mul (bucketSketch_product n K h N hslots hh) (Nat.lt_succ_sqrt' _).le
      _ = _ := by ring
  have hsqrt : (N * T).sqrt ≤ B * (U.sqrt + 1) := by
    by_contra! h
    have hlt : (B * (U.sqrt + 1)) ^ 2 < (N * T).sqrt ^ 2 := by
      simpa only [pow_two] using Nat.mul_self_lt_mul_self h
    exact (not_lt_of_ge hprod) (hlt.trans_le (Nat.sqrt_le' _))
  have hp := samplerMoment_pos n N η
  have hp' : 1 ≤ 294913 * samplerMoment n N η :=
    Nat.mul_pos (by decide) hp
  have hB : n ≤ B * (U.sqrt + 1) := by
    have ha : 0 < 3 * (K.sqrt + 1) * (U.sqrt + 1) := by positivity
    calc
      _ = n * 1 := by simp
      _ ≤ n * (3 * (K.sqrt + 1) * (U.sqrt + 1)) := Nat.mul_le_mul_left _ ha
      _ = _ := by unfold B; ring
  have hbase : max 1 n ≤ 294913 * samplerMoment n N η * (B * (U.sqrt + 1) + 1) := by
    rw [max_eq_right hn]
    have hbig := Nat.mul_le_mul hp' (hB.trans (Nat.le_succ _))
    simpa only [Nat.one_mul] using hbig
  unfold tunedSamplerQueryBound
  apply Nat.mul_le_mul_left
  apply max_le hbase
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hsqrt 1)

/-- One integer cost envelope for each bucket, including address recoding. -/
noncomputable def bucketSketchBudget (n K N : ℕ) (η : ℝ) : ℕ :=
  2 * (samplerDepth N * (294913 * samplerMoment n N η *
    (3 * n * (K.sqrt + 1) * ((bucketSamplerFactor n N η).sqrt + 1) + 1)))

theorem bucketSketchBudget_mono (n K : ℕ) {N N' : ℕ} (hNN : N ≤ N')
    {η : ℝ} (hη : 0 < η) :
    bucketSketchBudget n K N η ≤ bucketSketchBudget n K N' η := by
  have hdepth : samplerDepth N ≤ samplerDepth N' :=
    Nat.succ_le_succ (Nat.log_mono_right hNN)
  have hD : ⌈(samplerAllowance N η)⁻¹⌉₊ ≤ ⌈(samplerAllowance N' η)⁻¹⌉₊ := by
    apply Nat.ceil_mono
    simp only [samplerAllowance, inv_div]
    have hd : (samplerDepth N : ℝ) ≤ samplerDepth N' := by exact_mod_cast hdepth
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hη.le
  have hp : samplerMoment n N η ≤ samplerMoment n N' η :=
    Nat.succ_le_succ (Nat.clog_mono_right 2 (max_le_max_left n hD))
  have hf : bucketSamplerFactor n N η ≤ bucketSamplerFactor n N' η := by
    unfold bucketSamplerFactor
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hD) hD) _
  unfold bucketSketchBudget
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul hdepth
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hp)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt hf) _)) _

theorem bucketSlot_card_le_square {n : ℕ} (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) (h : ℕ) :
    Fintype.card (BucketSlot d h) ≤ n ^ 2 := by
  have hb : Function.Injective (fun a : BucketSlot d h => (bucketToArraySlot d hd a).val) :=
    Subtype.val_injective.comp (bucketToArraySlot_injective d hd h)
  simpa [pow_two] using Fintype.card_le_of_injective _ hb

/-- Audited one-bucket physical cost, uniform over public degree transcripts. -/
theorem physicalBucketSketch_budget_uniform {n L : ℕ} [NeZero L]
    {C : Type} [Fintype C] [DecidableEq C] (dec : C → ℚ) (z : Fin n)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) (B : EdgeBank (Fin n))
    (old : Partition (Fin n)) (h K : ℕ) (hh : h ≤ K) {η : ℝ} (hη : 0 < η) :
    (physicalBucketSketch (L := L) dec z d hd B old h (bucketAccuracy K h : ℚ) η).budget ≤
      bucketSketchBudget n K (n ^ 2) η := by
  let N := Fintype.card (BucketSlot d h)
  have hp : (0 : ℝ) < (bucketAccuracy K h : ℚ) := by exact_mod_cast bucketAccuracy_pos K h
  have hhalf : ((bucketAccuracy K h : ℚ) : ℝ) ≤ 1 / 2 := by
    have hs : (128 : ℚ) * bucketAccuracy K h ≤ 1 := by
      have h := bucketAccuracy_le K h
      norm_num [sweepAccuracy] at h
      linarith
    have hr : (128 : ℝ) * (bucketAccuracy K h : ℚ) ≤ 1 := by exact_mod_cast hs
    linarith
  have hbase := physicalBucketSketch_budget (L := L) dec z d hd B old h hp hhalf hη
  apply hbase.trans
  apply le_trans _ (bucketSketchBudget_mono n K (bucketSlot_card_le_square d hd h) hη)
  unfold bucketSketchBudget
  apply Nat.mul_le_mul_left
  exact (min_le_right N _).trans
    (bucketTunedSamplerQueryBound_le n K h N η z.isLt.pos hh (bucketSlot_card_le d h))

end QuantumQueryProblems.MinimumSTCut.Upper
