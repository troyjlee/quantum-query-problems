import QuantumQueryProblems.ImageSize.Lower.Correction

set_option linter.style.header false
set_option exponentiation.threshold 2048

/-! # Detecting a change with a symmetric set of integer nodes -/

namespace QuantumQueryProblems.ImageSize.Lower

open Real Finset

noncomputable section

variable {m k q h d : ℕ}

private theorem small_ratio (hm : 0 < m) (hq : 0 < q)
    (hu : k + 1 ≤ 32 * q) (hh : h ≤ 2 * (k + 1))
    (hd : (d : ℝ) ≤ √((m : ℝ) * (k + 1)) / 2 ^ 299) :
    tailRatio d m q h ≤ 1 / 2 ^ 540 := by
  have hu' : (k : ℝ) + 1 ≤ 32 * q := by exact_mod_cast hu
  have hh' : (h : ℝ) ≤ 2 * (k + 1 : ℝ) := by exact_mod_cast hh
  have hd' := pow_le_pow_left₀ (by positivity) hd 2
  rw [div_pow, sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hd'
  have hhq : ((k : ℝ) + 1) * h ≤ (32 * (q : ℝ)) * (2 * (32 * q)) :=
    mul_le_mul hu' (hh'.trans (by linarith)) (by positivity) (by positivity)
  have hprod := mul_le_mul_of_nonneg_left hhq (Nat.cast_nonneg (α := ℝ) m)
  unfold tailRatio
  field_simp
  linarith only [hprod, mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) h),
    show (0 : ℝ) ≤ m * (q : ℝ) ^ 2 by positivity]

private theorem ratio_le_half : (1 : ℝ) / 2 ^ 540 ≤ 1 / 2 := by
  exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by decide))

private theorem small_tail (hu : k + 1 ≤ 32 * q) :
    (2 : ℝ) * 132 ^ k * ((1 / 2 ^ 540) ^ q / (1 - 1 / 2 ^ 540)) ≤ 1 / 1000 := by
  have hb : (2 : ℝ) ^ 16 * 132 ^ k ≤ (2 ^ 540 : ℝ) ^ q := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 132)
        (by norm_num : (132 : ℝ) ≤ 2 ^ 8) k) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_pow, one_pow, ← mul_div_assoc, ← mul_div_assoc,
    div_le_iff₀ (by linarith [ratio_le_half]), div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left ratio_le_half 1) (by norm_num)) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num))
  linarith only [show (0 : ℝ) ≤ 132 ^ k by positivity]

private theorem separation {nodes : Finset ℕ} {a : ℕ} {g : ℕ → Bool}
    (hm : 2 ^ 50 * (k + 1) ≤ m) (hu : k + 1 ≤ 32 * q)
    (hn : ∀ h ∈ nodes, k / 2 ≤ h ∧ h ≤ 2 * (k + 1))
    (hw : (∑ h ∈ nodes, |dualWeight nodes k h|) ≤ 3)
    (hw' : (∑ h ∈ nodes, |dualWeight nodes k h| *
      Real.exp (((h : ℝ) - k) ^ 2 / (1024 * (k + 1 : ℝ)))) ≤ 8)
    (hc : 1 / 4 ≤ |∑ h ∈ nodes, dualWeight nodes k h * QuantumQueryComplexity.bit (g (a + h))|) :
    ∑ h ∈ nodes, |dualWeight nodes k h| *
        (correctionBudget m k (k / 2) h + 2 * 132 ^ k * ((1 / 2 ^ 540) ^ q / (1 - 1 / 2 ^ 540))) <
      |∑ h ∈ nodes, dualWeight nodes k h * QuantumQueryComplexity.bit (g (a + h))| := by
  refine lt_of_lt_of_le ?_ hc
  refine lt_of_le_of_lt (sum_le_sum fun h hh => mul_le_mul_of_nonneg_left
    (add_le_add (correction_weighted hm (hn h hh).2) (small_tail hu)) (abs_nonneg _)) ?_
  simp_rw [mul_add (|dualWeight nodes k _|), ← mul_assoc (|dualWeight nodes k _|),
    mul_right_comm (|dualWeight nodes k _|) (1 / 1000 : ℝ)]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  linarith only [hw, hw']

/-- A profile lower bound from integer nodes around a shifted change. The
weighted mass bound absorbs the nonuniform correction errors. -/
theorem profile_from_nodes {N R a l L D b : ℕ} {nodes : Finset ℕ} {g : ℕ → Bool}
    (hR : R = m + (l + a) + 1) (hL : L + l < N)
    (hm : 2 ^ 50 * (k + 1) ≤ m)
    (hb : 0 < b) (hsize : 448 * m + 5280 * b ≤ L)
    (hd : (3 ^ 16 * D) * (528 * b) ≤ L)
    (hc : ((3 ^ 16 * D / (b + 1) : ℕ) : ℝ) ≤ √((m : ℝ) * (k + 1)) / 2 ^ 299)
    (hq : 0 < q) (hu : k + 1 ≤ 32 * q) (hcard : q + 1 ≤ nodes.card)
    (hn : ∀ h ∈ nodes, k / 2 ≤ h ∧ h ≤ 2 * (k + 1))
    (hw : (∑ h ∈ nodes, |dualWeight nodes k h|) ≤ 3)
    (hw' : (∑ h ∈ nodes, |dualWeight nodes k h| *
      Real.exp (((h : ℝ) - k) ^ 2 / (1024 * (k + 1 : ℝ)))) ≤ 8)
    (hcorr : 1 / 4 ≤
      |∑ h ∈ nodes, dualWeight nodes k h * QuantumQueryComplexity.bit (g (a + h))|) :
    D < approxDegree N R g (1 / 3) := by
  have hm' : 3 * (k + 1) ≤ m := by omega
  have hq' : q + 1 ≤ 2 * (k + 1) + 1 := by
    rw [← card_range (2 * (k + 1) + 1)]
    exact hcard.trans (card_le_card (fun h hh => mem_range.mpr (Nat.lt_succ_of_le (hn h hh).2)))
  let t : ℝ := 1 / (132 * b)
  have ht : 0 < t := by unfold t; positivity
  have he : 132 * t * b = 1 := by unfold t; field_simp
  have hK : 4 ≤ t * ((528 * b : ℕ) : ℝ) := by
    push_cast
    linarith only [he]
  have hs : (m : ℝ) * (2 * t * 224) ≤ t * L - 40 := by
    have hs' : 448 * (m : ℝ) + 5280 * b ≤ L := by exact_mod_cast hsize
    linarith only [he, mul_le_mul_of_nonneg_left hs' ht.le]
  exact finite_lower _ nodes hR hL hd (by positivity) hb ht he.le hK hs
    (by omega : k / 2 ≤ k) hcard hq (by omega) (fun h hh =>
      ⟨(hn h hh).1, (hn h hh).2.trans (by omega)⟩)
    (by positivity : 0 ≤ (1 : ℝ) / 2 ^ 540) (by linarith [ratio_le_half])
    (fun h hh => small_ratio (by omega) hq hu (hn h hh).2 hc)
    (separation hm hu hn hw hw' hcorr)

end
end QuantumQueryProblems.ImageSize.Lower
