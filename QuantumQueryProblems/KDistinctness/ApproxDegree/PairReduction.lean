import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QuantumQueryProblems.KDistinctness.ApproxDegree.Lists
import QuantumQueryProblems.KDistinctness.ApproxDegree.PairAverages
import QuantumQueryProblems.KDistinctness.ApproxDegree.PairEstimate

set_option linter.style.header false

/-! # Element distinctness on lists

Average over positions and labels, then complete the random multiplicities
with fresh singletons. The same reduction handles a promise that every
multiplicity is at most B.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

variable {R N b B n d : ℕ} {ε M : ℝ}

private theorem mean_error (hN : 2 ≤ N) (hR : N ≤ R) {t : ℕ} (ht : t ≤ 1)
    {p : (Fin N → Fin R) → ℝ} {c : ℝ} (h : ∀ y, pairCount y = t → |p y - c| ≤ ε) :
    |meanOnPairs t p - c| ≤ ε := by
  have := pairClass_nonempty hN hR ht
  exact average_error fun y => h _ y.property

/-- The finite slope bound on the original lists requires only a magnitude
bound up to multiplicity b+1. The gap is between two uniform means. -/
theorem pair_gap_bound (hN : 2 ≤ N) (hR : N ≤ R) (hn : 8 * n ≤ N)
    (hd : d * (4 * (b + 1)) ≤ N) {p : (Fin N → Fin R) → ℝ}
    (hp : Low ind d p) (hM : 0 < M) (hb : ∀ y, (∀ a, counts y a ≤ b + 1) → |p y| ≤ M) :
    (n : ℝ) * b * |meanOnPairs 1 p - meanOnPairs 0 p| ≤ 8 * M * (d : ℝ)^2 := by
  obtain ⟨f, hf, hv, hf'⟩ := reduce_pair_means n hN hR (by omega) hp hb
  exact pair_estimate hn hd hf hM hf' hv

/-- Choose the smaller of B-1 and the integer part of the cube root of N.
The two estimates correspond to the slope bound and the case where d is
already too large for extrapolation. -/
private theorem pair_scale (hN : 2 ≤ N) (hB : 2 ≤ B) :
    let L := min ((N : ℝ) ^ (2 / 3 : ℝ)) (√((N : ℝ) * B))
    ∃ b : ℕ, b + 1 ≤ B ∧ L ^ 2 ≤ 2 * (N : ℝ) * b ∧
      L * (4 * ((b : ℝ) + 1)) ≤ 8 * N := by
  intro L
  let r := (N : ℝ) ^ (1 / 3 : ℝ)
  have hr : 1 ≤ r := one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have hr2 : r ^ 2 = (N : ℝ) ^ (2 / 3 : ℝ) := by
    unfold r
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have hr3 : r ^ 3 = (N : ℝ) := by
    unfold r
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  let b := min (B - 1) ⌊r⌋₊
  have hl : L ≤ r ^ 2 := (min_le_left _ _).trans hr2.ge
  have hl' : 0 ≤ L := by unfold L; positivity
  have hb : (b : ℝ) ≤ r :=
    (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (by linarith))
  refine ⟨b, by unfold b; omega, ?_, ?_⟩
  · by_cases h : B - 1 ≤ ⌊r⌋₊
    · have hb' : (B : ℝ) ≤ 2 * b := by
        exact_mod_cast (show B ≤ 2 * b by unfold b; omega)
      calc
        L ^ 2 ≤ √((N : ℝ) * B) ^ 2 := by gcongr; exact min_le_right ..
        _ = (N : ℝ) * B := sq_sqrt (by positivity)
        _ ≤ (N : ℝ) * (2 * b) := by gcongr
        _ = _ := by ring
    · have hb' : r ≤ 2 * b := by
        have h1 : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff r).mpr hr
        rw [show b = ⌊r⌋₊ by unfold b; omega]
        linarith [Nat.lt_floor_add_one r]
      calc
        L ^ 2 ≤ (r ^ 2) ^ 2 := by gcongr
        _ = r ^ 3 * r := by ring
        _ = (N : ℝ) * r := by rw [hr3]
        _ ≤ (N : ℝ) * (2 * b) := by gcongr
        _ = _ := by ring
  · calc
      _ ≤ r ^ 2 * (4 * (r + r)) := by gcongr
      _ = 8 * r ^ 3 := by ring
      _ = _ := by rw [hr3]

/-- A bounded test needs large degree even if it only separates the means
on injections and lists with a single duplicate. -/
theorem gap_pair_capped (hN : 2 ≤ N) (hR : N ≤ R) (hB : 2 ≤ B)
    {p : (Fin N → Fin R) → ℝ} (hp : Low ind d p) (hM : 0 < M)
    (hb : ∀ y, (∀ a, counts y a ≤ B) → |p y| ≤ M) :
    √(|meanOnPairs 1 p - meanOnPairs 0 p| / M) / 16 *
      min ((N : ℝ) ^ (2 / 3 : ℝ)) (√((N : ℝ) * B)) ≤ d := by
  by_cases hd₀ : d = 0
  · obtain ⟨f, hf, hv, _⟩ := reduce_pair_means 1 hN hR (by omega) hp hb
    have h := low_zero_eq hf hd₀ (fun _ => 1) (fun _ => 2)
    rw [hv.1 _ (by simp), hv.2 _ (by simp)] at h
    simp [h]
  let D := |meanOnPairs 1 p - meanOnPairs 0 p|
  let L := min ((N : ℝ) ^ (2 / 3 : ℝ)) (√((N : ℝ) * B))
  have hL : 0 ≤ L := by unfold L; positivity
  have hD : 0 ≤ D := abs_nonneg _
  have small (h : L ≤ 8 * (d : ℝ)) : √(D / M) / 16 * L ≤ d := by
    have hm (t : ℕ) (ht : t ≤ 1) : |meanOnPairs t p| ≤ M := by
      rw [← sub_zero (meanOnPairs _ _)]
      apply mean_error hN hR ht
      intro y hy
      rw [sub_zero]
      exact hb y fun i => (counts_le_two (hy.le.trans ht) i).trans hB
    have hu : √(D / M) ≤ 2 := by
      refine sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hM).mpr ?_⟩
      exact (abs_sub ..).trans ((add_le_add (hm 1 le_rfl) (hm 0 (by decide))).trans (by linarith))
    linarith only [mul_le_mul_of_nonneg_right hu hL, h]
  by_cases hn : 8 ≤ N
  case neg =>
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hl : L ≤ N := (min_le_left ..).trans (rpow_le_self_of_one_le h1 (by norm_num))
    apply small
    exact hl.trans (by exact_mod_cast (show N ≤ 8 * d by omega))
  obtain ⟨b, hb', h₂, h₃⟩ := pair_scale hN hB
  change L ^ 2 ≤ 2 * (N : ℝ) * b at h₂
  change L * _ ≤ _ at h₃
  by_cases hd : d * (4 * (b + 1)) ≤ N
  · let n := N / 8
    have hs := pair_gap_bound hN hR (by unfold n; omega : 8 * n ≤ N) hd hp hM
      (fun y hy => hb y fun i => (hy i).trans hb')
    have hsize : (N : ℝ) ≤ 16 * n := by
      exact_mod_cast (show N ≤ 16 * n by unfold n; omega)
    have hsq : L ^ 2 * D ≤ 256 * M * (d : ℝ)^2 := calc
      _ ≤ 2 * (N : ℝ) * b * D := by gcongr
      _ ≤ 2 * (16 * (n : ℝ)) * b * D := by gcongr
      _ = 32 * (n * (b : ℝ) * D) := by ring
      _ ≤ 32 * (8 * M * (d : ℝ)^2) := by gcongr
      _ = _ := by ring
    apply (sq_le_sq₀ (by positivity : 0 ≤ √(D / M) / 16 * L) (Nat.cast_nonneg d)).mp
    rw [mul_pow, div_pow, sq_sqrt (by positivity)]
    field_simp
    linarith only [hsq]
  · have hd' : (N : ℝ) ≤ d * (4 * ((b : ℝ) + 1)) := by
      exact_mod_cast (le_of_not_ge hd)
    apply small
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (N : ℝ))
    linarith only [mul_le_mul_of_nonneg_left hd' hL,
      mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg d)]

/-- The signed bound on lists whose labels have multiplicity at most B. -/
theorem signed_pair_capped (hN : 2 ≤ N) (hR : N ≤ R) (hB : 2 ≤ B)
    (he : 0 ≤ ε) (he' : ε < 1) {p : (Fin N → Fin R) → ℝ} (hp : Low ind d p)
    (ha : ∀ y, (∀ a, freq y a ≤ (B : ℝ)) → |p y - signK 2 y| ≤ ε) :
    √(1 - ε) / 16 * min ((N : ℝ) ^ (2 / 3 : ℝ)) (√((N : ℝ) * B)) ≤ d := by
  have hM : 0 < 1 + ε := by positivity
  have h (y) (hy : ∀ a, counts y a ≤ B) : |p y - signK 2 y| ≤ ε :=
    ha y (fun a => by rw [freq_counts]; exact Nat.cast_le.mpr (hy a))
  have hb (y) (hy : ∀ a, counts y a ≤ B) : |p y| ≤ 1 + ε := by
    have hh := h y hy
    rw [signK_eq] at hh
    split at hh <;> rw [abs_le] at hh ⊢ <;> constructor <;> linarith
  have hm (t : ℕ) (ht : t ≤ 1) : |meanOnPairs t p - (if t = 0 then 1 else -1)| ≤ ε := by
    apply mean_error hN hR ht
    intro y hy
    have hs : (∀ a, #{i | y i = a} < 2) ↔ t = 0 := (pairCount_zero_iff y).symm.trans (by rw [hy])
    simpa only [signK_eq, hs] using h y (fun i => (counts_le_two (hy.le.trans ht) i).trans hB)
  have hg : 1 - ε ≤ |meanOnPairs 1 p - meanOnPairs 0 p| / (1 + ε) := by
    have hU := hm 0 (by decide)
    have hV := hm 1 le_rfl
    norm_num at hU hV
    apply (le_div_iff₀ hM).mpr
    nlinarith [(abs_le.mp hU).1, (abs_le.mp hV).2, neg_le_abs (meanOnPairs 1 p - meanOnPairs 0 p)]
  refine le_trans ?_ (gap_pair_capped hN hR hB hp hM hb)
  gcongr

/-- Setting the cap to the full list length gives the unrestricted bound. -/
theorem signed_pair (hN : 2 ≤ N) (hR : N ≤ R) (he : 0 ≤ ε) (he' : ε < 1)
    {p : (Fin N → Fin R) → ℝ} (hp : Low ind d p) (ha : ∀ y, |p y - signK 2 y| ≤ ε) :
    √(1 - ε) / 16 * (N : ℝ) ^ (2 / 3 : ℝ) ≤ d := by
  have h := signed_pair_capped hN hR hN he he' hp (fun y _ => ha y)
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rwa [sqrt_mul_self (by positivity), min_eq_left (rpow_le_self_of_one_le h1 (by norm_num))] at h

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
