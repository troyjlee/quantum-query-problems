import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# The cost of a subset stage

CLM, Theorem 4.2 and Lemma 4.1. A subset stage selects a `k`-subset `A` of an `m`-element universe
`U` (`2 ≤ k`, `2k ≤ m`). A positive witness has two marked elements that must end up in `A`; its
flow is spread evenly over the `P = C(m − 2, k − 2)` starting `(k − 2)`-subsets avoiding both, then
adds the first marked element, then the second, then runs the continuation of the resulting
`k`-subset. Every block of the stage carries the factor `4/P` on its conductance. The four kinds of
blocks number

| stage | blocks `T` | `T/P` at most |
| --- | --- | --- |
| setup | `C(m, k − 2)` | `4` |
| first addition | `C(m, k − 2)(m − k + 2)` | `2m` |
| second addition | `C(m, k − 1)(m − k + 1)` | `2m²/k` |
| continuation | `C(m, k)` | `2(m/k)²` |

(`choose_setup_le`, `choose_add1_le`, `choose_add2_le`, `choose_cont_le`). For a fixed negative
input, setup blocks of cost at most `S²`, update blocks of cost at most `T²` and continuation
costs `H(A) ≥ 0` give a stage cost at most `16 [S² + (m/k)² (k T² + E_{|A| = k} H(A))]`
(`subsetStage_le`). The mean over `A` stays inside: bounding `H(A)` by its worst case here would
lose the saving of the sampling bound.
-/

namespace QuantumQueryProblems.Triangle.Upper

open Finset

section Ratios

/-- Core identity: `C(j+d+2, j)(d+2)(d+1) = C(j+d, j)(j+d+2)(j+d+1)`. -/
private theorem choose_core (j d : ℕ) :
    (j + d + 2).choose j * (d + 2) * (d + 1) = (j + d).choose j * (j + d + 2) * (j + d + 1) := by
  have h1 := Nat.choose_mul_succ_eq (j + d + 1) j
  have h2 := Nat.choose_mul_succ_eq (j + d) j
  rw [show j + d + 1 + 1 - j = d + 2 by omega, show j + d + 1 + 1 = j + d + 2 by omega] at h1
  rw [show j + d + 1 - j = d + 1 by omega] at h2
  calc (j + d + 2).choose j * (d + 2) * (d + 1)
      = (j + d + 1).choose j * (j + d + 2) * (d + 1) := by rw [h1]
    _ = (j + d + 2) * ((j + d + 1).choose j * (d + 1)) := by ring
    _ = (j + d + 2) * ((j + d).choose j * (j + d + 1)) := by rw [h2]
    _ = _ := by ring

/-- `C(j+d+2, j+2)(j+2)(j+1) = C(j+d+2, j)(d+2)(d+1)`. -/
private theorem choose_core' (j d : ℕ) :
    (j + d + 2).choose (j + 2) * (j + 2) * (j + 1) = (j + d + 2).choose j * (d + 2) * (d + 1) := by
  have h1 := Nat.choose_succ_right_eq (j + d + 2) (j + 1)
  have h2 := Nat.choose_succ_right_eq (j + d + 2) j
  rw [show j + d + 2 - (j + 1) = d + 1 by omega] at h1
  rw [show j + d + 2 - j = d + 2 by omega] at h2
  calc (j + d + 2).choose (j + 2) * (j + 2) * (j + 1)
      = (j + d + 2).choose (j + 1) * (d + 1) * (j + 1) := by rw [h1]
    _ = (j + d + 2).choose (j + 1) * (j + 1) * (d + 1) := by ring
    _ = _ := by rw [h2]

variable {m k : ℕ}

/-- Setup blocks: `C(m, k − 2) ≤ 4 C(m − 2, k − 2)`. -/
theorem choose_setup_le (hk : 2 ≤ k) (hkm : 2 * k ≤ m) :
    m.choose (k - 2) ≤ 4 * (m - 2).choose (k - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = j + d + 2 := ⟨m - j - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hc := choose_core j d
  have hpos : 0 < (d + 2) * (d + 1) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [← mul_assoc, hc]
  have ha : j + d + 2 ≤ 2 * (d + 2) := by omega
  have hb : j + d + 1 ≤ 2 * (d + 1) := by omega
  calc (j + d).choose j * (j + d + 2) * (j + d + 1)
      ≤ (j + d).choose j * (2 * (d + 2)) * (2 * (d + 1)) := by gcongr
    _ = _ := by ring

/-- First additions: `C(m, k − 2)(m − k + 2) ≤ 2m C(m − 2, k − 2)`. -/
theorem choose_add1_le (hk : 2 ≤ k) (hkm : 2 * k ≤ m) :
    m.choose (k - 2) * (m - (k - 2)) ≤ 2 * m * (m - 2).choose (k - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = j + d + 2 := ⟨m - j - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show j + d + 2 - j = d + 2 by omega]
  have hc := choose_core j d
  refine Nat.le_of_mul_le_mul_right (c := d + 1) ?_ (by positivity)
  rw [hc]
  have hb : j + d + 1 ≤ 2 * (d + 1) := by omega
  calc (j + d).choose j * (j + d + 2) * (j + d + 1)
      ≤ (j + d).choose j * (j + d + 2) * (2 * (d + 1)) := by gcongr
    _ = _ := by ring

/-- `k² C(m, k) ≤ 2m² C(m − 2, k − 2)`, stated early for `choose_add2_le`. -/
private theorem choose_cont_aux (hk : 2 ≤ k) (hkm : 2 * k ≤ m) :
    k ^ 2 * m.choose k ≤ 2 * m ^ 2 * (m - 2).choose (k - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = j + d + 2 := ⟨m - j - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hc : (j + d + 2).choose (j + 2) * (j + 2) * (j + 1)
      = (j + d).choose j * (j + d + 2) * (j + d + 1) := (choose_core' j d).trans (choose_core j d)
  refine Nat.le_of_mul_le_mul_right (c := j + 1) ?_ (by positivity)
  have hb : (j + 2) * (j + d + 1) ≤ 2 * (j + d + 2) * (j + 1) := by nlinarith
  calc (j + 2) ^ 2 * (j + d + 2).choose (j + 2) * (j + 1)
      = (j + 2) * ((j + d + 2).choose (j + 2) * (j + 2) * (j + 1)) := by ring
    _ = (j + 2) * ((j + d).choose j * (j + d + 2) * (j + d + 1)) := by rw [hc]
    _ = (j + d).choose j * (j + d + 2) * ((j + 2) * (j + d + 1)) := by ring
    _ ≤ (j + d).choose j * (j + d + 2) * (2 * (j + d + 2) * (j + 1)) := by gcongr
    _ = _ := by ring

/-- Second additions: `k C(m, k − 1)(m − k + 1) ≤ 2m² C(m − 2, k − 2)`. -/
theorem choose_add2_le (hk : 2 ≤ k) (hkm : 2 * k ≤ m) :
    k * (m.choose (k - 1) * (m - (k - 1))) ≤ 2 * m ^ 2 * (m - 2).choose (k - 2) := by
  have h := Nat.choose_succ_right_eq m (k - 1)
  rw [show k - 1 + 1 = k by omega] at h
  rw [← h]
  calc k * (m.choose k * k) = k ^ 2 * m.choose k := by ring
    _ ≤ _ := choose_cont_aux hk hkm

/-- Continuations: `k² C(m, k) ≤ 2m² C(m − 2, k − 2)`. -/
theorem choose_cont_le (hk : 2 ≤ k) (hkm : 2 * k ≤ m) :
    k ^ 2 * m.choose k ≤ 2 * m ^ 2 * (m - 2).choose (k - 2) :=
  choose_cont_aux hk hkm

end Ratios

/-- A double sum over the `j`-subsets `A` of `U` and the elements outside `A`, of terms bounded
by `B`. -/
private theorem sum_powersetCard_sdiff_le {α : Type} [DecidableEq α] (U : Finset α) (j : ℕ)
    (c : Finset α → α → ℝ) (B : ℝ) (h : ∀ A ∈ U.powersetCard j, ∀ v ∈ U \ A, c A v ≤ B) :
    ∑ A ∈ U.powersetCard j, ∑ v ∈ U \ A, c A v
      ≤ ((#U).choose j * (#U - j) : ℕ) * B := by
  calc ∑ A ∈ U.powersetCard j, ∑ v ∈ U \ A, c A v
      ≤ ∑ A ∈ U.powersetCard j, ((#U - j : ℕ) : ℝ) * B := by
        refine Finset.sum_le_sum fun A hA => ?_
        obtain ⟨hAU, hAc⟩ := Finset.mem_powersetCard.1 hA
        calc ∑ v ∈ U \ A, c A v ≤ ∑ v ∈ U \ A, B := Finset.sum_le_sum (h A hA)
          _ = _ := by rw [Finset.sum_const, Finset.card_sdiff_of_subset hAU, hAc, nsmul_eq_mul]
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; push_cast; ring

/-- **The cost of a subset stage** (CLM, Theorem 4.2). With the factor `4/P`,
`P = C(|U| − 2, k − 2)`, on every block: setup blocks indexed by the `(k − 2)`-subsets of `U`, of
cost at most `S²`; first additions indexed by a `(k − 2)`-subset and an element outside it, and
second additions indexed by a `(k − 1)`-subset and an element outside it, of cost at most `T²`;
continuations indexed by the `k`-subsets, of cost `H A ≥ 0`. The total is at most
`16 [S² + (|U|/k)² (k T² + E_A H A)]`, the mean over the `k`-subsets `A` of `U`. -/
theorem subsetStage_le {α : Type} [DecidableEq α] (U : Finset α) {k : ℕ} (hk : 2 ≤ k)
    (hkU : 2 * k ≤ #U) {S T : ℝ} (cS : Finset α → ℝ) (c1 c2 : Finset α → α → ℝ)
    (H : Finset α → ℝ)
    (hS : ∀ A ∈ U.powersetCard (k - 2), cS A ≤ S ^ 2)
    (h1 : ∀ A ∈ U.powersetCard (k - 2), ∀ v ∈ U \ A, c1 A v ≤ T ^ 2)
    (h2 : ∀ A ∈ U.powersetCard (k - 1), ∀ v ∈ U \ A, c2 A v ≤ T ^ 2)
    (hH : ∀ A ∈ U.powersetCard k, 0 ≤ H A) :
    4 / ((#U - 2).choose (k - 2) : ℝ) *
        (∑ A ∈ U.powersetCard (k - 2), cS A
          + ∑ A ∈ U.powersetCard (k - 2), ∑ v ∈ U \ A, c1 A v
          + ∑ A ∈ U.powersetCard (k - 1), ∑ v ∈ U \ A, c2 A v
          + ∑ A ∈ U.powersetCard k, H A)
      ≤ 16 * (S ^ 2 + ((#U : ℝ) / k) ^ 2 *
          (k * T ^ 2 + (∑ A ∈ U.powersetCard k, H A) / ((#U).choose k : ℝ))) := by
  have hP : (0 : ℝ) < ((#U - 2).choose (k - 2) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hCpos : (0 : ℝ) < ((#U).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkmR : (k : ℝ) ≤ #U := by exact_mod_cast (show k ≤ #U by omega)
  -- the four ratio bounds, cast to `ℝ`
  have r0 : ((#U).choose (k - 2) : ℝ) ≤ 4 * ((#U - 2).choose (k - 2) : ℝ) := by
    exact_mod_cast choose_setup_le hk hkU
  have r1 : (((#U).choose (k - 2) * (#U - (k - 2)) : ℕ) : ℝ)
      ≤ 2 * (#U : ℝ) * ((#U - 2).choose (k - 2) : ℝ) := by
    exact_mod_cast choose_add1_le hk hkU
  have r2 : (k : ℝ) * (((#U).choose (k - 1) * (#U - (k - 1)) : ℕ) : ℝ)
      ≤ 2 * (#U : ℝ) ^ 2 * ((#U - 2).choose (k - 2) : ℝ) := by
    exact_mod_cast choose_add2_le hk hkU
  have r3 : (k : ℝ) ^ 2 * ((#U).choose k : ℝ)
      ≤ 2 * (#U : ℝ) ^ 2 * ((#U - 2).choose (k - 2) : ℝ) := by
    exact_mod_cast choose_cont_le hk hkU
  -- the four sums
  have eS : ∑ A ∈ U.powersetCard (k - 2), cS A ≤ ((#U).choose (k - 2) : ℝ) * S ^ 2 := by
    calc ∑ A ∈ U.powersetCard (k - 2), cS A ≤ ∑ A ∈ U.powersetCard (k - 2), S ^ 2 :=
          Finset.sum_le_sum hS
      _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have e1 := sum_powersetCard_sdiff_le U (k - 2) c1 _ h1
  have e2 := sum_powersetCard_sdiff_le U (k - 1) c2 _ h2
  have hHs0 : 0 ≤ ∑ A ∈ U.powersetCard k, H A := Finset.sum_nonneg hH
  generalize ((#U - 2).choose (k - 2) : ℝ) = P at *
  generalize ((#U).choose (k - 2) : ℝ) = C0 at *
  generalize (((#U).choose (k - 2) * (#U - (k - 2)) : ℕ) : ℝ) = C1 at *
  generalize (((#U).choose (k - 1) * (#U - (k - 1)) : ℕ) : ℝ) = C2 at *
  generalize ((#U).choose k : ℝ) = C at *
  generalize ∑ A ∈ U.powersetCard k, H A = Hs at *
  generalize (#U : ℝ) = m at *
  -- the four stage bounds
  have hq : (m / k) ^ 2 * (k * T ^ 2) = 8 * m ^ 2 / k * T ^ 2 / 8 := by
    field_simp
  have b0 : 4 / P * (C0 * S ^ 2) ≤ 16 * S ^ 2 := by
    rw [show 4 / P * (C0 * S ^ 2) = 4 * C0 / P * S ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg S)
    rw [div_le_iff₀ hP]; linarith
  have b1 : 4 / P * (C1 * T ^ 2) ≤ 8 * ((m / k) ^ 2 * (k * T ^ 2)) := by
    rw [hq, show 4 / P * (C1 * T ^ 2) = 4 * C1 / P * T ^ 2 by ring,
      show 8 * (8 * m ^ 2 / k * T ^ 2 / 8) = 8 * m ^ 2 / k * T ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)
    calc 4 * C1 / P ≤ 8 * m := by rw [div_le_iff₀ hP]; linarith
      _ ≤ 8 * m ^ 2 / k := by rw [le_div_iff₀ hk0]; nlinarith
  have b2 : 4 / P * (C2 * T ^ 2) ≤ 8 * ((m / k) ^ 2 * (k * T ^ 2)) := by
    rw [hq, show 4 / P * (C2 * T ^ 2) = 4 * C2 / P * T ^ 2 by ring,
      show 8 * (8 * m ^ 2 / k * T ^ 2 / 8) = 8 * m ^ 2 / k * T ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)
    rw [div_le_div_iff₀ hP hk0]; linarith
  have b3 : 4 / P * Hs ≤ 16 * ((m / k) ^ 2 * (Hs / C)) := by
    have hX : 0 ≤ 8 * m ^ 2 / (k ^ 2 * C) * Hs := by positivity
    calc 4 / P * Hs ≤ 8 * m ^ 2 / (k ^ 2 * C) * Hs := by
          refine mul_le_mul_of_nonneg_right ?_ hHs0
          rw [div_le_div_iff₀ hP (by positivity)]; linarith
      _ ≤ 2 * (8 * m ^ 2 / (k ^ 2 * C) * Hs) := by linarith
      _ = _ := by field_simp; ring
  have hsum := add_le_add (add_le_add (add_le_add eS e1) e2) (le_refl Hs)
  have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4 / P by positivity)
  linarith

end QuantumQueryProblems.Triangle.Upper
