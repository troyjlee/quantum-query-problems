import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.RankOneTail

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Finite Bernoulli reweighting of normalized rank-one records

Choose the common denominator to be a power of two for fair-bit sampling.
Each record has its own numerator. Zero records may have threshold zero.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {L : ℕ} [NeZero L]

/-- Reweight a retained coefficient by the reciprocal of its probability. -/
noncomputable def bernoulliCoefficient (w : ℝ) (k : ℕ) (a : Fin L) : ℝ :=
  if a.val < k then w / ((k : ℝ) / (L : ℝ)) else 0

theorem card_filter_fin_lt (k : ℕ) (hk : k ≤ L) :
    (univ.filter fun a : Fin L => a.val < k).card = k := by
  let e : Fin k ↪ Fin L :=
    ⟨Fin.castLE hk, fun x y h => Fin.ext (congrArg (fun z : Fin L => z.val) h)⟩
  have hmap : (univ.filter fun a : Fin L => a.val < k) = univ.map e := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [hmap, card_map]
  simp

/-- Exact mean preservation, including zero-weight records with zero retention probability. -/
theorem expect_bernoulliCoefficient (w : ℝ) (k : ℕ) (hk : k ≤ L)
    (hz : k = 0 → w = 0) :
    (𝔼 a : Fin L, bernoulliCoefficient w k a) = w := by
  by_cases h : k = 0
  · simp [h, hz h, bernoulliCoefficient]
  · rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [bernoulliCoefficient, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_fin_lt k hk]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast h
    have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
    field_simp

theorem expect_finTuple_coord {Ω M : Type*} [Fintype Ω] [Nonempty Ω]
    [AddCommMonoid M] [Module ℚ≥0 M] {n : ℕ} (i : Fin n) (f : Ω → M) :
    (𝔼 w : Fin n → Ω, f (w i)) = 𝔼 a, f a := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    calc
      _ = 𝔼 v : Ω × (Fin n → Ω), f v.1 :=
        Fintype.expect_equiv (Fin.insertNthEquiv (fun _ => Ω) i).symm _ _ (fun _ => rfl)
      _ = _ := by
        rw [← univ_product_univ,
          Finset.expect_product' (univ : Finset Ω) (univ : Finset (Fin n → Ω)) (fun a _ => f a)]
        simp only [Fintype.expect_const]

private theorem expect_weightedRankOne {Ω : Type*} [Fintype Ω]
    (f : Ω → ℝ) (b : V → ℝ) :
    (𝔼 a, weightedRankOne (f a) b) = weightedRankOne (𝔼 a, f a) b := by
  ext i j
  have h : ∀ (g : Ω → Matrix V V ℝ), (𝔼 a, g a) i j = 𝔼 a, g a i j := by
    simp only [Finset.expect, Matrix.smul_apply, Matrix.sum_apply, implies_true]
  simp only [h, weightedRankOne_apply, Finset.expect_mul]

/-- Reweighted records on the public independent coin domain. -/
noncomputable def bernoulliRankOneSum {n : ℕ} (b : Fin n → V → ℝ) (w : Fin n → ℝ)
    (k : Fin n → ℕ) (a : Fin n → Fin L) : Matrix V V ℝ :=
  ∑ i, weightedRankOne (bernoulliCoefficient (w i) (k i) (a i)) (b i)

theorem expect_bernoulliRankOneSum {n : ℕ} (b : Fin n → V → ℝ) (w : Fin n → ℝ)
    (k : Fin n → ℕ) (hk : ∀ i, k i ≤ L) (hz : ∀ i, k i = 0 → w i = 0) :
    (𝔼 a : Fin n → Fin L, bernoulliRankOneSum b w k a) =
      ∑ i, weightedRankOne (w i) (b i) := by
  simp only [bernoulliRankOneSum, Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [expect_finTuple_coord i
      (fun a : Fin L => weightedRankOne (bernoulliCoefficient (w i) (k i) a) (b i)),
    expect_weightedRankOne, expect_bernoulliCoefficient _ _ (hk i) (hz i)]

/-- Explicit Bernoulli sampling tail relative to the original normalized Gram sum. -/
theorem bernoulliRankOneSum_tail {n : ℕ}
    (b : Fin n → V → ℝ) (w : Fin n → ℝ) (k : Fin n → ℕ) (hk : ∀ i, k i ≤ L)
    (hz : ∀ i, k i = 0 → w i = 0) (hw : ∀ i, 0 ≤ w i) {u : ℝ} (hu : 0 ≤ u)
    (hcap : ∀ i, (w i / ((k i : ℝ) / (L : ℝ))) * (b i ⬝ᵥ b i) ≤ u)
    (hμnorm : ‖∑ i, weightedRankOne (w i) (b i)‖ ≤ 1)
    {p : ℕ} (hp : 0 < p) (hdim : Fintype.card V ≤ 2 ^ p)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hover : 16 * (p : ℝ) * u ≤ (a / 2) ^ 2) :
    (𝔼 x : Fin n → Fin L, if
      a ≤ ‖bernoulliRankOneSum b w k x - ∑ i, weightedRankOne (w i) (b i)‖
        then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ (2 * p) := by
  refine rankOne_centered_tail b (fun i x => bernoulliCoefficient (w i) (k i) x) hu
    ?_ ?_ hp hdim _ (fun _ => rfl) _
    (expect_bernoulliRankOneSum b w k hk hz).symm hμnorm ha ha1 hover
  · intro i x
    unfold bernoulliCoefficient
    split
    · exact div_nonneg (hw i) (by positivity)
    · exact le_rfl
  · intro i x
    unfold bernoulliCoefficient
    split
    · exact hcap i
    · simpa using hu

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
