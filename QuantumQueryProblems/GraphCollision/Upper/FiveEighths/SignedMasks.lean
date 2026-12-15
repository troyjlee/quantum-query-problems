import QuantumQueryProblems.GraphCollision.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A universal family of masks isolating one element

For every nonempty subset of the ambient vertex set, a dyadic Bernoulli rate
selects exactly one element with probability at least `1/8`. We sum the finite
probability laws over rates. The same resulting weights work for every subset.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Isolation

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def bit (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private def law (p : ℝ) (f : V → Bool) : ℝ := ∏ i, bit p (f i)

private lemma law_sum (p : ℝ) : ∑ f : V → Bool, law p f = 1 := by
  unfold law
  rw [← Fintype.prod_sum (κ := fun _ : V => Bool) (fun _ b => bit p b)]
  simp [bit]

private lemma fixed_sum (S : Finset V) (y : V → Bool) (p : ℝ) :
    (∑ f : V → Bool, if ∀ i ∈ S, f i = y i then law p f else 0) =
      ∏ i ∈ S, bit p (y i) := by
  let g (i : V) (b : Bool) := if i ∈ S ∧ b ≠ y i then 0 else bit p b
  calc
    _ = ∑ f : V → Bool, ∏ i, g i (f i) := by
      apply sum_congr rfl
      intro f _
      split
      next h =>
        exact prod_congr rfl fun i _ => (ite_eq_right (fun a => a.2 (h i a.1))).symm
      next h =>
        push Not at h
        obtain ⟨i, hi, hne⟩ := h
        exact (prod_eq_zero (mem_univ i) (by simp [g, hi, hne])).symm
    _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum (κ := fun _ : V => Bool) g).symm
    _ = ∏ i : V, if i ∈ S then bit p (y i) else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> cases h : y i <;> simp [g, bit, hi, h]
    _ = _ := by rw [prod_ite_mem, univ_inter]

private lemma unique_iff (S : Finset V) (f : V → Bool) {v : V} (hv : v ∈ S) :
    (∀ i ∈ S, f i = decide (i = v)) ↔ S ∩ marked f = {v} := by
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ S
    · simp [marked, hi, h i hi]
    · have hne : i ≠ v := ne_of_mem_of_not_mem hv hi |>.symm
      simp [hi, hne]
  · intro h i hi
    have b : f i = true ↔ i = v := by
      simpa [marked, hi] using (show i ∈ S ∩ marked f ↔ i ∈ ({v} : Finset V) by rw [h])
    by_cases e : i = v
    · simp [e, show f v = true from e ▸ b.mpr e]
    · simp [e, Bool.eq_false_iff.mpr (mt b.mp e)]

private lemma single_sum (S : Finset V) (p : ℝ) {v : V} (hv : v ∈ S) :
    (∑ f : V → Bool, if S ∩ marked f = {v} then law p f else 0) =
      p * (1 - p) ^ (S.card - 1) := by
  have h := fixed_sum S (fun i => decide (i = v)) p
  simp only [unique_iff S _ hv] at h
  rw [h, ← mul_prod_erase S _ hv]
  have hprod : (∏ i ∈ S.erase v, bit p (decide (i = v))) =
      ∏ _i ∈ S.erase v, (1 - p) := by
    exact prod_congr rfl fun i hi => by simp [bit, (mem_erase.mp hi).1]
  rw [hprod, prod_const, card_erase_of_mem hv]
  simp [bit]

private lemma law_one (S : Finset V) (p : ℝ) :
    (∑ f : V → Bool with (S ∩ marked f).card = 1, law p f) =
      S.card * p * (1 - p) ^ (S.card - 1) := by
  calc
    _ = ∑ f : V → Bool, ∑ v ∈ S, if S ∩ marked f = {v} then law p f else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro f _
      by_cases he : (S ∩ marked f).card = 1
      · obtain ⟨v, hv⟩ := card_eq_one.mp he
        have hmem : v ∈ S := (mem_inter.mp (show v ∈ S ∩ marked f by simp [hv])).1
        rw [ite_eq_left he, sum_eq_single_of_mem v hmem]
        · simp [hv]
        · intro u _ hne
          simp [hv, Ne.symm hne]
      · rw [ite_eq_right he]
        symm
        exact sum_eq_zero fun v _ => ite_eq_right (fun h => he (card_eq_one.mpr ⟨v,h⟩))
    _ = ∑ _v ∈ S, p * (1 - p) ^ (S.card - 1) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ hv => single_sum S p hv
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

/-- One half of the inverse dyadic guess of the number of relevant labels. -/
def rate (j : ℕ) : ℝ := 1 / (2 * 2 ^ j)

private lemma rate_le (j : ℕ) : rate j ≤ 1 := by
  unfold rate
  rw [div_le_one (by positivity)]
  linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := j)]

private lemma rate_bounds {k : ℕ} (hk : 0 < k) :
    1 / 4 ≤ k * rate (Nat.clog 2 k) ∧ k * rate (Nat.clog 2 k) ≤ 1 / 2 := by
  have h₁ : (k : ℝ) ≤ 2 ^ Nat.clog 2 k := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) k
  have h₂ : (2 : ℝ) ^ Nat.clog 2 k ≤ 2 * k := by
    suffices h : 2 ^ Nat.clog 2 k ≤ 2 * k by exact_mod_cast h
    by_cases h : k = 1
    · simp [h]
    have hl : 1 < k := by omega
    have hp := Nat.clog_pos (by norm_num : 1 < 2) hl
    have hpred := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hl
    rw [← Nat.succ_pred_eq_of_pos hp, pow_succ]
    omega
  unfold rate
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith

private lemma law_good (S : Finset V) (hS : S.Nonempty) :
    (1 : ℝ) / 8 ≤ ∑ f : V → Bool with (S ∩ marked f).card = 1,
      law (rate (Nat.clog 2 S.card)) f := by
  rw [law_one]
  let p := rate (Nat.clog 2 S.card)
  obtain ⟨hlo, hhi⟩ := rate_bounds (card_pos.mpr hS)
  have hp : 0 ≤ p := by unfold p rate; positivity
  have hp1 : p ≤ 1 := rate_le _
  have h : 1 / 2 ≤ (1 - p) ^ (S.card - 1) := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -p) _)
    have hle : (((S.card - 1 : ℕ) : ℝ)) ≤ S.card := by exact_mod_cast Nat.sub_le S.card 1
    change (S.card : ℝ) * p ≤ 1 / 2 at hhi
    linarith [mul_le_mul_of_nonneg_right hle hp]
  exact le_trans (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4 * (1 / 2))
    (mul_le_mul hlo h (by norm_num) (by positivity))

/-- Number of dyadic guesses. -/
def guesses (n : ℕ) : ℕ := Nat.clog 2 n + 1

/-- Public weight of a mask, summed over all possible guesses. -/
def weight (f : V → Bool) : ℝ :=
  ∑ j ∈ range (guesses (Fintype.card V)), law (rate j) f

private lemma law_nonneg (j : ℕ) (f : V → Bool) : 0 ≤ law (rate j) f := by
  apply prod_nonneg
  intro i _
  unfold bit
  split
  · unfold rate
    positivity
  · exact sub_nonneg.mpr (rate_le _)

theorem weight_nonneg (f : V → Bool) : 0 ≤ weight f :=
  sum_nonneg fun _ _ => law_nonneg _ _

theorem weight_sum : ∑ f : V → Bool, weight f = guesses (Fintype.card V) := by
  unfold weight
  rw [sum_comm]
  simp [law_sum]

/-- Positive total weight, simultaneously for every possible marked set. -/
theorem weight_good (S : Finset V) (hS : S.Nonempty) :
    (1 : ℝ) / 8 ≤ ∑ f : V → Bool with (S ∩ marked f).card = 1, weight f := by
  have hj : Nat.clog 2 S.card ∈ range (guesses (Fintype.card V)) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.clog_mono_right _ (card_le_univ S)))
  unfold weight
  rw [sum_comm]
  refine (law_good S hS).trans ?_
  exact single_le_sum (f := fun i : ℕ =>
    ∑ f : V → Bool with (S ∩ marked f).card = 1, law (rate i) f)
    (fun i _ => sum_nonneg fun f _ => law_nonneg i f) hj

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Isolation
