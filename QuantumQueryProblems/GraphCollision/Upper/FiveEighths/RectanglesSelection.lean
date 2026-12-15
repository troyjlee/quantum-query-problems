import QuantumQueryProblems.GraphCollision.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Choosing centers for the rectangle deletion

A finite product calculation constructs a single subfamily hitting all the
high-multiplicity edges while keeping all column loads small. It makes no
assumptions on independence between the sets of centers.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


variable {V ι κ : Type} [Fintype V] [DecidableEq V]

private def coinWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private def weight (p : ℝ) (f : V → Bool) : ℝ := ∏ v, coinWeight p (f v)

private theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (f : V → Bool) :
    0 ≤ weight p f := by
  apply prod_nonneg
  intro i _
  unfold coinWeight
  split <;> linarith

private theorem weight_sum (p : ℝ) : ∑ f : V → Bool, weight p f = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ : V => Bool) (fun _ b => coinWeight p b)]
  simp [coinWeight]

private theorem exp_moment (p t : ℝ) (S : Finset V) :
    ∑ f : V → Bool, weight p f * Real.exp (t * ((S ∩ marked f).card : ℝ)) =
      (p * Real.exp t + (1 - p)) ^ S.card := by
  let g : V → Bool → ℝ := fun i b =>
    coinWeight p b * (if i ∈ S ∧ b = true then Real.exp t else 1)
  calc
    _ = ∑ f : V → Bool, ∏ i, g i (f i) := by
      apply sum_congr rfl
      intro f _
      simp only [g, prod_mul_distrib, weight]
      congr 1
      have eq : (univ.filter fun i => i ∈ S ∧ f i = true) = S ∩ marked f := by
        ext i
        simp [marked]
      rw [← prod_filter, eq, prod_const, mul_comm, Real.exp_nat_mul]
    _ = ∏ i, ∑ b, g i b :=
      (Fintype.prod_sum (κ := fun _ : V => Bool) g).symm
    _ = ∏ i : V, if i ∈ S then p * Real.exp t + (1 - p) else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi, g, coinWeight]
    _ = _ := by rw [← prod_filter]; simp

private theorem exp_moment_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (t b : ℝ) (ht : Real.exp t ≤ 1 + b) (S : Finset V) :
    ∑ f : V → Bool, weight p f * Real.exp
      (t * ((S ∩ marked f).card : ℝ) - b * p * S.card) ≤ 1 := by
  simp_rw [Real.exp_sub, ← mul_div_assoc]
  rw [← sum_div, exp_moment, div_le_iff₀ (Real.exp_pos _), one_mul,
    mul_comm (b * p), Real.exp_nat_mul]
  apply pow_le_pow_left₀ (add_nonneg (mul_nonneg hp (Real.exp_pos _).le) (by linarith))
  linarith [mul_le_mul_of_nonneg_left ht hp, Real.add_one_le_exp (b * p)]

private theorem potential_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (t b : ℝ) (ht : Real.exp t ≤ 1 + b)
    (I : Finset ι) (U : ι → Finset V) :
    ∑ f : V → Bool, weight p f * (∑ i ∈ I, Real.exp
      (t * ((U i ∩ marked f).card : ℝ) - b * p * (U i).card)) ≤ I.card := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (s := I) fun i _ => exp_moment_le hp hp' t b ht (U i)).trans
    (by simp)

/-- The same selected set has a uniform upper load bound on one family
and hits every large member of another family. The threshold need only be
logarithmic in the total number of constraints. -/
theorem exists_balancedCenters (I : Finset ι) (U : ι → Finset V)
    (J : Finset κ) (W : κ → Finset V) {p P : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hP : (I.card : ℝ) + J.card < Real.exp P) :
    ∃ S : Finset V,
      (∀ i ∈ I, ((U i ∩ S).card : ℝ) ≤ 2 * (p * (U i).card + P)) ∧
      (∀ j ∈ J, 2 * P ≤ p * (W j).card → (W j ∩ S).Nonempty) := by
  let A (f : V → Bool) (i : ι) :=
    Real.exp (1 / 2 * ((U i ∩ marked f).card : ℝ) - 1 * p * (U i).card)
  let B (f : V → Bool) (j : κ) :=
    Real.exp (-1 * ((W j ∩ marked f).card : ℝ) - (-1 / 2) * p * (W j).card)
  let T (f : V → Bool) := (∑ i ∈ I, A f i) + ∑ j ∈ J, B f j
  have hu : Real.exp (1 / 2) ≤ 1 + 1 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    norm_num
  have hl : Real.exp (-1) ≤ 1 + (-1 / 2) := by
    rw [Real.exp_neg, ← one_div]
    apply (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1)).trans
    norm_num
  have hsum : ∑ f : V → Bool, weight p f * T f ≤ (I.card : ℝ) + J.card := by
    simp only [T, mul_add, sum_add_distrib]
    exact add_le_add (potential_le hp hp' _ _ hu I U) (potential_le hp hp' _ _ hl J W)
  obtain ⟨f, -, hf⟩ := univ.exists_min_image T univ_nonempty
  have he : T f < Real.exp P := by
    apply lt_of_le_of_lt _ (hsum.trans_lt hP)
    calc
      T f = ∑ g : V → Bool, weight p g * T f := by
        rw [← sum_mul, weight_sum, one_mul]
      _ ≤ _ := sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hf g hg)
        (weight_nonneg hp hp' g)
  have ha : ∀ i ∈ I, 0 ≤ A f i := fun _ _ => (Real.exp_pos _).le
  have hb : ∀ j ∈ J, 0 ≤ B f j := fun _ _ => (Real.exp_pos _).le
  refine ⟨marked f, ?_, ?_⟩
  · intro i hi
    have h : A f i < Real.exp P :=
      lt_of_le_of_lt ((single_le_sum ha hi).trans
        (le_add_of_nonneg_right (sum_nonneg hb))) he
    unfold A at h
    linarith [Real.exp_lt_exp.mp h]
  · intro j hj hj'
    have h : B f j < Real.exp P :=
      lt_of_le_of_lt ((single_le_sum hb hj).trans
        (le_add_of_nonneg_left (sum_nonneg ha))) he
    unfold B at h
    have h' := Real.exp_lt_exp.mp h
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero] at h'
    linarith

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
