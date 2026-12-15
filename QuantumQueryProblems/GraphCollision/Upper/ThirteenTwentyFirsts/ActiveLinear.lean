import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.ActiveSamples

set_option linter.style.header false

/-!
# Active estimates under a squared weight bound

The estimator reads the first sample and ignores the second one. At each
row its variance is bounded by the sum of squares of the active weights
divided by the sampling rate.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths Finset ActiveVolume

namespace Active

variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : (V → Bool) → V → Bool} {a r ρ U : ℝ}

open Variance

variable {A : Finset V} {ε P δ : ℝ} {L l : ℕ}

def linear (W : V → V → ℝ) (ρ : ℝ) (o : Record V) (i : V) :=
  ∑ j ∈ o.2, W i j * weight ρ j o.1.1

def total (A : Finset V) (W : V → V → ℝ) (x : V → Bool) (i : V) :=
  ∑ j ∈ A ∩ marked x, W i j

theorem linear_eq (A : Finset V) (W : V → V → ℝ) (ρ : ℝ)
    (x : V → Bool) (w : Coins V) (i : V) :
    linear W ρ (ideal A x w) i - total A W x i =
      Variance.estimate ρ (A ∩ marked x) (fun j i => W i j) (total A W x) i w.1 := by
  have hs : selected A w ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  refine congrArg (· - total A W x i) (sum_subset
    (inter_subset_inter hs (Subset.refl _)) ?_)
  intro j hj hn
  have hh : ¬ w.1 j = true := fun h => hn (mem_inter.mpr
    ⟨mem_union_left _ (mem_filter.mpr ⟨(mem_inter.mp hj).1,h⟩),(mem_inter.mp hj).2⟩)
  simp [ideal,weight,hh]

theorem linear_variance (A : Finset V) (W : V → V → ℝ) (hρ : 0 < ρ)
    (x : V → Bool) (i : V) :
    avg (twice (law ρ)) (fun w => (linear W ρ (ideal A x w) i - total A W x i) ^ 2) ≤
      ρ⁻¹ * ∑ j ∈ A ∩ marked x, W i j ^ 2 := by
  let f := Variance.estimate ρ (A ∩ marked x) (fun j i => W i j) (total A W x) i
  have h := avg_twice (law ρ) (fun u => f u * f u) (fun _ => 1)
  rw [avg_const (law_mass ρ)] at h
  simp only [linear_eq,sq]
  simp only [mul_one,f,estimate_mixed _ _ _ hρ] at h
  rw [h]
  simp only [total,sub_self,mul_zero,zero_add]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
    (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem linear_failure (A : Finset V) (W : V → V → ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hδ : 0 < δ) (x : V → Bool) (i : V)
    (h : 16 * (∑ j ∈ A ∩ marked x, W i j ^ 2) ≤ ρ * δ ^ 2) :
    (∑ w, if δ < 1 * |linear W ρ (ideal A x w) i - total A W x i|
      then twice (law ρ) w else 0) ≤ 1 / 16 := by
  apply le_of_mul_le_mul_right _ (show 0 < δ ^ 2 by positivity)
  rw [sum_mul]
  refine le_trans ?_ ((linear_variance A W hρ x i).trans ?_)
  · refine sum_le_sum fun w _ => ?_
    have hn := twice_nonneg hρ hρ' w
    split
    next hbad =>
      rw [one_mul] at hbad
      refine mul_le_mul_of_nonneg_left ?_ hn
      exact (pow_le_pow_left₀ hδ.le hbad.le 2).trans_eq (sq_abs _)
    · rw [zero_mul]; positivity
  · rw [← div_eq_inv_mul,div_le_iff₀ hρ]
    linarith only [h]

open Classical in
theorem estimate_linear (d : Local F U) (hU : 0 ≤ U)
    (hF : ∀ x i, F x i = true → x i = true)
    (o : Overhead (Fintype.card V) P ε 400 L l) (ha : 0 < (A.card : ℝ))
    (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hδ : 0 < δ)
    (W : V → V → ℝ) :
    Procedure ((2 * repeats L l + 1) * sampleBudget A.card r ρ U) ε
      (fun x => ((A ∩ marked x).card : ℝ) ≤ r ∧
        ∀ i ∈ A, 16 * (∑ j ∈ A ∩ marked (F x), W i j ^ 2) ≤ ρ * δ ^ 2)
      (fun x (w : Samples V (repeats L l)) => ∀ i ∈ A,
        |readMedian (linear W ρ) w i - total A W (F x) i| ≤ δ) := by
  refine Procedure.weaken (simultaneous d hU hF A ha le_rfl hr hρ hρ' zero_lt_one _
    (linear W ρ) (fun x => total A W (F x)) (fun _ _ => δ) ?_ ?_ (repeats L l))
    (fun _ => id) ?_ le_rfl (median_error o A)
  · exact fun x hx => hx.1
  · exact fun x hx i hi => linear_failure A W hρ hρ' hδ _ i (hx.2 i hi)
  · intro x _ w hw i hi
    simpa only [one_mul] using hw i hi

end Active

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
