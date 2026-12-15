import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BernoulliSample

set_option linter.style.header false

/-!
# From ideal samples to observed marks

The ideal failure probability of an arbitrary event is transferred to
one bounded-budget measurement. The two public samples are shared across
all coordinates of the estimator.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open Finset QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V] {a r ρ : ℝ}

theorem pick_mean (A : Finset V) (hρ : 0 < ρ) :
    avg (law ρ) (fun w => ((pick A w).card : ℝ)) = ρ * A.card := by
  have h (w : V → Bool) : ((pick A w).card : ℝ) = ρ * ∑ j ∈ A, weight ρ j w := by
    simp [pick,weight,← sum_filter,hρ.ne',mul_comm]
  simp_rw [h]
  rw [avg_mul_left,avg_sum (law ρ) A (weight ρ)]
  simp [weight_mean hρ]

omit [DecidableEq V] in
theorem twice_nonneg (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (w : Coins V) : 0 ≤ twice (law ρ) w :=
  mul_nonneg (law_nonneg hρ.le hρ' _) (law_nonneg hρ.le hρ' _)

theorem selected_mean (A : Finset V) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    avg (twice (law ρ)) (fun w => ((selected A w).card : ℝ)) ≤ 2 * ρ * A.card := by
  let f : (V → Bool) → ℝ := fun w => (pick A w).card
  calc
    _ ≤ avg (twice (law ρ)) (fun w : Coins V => f w.1 * 1 + 1 * f w.2) := by
      refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (twice_nonneg hρ hρ' w)
      simp only [mul_one,one_mul,f]
      exact_mod_cast card_union_le (pick A w.1) (pick A w.2)
    _ = 2 * ρ * A.card := by
      rw [avg_add,avg_twice (law ρ) f (fun _ => 1),avg_twice (law ρ) (fun _ => 1) f,
        avg_const (law_mass ρ)]
      unfold f
      rw [pick_mean A hρ]
      ring

theorem oversize (A : Finset V) (ha : 0 < a) (hc : (A.card : ℝ) ≤ a)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    (∑ w, if 256 * ρ * a < (selected A w).card then twice (law ρ) w else 0) ≤ 1 / 128 := by
  apply le_of_mul_le_mul_right _ (show 0 < 256 * ρ * a by positivity)
  rw [sum_mul]
  calc
    _ ≤ avg (twice (law ρ)) (fun w => ((selected A w).card : ℝ)) := by
      refine sum_le_sum fun w _ => ?_
      have hw := twice_nonneg hρ hρ' w
      split
      next h => exact mul_le_mul_of_nonneg_left h.le hw
      · rw [zero_mul]
        positivity
    _ ≤ 2 * ρ * A.card := selected_mean A hρ hρ'
    _ ≤ 2 * ρ * a := by gcongr
    _ = _ := by ring

omit [Fintype V] in
theorem selected_inter (A B : Finset V) (w : Coins V) :
    selected A w ∩ B = selected (A ∩ B) w := by
  ext i
  simp only [selected,pick,mem_union,mem_filter,mem_inter]
  tauto

def ideal (A : Finset V) (x : V → Bool) (w : Coins V) : Record V := (w,selected A w ∩ marked x)

private theorem conditional_bad (A : Finset V) (x : V → Bool) (w : Coins V)
    (bad : Record V → Prop) [DecidablePred bad]
    (Q : Finset V → ℝ) (hQ : ∀ i, 0 ≤ Q i) (h1 : ∑ i, Q i = 1)
    (p : ℝ) (hp : 0 ≤ p)
    (hgood : ((selected A w).card : ℝ) ≤ 256 * ρ * a →
      ((selected A w ∩ marked x).card : ℝ) ≤ 256 * ρ * r →
      1 - 1 / 16 ≤ Q (selected A w ∩ marked x)) :
    (∑ O, if bad (w,O) then p * Q O else 0) ≤
      (if bad (ideal A x w) then p else 0) +
        (if 256 * ρ * a < (selected A w).card then p else 0) +
        (if 256 * ρ * r < (selected (A ∩ marked x) w).card then p else 0) + p * (1 / 16) := by
  have all : (∑ O, if bad (w,O) then p * Q O else 0) ≤ p := by
    calc
      _ ≤ ∑ O, p * Q O := sum_le_sum fun O _ => by
        split <;> first | exact le_rfl | exact mul_nonneg hp (hQ O)
      _ = p := by rw [← mul_sum,h1,mul_one]
  by_cases h : bad (ideal A x w)
  · rw [ite_eq_left h]
    split_ifs <;> linarith only [all,hp]
  rw [ite_eq_right h]
  by_cases ha : 256 * ρ * a < (selected A w).card
  · rw [ite_eq_left ha]
    split <;> linarith only [all,hp]
  rw [ite_eq_right ha]
  by_cases hr : 256 * ρ * r < (selected (A ∩ marked x) w).card
  · rw [ite_eq_left hr]
    linarith only [all,hp]
  rw [ite_eq_right hr]
  have hg := hgood (not_lt.mp ha) (by rw [selected_inter]; exact not_lt.mp hr)
  have h' : (∑ O, if bad (w,O) then p * Q O else 0) + p * Q (selected A w ∩ marked x) ≤ p := by
    calc
      _ = (∑ O, if bad (w,O) then p * Q O else 0) +
          ∑ O, if O = selected A w ∩ marked x then p * Q O else 0 := by simp
      _ ≤ ∑ O, p * Q O := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun O _ => ?_
        by_cases he : O = selected A w ∩ marked x
        · subst O
          unfold ideal at h
          simp [h]
        · simp only [he,ite_false,add_zero]
          split <;> first | exact le_rfl | exact mul_nonneg hp (hQ O)
      _ = p := by rw [← mul_sum,h1,mul_one]
  linarith only [h',mul_le_mul_of_nonneg_left hg hp]

theorem exists_sample (A : Finset V) (ha : 0 < a) (hc : (A.card : ℝ) ≤ a)
    (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ Q : (V → Bool) → Record V → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (samplingBudget a r ρ) Q ∧
      ∀ x, ((A ∩ marked x).card : ℝ) ≤ r →
        ∀ (bad : Record V → Prop) [DecidablePred bad],
          (∑ w, if bad (ideal A x w) then twice (law ρ) w else 0) ≤ 1 / 16 →
          (∑ o, if bad o then Q x o else 0) ≤ 1 / 6 := by
  obtain ⟨Q,hQ,hreal,hgood⟩ := sample_two A ha.le hr.le hρ hρ'
  refine ⟨_,hreal,fun x hx bad _ hbad => ?_⟩
  have h1 (w : Coins V) : ∑ O, Q w x O = 1 := by
    obtain ⟨W,_,_,alg,eq⟩ := hQ w
    simp only [← eq x]
    exact alg.sum_prob _ _
  rw [Fintype.sum_prod_type]
  refine le_trans (sum_le_sum fun w _ =>
    conditional_bad A x w bad (Q w x) ((hQ w).nonneg x) (h1 w) (twice (law ρ) w)
      (twice_nonneg hρ hρ' _) (hgood w x)) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,twice_mass (law_mass ρ)]
  linarith only [oversize A ha hc hρ hρ',oversize _ hr hx hρ hρ',hbad]

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
