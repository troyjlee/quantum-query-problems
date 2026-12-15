import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VarianceMoments

set_option linter.style.header false

/-!
# Exact finite Bernoulli law for the quadratic estimator

The same two public samples are reused at every coordinate. Each row can
restrict those samples to its own previously fixed set of eligible labels.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open Finset

variable {V I : Type} [Fintype I] [DecidableEq I]

def coin (ρ : ℝ) (b : Bool) := if b then ρ else 1 - ρ

def law (ρ : ℝ) (z : I → Bool) := ∏ j, coin ρ (z j)

def weight (ρ : ℝ) (j : I) (z : I → Bool) : ℝ := if z j then ρ⁻¹ else 0

def estimate (ρ : ℝ) (J : Finset I) (X : I → V → ℝ) (z : V → ℝ)
    (u : V) (w : I → Bool) : ℝ := (∑ j ∈ J, X j u * weight ρ j w) - z u

variable {ρ : ℝ}

omit [DecidableEq I] in
theorem law_nonneg (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (w : I → Bool) : 0 ≤ law ρ w := by
  refine prod_nonneg fun j _ => ?_
  unfold coin
  split
  · exact hρ
  · exact sub_nonneg.mpr hρ'

lemma prod_avg (ρ : ℝ) (f : I → Bool → ℝ) :
    avg (law ρ) (fun w => ∏ j, f j (w j)) =
      ∏ j, ∑ b, coin ρ b * f j b := by
  rw [avg,prod_univ_sum,Fintype.piFinset_univ]
  simp only [law,prod_mul_distrib]

theorem law_mass (ρ : ℝ) : ∑ w : I → Bool, law ρ w = 1 := by
  have h := prod_avg ρ (fun (_ : I) _ => 1)
  simpa [avg,coin] using h

theorem weight_mean (hρ : 0 < ρ) (j : I) :
    avg (law ρ) (weight ρ j) = 1 := by
  have h := prod_avg ρ (fun i b => if i = j then if b then ρ⁻¹ else 0 else 1)
  have h1 : ∀ i : I, (∑ b, coin ρ b *
      (if i = j then if b then ρ⁻¹ else 0 else 1)) = 1 := by
    intro i
    by_cases hi : i = j <;> simp [hi,coin,hρ.ne']
  simp only [h1,prod_const_one,prod_ite_eq',mem_univ,ite_true] at h
  exact h

theorem weight_mixed (hρ : 0 < ρ) (j k : I) :
    avg (law ρ) (fun w => weight ρ j w * weight ρ k w) =
      1 + if j = k then ρ⁻¹ - 1 else 0 := by
  let f := fun (i : I) (b : Bool) =>
    (if i = j then if b then ρ⁻¹ else 0 else 1) *
    (if i = k then if b then ρ⁻¹ else 0 else 1)
  have h := prod_avg ρ f
  simp only [f,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] at h
  unfold weight
  rw [h]
  by_cases he : j = k
  · subst k
    rw [Fintype.prod_eq_single j (fun i hi => by simp [hi,coin])]
    simp [coin,hρ.ne']
  · rw [Fintype.prod_eq_mul j k he (fun i hi => by simp [hi.1,hi.2,coin])]
    simp [he,Ne.symm he,coin,hρ.ne']

variable (J : Finset I) (X : I → V → ℝ) (z : V → ℝ)

theorem estimate_mean (hρ : 0 < ρ) (u : V) :
    avg (law ρ) (estimate ρ J X z u) = (∑ j ∈ J, X j u) - z u := by
  unfold estimate
  rw [avg_sub,avg_const (law_mass ρ),avg_sum (law ρ) J (fun j w => X j u * weight ρ j w)]
  congr 1
  exact sum_congr rfl fun j _ => by rw [avg_mul_left,weight_mean hρ,mul_one]

lemma estimate_uncentered (hρ : 0 < ρ) (u v : V) :
    avg (law ρ) (fun w =>
      (∑ j ∈ J, X j u * weight ρ j w) * (∑ k ∈ J, X k v * weight ρ k w)) =
      (∑ j ∈ J, X j u) * (∑ k ∈ J, X k v) +
      (ρ⁻¹ - 1) * ∑ j ∈ J, X j u * X j v := by
  simp_rw [sum_mul_sum]
  rw [avg_sum (law ρ) J (fun j w =>
    ∑ k ∈ J, X j u * weight ρ j w * (X k v * weight ρ k w)),
    mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [avg_sum (law ρ) J (fun k w => X j u * weight ρ j w * (X k v * weight ρ k w))]
  have h : (ρ⁻¹ - 1) * (X j u * X j v) =
      ∑ k ∈ J, if j = k then (ρ⁻¹ - 1) * (X j u * X k v) else 0 := by simp [hj]
  rw [h,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [show ∀ w, X j u * weight ρ j w * (X k v * weight ρ k w) =
    (X j u * X k v) * (weight ρ j w * weight ρ k w) from fun _ => by ring]
  rw [avg_mul_left,weight_mixed hρ]
  split <;> ring

theorem estimate_mixed (hρ : 0 < ρ) (u v : V) :
    avg (law ρ) (fun w => estimate ρ J X z u w * estimate ρ J X z v w) =
      ((∑ j ∈ J, X j u) - z u) * ((∑ j ∈ J, X j v) - z v) +
      (ρ⁻¹ - 1) * ∑ j ∈ J, X j u * X j v := by
  have h (u : V) : avg (law ρ) (fun w => ∑ j ∈ J, X j u * weight ρ j w) =
      ∑ j ∈ J, X j u := by
    have hs := estimate_mean J X (fun _ => 0) hρ u
    unfold estimate at hs
    simpa only [sub_zero] using hs
  unfold estimate
  simp_rw [show ∀ a b c d : ℝ, (a - b) * (c - d) = a * c - a * d - b * c + b * d from
    fun _ _ _ _ => by ring]
  rw [avg_add,avg_sub,avg_sub,avg_const (law_mass ρ),estimate_uncentered J X hρ,
    avg_mul_right,avg_mul_left,h,h]
  ring

theorem estimate_variance {U : Finset V} {c : V → V → ℝ} {y : V → ℝ}
    {θ M H A B h P Z R : ℝ}
    (loc : Local U (fun u v => ∑ j ∈ J, X j u * X j v) c
      (fun u => (∑ j ∈ J, X j u) - z u) y θ M H A B h P Z)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hR : 1 ≤ R) (hr : R ≤ θ * ρ) :
    R * avg (twice (law ρ)) (fun i =>
      (batch U (estimate ρ J X z) i -
        ∑ u ∈ U, ((∑ j ∈ J, X j u) - z u) ^ 2) ^ 2) ≤
      100 * P * (h * (h + ∑ u ∈ U, y u ^ 2)) +
        4 * globalPart U c θ A B (split θ M h) y := by
  refine loc.batch_bound (law_mass ρ) (estimate_mean J X z hρ)
    (estimate_mixed J X z hρ) ?_ hR ?_
  · exact sub_nonneg.mpr (one_le_inv₀ hρ |>.mpr hρ')
  · refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self ρ⁻¹ zero_le_one)
      (by positivity : 0 ≤ R)) ?_
    rwa [← div_eq_mul_inv,div_le_iff₀ hρ]

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
