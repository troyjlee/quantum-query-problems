import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.SeedAgreement

set_option linter.style.header false

/-!
# Revealing a marked row by secondary samples

On an input with a designated collision, add the projections for its row
over all marked seeds. Their pairwise inner products are the products of
the individual masses. The excess in squared norm comes only from the
diagonal.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths FiveEighths.Signed Finset

namespace Seed

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A B : Finset V} {ρ L R U : ℝ} {p : V → V → ℝ}

def pinSum (A : Finset V) (p : V → V → ℝ) (ρ : ℝ) (y : V → Bool) (i : V) (k : Full V) :=
  ∑ j ∈ markedIn A y, detected p ρ A y j i k

def pinned (A : Finset V) (p : V → V → ℝ) (ρ : ℝ) (y : V → Bool) (i : V) (k : Full V) :=
  (ρ * mass A p y i)⁻¹ * pinSum A p ρ y i k

variable (d : Rates A p ρ L)
include d

theorem pinSum_mass (y : V → Bool) {i : V} (hi : y i = true) :
    dot (pinSum A p ρ y i) (pinSum A p ρ y i) ≤
      (ρ * mass A p y i) ^ 2 + ρ * mass A p y i := by
  let S := markedIn A y
  let z := detected p ρ A y
  have expand : dot (pinSum A p ρ y i) (pinSum A p ρ y i) =
      ∑ j ∈ S, ∑ k ∈ S, dot (z j i) (z k i) := by
    rw [dot]
    simp only [pinSum,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [expand,pow_two,mass,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [mul_sum]
  have h : ∑ k ∈ S, (if k = j then ρ * p j i else 0) = ρ * p j i := by simp [hj]
  conv_rhs => rhs; rw [← h]
  rw [← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  by_cases heq : k = j
  · subst k
    rw [ite_eq_left rfl,show z j i = detected p ρ A y j i from rfl,detected_mass d]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  · rw [ite_eq_right heq,add_zero]
    exact (detected_cross d y (mem_filter.mp hj).1 (mem_filter.mp hk).1
      (mem_filter.mp hj).2 (mem_filter.mp hk).2 hi (Ne.symm heq)).le

theorem pinned_mass (y : V → Bool) {i : V} (hi : y i = true)
    (h : U ≤ mass A p y i) (hU : 0 < U) :
    dot (pinned A p ρ y i) (pinned A p ρ y i) ≤ 1 + 1 / (ρ * U) := by
  have hρ := d.pos
  have hm := hU.trans_le h
  unfold pinned
  rw [dot_mul]
  refine (mul_le_mul_of_nonneg_left (pinSum_mass d y hi) (mul_self_nonneg _)).trans ?_
  calc
    _ = 1 + 1 / (ρ * mass A p y i) := by field_simp
    _ ≤ _ := by gcongr

theorem pinned_dot (x y : V → Bool) {i : V} (hi : y i = true) :
    dot (register p ρ A x) (pinned A p ρ y i) =
      if x i = true then target A p ρ x y i else 0 := by
  have hρ := d.pos
  have aux : dot (register p ρ A x) (pinSum A p ρ y i) =
      ∑ j ∈ markedIn A y, dot (register p ρ A x) (detected p ρ A y j i) := by
    simp only [dot,pinSum,mul_sum]
    exact sum_comm
  unfold pinned
  have h := dot_mul 1 (ρ * mass A p y i)⁻¹ (register p ρ A x) (pinSum A p ρ y i)
  simp only [one_mul,aux] at h
  rw [h,mul_sum,target,ite_sum_zero]
  refine sum_congr rfl fun j hj => ?_
  rw [detected_dot d x y (mem_filter.mp hj).1 (mem_filter.mp hj).2 hi]
  by_cases hx : x i = true
  · rw [ite_eq_left hx,ite_eq_left hx,weight,leave,mul_inv_rev]
    field_simp
  · simp [hx]

theorem target_tag_dot (x y : V → Bool) (i : V) :
    dot (tag A p ρ (leave A) (fun _ => univ) (fun _ => 1) x i)
      (tag A p ρ (leave A) (fun _ => univ) (fun _ => (mass A p y i)⁻¹) y i) =
      target A p ρ x y i := by
  rw [tag_dot d]
  refine sum_congr rfl fun j hj => ?_
  have hm : y j = true := (mem_filter.mp hj).2
  cases hx : x j <;> simp [branch,hx,hm,weight]
  ring

theorem target_tag_mass (y : V → Bool) {i : V}
    (h : U ≤ mass A p y i) (hU : 0 < U) :
    let z := tag A p ρ (leave A) (fun _ => univ) (fun _ => (mass A p y i)⁻¹) y i
    dot z z ≤ 1 / U := by
  have hm := hU.trans_le h
  dsimp only
  rw [tag_mass d,← mul_sum,show ∑ j ∈ markedIn A y, p j i = mass A p y i from rfl]
  calc
    _ = 1 / mass A p y i := by field_simp
    _ ≤ _ := by gcongr

end Seed

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
