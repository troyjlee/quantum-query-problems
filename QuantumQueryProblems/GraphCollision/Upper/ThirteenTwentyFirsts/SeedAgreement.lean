import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.SeedCharge

set_option linter.style.header false

/-!
# Factoring the agreement complement and its correction

Projecting to a particular sampled seed replaces its agreement factor
by the conditional agreement given selection. The correction pays for
that discrepancy using the same first-disagreement arguments.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths FiveEighths.Signed Finset

namespace Seed

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A B : Finset V} {ρ L R U : ℝ} {p : V → V → ℝ}

variable {X Y : Type} {l : X → V → Bool} {r : Y → V → Bool}

def complementCost (a R ρ L : ℝ) :=
  Real.sqrt (a * (ρ ^ 2 * R)) + Real.sqrt (a * (ρ ^ 2 * R)) +
    Real.sqrt (R * L * (ρ ^ 2 * R * L))

omit [Fintype V] [DecidableEq V] in
theorem constant_mass {z : V → Bool} (ρ : ℝ)
    (h : ((markedIn A z).card : ℝ) ≤ R) :
    ∑ _ ∈ markedIn A z, ρ ^ 2 ≤ ρ ^ 2 * R := by
  rw [sum_const,nsmul_eq_mul,mul_comm]
  gcongr

open Classical in
omit [DecidableEq V] in
theorem complement (d : Rates A p ρ L)
    (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hl : ∀ x, ((markedIn A (l x)).card : ℝ) ≤ R)
    (hr : ∀ y, ((markedIn A (r y)).card : ℝ) ≤ R) :
    Factor l r (fun x y => 1 - full p ρ A (l x) (r y))
      (complementCost A.card R ρ L) := by
  obtain ⟨S,hS⟩ := exists_before A
  have h₁ := primary_factor d l S (f := fun _ _ => ρ) (by positivity : 0 ≤ ρ ^ 2 * R)
    (fun y => constant_mass ρ (hr y))
  have h₂ := primary_factor d r S (f := fun _ _ => ρ) (by positivity : 0 ≤ ρ ^ 2 * R)
    (fun x => constant_mass ρ (hl x))
  have h₃ := secondary_factor d S hR hL (by positivity : 0 ≤ ρ ^ 2 * R)
    hl (f := fun _ _ => ρ) (fun y => constant_mass ρ (hr y))
  refine ((h₁.add h₂.transpose).add h₃).congr fun x y => ?_
  unfold primary secondary markedIn
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib,
    show 1 - full p ρ A (l x) (r y) = _ from (hS (agree p ρ (l x) (r y))).symm]
  refine sum_congr rfl fun j _ => ?_
  rw [full_comm p ρ (S j) (r y)]
  cases hx : l x j <;> cases hy : r y j <;>
    simp [hx,hy,full,agree,branch]
  ring

def mass (A : Finset V) (p : V → V → ℝ) (y : V → Bool) (i : V) :=
  ∑ j ∈ markedIn A y, p j i

def weight (A : Finset V) (p : V → V → ℝ) (y : V → Bool) (i j : V) :=
  p j i / mass A p y i

def leave (A : Finset V) (j : V) := A \ {j}

def target (A : Finset V) (p : V → V → ℝ) (ρ : ℝ) (x y : V → Bool) (i : V) :=
  ∑ j ∈ markedIn A y, weight A p y i j * full p ρ (leave A j) x y * branch p x y j

omit [Fintype V] [DecidableEq V] in
theorem weight_sum {y : V → Bool} {i : V} (h : 0 < mass A p y i) :
    ∑ j ∈ markedIn A y, weight A p y i j = 1 := by
  unfold weight
  rw [← sum_div]
  exact div_self h.ne'

omit [DecidableEq V] in
theorem weight_sq (d : Rates A p ρ L) {y : V → Bool} {i : V} (h : 0 < mass A p y i) :
    ∑ j ∈ markedIn A y, ((1 - ρ) * weight A p y i j) ^ 2 ≤ 1 := by
  refine le_trans ?_ (weight_sum h).le
  refine sum_le_sum fun j hj => ?_
  have hp : 0 ≤ weight A p y i j := div_nonneg (d.rate j i) h.le
  have hp' : weight A p y i j ≤ 1 := (div_le_one h).mpr
    (single_le_sum (fun k _ => d.rate k i) hj)
  have hl := mul_le_of_le_one_left hp (sub_le_self (1 : ℝ) d.pos.le)
  exact (sq_le (mul_nonneg (sub_nonneg.mpr d.small) hp) (hl.trans hp')).trans hl

def correctionCost (a R L : ℝ) := Real.sqrt (a * 1) + Real.sqrt (R * L * (1 * L))

theorem correction (d : Rates A p ρ L)
    (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hl : ∀ x, ((markedIn A (l x)).card : ℝ) ≤ R)
    {i : Y → V} (hy : ∀ y, 0 < mass A p (r y) (i y)) :
    Factor l r (fun x y => full p ρ A (l x) (r y) - target A p ρ (l x) (r y) (i y))
      (correctionCost A.card R L) := by
  have h₁ := primary_factor d l (leave A) zero_le_one (fun y => weight_sq d (hy y))
  have h₂ := secondary_factor d (leave A) hR hL zero_le_one hl (fun y => weight_sq d (hy y))
  refine (h₁.add h₂).congr fun x y => ?_
  have hu : full p ρ A (l x) (r y) =
      ∑ j ∈ markedIn A (r y), weight A p (r y) (i y) j * full p ρ A (l x) (r y) := by
    rw [← sum_mul,weight_sum (hy y),one_mul]
  unfold primary secondary target
  rw [hu,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_filter.mp hj).1
  have hm : r y j = true := (mem_filter.mp hj).2
  have hf : full p ρ A (l x) (r y) =
      agree p ρ (l x) (r y) j * full p ρ (leave A j) (l x) (r y) :=
    prod_eq_mul_prod_sdiff_singleton_of_mem hj' _
  rw [hf]
  cases hx : l x j <;> simp [agree,branch,hx,hm] <;> ring

end Seed

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
