import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.SeedMask

set_option linter.style.header false

/-!
# Charging disagreements in a seed transcript

A seed disagreement is charged to the side on which its bit is one.
When both bits are one, a disagreement is charged to the first differing
label in the secondary sample. Coefficients on the positive side may
depend arbitrarily on the positive input.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths FiveEighths.Signed Finset

namespace Seed

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A B : Finset V} {ρ L R U : ℝ} {p : V → V → ℝ}

variable {X Y : Type} {l : X → V → Bool} {r : Y → V → Bool}
variable {S : V → Finset V} {f : Y → V → ℝ} {D : ℝ}

def primary (A : Finset V) (p : V → V → ℝ) (ρ : ℝ) (S : V → Finset V)
    (z : V → ℝ) (x y : V → Bool) :=
  ∑ j ∈ markedIn A y, if x j = y j then 0 else z j * full p ρ (S j) x y

def secondary (A : Finset V) (p : V → V → ℝ) (ρ : ℝ) (S : V → Finset V)
    (z : V → ℝ) (x y : V → Bool) :=
  ∑ j ∈ markedIn A y, if x j then
    z j * full p ρ (S j) x y * (1 - rowMask p univ x y j) else 0

open Classical in
omit [DecidableEq V] in
theorem primary_factor (d : Rates A p ρ L) (l : X → V → Bool) (S : V → Finset V)
    (hD : 0 ≤ D) (hf : ∀ y, ∑ j ∈ markedIn A (r y), f y j ^ 2 ≤ D) :
    Factor l r (fun x y => primary A p ρ S (f y) (l x) (r y)) (Real.sqrt (A.card * D)) := by
  refine Factor.support (fun _ => A) (fun y => markedIn A (r y))
    (fun x j => register p ρ (S j) (l x)) (fun y j k => f y j * register p ρ (S j) (r y) k)
    ?_ (Nat.cast_nonneg _) hD ?_ ?_
  · intro x y
    have sub : markedIn A (r y) ⊆ A := filter_subset _ _
    rw [inter_eq_right.mpr sub]
    refine sum_congr rfl fun j _ => ?_
    have h := dot_mul 1 (f y j) (register p ρ (S j) (l x)) (register p ρ (S j) (r y))
    simp only [one_mul,register_dot d] at h
    rw [h]
  · intro x
    simp [register_mass d]
  · intro y
    simpa only [dot_mul,register_mass d,mul_one,sq] using hf y

abbrev Tag (V : Type) := V × Full V × RowIndex V

def tag (A : Finset V) (p : V → V → ℝ) (ρ : ℝ) (S T : V → Finset V)
    (z : V → ℝ) (x : V → Bool) (i : V) (k : Tag V) :=
  if k.1 ∈ markedIn A x then z k.1 * Real.sqrt (p k.1 i) *
    (register p ρ (S k.1) x k.2.1 * rowState p (T i) x k.1 k.2.2) else 0

theorem tag_dot (d : Rates A p ρ L) (S T : V → Finset V)
    (z z' : V → ℝ) (x y : V → Bool) (i : V) :
    dot (tag A p ρ S T z x i) (tag A p ρ S T z' y i) =
      ∑ j ∈ markedIn A y, if x j then
        z j * z' j * p j i * (full p ρ (S j) x y * rowMask p (T i) x y j) else 0 := by
  rw [dot,Fintype.sum_prod_type,← sum_ite_mem_eq (markedIn A y)]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ markedIn A y
  · rw [ite_eq_left hj]
    have hja := (mem_filter.mp hj).1
    by_cases hx : x j = true
    · have hm : j ∈ markedIn A x := mem_filter.mpr ⟨hja,hx⟩
      simp only [tag,ite_eq_left hm,ite_eq_left hj,ite_eq_left hx]
      rw [← dot,dot_mul,dot_prod,register_dot d,row_dot d]
      have h := Real.mul_self_sqrt (d.rate j i)
      linear_combination z j * z' j * (full p ρ (S j) x y * rowMask p (T i) x y j) * h
    · have hm : j ∉ markedIn A x := fun h => hx (mem_filter.mp h).2
      simp [tag,hm,hx]
  · simp [tag,hj]

theorem tag_mass (d : Rates A p ρ L) (S T : V → Finset V)
    (z : V → ℝ) (x : V → Bool) (i : V) :
    dot (tag A p ρ S T z x i) (tag A p ρ S T z x i) =
      ∑ j ∈ markedIn A x, z j ^ 2 * p j i := by
  rw [tag_dot d]
  refine sum_congr rfl fun j hj => ?_
  simp only [ite_eq_left (show x j = true from (mem_filter.mp hj).2),
    full_refl,rowMask_refl,mul_one,sq]

theorem tag_total (d : Rates A p ρ L) (S T : V → Finset V)
    (z : V → ℝ) (x : V → Bool) :
    ∑ i, dot (tag A p ρ S T z x i) (tag A p ρ S T z x i) ≤
      (∑ j ∈ markedIn A x, z j ^ 2) * L := by
  simp only [tag_mass d]
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (d.length _ (mem_filter.mp hj).1) (sq_nonneg _)

open Classical in
omit [DecidableEq V] in
theorem secondary_factor (d : Rates A p ρ L) (S : V → Finset V)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hl : ∀ x, ((markedIn A (l x)).card : ℝ) ≤ R)
    (hf : ∀ y, ∑ j ∈ markedIn A (r y), f y j ^ 2 ≤ D) :
    Factor l r (fun x y => secondary A p ρ S (f y) (l x) (r y))
      (Real.sqrt (R * L * (D * L))) := by
  obtain ⟨T,hT⟩ := exists_before (univ : Finset V)
  refine Factor.balance (fun x => tag A p ρ S T (fun _ => 1) (l x))
    (fun y => tag A p ρ S T (f y) (r y)) ?_ (by positivity) (by positivity) ?_ ?_
  · intro x y
    simp only [tag_dot d,one_mul,ite_zero_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : l x j = true
    · simp only [ite_eq_left hj]
      rw [rowMask,← hT (fun i => if l x i = r y i then 1 else 1 - p j i),mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : l x i = r y i <;> simp [hi,rowMask]
      ring
    · simp [hj]
  · intro x
    refine (tag_total d S T _ _).trans (mul_le_mul_of_nonneg_right ?_ hL)
    simpa using hl x
  · intro y
    exact (tag_total d S T _ _).trans (mul_le_mul_of_nonneg_right (hf y) hL)

end Seed

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
