import QuantumQueryProblems.Surjectivity.Upper.SubsetSum

set_option linter.style.header false

/-! # Degree of the subset sum in list indicators -/

namespace QuantumQueryProblems.Surjectivity.Upper

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R d e J : ℕ} {q w : ℕ → ℝ}

/-- Number of occurrences of a in the list. -/
def occ (x : Fin N → Fin R) (a : Fin R) : ℕ := #{i | x i = a}

/-- Number of labels missing from the list. -/
def missing (x : Fin N → Fin R) : ℕ := #{a | occ x a = 0}

/-- The Boolean target is the indicator of zero missing labels. -/
theorem missing_zero (x : Fin N → Fin R) : missing x = 0 ↔ surjFun x = true := by
  simp [missing, occ, surjFun, Finset.filter_eq_empty_iff]

/-- Count the entries by their labels. -/
theorem sum_occ (x : Fin N → Fin R) : ∑ a, occ x a = N := by
  have he (a : Fin R) : occ x a = ∑ i, if x i = a then 1 else 0 := by simp [occ]
  simp only [he]
  rw [sum_comm]
  simp

/-- The exact constant term in Section 6. -/
theorem constant_eq (x : Fin N → Fin R) (w : ℕ → ℝ) :
    constantTerm (occ x) w univ 0 = (1 + w 0) ^ missing x := by
  simp only [constantTerm, ite_true, missing, ← prod_filter, prod_const]

private theorem occ_low (a : Fin R) :
    Low ind 1 (fun x : Fin N → Fin R => (occ x a : ℝ)) := by
  have h := Low.sum (v := ind) (s := univ) (p := fun i : Fin N => ind (i, a))
    (fun i _ => Low.coord _ _)
  simpa [occ, ind, bit] using h

private theorem arg_sum (I : Finset (Fin R)) (hq : Low arg d q) :
    Low ind d (fun x : Fin N → Fin R => q (∑ i ∈ I, occ x i)) := by
  apply hq.comp (fun x : Fin N → Fin R => ∑ i ∈ I, occ x i)
  intro _
  simp only [arg, Nat.cast_sum]
  exact Low.sum (p := fun i (x : Fin N → Fin R) => (occ x i : ℝ)) fun i _ => occ_low i

private theorem weights_low (I : Finset (Fin R)) (hw : Low arg e w) :
    Low ind (I.card * e) (fun x : Fin N → Fin R => ∏ i ∈ I, w (occ x i)) := by
  induction I using Finset.induction with
  | empty => simpa using Low.const (v := ind (I := Fin N) (A := Fin R)) 0 1
  | @insert i s hi ih =>
    have h : Low ind e (fun x : Fin N → Fin R => w (occ x i)) :=
      hw.comp (fun x => occ x i) (fun _ => occ_low i)
    simp only [prod_insert hi, card_insert_of_notMem hi, Nat.add_mul, one_mul]
    rw [Nat.add_comm]
    exact h.mul ih

/-- An inner approximant of degree d and weights of degree e give
degree at most J e + d after restricting to subsets of size at most J. -/
theorem truncated_low (hq : Low arg d q) (hw : Low arg e w) (J : ℕ) :
    Low ind (J * e + d) (fun x : Fin N → Fin R => truncated (occ x) w q univ J) := by
  apply Low.sum (p := fun I (x : Fin N → Fin R) =>
    (∏ i ∈ I, w (occ x i)) * q (∑ i ∈ I, occ x i))
  intro I hI
  have hle : I.card ≤ J := (mem_filter.mp hI).2
  exact ((weights_low I hw).mul (arg_sum I hq)).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right e hle) _)

/-- Constant weights require no truncation. -/
theorem total_low (hq : Low arg d q) (t : ℝ) :
    Low ind d (fun x : Fin N → Fin R => total (occ x) (fun _ => -t) q univ 0) := by
  simp only [total, zero_add]
  apply Low.sum (p := fun I (x : Fin N → Fin R) =>
    (∏ _i ∈ I, -t) * q (∑ i ∈ I, occ x i))
  intro I _
  exact (arg_sum I hq).scale _

end
end QuantumQueryProblems.Surjectivity.Upper
