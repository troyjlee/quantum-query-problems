import QuantumQueryProblems.Surjectivity.SmallError.Tensor
import QuantumQueryProblems.Surjectivity.Tight

set_option linter.style.header false

/-! # Independent surjectivity blocks with one padding label -/

namespace QuantumQueryProblems.Surjectivity.SmallError

open Real Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R j k r v : ℕ}

open Lower Upper

/-- Boolean error 3^(-k). -/
def err (k : ℕ) : ℝ := (1 / 3 : ℝ) ^ k

/-- A stronger error promise also suffices for any smaller number of blocks. -/
theorem err_anti (h : j ≤ k) : err k ≤ err j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- Block multiplicities and the unused labels, each of which occurs once.
The last padding label is supplied by the count reduction. -/
private def packed (l : ℕ) (x : Fin j → Fin (r + v) → Fin r) :
    (Fin j × Fin r) ⊕ Fin l → ℕ :=
  Sum.elim (fun p => occ (x p.1) p.2) (fun _ => 1)

private theorem packed_size (l : ℕ) (x : Fin j → Fin (r + v) → Fin r) :
    size (packed l x) = j * (r + v) + l := by
  simp [packed, size, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_occ]

private theorem packed_full (l : ℕ) (x : Fin j → Fin (r + v) → Fin r) :
    full (packed l x) = ∏ i, QuantumQueryComplexity.bit (surjFun (x i)) := by
  have he (i : Fin j) : (∏ a, present (occ (x i) a)) =
      QuantumQueryComplexity.bit (surjFun (x i)) := by
    change full (occ (x i)) = _
    simp [full_eq, occ, QuantumQueryComplexity.bit, Function.Surjective,
      card_pos, Finset.Nonempty]
  simp only [packed, full, Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.elim_inl,
    Sum.elim_inr, he]
  simp [present]

private theorem packed_low (l : ℕ) (a : (Fin j × Fin r) ⊕ Fin l) :
    Low (block ind) 1 (fun x : Fin j → Fin (r + v) → Fin r => coord a (packed l x)) := by
  cases a with
  | inr a => exact Low.const 1 ((1 : ℕ) : ℝ)
  | inl p =>
    have h := Low.sum (v := block (n := j) (ind (I := Fin (r + v)) (A := Fin r)))
      (s := univ) (p := fun i : Fin (r + v) => block ind (p.1, (i, p.2)))
      (fun _ _ => Low.coord _ _)
    simpa [packed, coord, block, occ, ind, bit] using h

/-- Restrict a list to j copies of a length r+v list over r labels.
The alphabet budget reserves one unused label, and only the excess
positions jv count against the slack N-R. -/
theorem surj_blocks (hj : 0 < j) (hjk : j ≤ k) (hr : j * r < R)
    (hv : j * v + R ≤ N) :
    j * approxDegree (r + v) r (1 / 3) ≤ approxDegree N R (err k) := by
  let l := R - j * r - 1
  obtain ⟨f, hf, ha⟩ := count_approximation (ι := (Fin j × Fin r) ⊕ Fin l)
    N (show R = Fintype.card ((Fin j × Fin r) ⊕ Fin l) + 1 by simp; omega)
    (by unfold err; positivity : 0 ≤ err k)
  have h := hf.comp (packed (j := j) (r := r) (v := v) l) (packed_low l)
  apply tensor (f := fun x => QuantumQueryComplexity.bit (surjFun x)) hj
    (fun _ _ hg he => approxDegree_le hg he) h
  intro x
  rw [← packed_full l]
  apply le_trans _ (err_anti hjk)
  exact ha _ (by rw [packed_size, Nat.mul_add]; omega)

end
end QuantumQueryProblems.Surjectivity.SmallError
