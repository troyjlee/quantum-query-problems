import QuantumQueryProblems.MinimumSTCut.Upper.PhysicalMarks

set_option linter.style.header false

/-! Monotone exact bank updates after successful enumeration. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper
open Finset MinimumCut

variable {V : Type}

/-- Keep old records, using validated new records only at previously empty slots. -/
def mergeBank (B delta : EdgeBank V) : EdgeBank V where
  record e := (B.record e).orElse (fun _ => delta.record e)
  nonneg u v := by
    have hB := B.nonneg u v
    have hD := delta.nonneg u v
    cases h : B.record s(u, v) <;> simp_all
  loopless u := by
    have hB := B.loopless u
    have hD := delta.loopless u
    cases h : B.record s(u, u) <;> simp_all

theorem mergeBank_exact (G : WGraph V) {B delta : EdgeBank V}
    (hB : B.ExactFor G) (hD : delta.ExactFor G) : (mergeBank B delta).ExactFor G := by
  intro e a ha
  unfold mergeBank at ha
  cases h : B.record e with
  | none => exact hD e a (by simpa [h] using ha)
  | some b =>
    have hEq : b = a := by simpa [h] using ha
    exact (hB e b h).trans hEq

theorem mergeBank_extends {n : ℕ} (B delta : EdgeBank (Fin n)) :
    BankExtends (mergeBank B delta) B := by
  intro e a h
  simp [mergeBank, h]

theorem mergeBank_covers_delta (B delta : EdgeBank V) (e : Sym2 V)
    (he : (delta.record e).isSome) :
    ((mergeBank B delta).record e).isSome := by
  unfold mergeBank
  cases h : B.record e <;> simp [h, he]

/-- Once all physical buckets have been classified successfully and their
validated records retained, the prefix invariant advances, even as the
partition coarsens. -/
theorem coveredBefore_merge_buckets {n : ℕ} {G : WGraph (Fin n)}
    {B delta : EdgeBank (Fin n)} {P Q : Partition (Fin n)} {j : ℕ}
    (hcoarse : Coarsens Q P) (hprefix : CoveredBefore G B P j)
    (hnew : ∀ b < bandCountBase n, ∀ e ∈ bandMarks G B P Q j (2 ^ b),
      (delta.record e).isSome) :
    CoveredBefore G (mergeBank B delta) Q (j + 1) := by
  refine coveredBefore_step_of_buckets hcoarse hprefix (mergeBank_extends B delta) ?_
  intro b hb e he
  exact mergeBank_covers_delta _ _ _ (hnew b hb e he)

end QuantumQueryProblems.MinimumSTCut.Upper
