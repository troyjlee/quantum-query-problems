import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VolumeNext
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.DegreeBuckets

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The dense filtering loop

With n halvings left, allow active volume 2^n t² on negative inputs.
The final round, at unit scale, has no surviving collision. After each
round we only keep the union of exceptional original rows.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} {A B R T : Finset V}
variable {P m s t v U q ε : ℝ} {k L l : ℕ} {F F' : Bucket.Filter V} {x : V → Bool}


namespace Bucket

open Classical in
theorem loop (method : BucketMethod V k) (o : Overhead (Fintype.card V) P ε 400 L l)
    (dense : ActiveVolume.Scale A.card B.card m s t) (n : ℕ)
    {G : SimpleGraph V} [DecidableRel G.Adj] (c : Context G A B k P m s q t)
    {U : ℝ} {F : Filter V} (hf : Valid F B U) (hu : 1 ≤ U)
    (hs : U + n * raise A.card B.card P t ≤ P ^ 520 * ActiveVolume.cost A.card B.card t) :
    Procedure ((n + 1) * stepQuota P t) (((n : ℝ) + 1) * stepError P ε)
      (Pre G A B k P m s q t F (2 ^ n)) (Done G A F P ((n + 1 : ℝ) * P)) := by
  have hp := o.pos
  have he := o.error
  have hE : 0 ≤ stepError P ε := by unfold stepError; positivity
  have hraise := raise_nonneg A B P dense.ht
  induction n generalizing G U F with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hs
    simp only [zero_add,Nat.cast_zero,one_mul,pow_zero]
    refine (full_step method o c dense hf hu hs le_rfl).map
      (Option.map Prod.fst) ?_
    rintro y _ (_|⟨S,H,f⟩) hy
    · exact hy
    refine ⟨hy.1,hy.2.1,fun hcol => ?_⟩
    exact (hy.2.2.2.2.2 hcol).resolve_right fun h => (lt_irrefl _ h.1)
  | succ n ih =>
    have hs' : U + raise A.card B.card P t + n * raise A.card B.card P t ≤
        P ^ 520 * ActiveVolume.cost A.card B.card t := by
      rw [Nat.cast_succ,add_mul,one_mul] at hs
      linarith
    have hsu : U ≤ P ^ 520 * ActiveVolume.cost A.card B.card t :=
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hraise)).trans hs
    have first := full_step method o c dense hf hu hsu
      (one_le_pow₀ (by norm_num) (n := n + 1) : 1 ≤ (2 : ℝ) ^ (n + 1))
    rw [show (n + 1 + 1) * stepQuota P t =
          stepQuota P t + (n + 1) * stepQuota P t by ring,
        Nat.cast_succ,show ((n : ℝ) + 1 + 1) * stepError P ε =
          stepError P ε + (n + 1) * stepError P ε by ring,
        show ((n : ℝ) + 1 + 1) * P = P + (n + 1) * P by ring]
    refine first.bind (by positivity) fun a => ?_
    rcases a with _|⟨S,H,f⟩
    · exact Procedure.ret none (fun _ h => h.2) (by positivity)
    by_cases hvalid : H ≤ G ∧ Valid f B (U + raise A.card B.card P t)
    · have tail := ih (c.mono hvalid.1) hvalid.2
        (hu.trans (le_add_of_nonneg_right hraise)) hs'
      let pre := fun y => Pre G A B k P m s q t F (2 ^ (n + 1)) y ∧
        Batch G G A B F P t (2 ^ (n + 1)) (U + raise A.card B.card P t) P y (some (S,H,f))
      have guarded := tail.guard (by positivity) pre (relevant G H f) (by
        intro y hy hg
        refine transfer_pre hvalid.1 hvalid.2 o.large hy.1.1 hg (by positivity) ?_
        intro hn
        simpa only [pow_succ (2 : ℝ) n] using hy.2.2.2.2.2.1 hn)
      refine guarded.map (fun out => addRows S (validate A P ((n + 1 : ℝ) * P) out)) ?_
      intro y hy out ho
      exact continue_done hvalid.1 hy.2.1 hy.2.2.1 hy.2.2.2.2.2.2 ho
    exact Procedure.ret none (fun _ h =>
      (hvalid ⟨h.2.2.2.1,h.2.2.2.2.1⟩).elim) (by positivity)

end Bucket

end
end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
