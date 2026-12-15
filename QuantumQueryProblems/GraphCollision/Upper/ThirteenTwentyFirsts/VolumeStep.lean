import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.DegreeBucketsInput
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketUnion

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# One round of dense filtering

The low-degree test uses the original marks. Each remaining bucket gets
the same allowance for previous filters. Only negative inputs and buckets
containing a surviving collision need to satisfy the bucket promise.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} {A B R T : Finset V}
variable {P m s t v U q ε : ℝ} {k L l : ℕ} {F F' : Bucket.Filter V} {x : V → Bool}


namespace Bucket

variable [DecidableRel G.Adj]

def Pre (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (k : ℕ) (P m s q t : ℝ) (F : Filter V) (v : ℝ) (x : V → Bool) :=
  LocalInput G A B k P m s q t x ∧
  (¬HasCollision G x → volume G A (F x) ≤ v * t ^ 2)

def stepQuota (P t : ℝ) := (1 + ⌊P⌋₊) * quota P t

def stepError (P ε : ℝ) := (1 + P) * (32 * ε)

def raise (a b P t : ℝ) := P ^ 500 * ActiveVolume.cost a b t

lemma raise_nonneg (A B : Finset V) (P : ℝ) (ht : 0 < t) :
    0 ≤ raise A.card B.card P t := by
  unfold raise ActiveVolume.cost
  positivity

lemma promote (D : DegreeBuckets G A B P m s t) (hf : Valid F B U)
    (hv : 1 ≤ v) (hl : ¬HasCollision D.lowGraph x) {o : Output V}
    (ho : Batch G (D.idx.sup D.graph) A B F P t v (U + raise A.card B.card P t) D.idx.card x o) :
    Batch G G A B F P t v (U + raise A.card B.card P t) P x o := by
  have hp : 0 < P := by linarith [D.two]
  have hv' : 0 < v := by linarith
  rcases o with _|⟨S,H,f⟩
  · exact ho
  obtain ⟨hs,hsz,hg,hf',hn,hc⟩ := ho
  refine ⟨hs,hsz.trans (mul_le_mul_of_nonneg_right D.card (by positivity)),
    hg.trans (Finset.sup_le (fun i _ => D.graph_le i)),hf',fun h => ?_,
    fun h => hc (D.survive hf hl h)⟩
  exact (hn h).trans (mul_le_mul_of_nonneg_right D.card (by positivity))

open Classical in
lemma step (method : BucketMethod V k) (o : Overhead (Fintype.card V) P ε 400 L l)
    (c : Context G A B k P m s q t) (dense : ActiveVolume.Scale A.card B.card m s t)
    (hf : Valid F B U) (hu : 1 ≤ U) (hs : U ≤ P ^ 520 * ActiveVolume.cost A.card B.card t)
    (hv : 1 ≤ v) (D : DegreeBuckets G A B P m s t)
    (low : Procedure (quota P t) (32 * ε) (LocalInput G A B k P m s q t)
      (fun x (b : Bool) => if b then HasCollision G x else ¬HasCollision D.lowGraph x)) :
    Procedure (stepQuota P t) (stepError P ε) (Pre G A B k P m s q t F v)
      (Batch G G A B F P t v (U + raise A.card B.card P t) P) := by
  have he := o.error
  let pre := Pre G A B k P m s q t F v
  have pieces (i : ℕ) (hi : i ∈ D.idx) : Procedure (quota P t) (32 * ε) pre
      (Batch G (D.graph i) A B F P t v (U + raise A.card B.card P t) 1) := by
    have p := method o (D.frame c dense hf hu hs hv i hi)
    have pg := p.guard (by positivity) pre
      (fun x => ¬HasCollision G x ∨ HasCollision (D.graph i) (F x))
      (fun x hx => D.input c dense hf hx.1 (fun hn => .inr (hx.2 hn)) i hi)
    exact pg.map (D.check i _) (fun _ _ => D.guarded i hi)
  have hu' : 1 ≤ U + raise A.card B.card P t :=
    hu.trans (le_add_of_nonneg_right (raise_nonneg A B P c.scale.ht))
  have all := D.all_buckets (by positivity) hu' pieces D.idx (Subset.refl _)
  have hc : D.idx.card ≤ ⌊P⌋₊ := Nat.le_floor D.card
  have hr := low.weaken (pre' := pre) (fun _ h => h.1) (fun _ _ _ => id) le_rfl le_rfl
  refine Procedure.weaken (q := quota P t + D.idx.card * quota P t)
    (ε := 32 * ε + D.idx.card * (32 * ε)) ?_ (fun _ h => h) (fun _ _ _ => id) ?_ ?_
  · refine hr.bind (by positivity) fun b => ?_
    cases b
    · refine all.weaken (fun _ h => h.1) ?_ le_rfl le_rfl
      exact fun _ h _ ho => promote D hf hv h.2 ho
    exact Procedure.ret none (fun _ h => h.2) (by positivity)
  · rw [stepQuota,add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
  rw [stepError,add_mul,one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right D.card (by positivity)) _

end Bucket

end
end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
