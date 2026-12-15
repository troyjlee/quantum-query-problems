import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.DegreeBucketsExistence
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.DegreeBucketsLow
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VolumeStep

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Partition and process every dense degree bucket

The partition is recalculated from the current public graph. The cost
and error allowances depend only on the initial scale.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} {A B R T : Finset V}
variable {P m s t v U q ε : ℝ} {k L l : ℕ} {F F' : Bucket.Filter V} {x : V → Bool}


namespace Bucket

variable [DecidableRel G.Adj]

open Classical in
theorem full_step (method : BucketMethod V k) (o : Overhead (Fintype.card V) P ε 400 L l)
    (c : Context G A B k P m s q t) (dense : ActiveVolume.Scale A.card B.card m s t)
    (hf : Valid F B U) (hu : 1 ≤ U) (hs : U ≤ P ^ 520 * ActiveVolume.cost A.card B.card t)
    (hv : 1 ≤ v) :
    Procedure (stepQuota P t) (stepError P ε) (Pre G A B k P m s q t F v)
      (Batch G G A B F P t v (U + raise A.card B.card P t) P) := by
  obtain ⟨D⟩ := DegreeBuckets.exists_buckets o c dense
  exact step method o c dense hf hu hs hv D (D.low_test o c)

end Bucket

end
end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
