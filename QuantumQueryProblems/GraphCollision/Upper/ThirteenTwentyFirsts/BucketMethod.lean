import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketFit
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketPeel
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketEnergy
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketEstimate
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Interior

set_option linter.style.header false

/-!
# The dense bucket procedure

On rejection of the rectangle and heavy-row tests every active collision
either has an exceptional endpoint or survives to the signed step. The
exceptional sets are returned for a single recursive call.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths Finset

namespace Bucket

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {A B X Y : Finset V} {F F' : Filter V}
variable {P m s t g v U ε η θ a b Z : ℝ} {k L l : ℕ}


open Classical in
theorem Frame.finish (c : Frame G A B F k P m s t g v U)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hk : 4100 ≤ k)
    (sub : H ≤ G) (hX : X ⊆ A) (hXS : (X.card : ℝ) ≤ A.card / P ^ 412)
    (hen : ∀ i ∈ A, ∑ j ∈ A, rowCodegree H i j ^ 2 ≤
      P ^ 10 * ActiveVolume.tolerance A.card B.card m s t g ^ 2 / (s ^ 2 * (A.card * s / t)))
    (F' : Filter V) :
    Procedure (smallQuota P t + (smallQuota P t + smallQuota P t)) (ε + (ε + ε))
      (fun x => (Input G A B F P m s t g v x ∧
        (HasCollision G (F x) → HasCollision H (F x) ∨ Incident G X x)) ∧
        AfterFilter H A B F F' P U (ActiveVolume.cost A.card B.card t)
          (ActiveVolume.tolerance A.card B.card m s t g) (A.card * s / t) x)
      (Good G A B F P t v U) := by
  have he := o.error
  have hp := o.one
  by_cases val : Valid F' B (carried U P (ActiveVolume.cost A.card B.card t))
  case neg => exact Procedure.ret none (fun _ hx => (val hx.2.valid).elim) (by positivity)
  refine ((c.energy_cut o hen).weaken (fun _ hx => hx.1.1.2.1) (fun _ _ _ => id)
    (c.energy_budget o) le_rfl).bind (by positivity) ?_
  intro Y
  obtain ⟨w,est⟩ := c.estimate o hk sub Y val
  refine (est.weaken (fun _ hx => ⟨hx.1.1.1.2.1,hx.2.2.2,hx.1.2.tail⟩)
    (fun _ _ _ => id) (c.active_budget o) le_rfl).bind he.le ?_
  intro out
  have hH : isolate H Y ≤ H := fun _ _ e => e.1
  have test := c.fit o (hH.trans sub) val (w out)
  refine (test.weaken (fun _ hx => ⟨hx.1.1.1.1,hx.1.1.2.sub,hx.2⟩)
    (fun _ _ _ => id) le_rfl le_rfl).map
      (Option.map (fun K => (X ∪ Y,K,F'))) ?_
  rintro x ⟨⟨⟨⟨_,hkeep⟩,after⟩,hY,hYS,_⟩,_⟩ (_ | K) ok
  · exact ok
  · obtain ⟨le,hvol,step⟩ := ok
    refine ⟨union_subset hX hY,?_,le.trans (hH.trans sub),val,after.sub,hvol,?_⟩
    · exact (merge_card (r := 411) o.large hXS hYS).trans (by gcongr; norm_num)
    · intro hc
      obtain hh | hi := hkeep hc
      · obtain hi | ha := incident_or_survive Y (after.survive hh)
        · obtain ⟨i,hiy,u,e,hi,hu⟩ := hi
          exact .inl ⟨i,mem_union_right _ hiy,u,sub e,val.2.1 x i hi,val.2.1 x u hu⟩
        · exact .inr (step ha)
      · exact .inl (hi.mono le_rfl subset_union_left)

end Bucket

open Classical in
theorem bucketMethod {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 4100 ≤ k) :
    BucketMethod V k := by
  intro P ε m s t g v U L l o G _ A B F c
  have he := o.error
  obtain ⟨H,X,sub,hX,hXS,hbound,test⟩ := c.peel o
  have seed := c.filter o hk sub (fun i hi => (hbound i hi).2)
  refine Procedure.weaken (ε := ε + ((ε + ε) + (ε + (ε + ε)))) ?_ (fun _ => id)
    (fun _ _ _ => id) (Bucket.total_budget o.large c.one) (by linarith)
  refine (test.weaken (fun _ hx => hx.2.1) (fun _ _ _ => id) le_rfl le_rfl).bind
    (by positivity) ?_
  rintro (_ | _)
  · refine (seed.weaken (fun _ hx => hx.1.2.1) (fun _ _ _ => id) le_rfl le_rfl).bind
      (by positivity) ?_
    rintro (_ | F')
    · refine Procedure.ret none ?_ (by positivity)
      intro x hx
      obtain ⟨i,u,e,hi,hu⟩ := hx.2
      exact ⟨i,u,sub e,hi,hu⟩
    · exact c.finish o hk sub hX hXS (fun i hi => (hbound i hi).1) F'
  · exact Procedure.ret none (fun _ hx => hx.2) (by positivity)

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
