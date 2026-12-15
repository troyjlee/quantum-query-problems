import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketSeed
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketCosts

set_option linter.style.header false

/-!
# Search followed by filtering

First search for a marked edge whose row carries a large mass. After an
unsuccessful search all active collisions survive the public filter. Every
active row left by the filter has a small tail.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths Finset

namespace Bucket

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {A B X Y : Finset V} {F F' : Filter V}
variable {P m s t g v U ε η θ a b Z : ℝ} {k L l : ℕ}

structure AfterFilter (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V)
    (F F' : Filter V) (P U Z η θ : ℝ) (x : V → Bool) : Prop where
  valid : Valid F' B (carried U P Z)
  sub : ∀ y i, F' y i = true → F y i = true
  tail : ∀ i ∈ A, F' x i = true →
    ∑ j ∈ A ∩ marked x with 2 * η / θ ≤ rowCodegree H i j, rowCodegree H i j ≤ η / P ^ 80
  survive : HasCollision H (F x) → HasCollision H (F' x)

def FilterResult (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V)
    (F : Filter V) (P U Z η θ : ℝ) (x : V → Bool) : Option (Filter V) → Prop
  | none => HasCollision H x
  | some F' => AfterFilter H A B F F' P U Z η θ x

open Classical in
theorem Frame.filter (c : Frame G A B F k P m s t g v U)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hk : 4100 ≤ k)
    (sub : H ≤ G) (tail : ∀ i ∈ A, ∑ j ∈ A with
      2 * ActiveVolume.tolerance A.card B.card m s t g / (A.card * s / t) ≤ rowCodegree H i j,
      rowCodegree H i j ≤ normalizer P (ActiveVolume.cost A.card B.card t)
        (ActiveVolume.tolerance A.card B.card m s t g)) :
    Procedure (smallQuota P t) (ε + ε) (fun x => ((A ∩ marked x).card : ℝ) ≤ marks A.card s P)
      (FilterResult H A B F P U (ActiveVolume.cost A.card B.card t)
        (ActiveVolume.tolerance A.card B.card m s t g) (A.card * s / t)) := by
  let Z := ActiveVolume.cost A.card B.card t
  let η := ActiveVolume.tolerance A.card B.card m s t g
  let θ := A.card * s / t
  let W := normalizer P Z η
  let p := probabilities H A (2 * η / θ) s W
  have hp := o.pos
  have hs := c.dense.hs
  have hZ : 1 ≤ Z := c.cost_one
  have hη : 0 < η := c.tol_pos
  have hW : 0 < W := by unfold W normalizer; positivity
  have hθ : 1 ≤ θ := (one_le_pow₀ o.one).trans (c.theta_large o.one hk)
  obtain ⟨d,col⟩ := prob_rates hs hW hθ (c.prob_cap sub o.one) tail
  have run := Seed.search H B d (by unfold marks; positivity : 0 ≤ marks A.card s P)
    (by positivity) (by unfold heavy; positivity : 0 < heavy P s Z) o.amp
  have coin := Seed.public_filter d (by positivity) col (draws P Z) o
  rw [← Nat.add_zero (smallQuota P t)]
  refine (run.weaken (fun _ => id) (fun _ _ _ => id) (c.seed_budget o) o.amp_small).bind
    o.error.le ?_
  rintro (_ | _)
  · refine (coin.weaken (fun _ _ => trivial) (fun _ _ _ => id) le_rfl le_rfl).map
      (fun w => some (update F A w)) ?_
    intro x hx w good
    have val := valid_update c.active c.sides.disj w (labels_bound o hZ)
    refine ⟨val,update_subset w,?_,?_⟩
    · intro i hi ha
      rw [update,ite_eq_left hi] at ha
      have keep := (Bool.and_eq_true _ _ |>.mp ha).2
      have hlt : (draws P Z : ℝ) * (Seed.mass A p x i / (1 / s)) < 6 :=
        lt_of_not_ge fun h => (Ne.symm Bool.false_ne_true) (keep.symm.trans ((good i hi).2 h))
      unfold p at hlt
      rw [prob_mass H _ s W x hi] at hlt
      exact clear_threshold o.large hη hs hZ hlt
    · intro hc
      obtain ⟨u,hu,i,hi,e,hx₁,hx₂⟩ := (c.sides.mono sub).collision hc
      have hu' := c.active.2.1 x u hx₁
      have hi' := c.active.2.1 x i hx₂
      have hm : Seed.mass A p x i ≤ heavy P s Z := le_of_not_ge fun h =>
        Bool.false_ne_true (hx.2.2 ⟨i,hi,u,hu,e.symm,hi',hu',h⟩)
      refine ⟨u,i,e,(val.2.2 x u hu).symm.trans hu',?_⟩
      rw [update,ite_eq_left hi,Bool.and_eq_true]
      refine ⟨hx₂,(good i hi).1 (le_trans ?_ (heavy_threshold o.large hs hZ))⟩
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (by positivity))
        (Nat.cast_nonneg _)
  · refine Procedure.ret none ?_ o.error.le
    intro x hx
    exact by_contra fun hn => (Ne.symm Bool.false_ne_true) (hx.2.1 hn)

end Bucket

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
