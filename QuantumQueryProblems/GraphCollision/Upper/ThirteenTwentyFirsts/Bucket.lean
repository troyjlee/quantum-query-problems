import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Local
import QuantumQueryProblems.GraphCollision.Upper.ActiveVolume.Schedule

set_option linter.style.header false

/-!
# The interface for one dense bucket

A and B include the original rows and columns, including unused slots.
When restricting to a bucket, the given activity predicate can be set to
zero on rows outside the bucket. The returned predicate only loses marks.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

namespace Bucket

abbrev Filter (V : Type) := (V → Bool) → V → Bool

abbrev Output (V : Type) := Option (Finset V × SimpleGraph V × Filter V)

def Valid {V : Type} (F : Filter V) (B : Finset V) (U : ℝ) :=
  Nonempty (ActiveVolume.Local F U) ∧
  (∀ x i, F x i = true → x i = true) ∧ (∀ x, ∀ i ∈ B, x i = F x i)

variable {V : Type} [Fintype V] [DecidableEq V]

structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (F : Filter V) (k : ℕ) (P m s t g v U : ℝ) : Prop where
  sides : Sides G A B
  degrees : RectangleFrame G A B P (m / (A.card * g)) (m / B.card)
  dense : ActiveVolume.Scale A.card B.card m s t
  one : 1 ≤ t
  group : 1 ≤ g
  kept : 1 ≤ ActiveVolume.scale m s t g
  volume : 1 ≤ v
  active : Valid F B U
  positive : 1 ≤ U
  support : U ≤ P ^ 520 * ActiveVolume.cost A.card B.card t
  sample : 4 * P ^ 120 ≤ A.card * s / sampleTime k P t

def Input (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (F : Filter V)
    (P m s t g v : ℝ) (x : V → Bool) :=
  Thin G A B x ∧ ((A ∩ marked x).card : ℝ) ≤ A.card * (P * s ^ 2) ∧
  (¬HasCollision G x → NbrBounded G A x (A.card * s / t) ∧
    ((A ∩ marked (F x)).card : ℝ) ≤ P * ActiveVolume.count A.card m s t g v)

def Good (G : SimpleGraph V) (A B : Finset V) (F : Filter V)
    (P t v U : ℝ) (x : V → Bool) : Output V → Prop
  | none => HasCollision G x
  | some (S,H,F') =>
    S ⊆ A ∧ (S.card : ℝ) ≤ A.card / P ^ 410 ∧ H ≤ G ∧
    Valid F' B (U + P ^ 500 * ActiveVolume.cost A.card B.card t) ∧
    (∀ y i, F' y i = true → F y i = true) ∧
    (¬ HasCollision G x → volume H A (F' x) ≤ 2 * (v * t ^ 2 / P ^ 6)) ∧
    (HasCollision G (F x) → Incident G S x ∨ (1 < v ∧ HasCollision H (F' x)))

def quota (P t : ℝ) := ⌈P ^ 4000 * t⌉₊

end Bucket

open Classical in
def BucketMethod (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :=
  ∀ {P ε m s t g v U : ℝ} {L l : ℕ}, Overhead (Fintype.card V) P ε 400 L l →
    ∀ {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {F : Bucket.Filter V},
      Bucket.Frame G A B F k P m s t g v U →
      Procedure (Bucket.quota P t) (32 * ε) (Bucket.Input G A B F P m s t g v)
        (Bucket.Good G A B F P t v U)

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
