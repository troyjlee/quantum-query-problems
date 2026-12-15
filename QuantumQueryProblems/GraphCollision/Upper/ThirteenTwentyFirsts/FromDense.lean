import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Main
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.NonDense

set_option linter.style.header false

/-!
# The unrestricted bound from the dense piece alone

Both non-dense branches are supplied by concrete procedures. The dense procedure
is supplied by `BucketMethod.dense` in `FromBucket` using the proof in `BucketMethod`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

def DenseMethod (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :=
  ∀ {P ε m s q t : ℝ} {L l : ℕ}, Overhead (Fintype.card V) P ε 400 L l →
    ∀ {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V},
      Context G A B k P m s q t → ActiveVolume.Scale A.card B.card m s t →
      LocalGoal G A B k P m s q t ε

theorem DenseMethod.localMethods (dense : DenseMethod V k) (hk : 4100 ≤ k) :
    LocalMethods V k where
  dense := dense
  quadratic := by
    intro P ε m s q t e L l o G inst A B c _ pre h
    exact c.non_dense o hk pre (.inl h)
  cubic := by
    intro P ε m s q t e L l o G inst A B c _ pre h
    exact c.non_dense o hk pre (.inr h)

theorem exists_alg_of_dense (dense : DenseMethod (V × Bool) k) (hk : 4100 ≤ k)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (budget k (Fintype.card V)) id (graphCollision G) (1 / 16) :=
  exists_alg_of_local (dense.localMethods hk) G

theorem thirteenTwentyFirsts_of_dense (dense : DenseMethod (V × Bool) k) (hk : 4100 ≤ k)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      constant k * (Fintype.card V : ℝ) ^ ((13 : ℝ) / 21) *
        (1 + Real.log (Fintype.card V + 1)) ^ logPower k :=
  thirteenTwentyFirsts_of_local (dense.localMethods hk) G

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
