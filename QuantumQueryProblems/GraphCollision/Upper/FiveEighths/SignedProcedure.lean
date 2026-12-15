import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedIsolation
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Procedure

set_option linter.style.header false

/-!
# Passing the recursive procedure to the row isolation reduction

Every negative input satisfies the row promise. Padding the recursive
program to its declared query bound therefore gives the exact pair of
promises needed for the signed combination of restrictions.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V} {q : ℕ} {ε : ℝ}

theorem Procedure.thinTest
    (p : Procedure q ε (Thin G A B) (fun x out => out = true ↔ HasCollision G x))
    (he : ε ≤ 1 / 3) : ThinTest G A B q := by
  classical
  obtain ⟨a,ha,hs⟩ := p
  refine ⟨fun x o => a.law x o,?_,?_,?_⟩
  · obtain ⟨W,_,_,b,hb⟩ := a.realizes
    refine ⟨CtrlWork V W, inferInstance, inferInstance, padAlg b a.budget (q - a.budget),
      fun x o => ?_⟩
    have h := padAlg_prob b a.budget (q - a.budget) (id x) o
    rw [Nat.add_sub_of_le ha] at h
    exact h.trans (hb x o)
  · intro x hx
    have h1 := a.sum_law x
    have h2 := hs x hx.2
    rw [Fintype.sum_bool] at h1
    simp [hx.1] at h2
    linarith only [h1,h2,he]
  · intro x hx
    have ht : Thin G A B x := fun u _ hu v _ hv h _ _ _ _ =>
      (hx ⟨u,v,hv,hu,h⟩).elim
    have h1 := a.sum_law x
    have h2 := hs x ht
    rw [Fintype.sum_bool] at h1
    simp [hx] at h2
    linarith only [h1,h2,he]

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
