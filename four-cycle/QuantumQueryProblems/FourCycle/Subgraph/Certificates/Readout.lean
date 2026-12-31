import QuantumQueryComplexity.Quantum.Transfer.Verifier

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option synthInstance.maxSize 1600

/-!
# Reading bits after a quantum algorithm

The uniqueness step of G2 (`four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, section 7) turns a vertex
set found by the masked finder into the edge set of the copy, by reading the slots inside it.
This module provides the generic construction: run `A` for `t` XOR queries, read `v` coordinates
`qry o k` that depend on `A`'s output `o`, and output `post o bits`.

`appendRead A t qry post` is the library's `QAlg.appendVerifier A t V` for the verifier
`V = ⟨qry, _⟩` with the readout replaced by `post`: the appended algorithm makes the `v` reads
coherently and keeps the bits in ancillary registers, and its steps depend on `V` only through
`qry`. Its specification is `xorSuccessProbOn_appendRead`: after `t + v` XOR queries, the output
satisfies a relation `Good` with exactly the probability that `A`'s output `o` after `t` queries
satisfies `Good (post o bits)`, where `bits k` is the input's value at `qry o k`. The proof
compares the run with that of `appendVerifier` for the verifier that accepts `o` iff
`Good (post o bits)` (`xorState_appendRead`), whose acceptance probability the library determines
(`xorSuccessProbOn_appendVerifier`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open QuantumQueryComplexity

variable {ι O O' W X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
  [DecidableEq O] [DecidableEq O'] [Fintype X] {v : ℕ}

/-- **`A` followed by `v` reads and a classical post-processing**: run `A` for `t` XOR queries,
read the coordinates `qry o k`, `k < v`, on `A`'s output `o`, and output `post o bits`. -/
noncomputable def appendRead (A : QAlg ι Bool O W) (t : ℕ) (qry : O → Fin v → ι)
    (post : O → (Fin v → Bool) → O') : QAlg ι Bool O' (VerWS ι W v) :=
  { A.appendVerifier t ⟨qry, fun _ _ => true⟩ with
    readout := fun p => post (A.readout (p.2.2.1.1.1, p.2.2.1.1.2, p.2.2.2)) p.2.2.1.2 }

/-- The run of `appendRead` is that of `appendVerifier` for any verifier with the same reads. -/
theorem xorState_appendRead (A : QAlg ι Bool O W) (t : ℕ) (qry : O → Fin v → ι)
    (post : O → (Fin v → Bool) → O') (dec : O → (Fin v → Bool) → Bool) (a : ι → Bool) (s : ℕ) :
    xorState (appendRead A t qry post) a s = xorState (A.appendVerifier t ⟨qry, dec⟩) a s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [xorState_succ, xorState_succ, ih]
    rfl

/-- **The specification of `appendRead`**: after `t + v` XOR queries the output satisfies
`Good x` with the probability that `A`'s output `o` after `t` queries satisfies
`Good x (post o bits)`, with `bits k = read x (qry o k)`. -/
theorem xorSuccessProbOn_appendRead (A : QAlg ι Bool O W) (t : ℕ) (qry : O → Fin v → ι)
    (post : O → (Fin v → Bool) → O') (read : X → ι → Bool) (Good : X → O' → Prop)
    [∀ x, DecidablePred (Good x)] (x : X) :
    xorSuccessProbOn (appendRead A t qry post) (t + v) read Good x
      = xorSuccessProbOn A t read (fun x o => Good x (post o fun k => read x (qry o k))) x := by
  set V : Verifier ι O v := ⟨qry, fun o bits => decide (Good x (post o bits))⟩ with hV
  have h := xorSuccessProbOn_appendVerifier A t V read x
  rw [xorSuccessProbOn, xorState_appendRead A t qry post V.dec]
  have hg : goodProb (appendRead A t qry post).readout (Good x)
        (xorState (A.appendVerifier t ⟨qry, V.dec⟩) (read x) (t + v))
      = goodProb (A.appendVerifier t V).readout (fun b => b = true)
        (xorState (A.appendVerifier t V) (read x) (t + v)) := by
    rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : (A.appendVerifier t V).readout p
        = decide (Good x ((appendRead A t qry post).readout p)) := rfl
    rw [hp]
    by_cases hG : Good x ((appendRead A t qry post).readout p)
    · simp only [hG, decide_true, ite_true]
      rfl
    · simp [hG]
  rw [hg]
  exact h

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
