import QuantumQueryComplexity.Quantum.OneHot
import QuantumQueryComplexity.Quantum.Relation
import QuantumQueryComplexity.Quantum.JointState.Success

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Word-XOR queries

The welded trees oracle [WT26, (26)] answers a query with a whole word: on `|i, a⟩` it XORs the
word `x i` into the answer register, `|i, a⟩ ↦ |i, a ⊕ x i⟩`, and one such query costs one. The
library's standard oracle is the swap oracle `|i, ⊥⟩ ↔ |i, x i⟩`, and its XOR oracle is Boolean,
so this file defines the word-XOR execution of a `QAlg` and its relational success. It is the
prototype of the generic interface planned for the library (milestone P1 of
`docs/welded-trees/FORMALIZATION_PLAN.md`); it is generic in the index type `ι`, the bit
positions `κ` and the workspace `W`, and assumes nothing about welded trees.

Words are `Hot κ = κ → Bool`, with the library's bitwise XOR `hotXor` (`QuantumQueryComplexity`,
`Quantum/OneHot.lean`). The answer register of a `QAlg` is `Option (Hot κ)`; as in the library's
Boolean XOR oracle, the oracle acts on `some a` and fixes the blank answer `none`, and it fixes
the idle index `none`. An algorithm that never uses the blank answer or the idle index is exactly
an algorithm in the model of [WT26]; conversely the idle index and the blank answer can be
simulated there (an address `l > M` is answered by the zero word).

## Main definitions

* `wordOracleMap x`, `wordOracleMat x`: the word-XOR oracle on the basis and its permutation
  matrix (`wordOracleMat_mem_unitaryGroup`).
* `wordState A x t`: the state after `t` word-XOR queries.
* `wordSuccessProb A q x Good`: the probability that the readout after `q` queries satisfies the
  relation `Good`; the output type needs no `Fintype` instance (`goodProb`).
* `avgWordSuccessProb ρ`: its average over a finite distribution of inputs.
-/

namespace QuantumQueryProblems.WeldedTrees

open Matrix QuantumQueryComplexity

variable {ι κ W : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype W] [DecidableEq W]

/-- **The word-XOR oracle** on the basis: `|i, a, w⟩ ↦ |i, a ⊕ x i, w⟩`; the idle index and the
blank answer are fixed. -/
def wordOracleMap (x : ι → Hot κ) : QBasis ι (Hot κ) W → QBasis ι (Hot κ) W
  | (none, t, w) => (none, t, w)
  | (some i, t, w) => (some i, optHotXor t (x i), w)

/-- The word-XOR oracle is an involution. -/
theorem wordOracleMap_involutive (x : ι → Hot κ) :
    Function.Involutive (wordOracleMap (W := W) x) := by
  rintro ⟨_ | i, t, w⟩ <;> simp [wordOracleMap, optHotXor_optHotXor]

/-- The word-XOR oracle as a permutation of the basis. -/
def wordOraclePerm (x : ι → Hot κ) : Equiv.Perm (QBasis ι (Hot κ) W) :=
  Function.Involutive.toPerm _ (wordOracleMap_involutive x)

/-- **The word-XOR oracle** as a permutation matrix. -/
noncomputable def wordOracleMat (x : ι → Hot κ) :
    Matrix (QBasis ι (Hot κ) W) (QBasis ι (Hot κ) W) ℂ :=
  qPerm (wordOraclePerm x)

/-- The word-XOR oracle is unitary. -/
theorem wordOracleMat_mem_unitaryGroup (x : ι → Hot κ) :
    wordOracleMat (W := W) x ∈ Matrix.unitaryGroup (QBasis ι (Hot κ) W) ℂ :=
  qPerm_mem_unitaryGroup _

variable {O : Type}

/-- **The state after `t` word-XOR queries**: `U_t O_x ⋯ O_x U_0 |init⟩`. -/
noncomputable def wordState (A : QAlg ι (Hot κ) O W) (x : ι → Hot κ) :
    ℕ → (QBasis ι (Hot κ) W → ℂ)
  | 0 => A.step 0 *ᵥ A.init
  | t + 1 => A.step (t + 1) *ᵥ (wordOracleMat x *ᵥ wordState A x t)

/-- **The success probability** of `A` with `q` word-XOR queries to `x`, for a relation `Good` on
outputs: the probability that the readout of the final state satisfies `Good`. -/
noncomputable def wordSuccessProb (A : QAlg ι (Hot κ) O W) (q : ℕ) (x : ι → Hot κ)
    (Good : O → Prop) [DecidablePred Good] : ℝ :=
  goodProb A.readout Good (wordState A x q)

variable {Ω : Type} [Fintype Ω]

/-- **The average success probability** over `ρ` of `A` with `q` word-XOR queries, the input `ω`
read as `read ω` and judged by `Good ω`. -/
noncomputable def avgWordSuccessProb (ρ : FinDist Ω) (A : QAlg ι (Hot κ) O W) (q : ℕ)
    (read : Ω → ι → Hot κ) (Good : Ω → O → Prop) [∀ ω, DecidablePred (Good ω)] : ℝ :=
  ∑ ω, ρ.mass ω * wordSuccessProb A q (read ω) (Good ω)

end QuantumQueryProblems.WeldedTrees
