import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.Collision
import QuantumQueryProblems.Test.CollisionExamples

/-!
# Axiom audit: collision

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/CollisionAxioms.lean

Every declaration of the six modules under `QuantumQueryProblems/Collision/` and of the examples
module `QuantumQueryProblems.Test.CollisionExamples` may depend only on `propext`,
`Classical.choice` and `Quot.sound`, transitively. Any other axiom fails the check, including
`sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. A module that contributes no declaration
also fails, as does a missing pin. (The root `QuantumQueryProblems.Collision` only imports these
modules and declares nothing.)

The checker is the library's `QuantumQueryComplexity.Test.AxiomSupport`. The pins are the problem
and its relabelling facts, the counting lemmas, Kutin's symmetrization (Lemma 2.2) with his
inputs, the lower bound (degree, algorithm and query-complexity forms), the BHT certificate and
upper bound, and both sandwiches.
-/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.Collision.Defs,
    QuantumQueryProblems.Collision.Counting,
    QuantumQueryProblems.Collision.Symmetrize,
    QuantumQueryProblems.Collision.Lower,
    QuantumQueryProblems.Collision.Upper,
    QuantumQueryProblems.Collision.Sandwich,
    QuantumQueryProblems.Test.CollisionExamples]
  pins [
    QuantumQueryProblems.Collision.not_isTwoToOne_of_injective,
    QuantumQueryProblems.Collision.collFun_of_injective,
    QuantumQueryProblems.Collision.collFun_of_isTwoToOne,
    QuantumQueryProblems.Collision.injective_perm_comp,
    QuantumQueryProblems.Collision.IsTwoToOne.perm_comp,
    QuantumQueryProblems.Collision.collFun_det,
    QuantumQueryProblems.Collision.card_embedding_mul_sum_perm,
    QuantumQueryProblems.Collision.card_embedding_mem_disjoint,
    QuantumQueryProblems.Collision.cast_descFactorial_eq_prod,
    QuantumQueryProblems.Collision.symAvg_le,
    QuantumQueryProblems.Collision.le_symAvg,
    QuantumQueryProblems.Collision.kutinFun_injective,
    QuantumQueryProblems.Collision.kutinFun_isTwoToOne,
    QuantumQueryProblems.Collision.card_kutinFun_fibre,
    QuantumQueryProblems.Collision.exists_symm_polynomial,
    QuantumQueryProblems.Collision.degree_lower,
    QuantumQueryProblems.Collision.queries_lower,
    QuantumQueryProblems.Collision.qQuery_lower,
    QuantumQueryProblems.Collision.hasDualOn_upper,
    QuantumQueryProblems.Collision.qQuery_upper,
    QuantumQueryProblems.Collision.qQuery_sandwich,
    QuantumQueryProblems.Collision.oneHotQQuery_lower,
    QuantumQueryProblems.Collision.oneHotQQuery_upper,
    QuantumQueryProblems.Collision.oneHotQQuery_sandwich,
    QuantumQueryProblems.Collision.Examples.symAvg_X,
    QuantumQueryProblems.Collision.Examples.symAvg_mixed,
    QuantumQueryProblems.Collision.Examples.kutin_2_1_1_2,
    QuantumQueryProblems.Collision.Examples.const_not_approx,
    QuantumQueryProblems.Collision.Examples.bht_cost_8]
