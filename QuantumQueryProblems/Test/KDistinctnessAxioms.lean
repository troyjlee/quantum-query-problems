import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.KDistinctness

/-!
# Axiom audit: the Element Distinctness search lower bound

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/KDistinctnessAxioms.lean

Every declaration of the six modules under `QuantumQueryProblems/KDistinctness/Lower/` may depend
only on `propext`, `Classical.choice` and `Quot.sound`, transitively. Any other axiom fails the
check, including `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. A module that
contributes no declaration also fails, as does a missing pin.

The checker is the library's `QuantumQueryComplexity.Test.AxiomSupport`. The pins are the shared
Equal Element machinery of [Bel26] Sections 4–6 (the knowledge system of a highlighted
collection, the Fourier norm formula, local alterations, Claim 6.4, Lemmas 6.6 and 6.8), the
Element Distinctness steps (Theorems 5.2 and 6.9, (6.4), Corollary 6.7, the relaxed bound,
Proposition 4.4 and the positivity of the strict-input count), and the four Theorem 6.10
endpoints.
-/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.KDistinctness.Lower.Partition,
    QuantumQueryProblems.KDistinctness.Lower.EqualElement,
    QuantumQueryProblems.KDistinctness.Lower.Fourier,
    QuantumQueryProblems.KDistinctness.Lower.LocalAlterations,
    QuantumQueryProblems.KDistinctness.Lower.Highlighted,
    QuantumQueryProblems.KDistinctness.Lower.ElementDistinctness]
  pins [
    QuantumQueryProblems.KDistinctness.Lower.isKnowledgeSystem_hlKnow,
    QuantumQueryProblems.KDistinctness.Lower.qNormSq_knowOp_mulVec,
    QuantumQueryProblems.KDistinctness.Lower.jNormSq_knowOp_mul,
    QuantumQueryProblems.KDistinctness.Lower.local_alterations,
    QuantumQueryProblems.KDistinctness.Lower.foldSq_boundary_le_of_isSplitOff,
    QuantumQueryProblems.KDistinctness.Lower.jNormSq_gainOp_le_of_isSplitOff,
    QuantumQueryProblems.KDistinctness.Lower.jNormSq_knowOp_singleton_le,
    QuantumQueryProblems.KDistinctness.Lower.ed_antiConc,
    QuantumQueryProblems.KDistinctness.Lower.ed_knowOp_single_le,
    QuantumQueryProblems.KDistinctness.Lower.ed_gainOp_pair_le,
    QuantumQueryProblems.KDistinctness.Lower.ed_knowledge,
    QuantumQueryProblems.KDistinctness.Lower.ed_relaxed_zq,
    QuantumQueryProblems.KDistinctness.Lower.card_uniqueCollision_pos,
    QuantumQueryProblems.KDistinctness.Lower.ed_strict_le_relaxed_zq,
    QuantumQueryProblems.KDistinctness.Lower.theorem_6_10_zq,
    QuantumQueryProblems.KDistinctness.Lower.theorem_6_10_std,
    QuantumQueryProblems.KDistinctness.Lower.theorem_6_10_zq_two_thirds,
    QuantumQueryProblems.KDistinctness.Lower.theorem_6_10_std_two_thirds]
