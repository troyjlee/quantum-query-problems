import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.WeldedTrees

/-!
# Axiom audit: the welded trees model

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/WeldedTreesAxioms.lean

Every declaration of the model modules and of the WT7 modules under
`QuantumQueryProblems/WeldedTrees/` may depend only on `propext`, `Classical.choice` and
`Quot.sound`, transitively. Any other axiom fails the check, including `sorryAx`,
`Lean.ofReduceBool` and `Lean.trustCompiler`. A module that contributes no declaration also
fails, as does a missing pin. (`WeldedTrees/Lower/Main.lean`, the endpoints of [WT26]
Theorems 4.1 and 1.1, is not audited yet: its proofs come in later milestones.)

The checker is the library's `QuantumQueryComplexity.Test.AxiomSupport`. The pins are the results
of [WT26] Section 3.1 formalized so far (milestone WT1): the word-XOR oracle is an involution and
unitary; labels are addressed by their binary words; the column sizes and the color counts of
Lemma 3.2; the neighbor functions are involutions on structural vertices and on labels; the
permuted classes are large (Observation 3.3) and the weld classes have order `N`; the single-cycle
event has positive probability, `D_sing` is uniform on it, and every input in its support is a
valid labelled welded trees instance. Milestone WT7 adds the generic hybrid argument along a
coupling, the generic sequential coupling of a random bijection with a uniform one, the coupling
of `D_prod` and `D_sing` with disagreement at most `4n/2^n`, and Lemma 4.13.
-/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.WeldedTrees.WordOracle,
    QuantumQueryProblems.WeldedTrees.Basic,
    QuantumQueryProblems.WeldedTrees.Graph,
    QuantumQueryProblems.WeldedTrees.Oracle,
    QuantumQueryProblems.WeldedTrees.Distributions,
    QuantumQueryProblems.WeldedTrees.Paths,
    QuantumQueryProblems.WeldedTrees.WordHybrid,
    QuantumQueryProblems.WeldedTrees.SeqCoupling,
    QuantumQueryProblems.WeldedTrees.Lower.SingleCycle]
  pins [
    QuantumQueryProblems.WeldedTrees.wordOracleMap_involutive,
    QuantumQueryProblems.WeldedTrees.wordOracleMat_mem_unitaryGroup,
    QuantumQueryProblems.WeldedTrees.wordLabel?_labelWord,
    QuantumQueryProblems.WeldedTrees.one_le_treeSize,
    QuantumQueryProblems.WeldedTrees.SVert.card_col,
    QuantumQueryProblems.WeldedTrees.SVert.card_parentColor_depth,
    QuantumQueryProblems.WeldedTrees.nbSV_nbSV,
    QuantumQueryProblems.WeldedTrees.nbLabel_nbLabel,
    QuantumQueryProblems.WeldedTrees.card_edgeSet_ge,
    QuantumQueryProblems.WeldedTrees.card_edgeSet_weld,
    QuantumQueryProblems.WeldedTrees.probOf_isSingleCycle_pos,
    QuantumQueryProblems.WeldedTrees.Dsing_mass,
    QuantumQueryProblems.WeldedTrees.isWeldedTrees_of_mass_pos,
    QuantumQueryProblems.WeldedTrees.sum_mass_qNormSq_wordState_sub_le,
    QuantumQueryProblems.WeldedTrees.avgWordSuccessProb_le_of_coupling,
    QuantumQueryProblems.WeldedTrees.SeqCoupling.exists_seqKernel,
    QuantumQueryProblems.WeldedTrees.SeqCoupling.seqBound_le,
    QuantumQueryProblems.WeldedTrees.exists_coupling_Dprod_Dsing,
    QuantumQueryProblems.WeldedTrees.lemma_4_13]
