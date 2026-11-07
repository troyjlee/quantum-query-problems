import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.GraphCollision

/-!
# Axiom audit: graph collision

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/GraphCollisionAxioms.lean

Every declaration of the four modules under `QuantumQueryProblems/GraphCollision/` may depend only
on `propext`, `Classical.choice` and `Quot.sound`, transitively. Any other axiom fails the check,
including `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. A module that contributes no
declaration also fails, as does a missing pin. (The root `QuantumQueryProblems.GraphCollision`
only imports these modules and declares nothing.)

The checker is the library's `QuantumQueryComplexity.Test.AxiomSupport`. The pins are the results
of [CGKLPZ26] formalized so far: the problem and negative inputs, edge deletion and unions,
marked volume (Definition 2.1, Lemma 2.2), the bipartite double cover (Lemma 2.3, combinatorial
part), the point–line incidence graph of Section 6, and the parameter conditions (6.1).
-/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.GraphCollision.Basic,
    QuantumQueryProblems.GraphCollision.Reductions,
    QuantumQueryProblems.GraphCollision.Lower.Incidence,
    QuantumQueryProblems.GraphCollision.Lower.Parameters]
  pins [
    QuantumQueryProblems.GraphCollision.graphCollision_eq_true_iff,
    QuantumQueryProblems.GraphCollision.not_hasCollision_iff,
    QuantumQueryProblems.GraphCollision.HasCollision.mono,
    QuantumQueryProblems.GraphCollision.hasCollision_sup,
    QuantumQueryProblems.GraphCollision.card_commonNeighbors_self,
    QuantumQueryProblems.GraphCollision.markedVol_eq_sum_card,
    QuantumQueryProblems.GraphCollision.markedVol_eq_sum_of_partition,
    QuantumQueryProblems.GraphCollision.hasCollision_doubleCover_iff,
    QuantumQueryProblems.GraphCollision.degree_doubleCover,
    QuantumQueryProblems.GraphCollision.doubleCover_adj_snd_ne,
    QuantumQueryProblems.GraphCollision.card_doubleCover_vertices,
    QuantumQueryProblems.GraphCollision.Lower.incGraph_adj_inl_inr,
    QuantumQueryProblems.GraphCollision.Lower.card_incVertex,
    QuantumQueryProblems.GraphCollision.Lower.degree_incGraph,
    QuantumQueryProblems.GraphCollision.Lower.card_edgeFinset_incGraph,
    QuantumQueryProblems.GraphCollision.Lower.card_commonNeighbors_inl_le_one,
    QuantumQueryProblems.GraphCollision.Lower.commonNeighbors_inl_eq_empty,
    QuantumQueryProblems.GraphCollision.Lower.card_commonNeighbors_inr_le_one,
    QuantumQueryProblems.GraphCollision.Lower.gcP_mul_pow,
    QuantumQueryProblems.GraphCollision.Lower.paramCond_of_le,
    QuantumQueryProblems.GraphCollision.Lower.ParamCond.one_le_gcK_mul,
    QuantumQueryProblems.GraphCollision.Lower.ParamCond.gcK_mul_le_two]
