import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.MinimumSTCut

/-!
# Axiom audit for minimum cut with prescribed terminals

The audit checks every declaration below, including the weighted graph construction,
sorted array simulation, exact cut classification, and value and shore endpoints.
-/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.MinimumSTCut.Basic,
    QuantumQueryProblems.MinimumSTCut.Lower.HardGraph,
    QuantumQueryProblems.MinimumSTCut.Lower.Geometry,
    QuantumQueryProblems.MinimumSTCut.Lower.TwoShore,
    QuantumQueryProblems.MinimumSTCut.Lower.Classification,
    QuantumQueryProblems.MinimumSTCut.Lower.OrderedArray,
    QuantumQueryProblems.MinimumSTCut.Lower.Transfer,
    QuantumQueryProblems.MinimumSTCut.Lower.Endpoints,
    QuantumQueryProblems.MinimumSTCut.Lower.Main]
  pins [
    QuantumQueryProblems.MinimumSTCut.stMinCut,
    QuantumQueryProblems.MinimumSTCut.exists_isMinSTShore,
    QuantumQueryProblems.MinimumSTCut.Lower.hardGraph_w_mem,
    QuantumQueryProblems.MinimumSTCut.Lower.deg_hardGraph_eq,
    QuantumQueryProblems.MinimumSTCut.Lower.weightedDegree_hardGraph_eq,
    QuantumQueryProblems.MinimumSTCut.Lower.card_OffDiag,
    QuantumQueryProblems.MinimumSTCut.Lower.hardGraph_stMinCut,
    QuantumQueryProblems.MinimumSTCut.Lower.isLocal_orderedRead,
    QuantumQueryProblems.MinimumSTCut.Lower.ordered_value_lower,
    QuantumQueryProblems.MinimumSTCut.Lower.ordered_shore_lower]
