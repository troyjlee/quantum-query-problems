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
    QuantumQueryProblems.MinimumSTCut.Lower.Main,
    QuantumQueryProblems.MinimumSTCut.Lower.AllSizeParams,
    QuantumQueryProblems.MinimumSTCut.Lower.Padding,
    QuantumQueryProblems.MinimumSTCut.Lower.PaddedArray,
    QuantumQueryProblems.MinimumSTCut.Lower.AllSizes,
    QuantumQueryProblems.MinimumSTCut.Upper.Atoms,
    QuantumQueryProblems.MinimumSTCut.Upper.Bank,
    QuantumQueryProblems.MinimumSTCut.Upper.Candidates,
    QuantumQueryProblems.MinimumSTCut.Upper.Gain,
    QuantumQueryProblems.MinimumSTCut.Upper.MinorityUnion,
    QuantumQueryProblems.MinimumSTCut.Upper.Polarization,
    QuantumQueryProblems.MinimumSTCut.Upper.LayerEnergy,
    QuantumQueryProblems.MinimumSTCut.Upper.Acquisition,
    QuantumQueryProblems.MinimumSTCut.Upper.BoundaryCover,
    QuantumQueryProblems.MinimumSTCut.Upper.PeelingCredit,
    QuantumQueryProblems.MinimumSTCut.Upper.CoarseRefinement]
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
    QuantumQueryProblems.MinimumSTCut.Lower.ordered_shore_lower,
    QuantumQueryProblems.MinimumSTCut.Lower.stMinCut_padGraph,
    QuantumQueryProblems.MinimumSTCut.Lower.isMinSTShore_padRestrict,
    QuantumQueryProblems.MinimumSTCut.Lower.isLocal_orderedRead_padGraph,
    QuantumQueryProblems.MinimumSTCut.Lower.allSizeHardGraph_weightCap,
    QuantumQueryProblems.MinimumSTCut.Lower.allSize_padding_le,
    QuantumQueryProblems.MinimumSTCut.Lower.allSizeHardGraph_deg_eq,
    QuantumQueryProblems.MinimumSTCut.Lower.allSizeHardGraph_weightedDegree_eq,
    QuantumQueryProblems.MinimumSTCut.Lower.all_n_ordered_value_lower,
    QuantumQueryProblems.MinimumSTCut.Lower.all_n_ordered_shore_lower,
    QuantumQueryProblems.MinimumSTCut.Upper.respects_sdiff,
    QuantumQueryProblems.MinimumSTCut.Upper.crossingEdges_subset_of_coarsens,
    QuantumQueryProblems.MinimumSTCut.Upper.EdgeBank.bankMinimum_correct,
    QuantumQueryProblems.MinimumSTCut.Upper.optimum_passes_cost,
    QuantumQueryProblems.MinimumSTCut.Upper.candidate_cutWeight_le_two,
    QuantumQueryProblems.MinimumSTCut.Upper.passesGain_of_nonimproving,
    QuantumQueryProblems.MinimumSTCut.Upper.gain_le_three_eighths_of_passes,
    QuantumQueryProblems.MinimumSTCut.Upper.minorityPotential_delete_of_gain,
    QuantumQueryProblems.MinimumSTCut.Upper.minorityUnion_volume_le,
    QuantumQueryProblems.MinimumSTCut.Upper.polarization_sq,
    QuantumQueryProblems.MinimumSTCut.Upper.sum_sq_weighted,
    QuantumQueryProblems.MinimumSTCut.Upper.moved_energy_bounds,
    QuantumQueryProblems.MinimumSTCut.Upper.gainError_of_record_sandwiches,
    QuantumQueryProblems.MinimumSTCut.Upper.splitPotential_replacement,
    QuantumQueryProblems.MinimumSTCut.Upper.splitPotential_chain,
    QuantumQueryProblems.MinimumSTCut.Upper.round_marks_le_cap,
    QuantumQueryProblems.MinimumSTCut.Upper.nextAtoms_coarsens,
    QuantumQueryProblems.MinimumSTCut.Upper.peelingCredit_peel,
    QuantumQueryProblems.MinimumSTCut.Upper.coarseFold_stable,
    QuantumQueryProblems.MinimumSTCut.Upper.splitLarge_potential,
    QuantumQueryProblems.MinimumSTCut.Upper.coarseFold_weight_cap,
    QuantumQueryProblems.MinimumSTCut.Upper.terminalCoarse_weight_le]
