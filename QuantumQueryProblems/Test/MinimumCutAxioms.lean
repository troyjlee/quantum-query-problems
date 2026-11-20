import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.MinimumCut

/-!
# Axiom audit: minimum cut

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/MinimumCutAxioms.lean

Every declaration of the twenty-two modules under `QuantumQueryProblems/MinimumCut/` may depend only
on `propext`, `Classical.choice` and `Quot.sound`, transitively. Any other axiom fails the check,
including `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. A module that contributes no
declaration also fails, as does a missing pin. (The root `QuantumQueryProblems.MinimumCut` only
imports these modules and declares nothing.)

The checker is the library's `QuantumQueryComplexity.Test.AxiomSupport`. The pins are the results of
[AL] formalized so far: weighted graphs (with the handshake lemma), cuts and the three outputs
(Section 2.1); the adjacency matrix, adjacency array and ordered adjacency array readings and the
uniqueness of the sorted table (Sections 2.3 and 6.1); Theorem 27 (exact counting) and Lemma 28
(support recovery) with their adversary matrices; the transfer of adversary bounds through readings
that query one bit at a time; the hard graphs `G_M` (labels, weights, public degrees, number of
edges), their special cuts, Lemma 30 and the minimum and approximate minimum cuts under the
promises; the locality of the ordered adjacency array and of the adjacency matrix of `G_M`; and the
endpoints: Theorem 29 (value, shore, approximate cut edges, the family, the query-complexity form)
and Corollary 31 (adjacency arrays; the adjacency matrix directly and in explicit form with
`log n`); and the same endpoints for the paper's additive oracles (Section 2.3), through the
library's two-query simulation of an additive query (`PaperOracles`). For the upper bound: atoms and
contractions (Sections 2.1 and 2.2) and Lemma 2, the weight of the contraction of the near-minimum
non-star cuts, with Claims 15 and 16 (`Upper.NearCuts`); bounded enumeration (Theorem 11) from the
prediction-tree dual, with plurality amplification (`Upper.Enumeration`); and Proposition 14 and the
subroutines of Lemma 18 other than the sparsifier, in the adjacency matrix (LearnContraction, the
extreme weights, FindMinStar; `Upper.LearnMatrix`) and the adjacency array (LearnContraction, the
extreme weights, FindMinStar; `Upper.LearnArray`); and, for the cut sparsifier, cut projections, the
canonical forest packing, one sampling round, insertion and filtering, learning the packing, the
composed sparsifier on a table of slots and its adjacency matrix and adjacency array forms with the
constant-accuracy U3 instances (`Upper.Sparsifier.Projection`, `Upper.Sparsifier.Packing`,
`Upper.Sparsifier.Sampling`, `Upper.Sparsifier.Filter`, `Upper.Sparsifier.LearnPacking`,
`Upper.Sparsifier.Main`, `Upper.Sparsifier.Matrix`, `Upper.Sparsifier.Array`).
-/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.MinimumCut.Basic,
    QuantumQueryProblems.MinimumCut.Oracle,
    QuantumQueryProblems.MinimumCut.Contraction,
    QuantumQueryProblems.MinimumCut.Lower.Counting,
    QuantumQueryProblems.MinimumCut.Lower.Transfer,
    QuantumQueryProblems.MinimumCut.Lower.HardGraph,
    QuantumQueryProblems.MinimumCut.Lower.CutClassification,
    QuantumQueryProblems.MinimumCut.Lower.OrderedArray,
    QuantumQueryProblems.MinimumCut.Lower.Main,
    QuantumQueryProblems.MinimumCut.Lower.PaperOracles,
    QuantumQueryProblems.MinimumCut.Upper.NearCuts,
    QuantumQueryProblems.MinimumCut.Upper.Enumeration,
    QuantumQueryProblems.MinimumCut.Upper.LearnMatrix,
    QuantumQueryProblems.MinimumCut.Upper.LearnArray,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Projection,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Packing,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Sampling,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Filter,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.LearnPacking,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Main,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Matrix,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Array]
  pins [
    QuantumQueryProblems.MinimumCut.WGraph.sum_deg_eq_two_mul,
    QuantumQueryProblems.MinimumCut.cutWeight_eq_sum_cutEdges,
    QuantumQueryProblems.MinimumCut.cutWeight_compl,
    QuantumQueryProblems.MinimumCut.cutEdges_compl,
    QuantumQueryProblems.MinimumCut.minCut_le,
    QuantumQueryProblems.MinimumCut.exists_isMinShore,
    QuantumQueryProblems.MinimumCut.isMinShore_iff,
    QuantumQueryProblems.MinimumCut.isMinShore_compl,
    QuantumQueryProblems.MinimumCut.IsMinShore.isApproxMinShore,
    QuantumQueryProblems.MinimumCut.isSortedTable_sortedTable,
    QuantumQueryProblems.MinimumCut.IsSortedTable.eq_sortedTable,
    QuantumQueryProblems.MinimumCut.Lower.countGamma_norm_ge,
    QuantumQueryProblems.MinimumCut.Lower.countGamma_mask_le,
    QuantumQueryProblems.MinimumCut.Lower.theorem_27,
    QuantumQueryProblems.MinimumCut.Lower.isAdvMatrixOn_johnsonGamma,
    QuantumQueryProblems.MinimumCut.Lower.johnsonGamma_norm_ge,
    QuantumQueryProblems.MinimumCut.Lower.johnsonGamma_mask_le,
    QuantumQueryProblems.MinimumCut.Lower.lemma_28,
    QuantumQueryProblems.MinimumCut.Lower.rectDOn_of_isLocal,
    QuantumQueryProblems.MinimumCut.Lower.advDOn_of_isLocal,
    QuantumQueryProblems.MinimumCut.Lower.le_of_computes_rect_local,
    QuantumQueryProblems.MinimumCut.Lower.le_of_computes_local,
    QuantumQueryProblems.MinimumCut.Lower.computesWithErrorOn_postcomp_of_solves,
    QuantumQueryProblems.MinimumCut.Lower.vtx_blk_idx,
    QuantumQueryProblems.MinimumCut.Lower.hardW_mem,
    QuantumQueryProblems.MinimumCut.Lower.deg_hardGraph_eq,
    QuantumQueryProblems.MinimumCut.Lower.card_edges_hardGraph,
    QuantumQueryProblems.MinimumCut.Lower.cutWeight_shoreLXY,
    QuantumQueryProblems.MinimumCut.Lower.cutWeight_shoreK,
    QuantumQueryProblems.MinimumCut.Lower.cutWeight_shoreLXYK,
    QuantumQueryProblems.MinimumCut.Lower.edgeDecode_cutEdges_shoreLXY,
    QuantumQueryProblems.MinimumCut.Lower.lemma_30,
    QuantumQueryProblems.MinimumCut.Lower.isMinShore_iff_of_hw_succ,
    QuantumQueryProblems.MinimumCut.Lower.minCut_of_hw_succ,
    QuantumQueryProblems.MinimumCut.Lower.isMinShore_iff_of_hw_pred,
    QuantumQueryProblems.MinimumCut.Lower.minCut_of_hw_pred,
    QuantumQueryProblems.MinimumCut.Lower.isApproxMinShore_iff_of_hw,
    QuantumQueryProblems.MinimumCut.Lower.isLocal_orderedRead,
    QuantumQueryProblems.MinimumCut.Lower.isLocal_matrixRead,
    QuantumQueryProblems.MinimumCut.Lower.value_lower_of_isLocal,
    QuantumQueryProblems.MinimumCut.Lower.shore_lower_of_isLocal,
    QuantumQueryProblems.MinimumCut.Lower.edges_lower_of_isLocal,
    QuantumQueryProblems.MinimumCut.Lower.theorem_29_family,
    QuantumQueryProblems.MinimumCut.Lower.theorem_29_value,
    QuantumQueryProblems.MinimumCut.Lower.theorem_29_shore,
    QuantumQueryProblems.MinimumCut.Lower.theorem_29_edges,
    QuantumQueryProblems.MinimumCut.Lower.theorem_29_value_qQuery,
    QuantumQueryProblems.MinimumCut.Lower.corollary_31_array_value,
    QuantumQueryProblems.MinimumCut.Lower.corollary_31_array_shore,
    QuantumQueryProblems.MinimumCut.Lower.corollary_31_array_edges,
    QuantumQueryProblems.MinimumCut.Lower.matrix_value_lower,
    QuantumQueryProblems.MinimumCut.Lower.matrix_shore_lower,
    QuantumQueryProblems.MinimumCut.Lower.matrix_edges_lower,
    QuantumQueryProblems.MinimumCut.Lower.matrix_value_qQuery,
    QuantumQueryProblems.MinimumCut.Lower.corollary_31_matrix_value,
    QuantumQueryProblems.MinimumCut.Lower.corollary_31_matrix_shore,
    QuantumQueryProblems.MinimumCut.Lower.corollary_31_matrix_edges,
    QuantumQueryProblems.MinimumCut.Lower.eq_of_orderedRead,
    QuantumQueryProblems.MinimumCut.Lower.isLocal_orderedSlotRead,
    QuantumQueryProblems.MinimumCut.Lower.theorem_29_value_add,
    QuantumQueryProblems.MinimumCut.Lower.theorem_29_shore_add,
    QuantumQueryProblems.MinimumCut.Lower.theorem_29_edges_add,
    QuantumQueryProblems.MinimumCut.Lower.theorem_29_value_qQuery_add,
    QuantumQueryProblems.MinimumCut.Lower.corollary_31_array_value_add,
    QuantumQueryProblems.MinimumCut.Lower.corollary_31_array_shore_add,
    QuantumQueryProblems.MinimumCut.Lower.corollary_31_array_edges_add,
    QuantumQueryProblems.MinimumCut.Lower.matrix_value_lower_add,
    QuantumQueryProblems.MinimumCut.Lower.matrix_shore_lower_add,
    QuantumQueryProblems.MinimumCut.Lower.matrix_edges_lower_add,
    QuantumQueryProblems.MinimumCut.Lower.matrix_value_qQuery_add,
    QuantumQueryProblems.MinimumCut.Lower.corollary_31_matrix_value_add,
    QuantumQueryProblems.MinimumCut.Lower.corollary_31_matrix_shore_add,
    QuantumQueryProblems.MinimumCut.Lower.corollary_31_matrix_edges_add,
    QuantumQueryProblems.MinimumCut.card_crossingEdges_le_crossingWeight,
    QuantumQueryProblems.MinimumCut.Upper.AL.good_card,
    QuantumQueryProblems.MinimumCut.Upper.claim_15,
    QuantumQueryProblems.MinimumCut.Upper.AL.exists_maximal_K,
    QuantumQueryProblems.MinimumCut.Upper.ALW.small_side_satW,
    QuantumQueryProblems.MinimumCut.Upper.ALW.ALW_count,
    QuantumQueryProblems.MinimumCut.Upper.respects_atoms_nearCuts,
    QuantumQueryProblems.MinimumCut.Upper.lemma_2,
    QuantumQueryProblems.MinimumCut.Upper.card_crossingEdges_atoms_nearCuts_le,
    QuantumQueryProblems.MinimumCut.Upper.scanTree_eval,
    QuantumQueryProblems.MinimumCut.Upper.scanTree_visits_le,
    QuantumQueryProblems.MinimumCut.Upper.scanTree_unpreds_le,
    QuantumQueryProblems.MinimumCut.Upper.hasDual_enumUpTo,
    QuantumQueryProblems.MinimumCut.Upper.exists_alg_of_hasDualOn,
    QuantumQueryProblems.MinimumCut.Upper.exists_enum_alg,
    QuantumQueryProblems.MinimumCut.Upper.exists_alg_amplify,
    QuantumQueryProblems.MinimumCut.Upper.theorem_11,
    QuantumQueryProblems.MinimumCut.starMin_spec,
    QuantumQueryProblems.MinimumCut.starMin_least,
    QuantumQueryProblems.MinimumCut.Upper.card_cutEdges_le,
    QuantumQueryProblems.MinimumCut.Upper.proposition_14_matrix,
    QuantumQueryProblems.MinimumCut.Upper.learnContraction_matrix,
    QuantumQueryProblems.MinimumCut.Upper.findMaxWeight_matrix,
    QuantumQueryProblems.MinimumCut.Upper.findMinWeight_matrix,
    QuantumQueryProblems.MinimumCut.Upper.findMinStar_matrix,
    QuantumQueryProblems.MinimumCut.Upper.exists_arcEnum_alg,
    QuantumQueryProblems.MinimumCut.Upper.proposition_14_array,
    QuantumQueryProblems.MinimumCut.Upper.learnContraction_array,
    QuantumQueryProblems.MinimumCut.Upper.findMaxWeight_array,
    QuantumQueryProblems.MinimumCut.Upper.findMinWeight_array,
    QuantumQueryProblems.MinimumCut.Upper.decDeg_enum,
    QuantumQueryProblems.MinimumCut.Upper.findMinStar_array,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.crosses_eq_of_reachable,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.crossing_eq_of_spans,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.crossing_nonempty_of_spans,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.crossing_eq_empty_of_card_lt,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.card_cutProjections_le,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.kruskal_subset,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.card_kruskal_le,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.spans_kruskal,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.kruskal_append_inter,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.forest_subset,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.card_forest_le,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.disjoint_forest,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.card_packing_le,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.spans_forest_of_notMem_packing,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.forest_take,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.packing_take,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.packing_threshold_reachable,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.crossing_resid_eq_empty,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.card_cutProjections_packing_le,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.coinProb_sign_tail_le,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.coinProb_round_unit_le,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.sum_mul_eq_sum_gap,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.halfSample_allCuts_shell,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.halfSample_allCuts,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.halfSample_allCuts_packing,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.spans_trans,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.mem_kruskal_iff,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.kruskal_filter_eq,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.notMem_kruskal_of_filter,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.packing_congr,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.canonOn_subset,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.card_canonOn_le,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.canonOn_congr,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.notMem_canonOn_of_subset,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.canonOn_eq_of_subset,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.canonOn_insert,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.canonOn_recover,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.mem_prio,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.prio_nodup,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.prio_pairwise,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.prio_filter_congr,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.canon_univ,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.canon_congr,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.coinProb_marks_gt_le,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.coinProb_lvl_nonempty_le,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.packBudget_le,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.learnPacking,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.learnPacking_lift,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.sparsBudget_le,
    QuantumQueryProblems.MinimumCut.Upper.Sparsifier.sparsifySlots,
    QuantumQueryProblems.MinimumCut.Upper.sparsify_matrix,
    QuantumQueryProblems.MinimumCut.Upper.sparsify_matrix_u3,
    QuantumQueryProblems.MinimumCut.Upper.sparsify_array,
    QuantumQueryProblems.MinimumCut.Upper.sparsify_array_u3]
