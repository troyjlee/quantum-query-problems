import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.WeldedTrees

/-!
# Axiom audit: the welded trees model

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/WeldedTreesAxioms.lean

Every declaration of the model modules, of the WT7 modules and of the P2–P4 modules
(`Operator`, `PermOracle/*`), of the WT2 modules (`Compressed/*`), of the WT3 modules
(`PostQuery`, `Verifier`, `Compressed/Recording`), of the WT4, WT5 and WT6 modules
(`Good/*`), of the WT8 modules (`Lower/Assembly`, `Lower/Main`, the endpoints of [WT26]
Theorems 4.1 and 1.1) and of the WT9 modules (`WordSim`, `Lower/OracleModels`) under
`QuantumQueryProblems/WeldedTrees/` may depend only on `propext`, `Classical.choice` and
`Quot.sound`, transitively. Any other axiom fails the check, including `sorryAx`,
`Lean.ofReduceBool` and `Lean.trustCompiler`. A module that contributes no declaration also
fails, as does a missing pin. The endpoints are restated in full in `WeldedTreesEndpoints.lean`.

The checker is the library's `QuantumQueryComplexity.Test.AxiomSupport`. The pins are the results
of [WT26] Section 3.1 formalized so far (milestone WT1): the word-XOR oracle is an involution and
unitary; labels are addressed by their binary words; the column sizes and the color counts of
Lemma 3.2; the neighbor functions are involutions on structural vertices and on labels; the
permuted classes are large (Observation 3.3) and the weld classes have order `N`; the single-cycle
event has positive probability, `D_sing` is uniform on it, and every input in its support is a
valid labelled welded trees instance. Milestone WT7 adds the generic hybrid argument along a
coupling, the generic sequential coupling of a random bijection with a uniform one, the coupling
of `D_prod` and `D_sing` with disagreement at most `4n/2^n`, and Lemma 4.13. Milestones P2–P4
(on top of Kim's compressed permutation oracle, audited in `KimOracleAxioms.lean`) add [WT26]
Lemmas 2.1–2.4, the database interface and level spaces, Observation 2.5, Proposition 2.6,
Observation 2.7, (13), (18), Lemma 2.8 with (15) for one register and for coherently controlled
queries on several registers, the product isometry (41) and its split at one register, joint
record levels, (46) and Lemma 3.11. Milestone WT2 adds the compressed welded trees oracles: the
register transport, `Nb_C`, the recording operators and `cpWT` (Definition 3.4), Observation 3.5,
the exact oracle `cpWT^` (Definition 3.6) with Observation 3.7 (intertwining and the sharp record
bounds `|L| ≤ 2q`, `|C| ≤ q`), and Lemma 3.8 with explicit local terms, constants and locality.
Milestone WT3 adds classical post-queries as an algorithm, loop erasure, the one-sided guarantee of
Algorithm 3.9, the verifiers and the color recovery as algorithms with `7q + 3` queries, the
purification over `D_prod`, the recorded crossing of an accepted short output, Theorem 3.12 and
the long-output bound. Milestone WT4 adds the good space of [WT26] Section 4.1: the structure of
the kernel `κ` (slots, row sums, large classes at the weld), the product form of the conditional
reference distribution, the empty start, monotonicity, compatibility with the size projectors and
algorithm steps, (53) `Π_Cross Π^{good}_t = 0`, the database facts and Observation 4.2, renaming,
the description of the good space by coefficient functions, and Lemmas 4.3–4.5 with explicit
constants. Milestone WT5 adds [WT26] Section 4.2: the small-parameter assumptions (49) and their
consequences, the coefficient representation of good vectors, the insertion and deletion estimates
(63), the block estimate (64), Lemmas 4.6–4.8 and Theorem 4.9 with explicit constants. Milestone WT6
adds [WT26] Section 4.3: Lemma 4.10 (boundary adjustment), Lemma 4.11 (class-local preservation)
and Proposition 4.12 for the exact compressed oracle, with explicit constants. Milestone WT8
assembles [WT26] Section 4.5: the leakage bound (75), the crossing probability, the transfer to
`D_sing` through the verifiers and Lemma 4.13, the complementary regime of (49), label-only outputs
by the short/long split, and the endpoints Theorem 4.1 (both output forms), Theorem 1.1 and the
query bounds (average and worst case), with explicit constants and in existential form. Milestone
WT9 adds the generic simulation of value queries by word-XOR queries (one simulated query is a fixed
routine of `2k` word queries acting as the value query on parked states with zeroed scratch words)
and, for the value oracle on the label table and for the adjacency-list oracle, the simulations
(overheads `2` and `6`), Theorem 1.1 and the query bounds (average and worst case), with explicit
constants.
-/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.WeldedTrees.WordOracle,
    QuantumQueryProblems.WeldedTrees.Basic,
    QuantumQueryProblems.WeldedTrees.Graph,
    QuantumQueryProblems.WeldedTrees.Heap,
    QuantumQueryProblems.WeldedTrees.Oracle,
    QuantumQueryProblems.WeldedTrees.Distributions,
    QuantumQueryProblems.WeldedTrees.Paths,
    QuantumQueryProblems.WeldedTrees.WordHybrid,
    QuantumQueryProblems.WeldedTrees.SeqCoupling,
    QuantumQueryProblems.WeldedTrees.Lower.SingleCycle,
    QuantumQueryProblems.WeldedTrees.Operator,
    QuantumQueryProblems.WeldedTrees.PermOracle.Database,
    QuantumQueryProblems.WeldedTrees.PermOracle.Single,
    QuantumQueryProblems.WeldedTrees.PermOracle.Registers,
    QuantumQueryProblems.WeldedTrees.PermOracle.AssignmentTest,
    QuantumQueryProblems.WeldedTrees.Compressed.Basic,
    QuantumQueryProblems.WeldedTrees.Compressed.Ordinary,
    QuantumQueryProblems.WeldedTrees.Compressed.Exact,
    QuantumQueryProblems.WeldedTrees.Compressed.Bridge,
    QuantumQueryProblems.WeldedTrees.PostQuery,
    QuantumQueryProblems.WeldedTrees.Verifier,
    QuantumQueryProblems.WeldedTrees.Compressed.Recording,
    QuantumQueryProblems.WeldedTrees.Good.Forest,
    QuantumQueryProblems.WeldedTrees.Good.Space,
    QuantumQueryProblems.WeldedTrees.Good.Coefficients,
    QuantumQueryProblems.WeldedTrees.Good.Sectors,
    QuantumQueryProblems.WeldedTrees.Good.Transfer,
    QuantumQueryProblems.WeldedTrees.Good.EdgeBlock,
    QuantumQueryProblems.WeldedTrees.Good.LabelOps,
    QuantumQueryProblems.WeldedTrees.Good.EdgeInsert,
    QuantumQueryProblems.WeldedTrees.Good.EdgeDelete,
    QuantumQueryProblems.WeldedTrees.Good.Preservation,
    QuantumQueryProblems.WeldedTrees.Good.BoundaryAdjust,
    QuantumQueryProblems.WeldedTrees.Good.ClassLocal,
    QuantumQueryProblems.WeldedTrees.Good.ExactQuery,
    QuantumQueryProblems.WeldedTrees.Lower.Assembly,
    QuantumQueryProblems.WeldedTrees.Lower.Main,
    QuantumQueryProblems.WeldedTrees.WordSim,
    QuantumQueryProblems.WeldedTrees.Lower.OracleModels]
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
    QuantumQueryProblems.WeldedTrees.lemma_4_13,
    QuantumQueryProblems.WeldedTrees.Operator.norm_sum_orthogonal_blocks,
    QuantumQueryProblems.WeldedTrees.Operator.norm_starProjection_map_sub_le,
    QuantumQueryProblems.WeldedTrees.Operator.norm_commutator_sum_le,
    QuantumQueryProblems.WeldedTrees.Operator.polar_comparison,
    QuantumQueryProblems.WeldedTrees.PermOracle.lookup_set,
    QuantumQueryProblems.WeldedTrees.PermOracle.card_completions,
    QuantumQueryProblems.WeldedTrees.PermOracle.levelLE_eq_span,
    QuantumQueryProblems.WeldedTrees.PermOracle.supported_extendsProjP,
    QuantumQueryProblems.WeldedTrees.PermOracle.pC_single_set,
    QuantumQueryProblems.WeldedTrees.PermOracle.norm_compression_sub_le,
    QuantumQueryProblems.WeldedTrees.PermOracle.isBanded_cpQuery,
    QuantumQueryProblems.WeldedTrees.PermOracle.supported_permQuery_succ,
    QuantumQueryProblems.WeldedTrees.PermOracle.supportedOn_iso_of_level,
    QuantumQueryProblems.WeldedTrees.PermOracle.norm_cpQuery_iso_sub_le,
    QuantumQueryProblems.WeldedTrees.PermOracle.exactCpQuery_iso,
    QuantumQueryProblems.WeldedTrees.PermOracle.norm_exactCpQuery_sub_le,
    QuantumQueryProblems.WeldedTrees.PermOracle.norm_prodMap,
    QuantumQueryProblems.WeldedTrees.PermOracle.supportedOn_prodIso_joint,
    QuantumQueryProblems.WeldedTrees.PermOracle.supported_extendsProjC,
    QuantumQueryProblems.WeldedTrees.PermOracle.prodIso_split,
    QuantumQueryProblems.WeldedTrees.PermOracle.supported_permQueryC_joint,
    QuantumQueryProblems.WeldedTrees.PermOracle.exactQueryC_prodIso,
    QuantumQueryProblems.WeldedTrees.PermOracle.norm_exactQueryC_sub_le,
    QuantumQueryProblems.WeldedTrees.PermOracle.norm_compressAt_sub_le,
    QuantumQueryProblems.WeldedTrees.PermOracle.norm_assignProj_iso_sub_le,
    QuantumQueryProblems.WeldedTrees.PermOracle.lemma_3_11,
    QuantumQueryProblems.WeldedTrees.Compressed.toInput_bijective,
    QuantumQueryProblems.WeldedTrees.Compressed.nbC_ofPermutation,
    QuantumQueryProblems.WeldedTrees.Compressed.cpWT_cpWT,
    QuantumQueryProblems.WeldedTrees.Compressed.norm_cpWT,
    QuantumQueryProblems.WeldedTrees.Compressed.supportedOn_cpWT,
    QuantumQueryProblems.WeldedTrees.Compressed.stdCircuit_zEmb,
    QuantumQueryProblems.WeldedTrees.Compressed.exactWT_prodIso,
    QuantumQueryProblems.WeldedTrees.Compressed.isSelfAdjoint_exactWT,
    QuantumQueryProblems.WeldedTrees.Compressed.norm_exactWT_le,
    QuantumQueryProblems.WeldedTrees.Compressed.exactRun_eq,
    QuantumQueryProblems.WeldedTrees.Compressed.stdRun_apply,
    QuantumQueryProblems.WeldedTrees.Compressed.exactRun_supportedOn,
    QuantumQueryProblems.WeldedTrees.Compressed.isSelfAdjoint_Tdiff,
    QuantumQueryProblems.WeldedTrees.Compressed.Tdiff_src,
    QuantumQueryProblems.WeldedTrees.Compressed.norm_Tdiff_le,
    QuantumQueryProblems.WeldedTrees.Compressed.bridge_identity,
    QuantumQueryProblems.WeldedTrees.Compressed.lemma_3_8,
    QuantumQueryProblems.WeldedTrees.Compressed.Tdiff_inner_eq_zero,
    QuantumQueryProblems.WeldedTrees.Compressed.Tdiff_inner_congr,
    QuantumQueryProblems.WeldedTrees.exists_postQuery,
    QuantumQueryProblems.WeldedTrees.isWalk_loopEraseL,
    QuantumQueryProblems.WeldedTrees.isColoredWalk_loopErase,
    QuantumQueryProblems.WeldedTrees.verAccept_of_isColoredWalk,
    QuantumQueryProblems.WeldedTrees.longAccept_of_isWalk,
    QuantumQueryProblems.WeldedTrees.exists_verifier,
    QuantumQueryProblems.WeldedTrees.exists_longVerifier,
    QuantumQueryProblems.WeldedTrees.exists_colorRecovery,
    QuantumQueryProblems.WeldedTrees.Compressed.avgWordSuccessProb_Dprod,
    QuantumQueryProblems.WeldedTrees.Compressed.holdsP_of_shortAccept,
    QuantumQueryProblems.WeldedTrees.Compressed.hasCrossing_of_holdsD,
    QuantumQueryProblems.WeldedTrees.Compressed.short_le,
    QuantumQueryProblems.WeldedTrees.Compressed.theorem_3_12,
    QuantumQueryProblems.WeldedTrees.Compressed.longAccept_le,
    QuantumQueryProblems.WeldedTrees.Good.AbsForest.card_le_two_mul_records,
    QuantumQueryProblems.WeldedTrees.Good.slot_inj,
    QuantumQueryProblems.WeldedTrees.Good.exists_slot,
    QuantumQueryProblems.WeldedTrees.Good.sum_kappa_eq_one,
    QuantumQueryProblems.WeldedTrees.Good.card_edgeSet_of_weldPts,
    QuantumQueryProblems.WeldedTrees.Good.condDist_eq_compWeight,
    QuantumQueryProblems.WeldedTrees.Good.fixedData_congr,
    QuantumQueryProblems.WeldedTrees.Good.empty_mem_goodSpace,
    QuantumQueryProblems.WeldedTrees.Good.goodSpace_mono,
    QuantumQueryProblems.WeldedTrees.Good.goodVec_supportedOn,
    QuantumQueryProblems.WeldedTrees.Good.goodProjW_slice,
    QuantumQueryProblems.WeldedTrees.Good.goodProjW_comm_size,
    QuantumQueryProblems.WeldedTrees.Good.diagProj_size_comp_goodProjW,
    QuantumQueryProblems.WeldedTrees.Good.algStep_mem_goodSpaceW,
    QuantumQueryProblems.WeldedTrees.Good.crossProj_comp_goodProjW,
    QuantumQueryProblems.WeldedTrees.Good.existsUnique_isDbOf,
    QuantumQueryProblems.WeldedTrees.Good.totalSize_of_isDbOf,
    QuantumQueryProblems.WeldedTrees.Good.isDbOf_iff_isIso,
    QuantumQueryProblems.WeldedTrees.Good.observation_4_2,
    QuantumQueryProblems.WeldedTrees.Good.diagProj_shape_mem_goodSpaceW,
    QuantumQueryProblems.WeldedTrees.Good.rename_mem_coefSub,
    QuantumQueryProblems.WeldedTrees.Good.goodSpaceW_eq_iSup,
    QuantumQueryProblems.WeldedTrees.Good.fixedEv_iff,
    QuantumQueryProblems.WeldedTrees.Good.lemma_4_3_point,
    QuantumQueryProblems.WeldedTrees.Good.lemma_4_3_coin_one,
    QuantumQueryProblems.WeldedTrees.Good.lemma_4_3_coin,
    QuantumQueryProblems.WeldedTrees.Good.lemma_4_4,
    QuantumQueryProblems.WeldedTrees.Good.weldDecomp_orthogonal,
    QuantumQueryProblems.WeldedTrees.Good.weldDecomp_unique,
    QuantumQueryProblems.WeldedTrees.Good.lemma_4_5,
    QuantumQueryProblems.WeldedTrees.Good.lemma_4_5_lift,
    QuantumQueryProblems.WeldedTrees.Good.approx_of_sectors,
    QuantumQueryProblems.WeldedTrees.Good.diagProj_mem_goodSpaceW_of_const,
    QuantumQueryProblems.WeldedTrees.Good.pinned_outside_mid,
    QuantumQueryProblems.WeldedTrees.Good.edgeAbsent_const,
    QuantumQueryProblems.WeldedTrees.Good.relabel_mem_goodSpace,
    QuantumQueryProblems.WeldedTrees.Good.addIso_mem_goodSpace,
    QuantumQueryProblems.WeldedTrees.Good.removeIso_mem_goodSpace,
    QuantumQueryProblems.WeldedTrees.Good.compressAt_single_of_lookup_eq_some,
    QuantumQueryProblems.WeldedTrees.Good.norm_dbMap_sq_le,
    QuantumQueryProblems.WeldedTrees.Good.exists_shape_decomp,
    QuantumQueryProblems.WeldedTrees.Good.exists_coef_repr,
    QuantumQueryProblems.WeldedTrees.Good.norm_edgeComp_goodProjW_le_of_estimates,
    QuantumQueryProblems.WeldedTrees.Good.invLabelComp_approx_goodSpaceW,
    QuantumQueryProblems.WeldedTrees.Good.forLabelComp_mem_goodSpaceW,
    QuantumQueryProblems.WeldedTrees.Good.answerXor_mem_goodSpaceW,
    QuantumQueryProblems.WeldedTrees.Good.edge_insert_estimate,
    QuantumQueryProblems.WeldedTrees.Good.edge_delete_estimate,
    QuantumQueryProblems.WeldedTrees.Good.StepSmall.mono,
    QuantumQueryProblems.WeldedTrees.Good.stepSmall_of_eq49,
    QuantumQueryProblems.WeldedTrees.Good.stepSmall_succ_of_eq49,
    QuantumQueryProblems.WeldedTrees.Good.lemma_4_6,
    QuantumQueryProblems.WeldedTrees.Good.lemma_4_7,
    QuantumQueryProblems.WeldedTrees.Good.lemma_4_8_forLabel,
    QuantumQueryProblems.WeldedTrees.Good.lemma_4_8_answer,
    QuantumQueryProblems.WeldedTrees.Good.theorem_4_9,
    QuantumQueryProblems.WeldedTrees.Good.theorem_4_9_of_eq49,
    QuantumQueryProblems.WeldedTrees.Good.norm_goodProjW_sub_union_le,
    QuantumQueryProblems.WeldedTrees.Good.Tdiff_mem_goodSpaceW_of_classPts_subset,
    QuantumQueryProblems.WeldedTrees.Good.classRepl_goodVec_mem,
    QuantumQueryProblems.WeldedTrees.Good.norm_commutator_sum_truncTdiff_le,
    QuantumQueryProblems.WeldedTrees.Good.lemma_4_10,
    QuantumQueryProblems.WeldedTrees.Good.lemma_4_11,
    QuantumQueryProblems.WeldedTrees.Good.ExactSmall.mono,
    QuantumQueryProblems.WeldedTrees.Good.exactSmall_of_eq49,
    QuantumQueryProblems.WeldedTrees.Good.proposition_4_12,
    QuantumQueryProblems.WeldedTrees.Good.proposition_4_12_of_eq49,
    QuantumQueryProblems.WeldedTrees.eq_75,
    QuantumQueryProblems.WeldedTrees.crossProb_le_of_eq49,
    QuantumQueryProblems.WeldedTrees.coloredSuccess_le_verAccept,
    QuantumQueryProblems.WeldedTrees.coloredSuccess_le_of_eq49,
    QuantumQueryProblems.WeldedTrees.one_le_bound_of_not_eq49,
    QuantumQueryProblems.WeldedTrees.labelSuccess_le_split,
    QuantumQueryProblems.WeldedTrees.labelSuccess_short_le,
    QuantumQueryProblems.WeldedTrees.labelSuccess_long_le,
    QuantumQueryProblems.WeldedTrees.bound_4_1_le_bound_1_1,
    QuantumQueryProblems.WeldedTrees.queries_ge_of_two_thirds_le,
    QuantumQueryProblems.WeldedTrees.twoThirds_le_avg_of_worstCase,
    QuantumQueryProblems.WeldedTrees.theorem_4_1_explicit,
    QuantumQueryProblems.WeldedTrees.theorem_4_1_labels_explicit,
    QuantumQueryProblems.WeldedTrees.theorem_1_1_explicit,
    QuantumQueryProblems.WeldedTrees.query_lower_bound_explicit,
    QuantumQueryProblems.WeldedTrees.query_lower_bound_worstCase_explicit,
    QuantumQueryProblems.WeldedTrees.theorem_4_1,
    QuantumQueryProblems.WeldedTrees.theorem_4_1_labels,
    QuantumQueryProblems.WeldedTrees.theorem_1_1,
    QuantumQueryProblems.WeldedTrees.query_lower_bound,
    QuantumQueryProblems.WeldedTrees.query_lower_bound_worstCase,
    QuantumQueryProblems.WeldedTrees.WordSim.block_basis,
    QuantumQueryProblems.WeldedTrees.WordSim.block_real,
    QuantumQueryProblems.WeldedTrees.exists_wordSim,
    QuantumQueryProblems.WeldedTrees.adjPort_oracleOf,
    QuantumQueryProblems.WeldedTrees.value_simulation,
    QuantumQueryProblems.WeldedTrees.adjacency_simulation,
    QuantumQueryProblems.WeldedTrees.theorem_1_1_value,
    QuantumQueryProblems.WeldedTrees.query_lower_bound_value,
    QuantumQueryProblems.WeldedTrees.query_lower_bound_worstCase_value,
    QuantumQueryProblems.WeldedTrees.theorem_1_1_adjacency,
    QuantumQueryProblems.WeldedTrees.query_lower_bound_adjacency,
    QuantumQueryProblems.WeldedTrees.query_lower_bound_worstCase_adjacency]
