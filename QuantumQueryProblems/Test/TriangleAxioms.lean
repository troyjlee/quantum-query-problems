import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.Triangle

/-!
# Axiom audit: the triangle finding lower bound

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/TriangleAxioms.lean

Every declaration of the nineteen modules under `QuantumQueryProblems/Triangle/Lower/` may depend
only on `propext`, `Classical.choice` and `Quot.sound`, transitively. Any other axiom fails the
check, including `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. A module that
contributes no declaration also fails, as does a missing pin.

The checker is the library's `QuantumQueryComplexity.Test.AxiomSupport`. The pins are the
graph facts, the distributions and their positivity, Lemmas 5.3–5.6 of Cornelissen–Gilani–Zhou
with the displayed estimates used to prove them, Theorem 5.1 and Theorem 1.1, each in both oracle
models, and the triangle detection bound with the facts it rests on: the detection cost, its
monotonicity and regularity, the finder and its parts, and the detection endpoints.
-/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.Triangle.Lower.Graph,
    QuantumQueryProblems.Triangle.Lower.Distributions,
    QuantumQueryProblems.Triangle.Lower.LocalComparison,
    QuantumQueryProblems.Triangle.Lower.Degrees,
    QuantumQueryProblems.Triangle.Lower.StarAverages,
    QuantumQueryProblems.Triangle.Lower.TriangleSums,
    QuantumQueryProblems.Triangle.Lower.QueryError,
    QuantumQueryProblems.Triangle.Lower.QueryBound,
    QuantumQueryProblems.Triangle.Lower.Verifier,
    QuantumQueryProblems.Triangle.Lower.Parameters,
    QuantumQueryProblems.Triangle.Lower.Theorem51,
    QuantumQueryProblems.Triangle.Lower.Tripartite,
    QuantumQueryProblems.Triangle.Lower.Main,
    QuantumQueryProblems.Triangle.Lower.DetectCost,
    QuantumQueryProblems.Triangle.Lower.Split,
    QuantumQueryProblems.Triangle.Lower.Tests,
    QuantumQueryProblems.Triangle.Lower.FinderCost,
    QuantumQueryProblems.Triangle.Lower.Finder,
    QuantumQueryProblems.Triangle.Lower.Detection]
  pins [
    QuantumQueryProblems.Triangle.Lower.card_triEdges,
    QuantumQueryProblems.Triangle.Lower.card_triEdges_inter_le_one,
    QuantumQueryProblems.Triangle.Lower.card_tri_mem_le_maxDegree,
    QuantumQueryProblems.Triangle.Lower.avoids_negCB_iff,
    QuantumQueryProblems.Triangle.Lower.mass_pos_negDist_iff,
    QuantumQueryProblems.Triangle.Lower.uniqueTri_iff,
    QuantumQueryProblems.Triangle.Lower.probOf_uniqueTri_pos,
    QuantumQueryProblems.Triangle.Lower.mass_pos_posDist_iff,
    QuantumQueryProblems.Triangle.Lower.Z_eq,
    QuantumQueryProblems.Triangle.Lower.Z_pos,
    QuantumQueryProblems.Triangle.Lower.ZT_pos,
    QuantumQueryProblems.Triangle.Lower.rT_pos,
    QuantumQueryProblems.Triangle.Lower.probOf_uniqueTri_eq,
    QuantumQueryProblems.Triangle.Lower.posDist_mass,
    QuantumQueryProblems.Triangle.Lower.one_sub_le_probOf_plantOK,
    QuantumQueryProblems.Triangle.Lower.probOf_plantOK_eq,
    QuantumQueryProblems.Triangle.Lower.rT_eq,
    QuantumQueryProblems.Triangle.Lower.rT_le,
    QuantumQueryProblems.Triangle.Lower.mass_pos_negDist_setT,
    QuantumQueryProblems.Triangle.Lower.posDist_mass_eq,
    QuantumQueryProblems.Triangle.Lower.wvec_fourMap_mul,
    QuantumQueryProblems.Triangle.Lower.fourMap_mul_eq,
    QuantumQueryProblems.Triangle.Lower.jNormSq_fZero_le,
    QuantumQueryProblems.Triangle.Lower.jNormSq_fOne_sub_fZero_le,
    QuantumQueryProblems.Triangle.Lower.fourMap_mulVec_ket,
    QuantumQueryProblems.Triangle.Lower.jNormSq_fourMap_mul_le,
    QuantumQueryProblems.Triangle.Lower.jNormSq_fourMap_mul_le_div,
    QuantumQueryProblems.Triangle.Lower.phaseComm_fourMap_of_not_mem,
    QuantumQueryProblems.Triangle.Lower.phaseComm_fourMap_mul_of_mem,
    QuantumQueryProblems.Triangle.Lower.jNormSq_phaseComm_fourMap_mul_le,
    QuantumQueryProblems.Triangle.Lower.card_star,
    QuantumQueryProblems.Triangle.Lower.d0_le,
    QuantumQueryProblems.Triangle.Lower.p_mul_d0_le,
    QuantumQueryProblems.Triangle.Lower.prior_probOf_degIn_ge,
    QuantumQueryProblems.Triangle.Lower.negDist_probOf_maxDegIn_gt,
    QuantumQueryProblems.Triangle.Lower.hT_le_two,
    QuantumQueryProblems.Triangle.Lower.sum_hT_le,
    QuantumQueryProblems.Triangle.Lower.triOp_eq_sum_starOp,
    QuantumQueryProblems.Triangle.Lower.triAvg_le_starAvg,
    QuantumQueryProblems.Triangle.Lower.triAvg_sq_le_triAvg,
    QuantumQueryProblems.Triangle.Lower.jNormSq_triAvg_condDiff_le,
    QuantumQueryProblems.Triangle.Lower.lemma_5_4_star,
    QuantumQueryProblems.Triangle.Lower.lemma_5_4_move,
    QuantumQueryProblems.Triangle.Lower.card_triThrough_le,
    QuantumQueryProblems.Triangle.Lower.card_tri_vertex_le,
    QuantumQueryProblems.Triangle.Lower.lemma_5_5_through,
    QuantumQueryProblems.Triangle.Lower.lemma_5_5_at,
    QuantumQueryProblems.Triangle.Lower.wvec_upsilon_mul,
    QuantumQueryProblems.Triangle.Lower.upsilon_mulVec_ket,
    QuantumQueryProblems.Triangle.Lower.jNormSq_phaseComm_upsilon,
    QuantumQueryProblems.Triangle.Lower.phaseComm_fourMap_triAvg,
    QuantumQueryProblems.Triangle.Lower.triAvg_phase_comm,
    QuantumQueryProblems.Triangle.Lower.phaseComm_fourMap_triAvg_eq_zero,
    QuantumQueryProblems.Triangle.Lower.sum_A_le,
    QuantumQueryProblems.Triangle.Lower.sum_B_le,
    QuantumQueryProblems.Triangle.Lower.lemma_5_6,
    QuantumQueryProblems.Triangle.Lower.triVerifier_accepts_iff,
    QuantumQueryProblems.Triangle.Lower.not_triOut_of_mass_pos_negDist,
    QuantumQueryProblems.Triangle.Lower.one_le_paramR,
    QuantumQueryProblems.Triangle.Lower.alphaQ_paramR_le,
    QuantumQueryProblems.Triangle.Lower.card_mul_betaQ_paramR_le,
    QuantumQueryProblems.Triangle.Lower.theorem_5_1,
    QuantumQueryProblems.Triangle.Lower.theorem_5_1_std,
    QuantumQueryProblems.Triangle.Lower.maxDegree_tripartite,
    QuantumQueryProblems.Triangle.Lower.card_edgeFinset_tripartite,
    QuantumQueryProblems.Triangle.Lower.card_tri_tripartite,
    QuantumQueryProblems.Triangle.Lower.nonempty_tri_tripartite,
    QuantumQueryProblems.Triangle.Lower.tripDensity_hyp,
    QuantumQueryProblems.Triangle.Lower.tripartite_bound,
    QuantumQueryProblems.Triangle.Lower.adjRead_liftGraph,
    QuantumQueryProblems.Triangle.Lower.triOut_of_isTriangleOut,
    QuantumQueryProblems.Triangle.Lower.not_cliqueFree_liftGraph,
    QuantumQueryProblems.Triangle.Lower.theorem_1_1,
    QuantumQueryProblems.Triangle.Lower.theorem_1_1_std,
    QuantumQueryProblems.Triangle.Lower.graphOf_adjRead,
    QuantumQueryProblems.Triangle.Lower.triDetect_adjRead,
    QuantumQueryProblems.Triangle.Lower.triDetect_padRead_pairMap,
    QuantumQueryProblems.Triangle.Lower.detCost_mem,
    QuantumQueryProblems.Triangle.Lower.detCost_mono,
    QuantumQueryProblems.Triangle.Lower.detCost_regular,
    QuantumQueryProblems.Triangle.Lower.testFun_iff,
    QuantumQueryProblems.Triangle.Lower.card_partUnion_le,
    QuantumQueryProblems.Triangle.Lower.exists_partUnion,
    QuantumQueryProblems.Triangle.Lower.hasTriIn_nextSet,
    QuantumQueryProblems.Triangle.Lower.baseDecode_good,
    QuantumQueryProblems.Triangle.Lower.exists_test,
    QuantumQueryProblems.Triangle.Lower.exists_level,
    QuantumQueryProblems.Triangle.Lower.exists_base,
    QuantumQueryProblems.Triangle.Lower.levelCost_le,
    QuantumQueryProblems.Triangle.Lower.realizes_step,
    QuantumQueryProblems.Triangle.Lower.exists_finder,
    QuantumQueryProblems.Triangle.Lower.detCost_le_of_decides,
    QuantumQueryProblems.Triangle.Lower.detCost_lower,
    QuantumQueryProblems.Triangle.Lower.detection_lower,
    QuantumQueryProblems.Triangle.Lower.detection_lower_std]
