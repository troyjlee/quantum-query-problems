import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.GraphCollision

/-!
# Axiom audit: graph collision

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/GraphCollisionAxioms.lean

Every declaration of the ten modules under `QuantumQueryProblems/GraphCollision/` may depend only
on `propext`, `Classical.choice` and `Quot.sound`, transitively. Any other axiom fails the check,
including `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. A module that contributes no
declaration also fails, as does a missing pin. (The root `QuantumQueryProblems.GraphCollision`
only imports these modules and declares nothing.)

The checker is the library's `QuantumQueryComplexity.Test.AxiomSupport`. The pins are the results
of [CGKLPZ26] formalized so far: the problem and negative inputs, edge deletion and unions,
marked volume (Definition 2.1, Lemma 2.2), the bipartite double cover (Lemma 2.3, combinatorial
part), the point–line incidence graph of Section 6, the parameter conditions (6.1), and the
adversary matrix of Section 6.1: the distributions and their supports, Lemma 6.2 (orthonormality,
completeness, `U±` orthogonal), (6.2), (6.3), Lemma 6.3 with the projection identities, the rows
and columns of `Γ`, Lemma 6.4, and Section 6.2 up to the counting: Lemma 6.5 (the local query
projections), Lemma 6.6 with its explicit constant, the weight identity, the identification of
the query mask with the mask of the library's rectangular adversary bound, and (6.5)–(6.6).
-/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.GraphCollision.Basic,
    QuantumQueryProblems.GraphCollision.Reductions,
    QuantumQueryProblems.GraphCollision.Lower.Incidence,
    QuantumQueryProblems.GraphCollision.Lower.Parameters,
    QuantumQueryProblems.GraphCollision.Lower.Distributions,
    QuantumQueryProblems.GraphCollision.Lower.Basis,
    QuantumQueryProblems.GraphCollision.Lower.Planting,
    QuantumQueryProblems.GraphCollision.Lower.Adversary,
    QuantumQueryProblems.GraphCollision.Lower.QueryProjections,
    QuantumQueryProblems.GraphCollision.Lower.IndexCount]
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
    QuantumQueryProblems.GraphCollision.Lower.ParamCond.gcK_mul_le_two,
    QuantumQueryProblems.GraphCollision.Lower.sum_negMass,
    QuantumQueryProblems.GraphCollision.Lower.negMass_pos_iff,
    QuantumQueryProblems.GraphCollision.Lower.sum_posMass,
    QuantumQueryProblems.GraphCollision.Lower.posMass_pos_iff,
    QuantumQueryProblems.GraphCollision.Lower.IsUniqueEdge.eq,
    QuantumQueryProblems.GraphCollision.Lower.isUniqueEdge_plant,
    QuantumQueryProblems.GraphCollision.Lower.phiNeg_orthonormal,
    QuantumQueryProblems.GraphCollision.Lower.phiPos_orthonormal,
    QuantumQueryProblems.GraphCollision.Lower.card_negIdx,
    QuantumQueryProblems.GraphCollision.Lower.card_posIdx,
    QuantumQueryProblems.GraphCollision.Lower.Uneg_transpose_mul,
    QuantumQueryProblems.GraphCollision.Lower.Uneg_mul_transpose,
    QuantumQueryProblems.GraphCollision.Lower.Upos_transpose_mul,
    QuantumQueryProblems.GraphCollision.Lower.Upos_mul_transpose,
    QuantumQueryProblems.GraphCollision.Lower.sum_negMass_mul_sq,
    QuantumQueryProblems.GraphCollision.Lower.sum_zF_mul_eta,
    QuantumQueryProblems.GraphCollision.Lower.card_sdiff_lineNbhd,
    QuantumQueryProblems.GraphCollision.Lower.plantB_transpose_apply,
    QuantumQueryProblems.GraphCollision.Lower.posProjBlock_mul_plantB,
    QuantumQueryProblems.GraphCollision.Lower.plantB_mul_negProj_line,
    QuantumQueryProblems.GraphCollision.Lower.graphCollision_posRead,
    QuantumQueryProblems.GraphCollision.Lower.graphCollision_negRead,
    QuantumQueryProblems.GraphCollision.Lower.posRead_injective,
    QuantumQueryProblems.GraphCollision.Lower.tildeGamma_mulVec_single_empty,
    QuantumQueryProblems.GraphCollision.Lower.norm_weightD_le_one,
    QuantumQueryProblems.GraphCollision.Lower.norm_adversaryGamma,
    QuantumQueryProblems.GraphCollision.Lower.sqrt_le_norm_tildeGamma,
    QuantumQueryProblems.GraphCollision.Lower.sqrt_le_norm_adversaryGamma,
    QuantumQueryProblems.GraphCollision.Lower.negProj_line_apply,
    QuantumQueryProblems.GraphCollision.Lower.negProj_point_apply,
    QuantumQueryProblems.GraphCollision.Lower.posProjBlock_planted_point,
    QuantumQueryProblems.GraphCollision.Lower.posProjBlock_planted_line,
    QuantumQueryProblems.GraphCollision.Lower.posProjBlock_point_on_line,
    QuantumQueryProblems.GraphCollision.Lower.posProjBlock_line_through,
    QuantumQueryProblems.GraphCollision.Lower.posProjBlock_line_apply,
    QuantumQueryProblems.GraphCollision.Lower.posProjBlock_point_apply,
    QuantumQueryProblems.GraphCollision.Lower.sum_zF_sq_mul_card_sub_one_sq,
    QuantumQueryProblems.GraphCollision.Lower.le_of_balance,
    QuantumQueryProblems.GraphCollision.Lower.norm_negProj_commutator_le,
    QuantumQueryProblems.GraphCollision.Lower.commutator_weightD,
    QuantumQueryProblems.GraphCollision.Lower.queryMask_eq_rectDOn,
    QuantumQueryProblems.GraphCollision.Lower.norm_hadamard_queryMask,
    QuantumQueryProblems.GraphCollision.Lower.posProj_mul_tildeGamma_sub,
    QuantumQueryProblems.GraphCollision.Lower.norm_hadamard_queryMask_le,
    QuantumQueryProblems.GraphCollision.Lower.norm_hadamard_queryMask_le_count]
