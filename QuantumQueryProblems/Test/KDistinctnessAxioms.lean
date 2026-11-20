import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.KDistinctness

/-!
# Axiom audit: the Element Distinctness and k-distinctness search lower bounds

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/KDistinctnessAxioms.lean

Every declaration of the ten modules under `QuantumQueryProblems/KDistinctness/Lower/` may depend
only on `propext`, `Classical.choice` and `Quot.sound`, transitively. Any other axiom fails the
check, including `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. A module that
contributes no declaration also fails, as does a missing pin.

The checker is the library's `QuantumQueryComplexity.Test.AxiomSupport`. The pins are the shared
Equal Element machinery of [Bel26] Sections 4–6 (the knowledge system of a highlighted
collection, the Fourier norm formula, local alterations, Claim 6.4, Lemmas 6.6 and 6.8), the
Element Distinctness steps (Theorems 5.2 and 6.9, (6.4), Corollary 6.7, the relaxed bound,
Proposition 4.4 and the positivity of the strict-input count), the four Theorem 6.10
endpoints, and for k-distinctness: Claim 6.5, the hard partition and the strict inputs,
Theorem 5.4, Claim 6.12, Lemma 6.14, (6.17), Corollary 6.7, Theorem 6.15, the relaxed bound,
Proposition 4.4 for every orbit, and the Theorem 6.16 endpoints.

For the upper bound after [Bel12] (milestones KU2–KU5), the audit covers all twenty-one
`Upper` modules: `Promise`, `Labels`, `Assignment`, `Construction`, `Shown`, `Certificate`,
`Lemma9`, `PerVertex`, `Normalization`, `Feasibility`, `Counting`, `Chains`, `Cost`,
`Parameters`, `CostBound`, `Main`, `SearchProg`, `Search`, `Sampling`, `TotalProg` and
`Restriction`, and the two-sided `Tight`. The pins
are the promise facts, the label count, the structure of assignments with `⋆` (the fixed point,
prefix stability, monotonicity of disagreement, loading one element), the certificate sequence and
the inserted vertices, the fault lemma, `I ≠ ∅`, Lemma 9, the contribution of one consistent vertex,
the normalization, the feasibility theorem `Upper.feasible`; for the cost, the symmetric count of
labelled sets, the avoid set, the stage-II count, the chains of equal values and the matched count,
the per-input cost of each stage, the exponent identities, the constant, the cost with the chosen
parameters, and the three endpoints `Upper.hasDualOn_kBounded`, `Upper.theorem_8_kBounded`,
`Upper.qQueryOn_kBounded_le`; for the search, restrictions and the pigeonhole over the parts, the
shrinking of a round, the error and the cost of the search program, the two search endpoints, and
the two-sided `theorem_6_16_tight` and `theorem_6_16_tight_real`; for the total function, the
binomial expectations, the product formula for independent sampling, the mean size, Markov, the good
event and its restriction, the good scale and its probability, the errors and the cost of the
random-restriction program, and the three endpoints `Upper.theorem_8`,
`Upper.theorem_8_boundedErrorQQuery`, `Upper.theorem_8_real`.
-/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.KDistinctness.Lower.Partition,
    QuantumQueryProblems.KDistinctness.Lower.EqualElement,
    QuantumQueryProblems.KDistinctness.Lower.Fourier,
    QuantumQueryProblems.KDistinctness.Lower.LocalAlterations,
    QuantumQueryProblems.KDistinctness.Lower.Highlighted,
    QuantumQueryProblems.KDistinctness.Lower.ElementDistinctness,
    QuantumQueryProblems.KDistinctness.Lower.Orbit,
    QuantumQueryProblems.KDistinctness.Lower.AntiConcentration,
    QuantumQueryProblems.KDistinctness.Lower.QueryProfile,
    QuantumQueryProblems.KDistinctness.Lower.KDistinctness,
    QuantumQueryProblems.KDistinctness.Upper.Promise,
    QuantumQueryProblems.KDistinctness.Upper.Labels,
    QuantumQueryProblems.KDistinctness.Upper.Assignment,
    QuantumQueryProblems.KDistinctness.Upper.Construction,
    QuantumQueryProblems.KDistinctness.Upper.Shown,
    QuantumQueryProblems.KDistinctness.Upper.Certificate,
    QuantumQueryProblems.KDistinctness.Upper.Lemma9,
    QuantumQueryProblems.KDistinctness.Upper.PerVertex,
    QuantumQueryProblems.KDistinctness.Upper.Normalization,
    QuantumQueryProblems.KDistinctness.Upper.Feasibility,
    QuantumQueryProblems.KDistinctness.Upper.Counting,
    QuantumQueryProblems.KDistinctness.Upper.Chains,
    QuantumQueryProblems.KDistinctness.Upper.Cost,
    QuantumQueryProblems.KDistinctness.Upper.Parameters,
    QuantumQueryProblems.KDistinctness.Upper.CostBound,
    QuantumQueryProblems.KDistinctness.Upper.Main,
    QuantumQueryProblems.KDistinctness.Upper.SearchProg,
    QuantumQueryProblems.KDistinctness.Upper.Search,
    QuantumQueryProblems.KDistinctness.Upper.Sampling,
    QuantumQueryProblems.KDistinctness.Upper.TotalProg,
    QuantumQueryProblems.KDistinctness.Upper.Restriction,
    QuantumQueryProblems.KDistinctness.Tight]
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
    QuantumQueryProblems.KDistinctness.Lower.theorem_6_10_std_two_thirds,
    QuantumQueryProblems.KDistinctness.Lower.nonempty_hlColl,
    QuantumQueryProblems.KDistinctness.Lower.nonempty_uColl,
    QuantumQueryProblems.KDistinctness.Lower.succ_mul_card_hlColl,
    QuantumQueryProblems.KDistinctness.Lower.mul_card_orbit,
    QuantumQueryProblems.KDistinctness.Lower.card_hlColl,
    QuantumQueryProblems.KDistinctness.Lower.exists_isKDPart,
    QuantumQueryProblems.KDistinctness.Lower.IsStrictFor.isUniqueKEqual,
    QuantumQueryProblems.KDistinctness.Lower.card_isStrictFor_pos,
    QuantumQueryProblems.KDistinctness.Lower.isKnowledgeSystem_kKnow,
    QuantumQueryProblems.KDistinctness.Lower.antiConc_singletons,
    QuantumQueryProblems.KDistinctness.Lower.knowOp_boundary_eq_zero_of_not_hlXi,
    QuantumQueryProblems.KDistinctness.Lower.jNormSq_xiMask_knowOp_le,
    QuantumQueryProblems.KDistinctness.Lower.kd_knowOp_one_le,
    QuantumQueryProblems.KDistinctness.Lower.kd_gainOp_le,
    QuantumQueryProblems.KDistinctness.Lower.kd_gainOp_top_le,
    QuantumQueryProblems.KDistinctness.Lower.kd_knowledge_level,
    QuantumQueryProblems.KDistinctness.Lower.kd_knowledge,
    QuantumQueryProblems.KDistinctness.Lower.kd_relaxed_zq,
    QuantumQueryProblems.KDistinctness.Lower.strict_le_relaxed_zq,
    QuantumQueryProblems.KDistinctness.Lower.theorem_6_16_profile_zq,
    QuantumQueryProblems.KDistinctness.Lower.theorem_6_16_profile_std,
    QuantumQueryProblems.KDistinctness.Lower.theorem_6_16_profile_zq_two_thirds,
    QuantumQueryProblems.KDistinctness.Lower.theorem_6_16_profile_std_two_thirds,
    QuantumQueryProblems.KDistinctness.Lower.theorem_6_16_zq,
    QuantumQueryProblems.KDistinctness.Lower.theorem_6_16_std,
    QuantumQueryProblems.KDistinctness.Lower.kd_exponent_eq,
    QuantumQueryProblems.KDistinctness.Upper.KBounded.comp,
    QuantumQueryProblems.KDistinctness.Upper.kBounded_of_kdFun_eq_false,
    QuantumQueryProblems.KDistinctness.Upper.IsUniqueKEqual.kBounded,
    QuantumQueryProblems.KDistinctness.Upper.IsUniqueKEqual.kdFun_eq_true,
    QuantumQueryProblems.KDistinctness.Upper.kdFun_eq_true_iff_of_kBounded,
    QuantumQueryProblems.KDistinctness.Upper.mem_shown_iff,
    QuantumQueryProblems.KDistinctness.Upper.mem_shown_before_iff,
    QuantumQueryProblems.KDistinctness.Upper.disagree_mono,
    QuantumQueryProblems.KDistinctness.Upper.shown_update,
    QuantumQueryProblems.KDistinctness.Upper.exists_certSeq,
    QuantumQueryProblems.KDistinctness.Upper.isVs_insertCert,
    QuantumQueryProblems.KDistinctness.Upper.a_mem_shown,
    QuantumQueryProblems.KDistinctness.Upper.agree_succ_iff,
    QuantumQueryProblems.KDistinctness.Upper.goodIdx_nonempty,
    QuantumQueryProblems.KDistinctness.Upper.block_sum,
    QuantumQueryProblems.KDistinctness.Upper.stageII_block,
    QuantumQueryProblems.KDistinctness.Upper.stageI_add_stageII,
    QuantumQueryProblems.KDistinctness.Upper.card_consistent_mul_qNorm,
    QuantumQueryProblems.KDistinctness.Upper.feasible,
    QuantumQueryProblems.KDistinctness.Upper.Label.card_level,
    QuantumQueryProblems.KDistinctness.Upper.tupleCount_cons,
    QuantumQueryProblems.KDistinctness.Upper.card_v1_tuple_mul,
    QuantumQueryProblems.KDistinctness.Upper.card_avoid_mul,
    QuantumQueryProblems.KDistinctness.Upper.card_v1_labels_mul,
    QuantumQueryProblems.KDistinctness.Upper.sum_vs_fibre_none_mul,
    QuantumQueryProblems.KDistinctness.Upper.exists_chain_of_matched,
    QuantumQueryProblems.KDistinctness.Upper.card_eqTuples_le,
    QuantumQueryProblems.KDistinctness.Upper.sum_card_matched_mul_le,
    QuantumQueryProblems.KDistinctness.Upper.sum_sq_stI_le,
    QuantumQueryProblems.KDistinctness.Upper.sum_stIBound,
    QuantumQueryProblems.KDistinctness.Upper.cost_le_pos,
    QuantumQueryProblems.KDistinctness.Upper.cost_le_neg,
    QuantumQueryProblems.KDistinctness.Upper.rho_sub_eExp,
    QuantumQueryProblems.KDistinctness.Upper.eExp_add_sum_rho,
    QuantumQueryProblems.KDistinctness.Upper.sum_rho_fExp,
    QuantumQueryProblems.KDistinctness.Upper.fExp_le_betaExp,
    QuantumQueryProblems.KDistinctness.Upper.stageConst_le,
    QuantumQueryProblems.KDistinctness.Upper.qNorm_mul_card_v1_le,
    QuantumQueryProblems.KDistinctness.Upper.matched_term_le,
    QuantumQueryProblems.KDistinctness.Upper.stageII_neg_term_le,
    QuantumQueryProblems.KDistinctness.Upper.cost_le_stageConst_pos,
    QuantumQueryProblems.KDistinctness.Upper.cost_le_stageConst_neg,
    QuantumQueryProblems.KDistinctness.Upper.hasDualOn_kBounded,
    QuantumQueryProblems.KDistinctness.Upper.theorem_8_kBounded,
    QuantumQueryProblems.KDistinctness.Upper.qQueryOn_kBounded_le,
    QuantumQueryProblems.KDistinctness.Upper.kdFun_enum_eq_true_iff,
    QuantumQueryProblems.KDistinctness.Upper.exists_posOn_restSet,
    QuantumQueryProblems.KDistinctness.Upper.card_restSet_le,
    QuantumQueryProblems.KDistinctness.Upper.round_error_le,
    QuantumQueryProblems.KDistinctness.Upper.tryParts_bad,
    QuantumQueryProblems.KDistinctness.Upper.searchProg_bad,
    QuantumQueryProblems.KDistinctness.Upper.promiseBudget_le,
    QuantumQueryProblems.KDistinctness.Upper.shrink_rpow_le,
    QuantumQueryProblems.KDistinctness.Upper.tryParts_budget,
    QuantumQueryProblems.KDistinctness.Upper.searchProg_budget,
    QuantumQueryProblems.KDistinctness.Upper.search_kBounded,
    QuantumQueryProblems.KDistinctness.Upper.search_uniqueKEqual,
    QuantumQueryProblems.KDistinctness.theorem_6_16_tight,
    QuantumQueryProblems.KDistinctness.theorem_6_16_tight_real,
    QuantumQueryProblems.KDistinctness.Upper.bexp_choose,
    QuantumQueryProblems.KDistinctness.Upper.bexp_indicator,
    QuantumQueryProblems.KDistinctness.Upper.bexp_ge_le,
    QuantumQueryProblems.KDistinctness.Upper.sum_selP_prod,
    QuantumQueryProblems.KDistinctness.Upper.sum_selP,
    QuantumQueryProblems.KDistinctness.Upper.sum_selP_card,
    QuantumQueryProblems.KDistinctness.Upper.markov_cap,
    QuantumQueryProblems.KDistinctness.Upper.kBounded_restrict,
    QuantumQueryProblems.KDistinctness.Upper.kdFun_restrict,
    QuantumQueryProblems.KDistinctness.Upper.quarter_pow_le,
    QuantumQueryProblems.KDistinctness.Upper.goodProb_ge,
    QuantumQueryProblems.KDistinctness.Upper.exists_good_scale,
    QuantumQueryProblems.KDistinctness.Upper.exists_scale_goodCap,
    QuantumQueryProblems.KDistinctness.Upper.realizes_const_law,
    QuantumQueryProblems.KDistinctness.Upper.totalProg_true_le,
    QuantumQueryProblems.KDistinctness.Upper.totalProg_false_le,
    QuantumQueryProblems.KDistinctness.Upper.one_sub_pow_mul_le,
    QuantumQueryProblems.KDistinctness.Upper.scales_budget,
    QuantumQueryProblems.KDistinctness.Upper.totalProg_budget_le,
    QuantumQueryProblems.KDistinctness.Upper.totalProg_correct,
    QuantumQueryProblems.KDistinctness.Upper.theorem_8_fin,
    QuantumQueryProblems.KDistinctness.Upper.kdFun_comp_equiv,
    QuantumQueryProblems.KDistinctness.Upper.theorem_8,
    QuantumQueryProblems.KDistinctness.Upper.theorem_8_boundedErrorQQuery,
    QuantumQueryProblems.KDistinctness.Upper.theorem_8_real]
