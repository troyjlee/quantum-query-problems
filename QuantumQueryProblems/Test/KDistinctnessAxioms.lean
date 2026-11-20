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

For the upper bound after [Bel12] (milestone KU2), the audit covers the nine `Upper` modules that
are fully proved: `Promise`, `Assignment`, `Construction`, `Shown`, `Certificate`, `Lemma9`,
`PerVertex`, `Normalization` and `Feasibility`. The pins are the promise facts, the structure of
assignments with `⋆` (the fixed point, prefix stability, monotonicity of disagreement, loading one
element), the certificate sequence and the inserted vertices, the fault lemma, `I ≠ ∅`, Lemma 9,
the contribution of one consistent vertex, the normalization and the feasibility theorem
`Upper.feasible`. `Labels` (`card_level`), `Main`, `Search`, `Restriction` and `Tight` keep the
`sorry`s of milestones KU3–KU5 and join the audit when they are proved.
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
    QuantumQueryProblems.KDistinctness.Upper.Assignment,
    QuantumQueryProblems.KDistinctness.Upper.Construction,
    QuantumQueryProblems.KDistinctness.Upper.Shown,
    QuantumQueryProblems.KDistinctness.Upper.Certificate,
    QuantumQueryProblems.KDistinctness.Upper.Lemma9,
    QuantumQueryProblems.KDistinctness.Upper.PerVertex,
    QuantumQueryProblems.KDistinctness.Upper.Normalization,
    QuantumQueryProblems.KDistinctness.Upper.Feasibility]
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
    QuantumQueryProblems.KDistinctness.Upper.feasible]
