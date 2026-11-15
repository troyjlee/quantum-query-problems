import QuantumQueryComplexity.Test.AxiomSupport
import QuantumOracle.Proof.FiniteSoundness
import QuantumOracle.Proof.ConditioningSoundness
import QuantumOracle.Model.PolarEmbedding
import QuantumOracle.Proof.PolarDegree
import QuantumOracle.Proof.PolarOrthogonal
import QuantumOracle.Proof.PolarInversion
import QuantumOracle.Model.ExtensionCount
import QuantumOracle.Model.Database
import QuantumOracle.Model.Query
import QuantumOracle.Model.CompressedQuery
import QuantumOracle.Model.CompressedCoherentQuery
import QuantumOracle.Model.ExactCoherentQuery
import QuantumOracle.Proof.CoherentComparison
import QuantumOracle.Model.WorkspaceKnowledge
import QuantumOracle.Model.ConsistencyGrowth
import QuantumOracle.Model.ExactQueryGrowth
import QuantumOracle.Model.CompressedSupport

/-!
# Axiom audit: the vendored compressed permutation oracle formalization

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/KimOracleAxioms.lean

Every declaration of the 162 vendored modules under `vendor/kim-cpo/` (Sunyeop Kim's
formalization of compressed permutation oracles, IACR ePrint 2026/2135, and the part of the
Etingof representation theory formalization it uses; see `vendor/kim-cpo/README.md`) may depend
only on `propext`, `Classical.choice` and `Quot.sound`, transitively. Any other axiom fails the
check, including `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. A module that
contributes no declaration also fails, as does a missing pin.

The pins are the results used for the compression isometry of [WT26]: the local conditioning
bound with `ε = 2/√s` (`conditioning_bound`); the per-query comparison of the compressed query
and the exact query through the isometry, for every state supported on the level-`t` knowledge
space with arbitrary workspace and coherent controls, and for a fixed point
(`lifted_query_error_le`, `ordinary_error_le`); the isometry maps the uniform state to the empty
database (`candidate_uniform`), converts levels into database sizes
(`candidate_intertwines_projection`) and intertwines inversion (`candidate_intertwines`); and a
database of size `r` has `(s − r)!` completions (`card_extensions`).
-/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumOracle.Model.Database,
    QuantumOracle.Model.PermutationExtensions,
    QuantumOracle.Model.ExtensionCount,
    QuantumOracle.Model.UniformState,
    QuantumOracle.Model.CompressionIndex,
    QuantumOracle.Model.ConsistentState,
    QuantumOracle.Model.CommonDatabases,
    QuantumOracle.Model.FiniteIncidence,
    QuantumOracle.Model.ExtensionOperator,
    QuantumOracle.Model.KnowledgeSpace,
    QuantumOracle.Model.ExtensionResolution,
    QuantumOracle.Model.GramRange,
    QuantumOracle.Model.AdjointCoefficients,
    QuantumOracle.Model.ConsistencyGrowth,
    QuantumOracle.Model.Query,
    QuantumOracle.Model.AnswerSelection,
    QuantumOracle.Model.BlockOperator,
    QuantumOracle.Model.BlockSupport,
    QuantumOracle.Model.ExactCoherentQuery,
    QuantumOracle.Model.OrthonormalSwap,
    QuantumOracle.Model.CompressionBlock,
    QuantumOracle.Model.Compression,
    QuantumOracle.Model.CompressedQuery,
    QuantumOracle.Model.CompressedSupport,
    QuantumOracle.Model.CompressedCoherentQuery,
    QuantumOracle.Model.WorkspaceKnowledge,
    QuantumOracle.Model.ExactQueryGrowth,
    QuantumOracle.Model.ExactExecution,
    QuantumOracle.Model.PurificationDistance,
    QuantumOracle.Model.HiddenIsometry,
    QuantumOracle.Model.ExactFinalState,
    QuantumOracle.Model.CompressedExecution,
    QuantumOracle.Model.CompressionAction,
    QuantumOracle.Model.CompressionCancellation,
    QuantumOracle.Model.ConcreteAlgorithm,
    QuantumOracle.Model.FinitePurification,
    QuantumOracle.Model.ProductReduction,
    QuantumOracle.Model.ConcreteExperiment,
    QuantumOracle.Model.OutputDiscard,
    QuantumOracle.Model.DiscardDistance,
    QuantumOracle.Model.FiniteDensity,
    QuantumOracle.Model.HarmonicLayers,
    QuantumOracle.Model.LevelEmbedding,
    QuantumOracle.Model.MatrixPolar,
    QuantumOracle.Model.OutputExperiment,
    QuantumOracle.Model.RawHarmonic,
    QuantumOracle.Model.RawEmbedding,
    QuantumOracle.Model.PolarEmbedding,
    QuantumOracle.Proof.ResidualPermutation,
    QuantumOracle.Proof.ResidualDatabase,
    QuantumOracle.Proof.Conditioning,
    QuantumOracle.Proof.LookupCoordinates,
    QuantumOracle.Proof.ConditioningQuery,
    QuantumOracle.Proof.ConditioningComparison,
    QuantumOracle.Proof.InversionSymmetry,
    QuantumOracle.Proof.ConditioningInverse,
    QuantumOracle.Proof.PolarIntertwining,
    QuantumOracle.Proof.PolarInversion,
    QuantumOracle.Proof.ConditioningInverseComparison,
    QuantumOracle.Proof.CoherentComparison,
    QuantumOracle.Proof.DatabaseDegree,
    QuantumOracle.Proof.KernelEquivariance,
    QuantumOracle.Proof.GramFiltration,
    QuantumOracle.Proof.HarmonicGram,
    QuantumOracle.Proof.RawDegree,
    QuantumOracle.Proof.PolarDegree,
    QuantumOracle.Proof.CompressionDegree,
    QuantumOracle.Proof.ConcreteHybrid,
    QuantumOracle.Proof.PolarEigenvector,
    QuantumOracle.Proof.PolarSpectrum,
    QuantumOracle.Proof.ResidualConsistency,
    QuantumOracle.Proof.ResidualAdjoint,
    QuantumOracle.Proof.ResidualRemoval,
    QuantumOracle.Proof.ConditioningSpectrum,
    QuantumOracle.Proof.ConditioningFirstRow,
    QuantumOracle.Proof.ConditioningFirstRowBounds,
    QuantumOracle.Proof.HookLengthCompat,
    QuantumOracle.Proof.HookLengthFormula,
    QuantumOracle.Proof.YoungHookRatio,
    QuantumOracle.Proof.OverlapBounds,
    QuantumOracle.Proof.HookRatioBounds,
    QuantumOracle.Proof.HookRatioProducts,
    QuantumOracle.Proof.ConditioningHookBounds,
    QuantumOracle.Proof.GramConvolution,
    QuantumOracle.Proof.SpechtFoundation,
    QuantumOracle.Proof.SpechtGram,
    QuantumOracle.Proof.SpechtCharacter,
    QuantumOracle.Proof.SpechtMultiplicity,
    QuantumOracle.Proof.SpechtBranchingMultiplicity,
    QuantumOracle.Proof.SpechtBranchingPaths,
    QuantumOracle.Proof.SpechtHookBridge,
    QuantumOracle.Proof.SpechtTrivialMultiplicity,
    QuantumOracle.Proof.SpechtLayers,
    QuantumOracle.Proof.SpechtMultiplicitySupport,
    QuantumOracle.Proof.HookRowFactorization,
    QuantumOracle.Proof.TailBranching,
    QuantumOracle.Proof.SpechtMinimalMultiplicity,
    QuantumOracle.Proof.SpechtIsotypic,
    QuantumOracle.Proof.SpechtOrthogonal,
    QuantumOracle.Proof.SpechtIsotypicLayers,
    QuantumOracle.Proof.SpechtSpectralFormula,
    QuantumOracle.Proof.YoungBranchCases,
    QuantumOracle.Proof.ResidualSpectralDecomposition,
    QuantumOracle.Proof.ResidualEquivariance,
    QuantumOracle.Proof.ResidualSpectralSymmetry,
    QuantumOracle.Proof.JointSpectralDecomposition,
    QuantumOracle.Proof.ConditioningSpechtBounds,
    QuantumOracle.Proof.ConditioningCrossTerms,
    QuantumOracle.Proof.ConditioningError,
    QuantumOracle.Proof.ConditioningLocalBound,
    QuantumOracle.Proof.OutputComparison,
    QuantumOracle.Proof.PolarComparison,
    QuantumOracle.Proof.ConditioningSoundness,
    QuantumOracle.Proof.ConditioningJointBound,
    QuantumOracle.Proof.SpechtRestrictionHom,
    QuantumOracle.Proof.SpechtRestrictionHomReverse,
    QuantumOracle.Proof.ResidualBranchSupport,
    QuantumOracle.Proof.FiniteSoundness,
    QuantumOracle.Proof.PolarOrthogonal,
    RepresentationTheory.Alignment.Attribute,
    RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions,
    RepresentationTheory.SymmetricGroup.PartitionGroupAlgebra,
    RepresentationTheory.SymmetricGroup.PartitionDominance,
    RepresentationTheory.Partitions.SquareScalar,
    RepresentationTheory.PartitionAuxiliary,
    RepresentationTheory.SymmetricPolynomials.Alternant,
    RepresentationTheory.CentralizerDecomposition,
    RepresentationTheory.PiTensorProduct.Constructions,
    RepresentationTheory.TensorProducts.Auxiliary,
    RepresentationTheory.AuxiliaryEndomorphismActions,
    RepresentationTheory.Auxiliary.MutualCentralizers,
    RepresentationTheory.YoungDiagram.PartitionConstructions,
    RepresentationTheory.FDRep.GroupAlgebraDecomposition,
    RepresentationTheory.Group.SimpleRepresentations,
    RepresentationTheory.PartitionLinearEquivBoundsAndMonoidAlgebra,
    RepresentationTheory.SimpleModule.SubtypeRepresentation,
    RepresentationTheory.PartitionLinearMapVanishing,
    RepresentationTheory.PermutationPolynomialAuxiliary,
    RepresentationTheory.Auxiliary.PermutationPolynomials,
    RepresentationTheory.LinearAlgebra.AuxiliaryPowerSeriesMatrix,
    RepresentationTheory.MvPowerSeries.AuxiliaryExponentCoefficients,
    RepresentationTheory.Combinatorics.PermutationPowerSeries,
    RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial,
    RepresentationTheory.GeneralLinearGroup.WeightCharacter,
    RepresentationTheory.Combinatorics.PartitionPolynomialAuxiliary,
    RepresentationTheory.Partition.YoungDiagram,
    RepresentationTheory.Combinatorics.YoungDiagram.CornerStatistics,
    RepresentationTheory.YoungDiagram.PartitionFormulas,
    RepresentationTheory.PartitionFinrank,
    RepresentationTheory.Auxiliary.PartitionPermutationRelations,
    RepresentationTheory.SymmetricGroup.PartitionSubmodules,
    RepresentationTheory.SymmetricGroupAlgebra.SignTwist,
    RepresentationTheory.FDRep.Character,
    RepresentationTheory.PermutationDegreeFour,
    RepresentationTheory.FiniteGroups.CharacterRigidity,
    RepresentationTheory.InductionAndCoinduction,
    RepresentationTheory.Subgroup.HomAdjunction,
    RepresentationTheory.RepresentationAveragingTrace,
    RepresentationTheory.AuxiliaryUnavailableStatement,
    RepresentationTheory.AuxiliaryRepresentationComputations,
    RepresentationTheory.FiniteGroupRepresentations.SubgroupInductionAuxiliary,
    RepresentationTheory.SymmetricGroup.PartitionSubspaceAuxiliary]
  pins [
    QuantumOracle.FiniteSoundness.conditioning_bound,
    QuantumOracle.ConditioningSoundness.lifted_query_error_le,
    QuantumOracle.ConditioningLocalBound.ordinary_error_le,
    QuantumOracle.PolarEmbedding.candidate_uniform,
    QuantumOracle.PolarDegree.candidate_intertwines_projection,
    QuantumOracle.PolarInversion.candidate_intertwines,
    QuantumOracle.PermutationExtensions.card_extensions]
