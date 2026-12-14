import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.Surjectivity

/-! # Axiom audit of every surjectivity module and its principal declarations -/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.Surjectivity.Basic,
    QuantumQueryProblems.Surjectivity.Restrictions,
    QuantumQueryProblems.Surjectivity.Lower.Amplify,
    QuantumQueryProblems.Surjectivity.Lower.Counts,
    QuantumQueryProblems.Surjectivity.Lower.Monomials,
    QuantumQueryProblems.Surjectivity.Lower.Mixture,
    QuantumQueryProblems.Surjectivity.Lower.PairedDeletion,
    QuantumQueryProblems.Surjectivity.Lower.Overflow,
    QuantumQueryProblems.Surjectivity.Lower.Tails,
    QuantumQueryProblems.Surjectivity.Lower.Separation,
    QuantumQueryProblems.Surjectivity.Lower.Laws,
    QuantumQueryProblems.Surjectivity.Lower.Window,
    QuantumQueryProblems.Surjectivity.Lower.Finite,
    QuantumQueryProblems.Surjectivity.Lower.Correction,
    QuantumQueryProblems.Surjectivity.Lower.CorrectionBounds,
    QuantumQueryProblems.Surjectivity.Lower.Grid,
    QuantumQueryProblems.Surjectivity.Lower.Parameters,
    QuantumQueryProblems.Surjectivity.Lower.Scale,
    QuantumQueryProblems.Surjectivity.Lower.Main]
  pins [
    QuantumQueryProblems.Surjectivity.approxDegree_attained,
    QuantumQueryProblems.Surjectivity.exact_polynomial,
    QuantumQueryProblems.Surjectivity.represents,
    QuantumQueryProblems.Surjectivity.square_lower,
    QuantumQueryProblems.Surjectivity.square_le,
    QuantumQueryProblems.Surjectivity.element_lower,
    QuantumQueryProblems.Surjectivity.or_lower,
    QuantumQueryProblems.Surjectivity.Lower.amplified_counts,
    QuantumQueryProblems.Surjectivity.Lower.experiment_poly,
    QuantumQueryProblems.Surjectivity.Lower.window_fits,
    QuantumQueryProblems.Surjectivity.Lower.thin_close,
    QuantumQueryProblems.Surjectivity.Lower.paired_close,
    QuantumQueryProblems.Surjectivity.Lower.paired_lower,
    QuantumQueryProblems.Surjectivity.Lower.degree_alternative,
    QuantumQueryProblems.Surjectivity.Lower.Correction.matched,
    QuantumQueryProblems.Surjectivity.Lower.exists_count_laws,
    QuantumQueryProblems.Surjectivity.Lower.integer_alternative,
    QuantumQueryProblems.Surjectivity.Lower.large_slack,
    QuantumQueryProblems.Surjectivity.Lower.fourth_power_lower,
    QuantumQueryProblems.Surjectivity.approxDegree_lower,
    QuantumQueryProblems.Surjectivity.polynomial_lower]
