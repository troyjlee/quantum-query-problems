import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.FourCycle.Improved.LocalAlgebra
import QuantumQueryProblems.FourCycle.Improved.OperatorAlgebra

/-! Add all subsequent improved modules and their public milestones here. -/
open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.FourCycle.Improved.LocalAlgebra,
    QuantumQueryProblems.FourCycle.Improved.OperatorAlgebra]
  pins [
    QuantumQueryProblems.FourCycle.Improved.eleven_constant,
    QuantumQueryProblems.FourCycle.Improved.eleven_expansion,
    QuantumQueryProblems.FourCycle.Improved.eleven_phase,
    QuantumQueryProblems.FourCycle.Improved.centered_square,
    QuantumQueryProblems.FourCycle.Improved.mixed_mass_factor,
    QuantumQueryProblems.FourCycle.Improved.bracket_two,
    QuantumQueryProblems.FourCycle.Improved.source_two,
    QuantumQueryProblems.FourCycle.Improved.subtract_commuting,
    QuantumQueryProblems.FourCycle.Improved.bracket_inverse]
