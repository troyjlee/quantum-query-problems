# Scope of the starter verification

The two source modules were compiled as Lean modules under the intended names using Lean 4.35.0-rc2 on Linux with trust level zero. They import only Std. The axiom checker was separately compiled from the fork's pinned QuantumQueryComplexity source at revision 194b3f5a8c45eb43015ef85f451d37b61cac4e84. Its import is Lean. The checker is already a dependency of the original repository. The archive omits generated object files and third-party sources.

The following is the output of the audit of the two modules followed by the nine axiom reports.

```text
axiom audit: QuantumQueryProblems.FourCycle.Improved.LocalAlgebra: 12 declarations checked
axiom audit: QuantumQueryProblems.FourCycle.Improved.OperatorAlgebra: 11 declarations checked
axiom audit: 23 declarations in 2 modules, 9 pins; axioms encountered: [propext, Classical.choice, Quot.sound]
'QuantumQueryProblems.FourCycle.Improved.eleven_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumQueryProblems.FourCycle.Improved.eleven_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumQueryProblems.FourCycle.Improved.eleven_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumQueryProblems.FourCycle.Improved.centered_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumQueryProblems.FourCycle.Improved.mixed_mass_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumQueryProblems.FourCycle.Improved.bracket_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumQueryProblems.FourCycle.Improved.source_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumQueryProblems.FourCycle.Improved.subtract_commuting' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumQueryProblems.FourCycle.Improved.bracket_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This audit covers the additive cancellation, centered-bit polynomial and variance identities and several noncommutative ring identities. It does not derive the probabilistic inequalities or instantiate the full quantum model. The explicitly named pins are a subset of all the declarations checked by the audit.

The fork was inspected at e7ce999687f2be27e1f3d7e5f6dd4d6f55659702. No full Lake build of the fork was performed in preparing this kit. Probe.lean and Targets.lean are repository-dependent source templates awaiting elaboration against that checkout. The optional resolvent note is mathematical prose. Neither endpoint for the improved bound is claimed as a Lean theorem.
