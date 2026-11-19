import QuantumQueryProblems.Test.MinimumSTCutAxioms
import QuantumQueryProblems.Test.TriangleAxioms
import QuantumQueryProblems.Test.TriangleEndpoints

/-!
# Regression checks

The default build compiles the checks in `QuantumQueryProblems/Test/`: for each problem, an
axiom audit of every declaration and the endpoint statements restated in full. Compiling a check
runs it, so `lake build` fails if a check fails. CI also runs each check directly with
`lake env lean --trust=0`.
-/
