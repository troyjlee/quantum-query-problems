import QuantumQueryProblems.Test.MinimumSTCutAxioms
import QuantumQueryProblems.Test.MinimumSTCutEndpoints
import QuantumQueryProblems.Test.TriangleAxioms
import QuantumQueryProblems.Test.TriangleEndpoints
import QuantumQueryProblems.FourCycle.Test.Axioms
import QuantumQueryProblems.FourCycle.Test.Endpoints
import QuantumQueryProblems.FourCycle.Test.QuadraticEndpoints
import QuantumQueryProblems.FourCycle.Test.SubgraphStatements
import QuantumQueryProblems.FourCycle.Test.SubgraphLaws
import QuantumQueryProblems.FourCycle.Test.SubgraphTails
import QuantumQueryProblems.FourCycle.Test.SubgraphTwoSlot
import QuantumQueryProblems.FourCycle.Test.SubgraphQueryBound
import QuantumQueryProblems.FourCycle.Test.SubgraphFinder
import QuantumQueryProblems.FourCycle.Test.SubgraphEndpoints
import QuantumQueryProblems.FourCycle.Test.SubgraphPowers
import QuantumQueryProblems.FourCycle.Test.SubgraphForests
import QuantumQueryProblems.FourCycle.Test.SubgraphQueryBoundD
import QuantumQueryProblems.FourCycle.Test.EndpointLaws
import QuantumQueryProblems.FourCycle.Test.CertificateSearch
import QuantumQueryProblems.FourCycle.Test.CertificateGirth
import QuantumQueryProblems.FourCycle.Test.CertificatePattern
import QuantumQueryProblems.FourCycle.Test.BlockEndpoints
import QuantumQueryProblems.FourCycle.Test.BlockExistence
import QuantumQueryProblems.FourCycle.Test.BlockComponents
import QuantumQueryProblems.FourCycle.Test.BlockTransfer
import QuantumQueryProblems.FourCycle.Test.BlockUniform
import QuantumQueryProblems.FourCycle.Test.BlockCyclic
import QuantumQueryProblems.FourCycle.Test.BlockGirth
import QuantumQueryProblems.FourCycle.Test.EndpointCritical
import QuantumQueryProblems.FourCycle.Test.EndpointPivot
import QuantumQueryProblems.FourCycle.Test.EndpointLegal
import QuantumQueryProblems.FourCycle.Test.EndpointTails
import QuantumQueryProblems.FourCycle.Test.EndpointPlant
import QuantumQueryProblems.FourCycle.Test.EndpointMultiplicities
import QuantumQueryProblems.FourCycle.Test.EndpointCalculus
import QuantumQueryProblems.FourCycle.Test.EndpointClosing
import QuantumQueryProblems.FourCycle.Test.EndpointParams
import QuantumQueryProblems.FourCycle.Test.Endpoint

/-!
# Regression checks

The default build compiles the checks in `QuantumQueryProblems/Test/` and, for four-cycle
detection, in `four-cycle/QuantumQueryProblems/FourCycle/Test/`: for each problem, an axiom audit
of every declaration and the endpoint statements restated in full. Compiling a check
runs it, so `lake build` fails if a check fails. CI also runs each check directly with
`lake env lean --trust=0`.
-/
