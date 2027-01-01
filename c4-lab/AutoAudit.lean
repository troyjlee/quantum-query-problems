import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.FourCycle.Improved.CommSums
import QuantumQueryProblems.FourCycle.Improved.CommTwo
import QuantumQueryProblems.FourCycle.Improved.Comparison
import QuantumQueryProblems.FourCycle.Improved.CompTotal
import QuantumQueryProblems.FourCycle.Improved.FamilyBound
import QuantumQueryProblems.FourCycle.Improved.FamilySecond
import QuantumQueryProblems.FourCycle.Improved.FamilySecondSum
import QuantumQueryProblems.FourCycle.Improved.FamilySums
import QuantumQueryProblems.FourCycle.Improved.FindingI
import QuantumQueryProblems.FourCycle.Improved.Interact
import QuantumQueryProblems.FourCycle.Improved.LocalAlgebra
import QuantumQueryProblems.FourCycle.Improved.Main
import QuantumQueryProblems.FourCycle.Improved.OneEnd
import QuantumQueryProblems.FourCycle.Improved.OneEndBlock
import QuantumQueryProblems.FourCycle.Improved.OneEndInst
import QuantumQueryProblems.FourCycle.Improved.OneEndSum
import QuantumQueryProblems.FourCycle.Improved.OperatorAlgebra
import QuantumQueryProblems.FourCycle.Improved.Orient
import QuantumQueryProblems.FourCycle.Improved.Pair
import QuantumQueryProblems.FourCycle.Improved.PairMap
import QuantumQueryProblems.FourCycle.Improved.Params
import QuantumQueryProblems.FourCycle.Improved.Partial
import QuantumQueryProblems.FourCycle.Improved.Partition
import QuantumQueryProblems.FourCycle.Improved.QBDebug
import QuantumQueryProblems.FourCycle.Improved.QueryArray
import QuantumQueryProblems.FourCycle.Improved.QueryBound
import QuantumQueryProblems.FourCycle.Improved.QueryComm
import QuantumQueryProblems.FourCycle.Improved.QuerySplit
import QuantumQueryProblems.FourCycle.Improved.ResolventDiff
import QuantumQueryProblems.FourCycle.Improved.ResolventSums
import QuantumQueryProblems.FourCycle.Improved.SecondComm
import QuantumQueryProblems.FourCycle.Improved.SquareI
import QuantumQueryProblems.FourCycle.Improved.ThruSum
import QuantumQueryProblems.FourCycle.Improved.TwoStar
import QuantumQueryProblems.FourCycle.Improved.Ups
open QuantumQueryComplexity.AxiomAudit
#audit_axioms_of_modules [
  QuantumQueryProblems.FourCycle.Improved.CommSums,
  QuantumQueryProblems.FourCycle.Improved.CommTwo,
  QuantumQueryProblems.FourCycle.Improved.Comparison,
  QuantumQueryProblems.FourCycle.Improved.CompTotal,
  QuantumQueryProblems.FourCycle.Improved.FamilyBound,
  QuantumQueryProblems.FourCycle.Improved.FamilySecond,
  QuantumQueryProblems.FourCycle.Improved.FamilySecondSum,
  QuantumQueryProblems.FourCycle.Improved.FamilySums,
  QuantumQueryProblems.FourCycle.Improved.FindingI,
  QuantumQueryProblems.FourCycle.Improved.Interact,
  QuantumQueryProblems.FourCycle.Improved.LocalAlgebra,
  QuantumQueryProblems.FourCycle.Improved.Main,
  QuantumQueryProblems.FourCycle.Improved.OneEnd,
  QuantumQueryProblems.FourCycle.Improved.OneEndBlock,
  QuantumQueryProblems.FourCycle.Improved.OneEndInst,
  QuantumQueryProblems.FourCycle.Improved.OneEndSum,
  QuantumQueryProblems.FourCycle.Improved.OperatorAlgebra,
  QuantumQueryProblems.FourCycle.Improved.Orient,
  QuantumQueryProblems.FourCycle.Improved.Pair,
  QuantumQueryProblems.FourCycle.Improved.PairMap,
  QuantumQueryProblems.FourCycle.Improved.Params,
  QuantumQueryProblems.FourCycle.Improved.Partial,
  QuantumQueryProblems.FourCycle.Improved.Partition,
  QuantumQueryProblems.FourCycle.Improved.QBDebug,
  QuantumQueryProblems.FourCycle.Improved.QueryArray,
  QuantumQueryProblems.FourCycle.Improved.QueryBound,
  QuantumQueryProblems.FourCycle.Improved.QueryComm,
  QuantumQueryProblems.FourCycle.Improved.QuerySplit,
  QuantumQueryProblems.FourCycle.Improved.ResolventDiff,
  QuantumQueryProblems.FourCycle.Improved.ResolventSums,
  QuantumQueryProblems.FourCycle.Improved.SecondComm,
  QuantumQueryProblems.FourCycle.Improved.SquareI,
  QuantumQueryProblems.FourCycle.Improved.ThruSum,
  QuantumQueryProblems.FourCycle.Improved.TwoStar,
  QuantumQueryProblems.FourCycle.Improved.Ups] pins [
  QuantumQueryProblems.FourCycle.Improved.eleven_constant,
  QuantumQueryProblems.FourCycle.Improved.eleven_expansion,
  QuantumQueryProblems.FourCycle.Improved.eleven_phase,
  QuantumQueryProblems.FourCycle.Improved.centered_square,
  QuantumQueryProblems.FourCycle.Improved.mixed_mass_factor,
  QuantumQueryProblems.FourCycle.Improved.bracket_two,
  QuantumQueryProblems.FourCycle.Improved.source_two,
  QuantumQueryProblems.FourCycle.Improved.subtract_commuting,
  QuantumQueryProblems.FourCycle.Improved.bracket_inverse,
  QuantumQueryProblems.FourCycle.Improved.promised_13_12,
  QuantumQueryProblems.FourCycle.Improved.detection_13_12]
