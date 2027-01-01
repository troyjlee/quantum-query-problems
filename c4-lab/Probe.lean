import QuantumQueryProblems.FourCycle

/-! Read-only API inventory. This file proves no new bound. -/
open QuantumQueryComplexity QuantumQueryProblems.FourCycle
#check Rect.card_edges
#check mass_pos_negDist_setC
#check posDist_mass_eq
#check fZero
#check fOne
#check fiveMap
#check phaseComm_fiveMap_mul_of_mem
#check jNormSq_fOne_sub_fZero_le
#check CondBern.wvec_condDiff_mul
#check CondBern.jNormSq_condDiff_mul_eq
#check CondBern.diffComm_sq_le_interact_condDiff
#check CondBern.anticomm_ge
#check rectAvg
#check starAvg_block
#check rectAvg_phase_comm
#check negDist_probOf_maxDegIn_gt
#check CompBound
#print QuantumQueryComplexity.CompBound
#check queryBound
#check theorem_4_1_std
#check maskedFinder_successProbOn
#check QuantumQueryProblems.FourCycle.Lower.promised_square_bound
#check QuantumQueryProblems.FourCycle.Plain.detection_lower_plain
#check QuantumQueryProblems.FourCycle.Plain.unique_bipartite_detection_lower_plain_offDiag
#print axioms QuantumQueryProblems.FourCycle.Plain.detection_lower_plain
