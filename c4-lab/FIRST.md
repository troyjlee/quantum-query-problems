# First OpenCode task

Paste the text below in OpenCode from the root of your checkout.

---

Work locally on my proposed four-cycle lower bound. Read c4-lab/WORKFLOW.md sections "Rules" and "Milestone 1" only. Run git status --short and git rev-parse HEAD. Check the pinned Lean version. If the baseline has not been verified, run bash c4-lab/check.sh and report the first failure. Distinguish dependency issues from proof issues. If a c4-lab probe or target has a compatibility error, explain it and fix only the elaboration, preserving the exact mathematical statement. Do not modify Lee’s files, pins or tests.

For this session do only Milestone 1. Read the signatures of mass_pos_negDist_setC, Rect.card_edges and fOne in the existing sources. Create four-cycle/QuantumQueryProblems/FourCycle/Improved/Pair.lean. Inside namespace QuantumQueryProblems.FourCycle.Improved, prove that for any rectangle C and distinct i,j in C.edges, the two-element finset is a strict subset of C.edges. Deduce the positivity of the negative mass after setting C to exactly that pair on any input y with UniqueRect n C y. Use the existing mass_pos_negDist_setC. Define fPair using the exact weighted-vector convention of fOne, then prove symmetry of fPair under swapping i and j. Use no placeholders or added axioms. Stop before the mixed norm inequality.

Compile the file, rebuild its module, and add the new module and theorem names to c4-lab/Audit.lean without removing any pins. Run the audit with --trust=0. Record actual commands, results, declaration names, and exactly one next task in c4-lab/STATUS.md. Show me the diff and any untracked files. No commits, pushes, model changes, or network publishing. If blocked, return the minimal failing goal and file location instead of changing the claim.
