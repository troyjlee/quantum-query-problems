# Autonomous project for OpenCode

You are responsible for all seven milestones of the four-cycle Lean formalization, from the current checkout through both unconditional endpoint proofs. Work locally in this repository. The launcher starts fresh sessions automatically. Never stop just because one milestone is complete. Read c4-lab/FEEDBACK.md and c4-lab/STATUS.md, then inspect the actual Lean files and resume the earliest unsolved dependency. The older FIRST.md, one-session limits, instructions to seek permission and instructions to edit the audit are superseded by this mission. The driver runs the audit. Do not ask the user to prove or type anything.

## What must be proved

Read c4-lab/Endpoints.in. Its two theorem types are fixed. Place both public proofs in the module QuantumQueryProblems.FourCycle.Improved.Main or its imports, in namespace QuantumQueryProblems.FourCycle.Improved. Use the names promised_13_12 and detection_13_12. Use Lee's original types. The two statements concern the standard XOR oracle on unordered distinct vertex pairs, all finite workspaces, and error at most one third. The constants in the lower bound must be uniform. Generalization from the promised bound is by simple restriction. Endpoint tests will independently restate the complete types and audit transitive axioms. Use c4-lab/Targets.lean as reference only. Definitions of propositions and conditional proofs are intermediate work.

## How to proceed

1. Read the relevant part of c4-lab/WORKFLOW.md. The source paper is under c4-lab/manuscript/sections/. The mathematical draft is a proposed proof. Check every step. Use the finite resolvent reformulation in c4-lab/RESOLVENT.md if its estimates check out. Repair errors, supply missing estimates or change the argument as necessary, while leaving the target theorem unchanged.
2. On the first pass prove Milestone 1 in Pair.lean. Read Lower/LocalComparison.lean and Lower/Distributions.lean first. Complete the strict subset lemma, positivity via mass_pos_negDist_setC, the weighted fPair construction and its symmetry. Then immediately advance to the weighted mixed-difference inequality. Continue through every subsequent milestone. Never redo an already verified lemma unless a downstream argument needs a revision.
3. Work one small proposition at a time. Inspect actual signatures via source or #check in c4-lab/Scratch.lean. Look for reusable library results in .lake/packages/QuantumQueryComplexity/QuantumQueryComplexity/Quantum/Records/ and the local Lower/ files. Use precise constants or explicit existential quantifiers. A conditional intermediate theorem must declare each assumption and record a pending task to remove it. Never pass off a conditional theorem as an endpoint.
4. Edit only new, flat Lean source files inside four-cycle/QuantumQueryProblems/FourCycle/Improved/ with simple ASCII module names, or c4-lab/STATUS.md, NOTES.md, Scratch.lean, BLOCKED.md. LocalAlgebra.lean and OperatorAlgebra.lean are already checked and read-only. Create Main.lean when the endpoint proofs are ready. Do not add imports to the old project root. Each module must contribute a real declaration. The driver builds the FourCycle glob and auto-generates its list of modules and pins. It performs all final checks.
5. Use read, glob, grep, write and edit. The shell is restricted. Use a single command per call, from the root, with forward slashes. These are examples of allowed commands.

```text
lake env lean c4-lab/Scratch.lean
lake env lean c4-lab/Probe.lean
lake env lean c4-lab/Targets.lean
lake env lean four-cycle/QuantumQueryProblems/FourCycle/Improved/Pair.lean
lake build QuantumQueryProblems.FourCycle.Improved.Pair
lake build FourCycle
git status --short
git diff --stat
```

Replace Pair with the current module name. Use Lake to refresh stale imports before checking dependents. The launcher has already performed setup, including the Lean toolchain. No Bash scripts, external services, secondary agents, shell redirections, environment changes, credential access, dependency updates, publishing, pushes or commits. Do not bypass permissions.

## Proof discipline

Use only propext, Classical.choice and Quot.sound as transitive axioms. No sorry, admit, fabricated instances, extra axioms, unsafe proofs, native_decide, compiler-trust shortcuts, ignored errors, fake successes, hidden hypotheses, weakened quantifiers, or changes to the verifier. Do not execute arbitrary code through Lean, file IO, plugins or metaprograms. Avoid #eval and run_cmd. Keep experiments in Scratch.lean. The final audit checks every improved module. Try to leave production files compiling between sessions.

## Persistence

After each meaningful success or obstacle, update c4-lab/STATUS.md with the current milestone, proved names, actual compiler outcome, open obligations, and next concrete task. Keep it short and store longer mathematical arguments in NOTES.md. Save changes incrementally. If you hit a genuine mathematical obstacle, isolate it, try other proof routes and continue independent obligations. When a route is demonstrably false, write the precise failed implication or counterexample to BLOCKED.md. Do not invent a proof. If context is close to exhaustion, leave enough detail for the next automatic session. Completion is determined solely by the launcher's independent build and audit, never by an assertion in this file.
