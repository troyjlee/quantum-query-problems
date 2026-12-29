# From Lee’s proof to the proposed four-cycle bound

**Current state.** Nine algebraic lemmas in two modules passed Lean 4.35.0-rc2 and the pinned axiom checker. This kit makes no claim to have proved the new lower bound. The Lake build, repository-dependent target specifications and API probe still need to run in your checkout. Read `VALIDATION.md` for the precise test scope.

## First use

Install Git and Lean via [the official Lean setup](https://lean-lang.org/install/). Elan selects the version in `lean-toolchain`. Use a Bash terminal on macOS or Linux, or a Linux terminal inside WSL on Windows. Keep Lean, Git, the checkout and OpenCode in the same environment. Put the ZIP in the directory from which you run these commands.

```bash
git clone https://github.com/The-AnhTa/quantum-query-problems.git
cd quantum-query-problems
git switch -c c4-quadratic
git rev-parse HEAD
cat lean-toolchain
lean --version
lake --version
unzip -n ../c4_lean_starter.zip
bash c4-lab/quick.sh
```

If you already have a clone, start there, check `git status` and create a fresh branch with a clean working tree. Adjust the ZIP path if needed. The archive adds only `c4-lab/` and `four-cycle/QuantumQueryProblems/FourCycle/Improved/`. Keep the manuscript local until you decide to publish. Neither a push nor a pull request is necessary.

The quick check needs the Lean toolchain only. It prints each theorem’s axiom dependencies. Next run

```bash
lake exe cache get
bash c4-lab/check.sh
opencode
```

The cache command retrieves prebuilt Mathlib dependencies. The first build may take considerable time. The check script builds just `FourCycle`, checks Lee’s two tests, probes the APIs, checks the goal statements, and runs the starter audit. If a check fails, keep the first error with its file and line number. Do not upgrade Lean, run `lake update` or edit test expectations to clear it.

Choose your configured local GLM model in OpenCode. Start in the repository root. First paste the short prompt in `FIRST.md`. Use the continuation prompt in `WORKFLOW.md` only after the first task succeeds. If the model has a short context window, ask it to read only the indicated subsection and one reference file per task.

## Four terms you will use

- **Lean** checks the proof terms in a source file. An editor showing no red marks can still hide unfinished declarations.
- **Lake** builds modules and supplies the import paths. `lake env lean path/to/File.lean` checks one file against its already built imports. Rebuild changed imports before relying on a downstream check.
- **Axiom audit** checks which assumptions a proof depends on. A proof with `sorry` can build and still fail the audit.
- **Endpoint test** independently writes out the intended theorem. It catches a changed exponent, promise, oracle, error threshold or order of quantifiers even when a weakened theorem passes the axiom audit.

## What is where

| File | Use |
|---|---|
| `c4-lab/manuscript/sections/` | Original eight-section draft. The TeX is the mathematical reference. |
| `c4-lab/Targets.lean` | Proposed unrestricted and promised goals. A conditional reduction alone proves neither goal. |
| `c4-lab/Probe.lean` | Prints signatures from Lee’s proof and its pinned dependency. |
| `c4-lab/Audit.lean` | Checks all declarations in the two starter modules. Extend the module and pin lists with every milestone. |
| `c4-lab/WORKFLOW.md` | Milestone order, source locations and review protocol. |
| `c4-lab/RESOLVENT.md` | Optional finite-dimensional proof route that uses Lee’s averaging operator. This is a separate mathematical argument to check. |
| `four-cycle/QuantumQueryProblems/FourCycle/Improved/` | Editable Lean modules. Use this new subdirectory for the improved bound. |

The inspected fork commit was `e7ce999687f2be27e1f3d7e5f6dd4d6f55659702`. The dependency QuantumQueryComplexity was pinned at `194b3f5a8c45eb43015ef85f451d37b61cac4e84`. If your checkout differs, recheck signatures locally before editing.
