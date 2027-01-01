#!/usr/bin/env bash
# Run from a checkout with the repository dependencies available.
set -euo pipefail
cd "$(dirname "$0")/.."
test -f lakefile.toml
test -f four-cycle/QuantumQueryProblems/FourCycle.lean
base=four-cycle/QuantumQueryProblems/FourCycle
lake build FourCycle
lake env lean --trust=0 "$base/Test/Axioms.lean"
lake env lean --trust=0 "$base/Test/Endpoints.lean"
lake env lean --trust=0 c4-lab/Probe.lean
lake env lean --trust=0 c4-lab/Targets.lean
lake env lean --trust=0 c4-lab/Audit.lean
echo 'Baseline, goal specifications and current audit completed. The final bound requires separate endpoint proofs.'
