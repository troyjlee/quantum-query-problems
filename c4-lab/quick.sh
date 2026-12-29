#!/usr/bin/env bash
# No Lake dependencies. Compile into a private temporary directory.
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
scratch="$(mktemp -d "$PWD/.c4-test-XXXXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
sub=QuantumQueryProblems/FourCycle/Improved
mkdir -p "$scratch/$sub"
for m in LocalAlgebra OperatorAlgebra; do
  lean --trust=0 -R four-cycle -o "$scratch/$sub/$m.olean" "four-cycle/$sub/$m.lean"
done
LEAN_PATH="$scratch" lean --trust=0 c4-lab/AlgebraCheck.lean
echo 'Both algebra modules compiled. This is a partial result only.'
