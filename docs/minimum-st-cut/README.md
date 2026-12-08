# Weighted fixed-terminal minimum cut

The Lean development lives in `QuantumQueryProblems/MinimumSTCut/` and shares the
weighted graph, array oracle, and adversary infrastructure of the global minimum-cut
development. Build with `lake build MinimumSTCut`; run the independent axiom
audit with `lake env lean --trust=0 QuantumQueryProblems/Test/MinimumSTCutAxioms.lean`
and the endpoint check with
`lake env lean --trust=0 QuantumQueryProblems/Test/MinimumSTCutEndpoints.lean`.

The lower-bound development uses four interleaved cliques of size `q` and one
extra terminal. Heavy diagonal edges bind the clique pairs. Every off-diagonal
switch keeps both kinds of degree fixed, and any query to the sorted array is
local to one switch bit. Among feasible shores only the sink singleton and
the partition into clique pairs can minimize the cut. Their weights are
`(q / 4) * W` and twice the switch count. The promise uses the two layers
one below and one above `(q / 8) * W`, rather than the adjacent-layer
version in the proof of T. Lee, *Tight Quantum Query Complexity of Weighted s–t Minimum Cut*
(manuscript in progress, 2026), in order to reuse the global counting lemmas.

For `n = 4*q+1` with `q ≥ 8` a multiple of eight and `1 ≤ W ≤ q`,
`Lower.ordered_value_lower` and `Lower.ordered_shore_lower` give the explicit
bound `n * sqrt(n*W) / 6120` queries at error at most `1/3`.
For every `n ≥ 33` and real `τ ≥ 1`, `Lower.all_n_ordered_value_lower`
and `Lower.all_n_ordered_shore_lower` now prove the explicit lower bound
`min(n², n*sqrt(n*τ)) / 48960` for graphs of exactly that size with
positive input weights in `[1, τ]`. The weight promise is certified by
`Lower.allSizeHardGraph_weightCap` for the finite hard family. The extension
chooses `q = 8 * floor((n-1)/32)` and `W = min(q, floor τ)` and appends
at most 31 unit-weight leaves to the source. The leaves preserve the optimum
value and every new optimal shore restricts to an old optimum. Old sorted
slots are unchanged, so direct reduction to the hidden bits incurs no
additional oracle simulation factor.
Ordinary and weighted degrees of the padded family are both public.
