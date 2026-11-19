# Weighted fixed-terminal minimum cut

The Lean development lives in `QuantumQueryProblems/MinimumSTCut/` and shares the
weighted graph, array oracle, and adversary infrastructure of the global minimum-cut
development. Build with `lake build MinimumSTCut`; run the independent axiom
audit with `lake env lean --trust=0 QuantumQueryProblems/Test/MinimumSTCutAxioms.lean`.

The lower-bound development uses four interleaved cliques of size `q` and one
extra terminal. Heavy diagonal edges bind the clique pairs. Every off-diagonal
switch keeps both kinds of degree fixed, and any query to the sorted array is
local to one switch bit. Among feasible shores only the sink singleton and
the partition into clique pairs can minimize the cut. Their weights are
`(q / 4) * W` and twice the switch count. The promise uses the two layers
one below and one above `(q / 8) * W`, rather than the adjacent-layer
version in the TeX proof, in order to reuse the global counting lemmas.

For `n = 4*q+1` with `q ≥ 8` a multiple of eight and `1 ≤ W ≤ q`,
`Lower.ordered_value_lower` and `Lower.ordered_shore_lower` give the explicit
bound `n * sqrt(n*W) / 6120` queries at error at most `1/3`.
The remaining extrapolation is a sorted-oracle padding lemma giving exactly
every sufficiently large vertex count, followed by the weight-cap
specialization `W = min(q, floor τ)` and the final asymptotic statement.
