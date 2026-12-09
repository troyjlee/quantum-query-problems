# Stock trading (local draft)

Build with `lake build StockTrading`. This target is not a default build
target. The worktree is on `private/stock-trading`; do not publish or push
the branch while the result remains private.

- `Basic.lean`: Boolean holdings with false sentinels, independent
  buy/sell quotes and directional date flags, exact-count optimality,
  legality and cash/transition accounting for one agreement splice.
- `Augmentation.lean`: numerical exchange on independently switchable
  components, without a nonnegative-profit assumption.

- `Blocks.lean`: label edges by their last agreement vertex and prove
  legality and exact gain/count additivity when swapping any subset.
- `Cardinality.lean`: parity of transition counts, at most two
  boundary changes per block, and trade-count changes in {-1, 0, 1}.
- `Optimality.lean`, `Interval.lean`: one disagreement block gives a
  higher-budget optimum, and is exactly an interval complement.
- `Concavity.lean`: feasibility implies an optimizer, the best legal
  augmentation is optimal, and exact-budget values are midpoint concave.

Next: derive flip gains and search eligibility from the signed prefix
prices, formalize lazy-tree correctness and its node ledger, and compose
witnessed extrema via the upstream dual API. Keep gate-cost and input-query
claims separate.
