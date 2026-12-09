# Stock trading (local draft)

Build with `lake build StockTrading`. This target is not a default build
target. The worktree is on `private/stock-trading`; do not publish or push
the branch while the result remains private.

- `Basic.lean`: Boolean holdings with false sentinels, independent
  buy/sell quotes and directional date flags, exact-count optimality,
  legality and cash/transition accounting for one agreement splice.
- `Augmentation.lean`: numerical exchange on independently switchable
  components, without a nonnegative-profit assumption.

Next: partition the schedule edges at successive agreement vertices and
prove legality and additivity for any subset of those blocks. Show that
only the two boundary edges change the count in a disagreement block,
and that the trade-count delta is -1, 0 or 1. Use the numerical theorem
to prove optimal augmentation (and the net-two split for concavity).
Then formalize the lazy tree and compose witnessed extrema via the
upstream dual API. Keep gate-cost and input-query claims separate.
