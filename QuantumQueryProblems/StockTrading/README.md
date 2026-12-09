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

- `FlipScore.lean`, `Eligibility.lean`, `Affine.lean`, `OrderedPair.lean`:
  exact signed-prefix scoring, legal endpoint and barrier criteria, and
  the two affine updates. An optimal augmentation is a best eligible pair.
- `Greedy.lean`: exact and capped correctness, explicit infeasibility,
  and a finite reference selector (not a query-efficient implementation).
- `Scan.lean`, `ScanSpec.lean`, `WitnessScan.lean`: constant-size merges,
  score semantics by enumeration, affine tags, and witness projections.
- `Dyadic.lean`, `RawCorrectness.lean`, `RawSummary.lean`: raw interval
  covers, witness correctness, and dual cost for fresh-node queries.
- `QueryComponents.lean`, `Extraction.lean`: adaptive trace composition
  and bounded-error query extraction in the native oracle model.
- `Ledger.lean`: finite endpoint exposure bound and levelwise cost sum.
- `PreopenedLedger.lean`: a smaller shape-only refinement model. After
  pre-initializing a public level with between t and 2t blocks, an update
  has a geometric per-block cost cap. No global distinct-node count is
  needed for the intended traversal. This is the syntactic ledger; its
  connection to the summary-carrying state remains to be proved.

- `SpentSweep.lean`: reconstruct signed coordinates from the original
  midpoint, the holding sign and the offset from earlier spent dates.
  Clear tiles use one affine map; spent barriers are immutable, and a
  legal augmentation inserts exactly two spent dates.

Remaining for the end-to-end quantum theorem: define the concrete cached
dyadic traversal, prove its state represents the current holdings and
preserves maximizing witnesses in the immutable-cache sweep, and show its actual
materializations are exactly those covered by the ledger (including
padding and partial updates). Then use the compiled trace to extract the
stock result with the stated resource bound. These modules do not yet
claim that end-to-end bound or a gate bound.
