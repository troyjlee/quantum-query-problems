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

- `CacheTraversal.lean`: concrete immutable-cache refinement, exact
  raw-call trace, static raw-cache correctness, and spent-address override.
- `CacheCover.lean`: exact ordered cover of each dyadic block by cache leaves.
- `WitnessFold.lean`, `FrontierFold.lean`, `FrontierSemantics.lean`:
  witnessed merge/offset laws, exact pair semantics across barriers,
  and agreement of a valid cache frontier with the full market fold.
- `AgendaPlan.lean`, `RefinementPlan.lean`: finite address replay and
  bounded descriptor programs for a concrete refinement and repeated rounds.

- `MarketSelector.lean`: the full witness fold gives exactly the best
  eligible stock pair, with absence iff there is no eligible pair.
- `RawTileQuery.lean`, `RawTileCorrectness.lean`, `RawRelabel.lean`,
  `AddressOracle.lean`: canonical raw loaders, exact global witnesses,
  known padding, native dual cost and a common multiplier by block height.
- `CacheDates.lean`, `CacheMarketFold.lean`, `CacheOptimizer.lean`: the
  market cache invariant is preserved by each legal flip, the actual cache
  sweep returns the full market selector, and the cached reference run is
  correct for exact and capped trade budgets.

Remaining for the end-to-end quantum theorem: explicitly construct the
pre-opened initial cache and the bounded adaptive stock program (including
the two point reads), charge its actual branches by the ledger, and extract
the final result in the physical oracle model, with padded-date readout.
The deterministic transcript and local oracle costs are checked; this
does not yet instantiate the global query bound. No gate bound is claimed.
