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
  needed for the traversal. The concrete connection is in PreopenedCache.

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


## End-to-end upper bound

`Unpadding.lean` exports `stockTrading_correct` and
`qQuery_stockTrading`. On a native whole-letter oracle for an arbitrary
finite alphabet, each letter decodes to an integer buy quote, an integer
sell quote, and independent date eligibility flags. One bounded-error
algorithm outputs the exact-count optimum or infeasibility, and the
at-most-budget optimum. Both present answers include actual schedules
on the original dates and their gains. The explicit bound scales as
`O(1 + sqrt(n * u * (1 + ceil(log2(n)) - ceil(log2(u)))))` for
`u = min(t,n) > 0`; no price-range or
alphabet-cardinality factor appears. The logarithm is a function of
the public block height, at most `ceil(log2(n/u))`.
The padded tail costs no physical
queries. No gate/time bound or matching lower bound is formalized here.

- `PreopenedCache.lean`: concrete preopened initialization and topology,
  plus a per-update charge at the public block height.
- `FiniteRead.lean`: each descriptor has finite reachable values for its
  own read on the finite input space, so unbounded integer payload types
  do not require a fictitious finite bound.
- `NativePlan.lean`, `NativeOptimizer.lean`: physical point/tile reads,
  exact replay, and the uniform cost of the entire adaptive transcript.
- `NativeTheorem.lean`, `AllSizes.lean`, `Unpadding.lean`: exact and capped
  readout, one query extraction, dyadic scale selection, and leaving out
  known padding without changing either objective.

## Where the remaining logarithm comes from

The raw summary for a block of length m finds two masked endpoint extrema
and two best ordered pairs (one for each holding orientation). The
ordered-pair primitive currently uses a fixed cover of all i < j by
rectangles A × B with max(A) < min(B). Its squared-cost accounting pays a
constant times |A| + |B| per rectangle. Rebalancing this cover alone cannot
reduce that accounting below m log₂ m: independently choose one side
of each rectangle uniformly. Index i survives if every rectangle that
contains it chose its side. Two distinct indices cannot both survive,
because some rectangle covers their pair. If d_i counts the rectangles
containing i, then Σ_i 2^(−d_i) ≤ 1, and convexity gives
Σ_i d_i ≥ m log₂ m. This is a limitation of the static cover accounting,
not a quantum query lower bound. A log-free raw ordered-pair primitive
would give a log-free stock-trading bound with the same cache ledger.
