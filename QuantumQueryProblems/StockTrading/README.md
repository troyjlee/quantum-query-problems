# Stock trading

Build with `lake build StockTrading`. The development uses the
[MonoidProduct](https://github.com/troyjlee/monoid-product) library at the
revision pinned in `lakefile.toml`. The reader
[`papers/stock-trading/README.md`](../../papers/stock-trading/README.md) shows
the headline statements and how to read them.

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
`O(1 + sqrt(n * min(t,n)))`. No logarithm of the number of days, price
range, or alphabet size appears. The padded tail costs no physical queries. No gate or time bound is claimed.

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

## Replacing the dyadic query certificate

The raw summary for a block of length m finds two masked endpoint extrema
and two best ordered pairs (one for each holding orientation). The
old ordered-pair certificate used a fixed cover of all i < j by
rectangles A × B with max(A) < min(B). Its squared-cost accounting pays a
constant times |A| + |B| per rectangle. Rebalancing this cover alone cannot
reduce that accounting below m log₂ m: independently choose one side
of each rectangle uniformly. Index i survives if every rectangle that
contains it chose its side. Two distinct indices cannot both survive,
because some rectangle covers their pair. If d_i counts the rectangles
containing i, then Σ_i 2^(−d_i) ≤ 1, and convexity gives
Σ_i d_i ≥ m log₂ m. This is a limitation of the static cover accounting,
not a quantum query lower bound.

`LogFreePairs.lean` reuses
`MonoidProduct.Tropical.WidthThree.hasDual_canonicalPairRecord` from
`WidthThreeQuery.lean`. It encodes the integer pair score and the original
greatest-lex witness as one integer via fixed positional digits. The new
certificate thus computes exactly the same raw descriptor, including
negative scores, ties and absent pairs. Both holding orientations use
the new certificate; the cache semantics and query ledger are unchanged.


## Matching lower bounds

`BinaryFamily.lean` proves that on the bit-local price tape
`(0, x₀), (0, x₁), …` (with any leftover dates zero), the optimal
profit is `min(t, |x|)`: an optimal exact schedule fills unused trade
slots with zero-profit pairs, while every profit unit needs a sale at
a distinct marked date. Buy and sell quotes agree, and all dates are
eligible. This is the same binary gadget used for capped budgets in
[Senge's write-up](https://github.com/ssenge/LAIF/tree/main/laif/stock-transactions-queries#theorem-2-the-lower-bound).

`LowerBound.lean` reuses the checked rectangular counting adversary
from MinimumSTCut, with two Hamming layers separated by two bits.
The native transfer is exact: every date is public or a function of a
single hidden bit. The exported lower bounds apply to computing profit
alone (without a schedule): `sqrt(n*t)/408` for feasible exact budgets
and `sqrt(n*min(t,floor(n/2)))/408` for capped budgets. Theorems cover
all sizes including odd lengths, tiny markets, and saturated budgets.
`qQuery_binaryStockTrading_tight` states matching constant-factor bounds
for the combined exact and capped output when n ≥ 2 and t ≥ 1.

`ProfitBound.lean` defines the best profit `maxProfit market t` directly,
as the largest gain of a legal schedule with at most `2t` changes, and
proves that it is the capped value of every correct answer. The upper
bound for the full answer then bounds it, and the binary lower bound
transfers to any finite alphabet with letters for the prices 0 and 1, at
two queries per query (the library's alphabet simulation).
`qQuery_maxProfit_prices_tight` states the result for prices
`{0, …, W}`, `W ≥ 1`: `sqrt(n*min(t,floor(n/2)))/816 ≤ q ≤ C*sqrt(...)`
with `C = 8192*(1 + 208*overhead)`, independent of `W`, `n` and `t`.
