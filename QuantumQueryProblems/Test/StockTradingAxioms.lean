import QuantumQueryComplexity.Test.AxiomSupport
import QuantumQueryProblems.StockTrading

/-!
# Axiom audit for stock trading with t transactions

The audit checks every declaration below, including the market model, the exact and capped
optimizers, the preopened query algorithm, the binary lower-bound family and the best-profit
bounds.
-/

open QuantumQueryComplexity.AxiomAudit

#audit_axioms_of_modules [
    QuantumQueryProblems.StockTrading.AddressOracle,
    QuantumQueryProblems.StockTrading.Affine,
    QuantumQueryProblems.StockTrading.AgendaPlan,
    QuantumQueryProblems.StockTrading.AllSizes,
    QuantumQueryProblems.StockTrading.Augmentation,
    QuantumQueryProblems.StockTrading.Basic,
    QuantumQueryProblems.StockTrading.BinaryFamily,
    QuantumQueryProblems.StockTrading.Blocks,
    QuantumQueryProblems.StockTrading.CacheCover,
    QuantumQueryProblems.StockTrading.CacheDates,
    QuantumQueryProblems.StockTrading.CacheMarketFold,
    QuantumQueryProblems.StockTrading.CacheOptimizer,
    QuantumQueryProblems.StockTrading.CacheTraversal,
    QuantumQueryProblems.StockTrading.Cardinality,
    QuantumQueryProblems.StockTrading.Concavity,
    QuantumQueryProblems.StockTrading.Dyadic,
    QuantumQueryProblems.StockTrading.Eligibility,
    QuantumQueryProblems.StockTrading.Extraction,
    QuantumQueryProblems.StockTrading.FiniteRead,
    QuantumQueryProblems.StockTrading.FlipScore,
    QuantumQueryProblems.StockTrading.FrontierFold,
    QuantumQueryProblems.StockTrading.FrontierSemantics,
    QuantumQueryProblems.StockTrading.Greedy,
    QuantumQueryProblems.StockTrading.Interval,
    QuantumQueryProblems.StockTrading.Ledger,
    QuantumQueryProblems.StockTrading.LogFreePairs,
    QuantumQueryProblems.StockTrading.LowerBound,
    QuantumQueryProblems.StockTrading.MarketSelector,
    QuantumQueryProblems.StockTrading.NativeOptimizer,
    QuantumQueryProblems.StockTrading.NativePlan,
    QuantumQueryProblems.StockTrading.NativeTheorem,
    QuantumQueryProblems.StockTrading.Optimality,
    QuantumQueryProblems.StockTrading.OrderedPair,
    QuantumQueryProblems.StockTrading.PreopenedCache,
    QuantumQueryProblems.StockTrading.PreopenedLedger,
    QuantumQueryProblems.StockTrading.ProfitBound,
    QuantumQueryProblems.StockTrading.QueryComponents,
    QuantumQueryProblems.StockTrading.RawCorrectness,
    QuantumQueryProblems.StockTrading.RawRelabel,
    QuantumQueryProblems.StockTrading.RawSummary,
    QuantumQueryProblems.StockTrading.RawTileCorrectness,
    QuantumQueryProblems.StockTrading.RawTileQuery,
    QuantumQueryProblems.StockTrading.RefinementPlan,
    QuantumQueryProblems.StockTrading.Scan,
    QuantumQueryProblems.StockTrading.ScanSpec,
    QuantumQueryProblems.StockTrading.SpentSweep,
    QuantumQueryProblems.StockTrading.Unpadding,
    QuantumQueryProblems.StockTrading.WitnessFold,
    QuantumQueryProblems.StockTrading.WitnessScan]
  pins [
    QuantumQueryProblems.StockTrading.qQuery_maxProfit_prices_tight,
    QuantumQueryProblems.StockTrading.qQuery_maxProfit_tight,
    QuantumQueryProblems.StockTrading.maxProfit_eq,
    QuantumQueryProblems.StockTrading.Preopened.qQuery_stockTrading,
    QuantumQueryProblems.StockTrading.Preopened.exists_stockTrading_algorithm,
    QuantumQueryProblems.StockTrading.Preopened.stockTrading_correct,
    QuantumQueryProblems.StockTrading.Lower.qQuery_cappedProfit_lower,
    QuantumQueryProblems.StockTrading.Lower.qQuery_exactProfit_lower,
    QuantumQueryProblems.StockTrading.Lower.qQuery_binaryStockTrading_tight]
