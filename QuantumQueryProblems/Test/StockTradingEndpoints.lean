import QuantumQueryProblems.StockTrading

/-!
# Endpoint statements of the stock trading bounds

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/StockTradingEndpoints.lean

The endpoints named in the README are restated here in full, with every hypothesis and constant
written out, and each restatement is proved by the theorem it restates. A change that weakens an
endpoint, or changes what it says, breaks this file. The definitions the statements rest on are
restated by their defining equations first. The axioms of the endpoints are checked by
`StockTradingAxioms.lean`.

The **upper** bounds bound `qQueryOn`, and `exists_stockTrading_algorithm` supplies an algorithm,
so the bound is not about an empty set. Every **lower** bound bounds `qQueryOn` from below, so it
holds for every finite workspace and every algorithm computing the function with error at most
`1/3`.
-/

namespace QuantumQueryProblems.Test.StockTradingEndpoints

open QuantumQueryComplexity StockTrading StockTrading.Preopened StockTrading.Lower

/-! ## Definitions -/

/-- A legal schedule starts and ends without a share, and every day's change is allowed by
that day's flags. -/
example {n : ℕ} (market : Fin n → Quote) (h : Holdings n) :
    Legal market h ↔ h 0 = false ∧ h (Fin.last n) = false ∧
      ∀ i : Fin n, (market i).allows (h i.castSucc) (h i.succ) = true :=
  Iff.rfl

/-- A day allows keeping the holding, and allows buying or selling when its flag does. -/
example (q : Quote) (x y : Bool) :
    q.allows x y = if x = y then true else if y then q.canBuy else q.canSell :=
  rfl

/-- The cash flow of one day: pay the buying price to buy, receive the selling price to sell. -/
example (q : Quote) (x y : Bool) :
    q.reward x y = if x = y then 0 else if y then -q.buy else q.sell :=
  rfl

/-- The gain of a schedule is its total cash flow. -/
example {n : ℕ} (market : Fin n → Quote) (h : Holdings n) :
    gain market h = ∑ i : Fin n, (market i).reward (h i.castSucc) (h i.succ) :=
  rfl

/-- The number of days on which the holding changes; one transaction is two changes. -/
example {n : ℕ} (h : Holdings n) :
    changes h = ∑ i : Fin n, if h i.castSucc = h i.succ then 0 else 1 :=
  rfl

/-- Every legal schedule with at most `t` transactions gains at most `maxProfit market t`. -/
example {n : ℕ} {market : Fin n → Quote} {t : ℕ} {h : Holdings n} (hl : Legal market h)
    (hc : changes h ≤ 2 * t) : gain market h ≤ maxProfit market t :=
  le_maxProfit hl hc

/-- Some legal schedule with at most `t` transactions gains exactly `maxProfit market t`. -/
example {n : ℕ} (market : Fin n → Quote) (t : ℕ) :
    ∃ h : Holdings n, Legal market h ∧ changes h ≤ 2 * t ∧ gain market h = maxProfit market t :=
  exists_maxProfit market t

/-- A day with price `p`, at which one may buy or sell at that price. -/
example (p : ℕ) : priceQuote p = ⟨p, p, true, true⟩ :=
  rfl

/-- The binary prices: `1` for `true`, `0` for `false`, buying and selling allowed. -/
example (x : Bool) : binaryQuote x = ⟨if x then 1 else 0, if x then 1 else 0, true, true⟩ :=
  rfl

/-- A correct answer: the optimum with exactly `t` transactions (or `none` when there is no such
schedule), and an optimal schedule with at most `t` transactions with its gain. -/
example {n : ℕ} (m : Fin n → Quote) (t : ℕ) (a : PhysicalAnswer n) :
    AnswerOK m t a ↔
      (match a.1 with
      | none => ¬∃ h : Holdings n, Legal m h ∧ changes h = 2 * t
      | some (v, h) => OptimalAt m t h ∧ v = gain m h) ∧
      (Legal m a.2.2 ∧ a.2.1 = gain m a.2.2 ∧
        (∃ j ≤ t, changes a.2.2 = 2 * j) ∧
        ∀ j ≤ t, ∀ h, Legal m h → changes h = 2 * j → gain m h ≤ a.2.1) :=
  Iff.rfl

/-- An optimal schedule with exactly `k` transactions. -/
example {n : ℕ} (market : Fin n → Quote) (k : ℕ) (h : Holdings n) :
    OptimalAt market k h ↔ Legal market h ∧ changes h = 2 * k ∧
      ∀ g : Holdings n, Legal market g → changes g = 2 * k → gain market g ≤ gain market h :=
  Iff.rfl

/-! ## The best profit -/

/-- **The best profit with prices `{0, …, W}`** is `Θ(√(n · min(t, ⌊n/2⌋)))`. -/
example {n t W : ℕ} (hW : 1 ≤ W) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 816 ≤
        (qQueryOn id (fun x : Fin n → Fin (W + 1) => maxProfit (fun i => priceQuote (x i)) t)
          (1 / 3) : ℝ) ∧
      (qQueryOn id (fun x : Fin n → Fin (W + 1) => maxProfit (fun i => priceQuote (x i)) t)
          (1 / 3) : ℝ) ≤
        uniformExtractionConstant * (1 + 208 * Preopened.overhead) *
          Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) :=
  qQuery_maxProfit_prices_tight hW hn ht

/-- The same for every finite alphabet with letters that decode to the prices `0` and `1`. -/
example {n t : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (decode : σ → Quote) (e : Bool → σ)
    (he : ∀ b, decode (e b) = binaryQuote b) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 816 ≤
        (qQueryOn id (fun x : Fin n → σ => maxProfit (decode ∘ x) t) (1 / 3) : ℝ) ∧
      (qQueryOn id (fun x : Fin n → σ => maxProfit (decode ∘ x) t) (1 / 3) : ℝ) ≤
        uniformExtractionConstant * (1 + 208 * Preopened.overhead) *
          Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) :=
  qQuery_maxProfit_tight decode e he hn ht

/-- Every correct answer's capped value is the best profit. -/
example {n : ℕ} {market : Fin n → Quote} {t : ℕ} {a : PhysicalAnswer n}
    (hok : AnswerOK market t a) : maxProfit market t = a.2.1 :=
  maxProfit_eq hok

/-! ## The full answer -/

/-- The answer computed is correct, for every alphabet, decoding, budget and input. -/
example {n : ℕ} {σ : Type} (decode : σ → Quote) (t : ℕ) (x : Fin n → σ) :
    AnswerOK (decode ∘ x) t (stockTrading decode t x) :=
  stockTrading_correct decode t x

/-- **Upper bound** for the full answer. -/
example {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (decode : σ → Quote) (t : ℕ) :
    (qQueryOn id (stockTrading (n := n) decode t) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + 104 * overhead *
        Real.sqrt ((n : ℝ) * (min t n : ℕ))) :=
  qQuery_stockTrading decode t

/-- An algorithm with that many queries exists. -/
example {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (decode : σ → Quote) (t : ℕ) :
    ∃ (q : ℕ) (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) σ (PhysicalAnswer n) W),
      ComputesWithErrorOn A q id (stockTrading decode t) (1 / 3) ∧
      (q : ℝ) ≤ uniformExtractionConstant * (1 + 104 * overhead *
        Real.sqrt ((n : ℝ) * (min t n : ℕ))) :=
  exists_stockTrading_algorithm decode t

/-- **Lower bound** for the profit with at most `t` transactions, on prices in `{0, 1}`. -/
example (n t : ℕ) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 408 ≤
      (qQueryOn id (fun x : Fin n → Bool => (stockTrading binaryQuote t x).2.1) (1 / 3) : ℝ) :=
  qQuery_cappedProfit_lower n t

/-- **Lower bound** for the profit with exactly `t ≤ ⌊n/2⌋` transactions, on prices in `{0, 1}`. -/
example {n t : ℕ} (ht : t ≤ n / 2) :
    Real.sqrt ((n : ℝ) * t) / 408 ≤
      (qQueryOn id (fun x : Fin n → Bool => exactReadout (stockTrading binaryQuote t x))
        (1 / 3) : ℝ) :=
  qQuery_exactProfit_lower ht

/-- The two bounds for the full answer on prices in `{0, 1}`. -/
example {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 408 ≤
        (qQueryOn id (stockTrading (n := n) binaryQuote t) (1 / 3) : ℝ) ∧
      (qQueryOn id (stockTrading (n := n) binaryQuote t) (1 / 3) : ℝ) ≤
        uniformExtractionConstant * (1 + 208 * Preopened.overhead) *
          Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) :=
  qQuery_binaryStockTrading_tight hn ht

/-- The exact readout: the value of the exact part of the answer, `0` for `none`. -/
example {n : ℕ} (a : PhysicalAnswer n) : exactReadout a = (a.1.map Prod.fst).getD 0 :=
  rfl

end QuantumQueryProblems.Test.StockTradingEndpoints
