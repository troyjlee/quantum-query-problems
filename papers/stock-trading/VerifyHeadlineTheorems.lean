import QuantumQueryProblems.StockTrading
import QuantumQueryComplexity.Quantum.Simulation

/-! # Stock trading: checking the headline theorem statements

Each `check_…` theorem below restates a theorem shown or cited in `README.md` in this folder,
word for word, and proves it by citing the library. If this file compiles, the library proves
exactly these statements. After every theorem, `#print axioms`, guarded by `#guard_msgs`,
confirms that the proof uses only Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), or some of them: no `sorry` and no extra assumption. Compiling fails if any of
these checks fails.

The other theorems prove the small facts the page relies on: the unfolded forms of the library's
definitions that the page quotes, the XOR-oracle comparison, the upper bound in the form `C √(tn)`,
the size of its constant, the worked market example, and the claim in the form `√(tn)`
(`prices_tight_sqrt_form`).

Run from the root of the repository, after building the `StockTrading` target and the library
module `QuantumQueryComplexity.Quantum.Simulation` (see `README.md` in this folder):

    lake env lean papers/stock-trading/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace StockTradingHeadlineVerification

/-! ## The library's model: unfolded definitions -/

section Model

open QuantumQueryComplexity
open scoped Matrix

variable {ι σ O W : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype W] [DecidableEq W]

/-- The state after `t + 1` queries: a query, then the next input-independent unitary. -/
theorem state_succ_unfold (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) :
    A.state a (t + 1) = A.step (t + 1) *ᵥ (oracleMat a *ᵥ A.state a t) :=
  rfl

/-- info: 'StockTradingHeadlineVerification.state_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StockTradingHeadlineVerification.state_succ_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- The value oracle on a query index: swap the blank answer with the answer `a i`. -/
theorem oracleMap_some (a : ι → σ) (i : ι) (t : Option σ) (w : W) :
    oracleMap a (some i, t, w) = (some i, Equiv.swap none (some (a i)) t, w) :=
  rfl

/-- info: 'StockTradingHeadlineVerification.oracleMap_some' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StockTradingHeadlineVerification.oracleMap_some

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- The value oracle does nothing when no query is made. -/
theorem oracleMap_none (a : ι → σ) (t : Option σ) (w : W) :
    oracleMap a ((none : Option ι), t, w) = (none, t, w) :=
  rfl

/-- info: 'StockTradingHeadlineVerification.oracleMap_none' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StockTradingHeadlineVerification.oracleMap_none

/-- The probability of output `o`: measure the final state and apply the readout. -/
theorem prob_unfold [DecidableEq O] (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) (o : O) :
    A.prob a t o = ∑ h, if A.readout h = o then Complex.normSq (A.state a t h) else 0 :=
  rfl

/-- info: 'StockTradingHeadlineVerification.prob_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StockTradingHeadlineVerification.prob_unfold

/-- Computing a function with error `ε`: the right value with probability at least `1 − ε`, on
every input. -/
theorem computesWithErrorOn_unfold {X : Type} [DecidableEq O] (A : QAlg ι σ O W) (q : ℕ)
    (read : X → ι → σ) (f : X → O) (ε : ℝ) :
    ComputesWithErrorOn A q read f ε ↔ ∀ x : X, 1 - ε ≤ A.prob (read x) q (f x) :=
  Iff.rfl

/-- info: 'StockTradingHeadlineVerification.computesWithErrorOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.computesWithErrorOn_unfold

omit [Fintype W] [DecidableEq W] in
/-- The query complexity: the least budget at which some algorithm on some finite workspace
computes `f` with error at most `ε`. -/
theorem qQueryOn_unfold {X : Type} [DecidableEq O] (read : X → ι → σ) (f : X → O) (ε : ℝ) :
    qQueryOn read f ε
      = sInf {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
          ComputesWithErrorOn A q read f ε} :=
  rfl

/-- info: 'StockTradingHeadlineVerification.qQueryOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StockTradingHeadlineVerification.qQueryOn_unfold

/-- The extraction constant is the number `8192`. -/
theorem uniformExtractionConstant_eq : uniformExtractionConstant = 8192 :=
  rfl

/-- info: 'StockTradingHeadlineVerification.uniformExtractionConstant_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.uniformExtractionConstant_eq

end Model

/-! ## The XOR oracle: the same complexity up to a factor two -/

section Xor

open QuantumQueryComplexity

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
variable {O : Type} [DecidableEq O] {X : Type} [Fintype X]

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] in
/-- The XOR oracle on a query index: XOR the bit `a i` into a nonblank answer bit. -/
theorem xorOracleMap_some (a : ι → Bool) (i : ι) (b : Bool) (w : W) :
    xorOracleMap a (some i, some b, w) = (some i, some (xor b (a i)), w) :=
  rfl

/-- info: 'StockTradingHeadlineVerification.xorOracleMap_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms StockTradingHeadlineVerification.xorOracleMap_some

variable [Nonempty O]

omit [Fintype W] [DecidableEq W] in
theorem check_qQueryOn_le_two_mul_xorQQueryOn {read : X → ι → Bool} {f : X → O}
    {ε : ℝ} (hdet : ∀ x y, read x = read y → f x = f y) (hε0 : 0 ≤ ε) :
    qQueryOn read f ε ≤ 2 * xorQQueryOn read f ε :=
  QuantumQueryComplexity.qQueryOn_le_two_mul_xorQQueryOn hdet hε0

/-- info: 'StockTradingHeadlineVerification.check_qQueryOn_le_two_mul_xorQQueryOn' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_qQueryOn_le_two_mul_xorQQueryOn

omit [Fintype W] [DecidableEq W] in
theorem check_xorQQueryOn_le_two_mul_qQueryOn {read : X → ι → Bool} {f : X → O}
    {ε : ℝ} (hdet : ∀ x y, read x = read y → f x = f y) (hε0 : 0 ≤ ε) :
    xorQQueryOn read f ε ≤ 2 * qQueryOn read f ε :=
  QuantumQueryComplexity.xorQQueryOn_le_two_mul_qQueryOn hdet hε0

/-- info: 'StockTradingHeadlineVerification.check_xorQQueryOn_le_two_mul_qQueryOn' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_xorQQueryOn_le_two_mul_qQueryOn

end Xor

/-! ## Markets and schedules: the worked example -/

section Market

open QuantumQueryProblems.StockTrading

/-- The example market of the reading guide: prices `1, 3, 0, 2`, the schedule that buys on
days `0` and `2` and sells on days `1` and `3`, and its two transactions and gain `4`. -/
example :
    let market : Fin 4 → Quote := fun i => ⟨![1, 3, 0, 2] i, ![1, 3, 0, 2] i, true, true⟩
    let h : Holdings 4 := ![false, true, false, true, false]
    Legal market h ∧ changes h = 2 * 2 ∧ gain market h = 4 := by
  refine ⟨⟨rfl, rfl, ?_⟩, ?_, ?_⟩ <;> decide

/-- No schedule with at most two transactions does better on the example market. -/
theorem example_market_best :
    let market : Fin 4 → Quote := fun i => ⟨![1, 3, 0, 2] i, ![1, 3, 0, 2] i, true, true⟩
    ∀ g : Holdings 4, Legal market g → changes g ≤ 2 * 2 → gain market g ≤ 4 := by
  unfold Legal
  decide

/-- info: 'StockTradingHeadlineVerification.example_market_best' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.example_market_best

end Market

/-! ## Theorem 1: the upper bound -/

section Upper

open QuantumQueryComplexity
open QuantumQueryProblems.StockTrading
open QuantumQueryProblems.StockTrading.Preopened

variable {n : ℕ} {σ : Type}

theorem check_stockTrading_correct (decode : σ → Quote) (t : ℕ) (x : Fin n → σ) :
    AnswerOK (decode ∘ x) t (stockTrading decode t x) :=
  QuantumQueryProblems.StockTrading.Preopened.stockTrading_correct decode t x

/-- info: 'StockTradingHeadlineVerification.check_stockTrading_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_stockTrading_correct

theorem check_qQuery_stockTrading [Fintype σ] [DecidableEq σ] (decode : σ → Quote) (t : ℕ) :
    (qQueryOn id (stockTrading (n := n) decode t) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + 104 * overhead *
        Real.sqrt ((n : ℝ) * (min t n : ℕ))) :=
  QuantumQueryProblems.StockTrading.Preopened.qQuery_stockTrading decode t

/-- info: 'StockTradingHeadlineVerification.check_qQuery_stockTrading' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_qQuery_stockTrading

theorem check_exists_stockTrading_algorithm [Fintype σ] [DecidableEq σ]
    (decode : σ → Quote) (t : ℕ) :
    ∃ (q : ℕ) (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) σ (PhysicalAnswer n) W),
      ComputesWithErrorOn A q id (stockTrading decode t) (1 / 3) ∧
      (q : ℝ) ≤ uniformExtractionConstant * (1 + 104 * overhead *
        Real.sqrt ((n : ℝ) * (min t n : ℕ))) :=
  QuantumQueryProblems.StockTrading.Preopened.exists_stockTrading_algorithm decode t

/-- info: 'StockTradingHeadlineVerification.check_exists_stockTrading_algorithm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_exists_stockTrading_algorithm

/-- For `1 ≤ t ≤ n` the upper bound has the form `C √(tn)`, with
`C = 8192 (1 + 104 · overhead)`. -/
theorem upper_sqrt_form [Fintype σ] [DecidableEq σ] (decode : σ → Quote) {t : ℕ}
    (ht : 1 ≤ t) (htn : t ≤ n) :
    (qQueryOn id (stockTrading (n := n) decode t) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + 104 * overhead) * Real.sqrt ((n : ℝ) * t) := by
  have h := QuantumQueryProblems.StockTrading.Preopened.qQuery_stockTrading (n := n) decode t
  rw [Nat.min_eq_left htn] at h
  have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * t) := by
    have hnat : 1 ≤ n * t := Nat.mul_pos (by omega) (by omega)
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (by exact_mod_cast hnat : (1 : ℝ) ≤ (n : ℝ) * t)
  have hov : 0 ≤ overhead := QuantumQueryProblems.StockTrading.rawTileConstant_nonneg
  have hC : (0 : ℝ) ≤ uniformExtractionConstant := by
    rw [show uniformExtractionConstant = 8192 from rfl]; norm_num
  refine h.trans ?_
  nlinarith [mul_nonneg hC (sub_nonneg.mpr h1), mul_nonneg hC hov]

/-- info: 'StockTradingHeadlineVerification.upper_sqrt_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.upper_sqrt_form

/-- The constant `overhead` lies between `2.25 · 10³⁶` and `2.27 · 10³⁶`. -/
theorem overhead_bounds : 225 * 10 ^ 34 ≤ overhead ∧ overhead ≤ 227 * 10 ^ 34 := by
  have hcard : Fintype.card (Option (MonoidProduct.Stock.Optimization.Trade 256)) ≤ 257 ^ 2 := by
    rw [Fintype.card_option]
    have h := Fintype.card_subtype_le (fun p : Fin 256 × Fin 256 => p.1 < p.2)
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have : Fintype.card (MonoidProduct.Stock.Optimization.Trade 256) ≤ 256 * 256 := h
    omega
  have hs0 := Real.sqrt_nonneg
    (Fintype.card (Option (MonoidProduct.Stock.Optimization.Trade 256)) : ℝ)
  have hs1 : Real.sqrt
      (Fintype.card (Option (MonoidProduct.Stock.Optimization.Trade 256)) : ℝ) ≤ 257 := by
    rw [Real.sqrt_le_left (by norm_num)]
    exact_mod_cast hcard
  simp only [overhead, rawTileConstant, MonoidProduct.Tropical.WidthThree.pairDualConstant,
    MonoidProduct.Stock.Optimization.stockDualConstant,
    MonoidProduct.Stock.Optimization.strictPreparationCoefficient,
    MonoidProduct.Stock.Optimization.optimizerCapCoefficient,
    MonoidProduct.Stock.Optimization.thresholdCapCoefficient,
    MonoidProduct.Stock.Optimization.crossoverCapCoefficient,
    MonoidProduct.Stock.Optimization.crossoverConstant,
    MonoidProduct.ColoredInversion.coloredSqrtConstant,
    MonoidProduct.ColoredInversion.coloredProfileConstant,
    MonoidProduct.ColoredInversion.localCostConstant,
    MonoidProduct.ColoredInversion.augmentedCostConstant,
    MonoidProduct.ColoredInversion.RadiusPreparation.queryConstant,
    uniformExtractionConstant]
  constructor <;> nlinarith

/-- info: 'StockTradingHeadlineVerification.overhead_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.overhead_bounds

/-- The constant of `upper_sqrt_form`, `8192 · (1 + 104 · overhead)`, lies between `1.9 · 10⁴²`
and `2 · 10⁴²`. -/
theorem sqrt_form_constant_bounds :
    19 * 10 ^ 41 ≤ uniformExtractionConstant * (1 + 104 * overhead) ∧
      uniformExtractionConstant * (1 + 104 * overhead) ≤ 2 * 10 ^ 42 := by
  obtain ⟨h1, h2⟩ := overhead_bounds
  rw [show uniformExtractionConstant = 8192 from rfl]
  constructor <;> nlinarith

/-- info: 'StockTradingHeadlineVerification.sqrt_form_constant_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.sqrt_form_constant_bounds

end Upper

/-! ## Theorems 2 and 3: the lower bounds and the two-sided bound -/

section Lower

open QuantumQueryComplexity
open QuantumQueryProblems.StockTrading
open QuantumQueryProblems.StockTrading.Lower
open QuantumQueryProblems.MinimumCut.Lower (hw ones)
open QuantumQueryProblems.MinimumSTCut.Lower (CountPromise count_lower_of_isLocal)
open QuantumQueryProblems.StockTrading.Preopened (stockTrading stockTrading_correct PhysicalAnswer)

theorem check_qQuery_cappedProfit_lower (n t : ℕ) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 408 ≤
      (qQueryOn id (fun x : Fin n → Bool => (stockTrading binaryQuote t x).2.1) (1 / 3) : ℝ) :=
  QuantumQueryProblems.StockTrading.Lower.qQuery_cappedProfit_lower n t

/-- info: 'StockTradingHeadlineVerification.check_qQuery_cappedProfit_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_qQuery_cappedProfit_lower

theorem check_qQuery_exactProfit_lower {n t : ℕ} (ht : t ≤ n / 2) :
    Real.sqrt ((n : ℝ) * t) / 408 ≤
      (qQueryOn id (fun x : Fin n → Bool => exactReadout (stockTrading binaryQuote t x))
        (1 / 3) : ℝ) :=
  QuantumQueryProblems.StockTrading.Lower.qQuery_exactProfit_lower ht

/-- info: 'StockTradingHeadlineVerification.check_qQuery_exactProfit_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_qQuery_exactProfit_lower

theorem check_qQuery_binaryStockTrading_tight {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    let q := (qQueryOn id (stockTrading (n := n) binaryQuote t) (1 / 3) : ℝ)
    let r := Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ))
    r / 408 ≤ q ∧ q ≤ uniformExtractionConstant * (1 + 208 * Preopened.overhead) * r :=
  QuantumQueryProblems.StockTrading.Lower.qQuery_binaryStockTrading_tight hn ht

/-- info: 'StockTradingHeadlineVerification.check_qQuery_binaryStockTrading_tight' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_qQuery_binaryStockTrading_tight

theorem check_qQuery_binaryStockTrading_lower (n t : ℕ) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 408 ≤
      (qQueryOn id (stockTrading (n := n) binaryQuote t) (1 / 3) : ℝ) :=
  QuantumQueryProblems.StockTrading.Lower.qQuery_binaryStockTrading_lower n t

/-- info: 'StockTradingHeadlineVerification.check_qQuery_binaryStockTrading_lower' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_qQuery_binaryStockTrading_lower

theorem check_lower_of_binary_profit {n t q : ℕ} {O W : Type}
    [DecidableEq O] [Fintype W] [DecidableEq W]
    {A : QAlg (Fin n) Bool O W} {F : (Fin n → Bool) → O}
    (pay : O → ℤ)
    (hp : ∀ x : Fin (n / 2) → Bool, pay (F (binaryWord x)) = (min t (hw x) : ℕ))
    (hA : ComputesWithErrorOn A q id F (1 / 3)) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 408 ≤ q :=
  QuantumQueryProblems.StockTrading.Lower.lower_of_binary_profit pay hp hA

/-- info: 'StockTradingHeadlineVerification.check_lower_of_binary_profit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_lower_of_binary_profit

theorem check_binary_capped_readout {m n : ℕ} (hn : 2 * m ≤ n) (x : Fin m → Bool) (t : ℕ) :
    (stockTrading binaryQuote t (binaryWord (n := n) x)).2.1 = (min t (hw x) : ℕ) :=
  QuantumQueryProblems.StockTrading.Lower.binary_capped_readout hn x t

/-- info: 'StockTradingHeadlineVerification.check_binary_capped_readout' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_binary_capped_readout

theorem check_exact_none_above_capacity {n : ℕ} {σ : Type} (decode : σ → Quote)
    (t : ℕ) (ht : n / 2 < t) (x : Fin n → σ) : (stockTrading decode t x).1 = none :=
  QuantumQueryProblems.StockTrading.Lower.exact_none_above_capacity decode t ht x

/-- info: 'StockTradingHeadlineVerification.check_exact_none_above_capacity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_exact_none_above_capacity

end Lower

/-! ## Theorem 4: the best profit alone -/

section ProfitAlone

open QuantumQueryComplexity
open QuantumQueryProblems.StockTrading
open Preopened (stockTrading stockTrading_correct PhysicalAnswer AnswerOK)
open Lower (binaryQuote bit)

variable {n : ℕ}

theorem check_maxProfit_eq {market : Fin n → Quote} {t : ℕ} {a : PhysicalAnswer n}
    (hok : AnswerOK market t a) : maxProfit market t = a.2.1 :=
  QuantumQueryProblems.StockTrading.maxProfit_eq hok

/-- info: 'StockTradingHeadlineVerification.check_maxProfit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StockTradingHeadlineVerification.check_maxProfit_eq

theorem check_qQuery_maxProfit_tight {t : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (decode : σ → Quote) (e : Bool → σ) (he : ∀ b, decode (e b) = binaryQuote b)
    (hn : 2 ≤ n) (ht : 1 ≤ t) :
    let q := (qQueryOn id (fun x : Fin n → σ => maxProfit (decode ∘ x) t) (1 / 3) : ℝ)
    let r := Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ))
    r / 816 ≤ q ∧ q ≤ uniformExtractionConstant * (1 + 208 * Preopened.overhead) * r :=
  QuantumQueryProblems.StockTrading.qQuery_maxProfit_tight decode e he hn ht

/-- info: 'StockTradingHeadlineVerification.check_qQuery_maxProfit_tight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_qQuery_maxProfit_tight

theorem check_qQuery_maxProfit_prices_tight {t W : ℕ} (hW : 1 ≤ W) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    let q := (qQueryOn id
      (fun x : Fin n → Fin (W + 1) => maxProfit (fun i => priceQuote (x i)) t) (1 / 3) : ℝ)
    let r := Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ))
    r / 816 ≤ q ∧ q ≤ uniformExtractionConstant * (1 + 208 * Preopened.overhead) * r :=
  QuantumQueryProblems.StockTrading.qQuery_maxProfit_prices_tight hW hn ht

/-- info: 'StockTradingHeadlineVerification.check_qQuery_maxProfit_prices_tight' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_qQuery_maxProfit_prices_tight

theorem check_qQuery_maxProfit_le {σ : Type} [Fintype σ] [DecidableEq σ] (decode : σ → Quote)
    (t : ℕ) :
    (qQueryOn id (fun x : Fin n → σ => maxProfit (decode ∘ x) t) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + 104 * Preopened.overhead *
        Real.sqrt ((n : ℝ) * (min t n : ℕ))) :=
  QuantumQueryProblems.StockTrading.qQuery_maxProfit_le decode t

/-- info: 'StockTradingHeadlineVerification.check_qQuery_maxProfit_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_qQuery_maxProfit_le

theorem check_qQuery_maxProfit_lower {σ : Type} [Fintype σ] [DecidableEq σ] (decode : σ → Quote)
    (e : Bool → σ) (he : ∀ b, decode (e b) = binaryQuote b) (t : ℕ) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 816 ≤
      (qQueryOn id (fun x : Fin n → σ => maxProfit (decode ∘ x) t) (1 / 3) : ℝ) :=
  QuantumQueryProblems.StockTrading.qQuery_maxProfit_lower decode e he t

/-- info: 'StockTradingHeadlineVerification.check_qQuery_maxProfit_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.check_qQuery_maxProfit_lower

/-- On the example market, `maxProfit` with at most two transactions is `4`. -/
theorem example_maxProfit :
    let market : Fin 4 → Quote := fun i => ⟨![1, 3, 0, 2] i, ![1, 3, 0, 2] i, true, true⟩
    maxProfit market 2 = 4 := by
  intro market
  classical
  apply le_antisymm
  · unfold maxProfit
    refine Finset.sup'_le _ _ fun g hg => ?_
    obtain ⟨_, hl, hc⟩ := Finset.mem_filter.mp hg
    exact example_market_best g hl hc
  · have hl : Legal market ![false, true, false, true, false] := by
      refine ⟨rfl, rfl, ?_⟩
      decide
    have hc : changes (![false, true, false, true, false] : Holdings 4) ≤ 2 * 2 := by decide
    have hg : gain market ![false, true, false, true, false] = 4 := by decide
    rw [← hg]
    unfold maxProfit
    exact Finset.le_sup' (gain market) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hc⟩)

/-- info: 'StockTradingHeadlineVerification.example_maxProfit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.example_maxProfit

/-- The constant of Theorem 4, `8192 · (1 + 208 · overhead)`, lies between `3.8 · 10⁴²` and
`3.9 · 10⁴²`. -/
theorem tight_constant_bounds :
    38 * 10 ^ 41 ≤ uniformExtractionConstant * (1 + 208 * Preopened.overhead) ∧
      uniformExtractionConstant * (1 + 208 * Preopened.overhead) ≤ 39 * 10 ^ 41 := by
  obtain ⟨h1, h2⟩ := overhead_bounds
  rw [show uniformExtractionConstant = 8192 from rfl]
  constructor <;> nlinarith

/-- info: 'StockTradingHeadlineVerification.tight_constant_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.tight_constant_bounds

/-- For `1 ≤ t ≤ ⌊n/2⌋`, the claim's form: `√(tn)/816 ≤ q ≤ C √(tn)`. -/
theorem prices_tight_sqrt_form {t W : ℕ} (hW : 1 ≤ W) (ht : 1 ≤ t) (htn : t ≤ n / 2) :
    let q := (qQueryOn id
      (fun x : Fin n → Fin (W + 1) => maxProfit (fun i => priceQuote (x i)) t) (1 / 3) : ℝ)
    Real.sqrt ((n : ℝ) * t) / 816 ≤ q ∧
      q ≤ uniformExtractionConstant * (1 + 208 * Preopened.overhead) * Real.sqrt ((n : ℝ) * t) := by
  have h := qQuery_maxProfit_prices_tight (n := n) hW (by omega) ht
  rw [Nat.min_eq_left htn] at h
  exact h

/-- info: 'StockTradingHeadlineVerification.prices_tight_sqrt_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms StockTradingHeadlineVerification.prices_tight_sqrt_form

end ProfitAlone

end StockTradingHeadlineVerification
