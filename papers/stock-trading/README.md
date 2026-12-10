# Stock trading with t transactions in Lean: the headline theorems

**The problem.** The input is a sequence of `n` integer prices `x_1, …, x_n`, and one query
returns one price. A transaction buys on a day `i` and sells on a later day `j > i`, for a profit
of `x_j − x_i`. With at most `t` transactions whose intervals are disjoint,
`i_1 < j_1 < i_2 < j_2 < ⋯`, the task is to compute the largest total profit `f(t)`. Some versions
ask for the largest profit with exactly `t` transactions instead.

**References.**
- [ABBLS25] J. Allcock, J. Bao, A. Belovs, T. Lee and M. Santha, *On the quantum time complexity
  of divide and conquer*, ICALP 2025, [arXiv:2311.16401](https://arxiv.org/abs/2311.16401). It
  gives quantum algorithms for several optimization problems on stock transactions.
- [Sen26] S. Senge, *Stock trading with at most t transactions: quantum queries*,
  [write-up in the LAIF repository](https://github.com/ssenge/LAIF/tree/main/laif/stock-transactions-queries).
  It states the problem as above, with prices in `[0, W]`, and gives, with written proofs,
  `O(√(nt) · log(W+2) · log^{3/2}(n+1) · log(n log(W+2)))` and, for `1 ≤ t ≤ n/4`, `Ω(√(nt))`.

**The claim.** For `1 ≤ t ≤ n/2`, the bounded-error quantum query complexity of `f(t)` is
`Θ(√(tn))`, with no logarithmic factor and no dependence on the size of the prices. (For
`t ≥ ⌊n/2⌋`, `f(t) = f(⌊n/2⌋)`, so the complexity is `Θ(n)` there.)

This page shows the Lean statements of the upper bound, the lower bound and the two together,
and explains how to read them. Theorem 4 states the claim itself, for `f(t)` defined directly as
a maximum over schedules. Theorems 1 to 3, about the full answer that the algorithm outputs, are
the steps it follows from. There is no paper yet, so the page compares each statement with
the problem and the claim above. You do not need to read any Lean proofs. Lean's kernel checks
those, so what matters is whether the *statements* say what the claim says. At the end we
explain how to confirm that the proofs are complete.

| Claim | Lean theorem (namespace `QuantumQueryProblems.StockTrading`) |
| --- | --- |
| Upper bound `O(√(tn))`, for every finite set of prices | [`Preopened.qQuery_stockTrading`](#theorem-1-the-upper-bound) |
| Lower bound `Ω(√(tn))`, already for prices in `{0, 1}` | [`Lower.qQuery_cappedProfit_lower`, `Lower.qQuery_exactProfit_lower`](#theorem-2-the-lower-bound) |
| The two together, for the full answer: `Θ(√(n · min(t, ⌊n/2⌋)))` on prices in `{0, 1}` | [`Lower.qQuery_binaryStockTrading_tight`](#theorem-3-the-two-bounds-together) |
| The claim: `f(t)` alone, prices `{0, …, W}`, `Θ(√(n · min(t, ⌊n/2⌋)))` | [`qQuery_maxProfit_prices_tight`](#theorem-4-the-best-profit-alone) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted. The model of quantum
algorithms comes from the `QuantumQueryComplexity` library, which this repository uses as a
dependency; its definitions are quoted in `text` blocks (with comments omitted), with links to the
library's source at the pinned revision. The upper bound also uses the
[`MonoidProduct`](https://github.com/troyjlee/monoid-product) library, also a dependency; the one
definition this page needs from it, a constant, is quoted in a `text` block in the
[appendix](#appendix-the-computed-answer-and-the-constant).

## How to read the statements

### Markets and schedules

| Claim | Lean | Meaning |
| --- | --- | --- |
| days `1, …, n` | `Fin n` | `Fin n = {0, …, n−1}`: days are numbered from `0` |
| the price on a day | `q : Quote` | a buying price, a selling price and two flags |
| a trading schedule | `h : Holdings n` | `h i` says whether a share is held just before day `i` |
| the profit of a schedule | `gain market h` | the total cash flow |
| the best profit `f(t)` | `maxProfit market t` | defined in [Theorem 4](#theorem-4-the-best-profit-alone) |
| the number of transactions | `changes h / 2` | `changes h` counts the days on which the holding changes |
| `⌊n/2⌋` | `n / 2` | division of natural numbers rounds down |
| `n` as a real number | `(n : ℝ)` | Lean writes conversions between number types explicitly |
| `√x` | `Real.sqrt x` | the real square root |
| `min(t, n)` | `min t n` | here a natural number, then cast to `ℝ` |

These are the definitions, from
[StockTrading/Basic.lean](../../QuantumQueryProblems/StockTrading/Basic.lean#L15):

```lean
structure Quote where
  buy : ℤ
  sell : ℤ
  canBuy : Bool
  canSell : Bool
  deriving DecidableEq
```

```lean
abbrev Holdings (n : ℕ) := Fin (n + 1) → Bool
```

```lean
def allows (q : Quote) (x y : Bool) : Bool :=
  if x = y then true else if y then q.canBuy else q.canSell
```

```lean
def reward (q : Quote) (x y : Bool) : ℤ :=
  if x = y then 0 else if y then -q.buy else q.sell
```

```lean
def Legal (market : Fin n → Quote) (h : Holdings n) : Prop :=
  h 0 = false ∧ h (Fin.last n) = false ∧
    ∀ i : Fin n, (market i).allows (h i.castSucc) (h i.succ) = true
```

```lean
def gain (market : Fin n → Quote) (h : Holdings n) : ℤ :=
  ∑ i : Fin n, (market i).reward (h i.castSucc) (h i.succ)
```

```lean
def changes (h : Holdings n) : ℕ :=
  ∑ i : Fin n, if h i.castSucc = h i.succ then 0 else 1
```

`allows` and `reward` are in the namespace `Quote`, so `(market i).allows` is `Quote.allows
(market i)`. Throughout, `n : ℕ` is an implicit argument, from a `variable` line.

A *market* is a function `market : Fin n → Quote`, one quote per day. A schedule
`h : Holdings n` has `n + 1` entries: `h i` is the holding just before day `i`, and `h (i + 1)`
the holding just after it (`i.castSucc` and `i.succ` are the indices `i` and `i + 1` in
`Fin (n + 1)`). A holding is `true` or `false`, so at most one share is held at a time. On day `i`,
a change from `false` to `true` buys at `buy` and a change from `true` to `false` sells at
`sell`; `reward` is the resulting cash flow, and `gain` adds it up over the days. `Legal` asks
that the schedule start and end without a share, and that every purchase and every sale happen
on a day whose flag allows it. Because the schedule starts and ends at `false`, its changes
alternate between purchases and sales, so a legal schedule with `changes h = 2k` is exactly a
sequence of `k` transactions `i_1 < j_1 < i_2 < j_2 < ⋯ < j_k`, buying on each `i_ℓ` and selling on
each `j_ℓ`. (Lean has no separate definition by lists of transactions; this correspondence is
what the definitions say, not a theorem.)

The problem of the claim is the special case in which every quote is `⟨x_i, x_i, true, true⟩`:
buying and selling prices agree, and every day allows both. In this case `gain market h` is the
sum of `x_{j_ℓ} − x_{i_ℓ}` over the transactions. A sale and a purchase can never happen on the
same day, since a day changes the holding at most once. This does not change `f(t)`: selling and
buying again on the same day at the same price gives the same profit as keeping the share, with
one transaction fewer.

For example, with prices `1, 3, 0, 2`, buying on days `0` and `2` and selling on days `1` and `3`
is a legal schedule with two transactions and profit `(3 − 1) + (2 − 0) = 4`:

```lean
example :
    let market : Fin 4 → Quote := fun i => ⟨![1, 3, 0, 2] i, ![1, 3, 0, 2] i, true, true⟩
    let h : Holdings 4 := ![false, true, false, true, false]
    Legal market h ∧ changes h = 2 * 2 ∧ gain market h = 4 := by
  refine ⟨⟨rfl, rfl, ?_⟩, ?_, ?_⟩ <;> decide
```

Here `![a, b, …]` is the function on `Fin k` with those values. No legal schedule with at most
two transactions does better, so `f(2) = 4` for these prices (`example_market_best`). Both are
checked in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean).

### Quantum algorithms

A quantum query algorithm is a `QAlg ι σ O W`
([Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L55),
[Quantum/Oracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Oracle.lean#L50)):

```text
abbrev QBasis (ι σ W : Type*) : Type _ := Option ι × Option σ × W

structure QAlg (ι σ O W : Type) [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [Fintype W] [DecidableEq W] where
  init : QBasis ι σ W → ℂ
  init_isQState : IsQState init
  step : ℕ → Matrix (QBasis ι σ W) (QBasis ι σ W) ℂ
  step_unitary : ∀ t, step t ∈ Matrix.unitaryGroup (QBasis ι σ W) ℂ
  readout : QBasis ι σ W → O
```

The state space has a basis indexed by triples: a query index (`none` means no query), an answer
register (`none` means blank), and a workspace `W`, which may be any finite type. An algorithm
fixes a unit initial vector `init`, unitaries `step t` (`step 0` before the first query, `step t`
after the `t`-th), and a `readout` that turns the measured basis state into an output of type `O`.
Nothing in a `QAlg` depends on the input. The input enters only through the queries
([Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L72),
[Quantum/Oracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Oracle.lean#L56)):

```text
def state (A : QAlg ι σ O W) (a : ι → σ) : ℕ → (QBasis ι σ W → ℂ)
  | 0 => A.step 0 *ᵥ A.init
  | t + 1 => A.step (t + 1) *ᵥ (oracleMat a *ᵥ A.state a t)

def oracleMap (a : ι → σ) : QBasis ι σ W → QBasis ι σ W
  | (none, t, w) => (none, t, w)
  | (some i, t, w) => (some i, Equiv.swap none (some (a i)) t, w)
```

`A.state a t` is the state after `t` queries on input `a`. Each query applies `oracleMat a`, the
permutation matrix of `oracleMap a`: on index `i` it swaps a blank answer with the answer `a i`,
and it does nothing when no query is made. Measuring the final state gives output `o` with
probability
([Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L95),
[Quantum/Measurement.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Measurement.lean#L40))

```text
def prob (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) (o : O) : ℝ :=
  qProb A.readout (A.state a t) o

def qProb (p : H → O) (ψ : H → ℂ) (o : O) : ℝ :=
  ∑ h, if p h = o then Complex.normSq (ψ h) else 0
```

the total squared amplitude on basis states that the readout sends to `o`. `state_succ_unfold`,
`oracleMap_some`, `oracleMap_none` and `prob_unfold` in
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) check these descriptions. Only
queries are counted; the unitaries between them are free.

This oracle swaps a blank answer with `a i` rather than XORing `a i` into the answer. For
Boolean inputs the library also defines the XOR oracle, `xorOracleMap`, which on index `i`
replaces an answer bit `b` by `b ⊕ a i` (`xorOracleMap_some`), and it proves that the two
models' query complexities agree within a factor two in each direction
(`qQueryOn_le_two_mul_xorQQueryOn` and `xorQQueryOn_le_two_mul_qQueryOn`, restated in
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)). The choice of oracle therefore does
not affect a bound of the form `Θ(√(tn))`.

**Success and query complexity.** An algorithm computes `f` when it is right with probability at
least `1 − ε` on every input, and the query complexity is the least number of queries with which
some algorithm does so
([Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L113),
[Quantum/Complexity.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Complexity.lean#L34)):

```text
def ComputesWithErrorOn (A : QAlg ι σ O W) (q : ℕ) (read : X → ι → σ) (f : X → O)
    (ε : ℝ) : Prop :=
  ∀ x : X, 1 - ε ≤ A.prob (read x) q (f x)

def QueryCounts (read : X → ι → σ) (f : X → O) (ε : ℝ) : Set ℕ :=
  {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
    ComputesWithErrorOn A q read f ε}

noncomputable def qQueryOn (read : X → ι → σ) (f : X → O) (ε : ℝ) : ℕ :=
  sInf (QueryCounts read f ε)
```

Here the inputs form a type `X`, and `read x` is the string that the oracle answers from. The
`variable` lines of these files, omitted above, assume that `X` is finite (`[Fintype X]`) and that
outputs can be compared (`[DecidableEq O]`). In every theorem below, `X = Fin n → σ` and `read = id`: the input is a word `x` of `n` letters
from a finite alphabet `σ`, and a query on day `i` returns the letter `x i`. A function
`decode : σ → Quote` turns letters into quotes, so the market of input `x` is `decode ∘ x`, and
one query reveals a whole day's quote. This is the claim's model, in which one query returns one
price. `ε = 1 / 3` is a real number, so the success probability is at least `2/3` on every input
(`computesWithErrorOn_unfold`, `qQueryOn_unfold`). All the theorems fix this error. A lower bound
at error `1/3` also bounds every algorithm with a smaller error; other constant errors below
`1/2` change the complexity only by a constant factor, by the usual amplification, which the
theorems here do not use. In statements such as
`∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg …), …`, the unnamed binders say that
the workspace `W` is a finite type with decidable equality. `qQueryOn` is an `sInf` of a set of
natural numbers, and Lean sets `sInf ∅ = 0`; so an upper bound on `qQueryOn` means something only
together with the existence of an algorithm, which
[Theorem 1](#theorem-1-the-upper-bound) provides.

### The shape of the theorems

An **upper bound** bounds `qQueryOn`, the least `q` for which an algorithm exists:

```text
∀ [n, t, a finite alphabet σ, decode : σ → Quote],
  qQueryOn id (fun x => [the answer on input x]) (1 / 3) ≤ [explicit function of n and t]
```

A **lower bound** bounds it from below, which says that every algorithm computing the function
with error at most `1/3` uses at least that many queries:

```text
∀ [n, t], [explicit function of n and t] ≤ qQueryOn id (fun x => [the profit on input x]) (1 / 3)
```

Check these points when reading one:

1. **Quantifier order.** Behind `qQueryOn` is a single algorithm that works for every input
   `x`. It may depend on `n`, `t`, `σ` and `decode`, which come before the input, but not on
   `x`. Every constant is a fixed number.
2. **The algorithm sees the input only through queries.** This is built into `QAlg`: `init`,
   `step` and `readout` do not mention the input.
3. **Worst case.** `ComputesWithErrorOn` asks for success probability at least `2/3` on every
   input, not on average.
4. **The function computed.** `qQueryOn id f` is about computing one function `f` exactly: the
   algorithm must output the value `f x`. Each theorem says what `f` is, and a correctness
   theorem says why its value answers the problem.
5. **Numbers.** `qQueryOn` is a natural number; the bounds are inequalities between real numbers,
   with explicit casts.

**Notation.** `a.1` and `a.2` are the two parts of a pair, so for an answer `a = (e, (v, h))`,
`a.1 = e`, `a.2.1 = v` and `a.2.2 = h`. In `stockTrading (n := n) decode t`, the implicit argument
`n` is given by name. The theorems are in two namespaces under `QuantumQueryProblems.StockTrading`:
`Preopened` for the upper bound and `Lower` for the lower bound. In the library's definitions
above, `t` also names a number of queries (in `state` and `prob`) and an answer register (in
`oracleMap`); in the theorems below, `t` is always the budget of transactions.

## Theorem 1: the upper bound

**Claim.** For every finite set of integer prices, `f(t)` can be computed with `O(√(tn))`
queries, with a constant that does not depend on the prices.

The answer has two parts. Each part is a *candidate*, a value together with a schedule
([StockTrading/Unpadding.lean](../../QuantumQueryProblems/StockTrading/Unpadding.lean#L157)):

```lean
abbrev PhysicalCandidate (n : ℕ) := ℤ × Holdings n
```

```lean
abbrev PhysicalAnswer (n : ℕ) := Option (PhysicalCandidate n) × PhysicalCandidate n
```

The first part is optional: `none` will mean that no schedule has exactly `t` transactions.
`AnswerOK` says when an answer is correct
([StockTrading/Unpadding.lean](../../QuantumQueryProblems/StockTrading/Unpadding.lean#L164),
[StockTrading/Greedy.lean](../../QuantumQueryProblems/StockTrading/Greedy.lean#L14),
[StockTrading/Basic.lean](../../QuantumQueryProblems/StockTrading/Basic.lean#L49)):

```lean
def AnswerOK (m : Fin n → Quote) (t : ℕ) (a : PhysicalAnswer n) : Prop :=
  (match a.1 with
  | none => ¬Feasible m t
  | some (v, h) => OptimalAt m t h ∧ v = gain m h) ∧
  (Legal m a.2.2 ∧ a.2.1 = gain m a.2.2 ∧
    (∃ j ≤ t, changes a.2.2 = 2 * j) ∧
    ∀ j ≤ t, ∀ h, Legal m h → changes h = 2 * j → gain m h ≤ a.2.1)
```

```lean
def Feasible (market : Fin n → Quote) (k : ℕ) : Prop :=
  ∃ h : Holdings n, Legal market h ∧ changes h = 2 * k
```

```lean
def OptimalAt (market : Fin n → Quote) (k : ℕ) (h : Holdings n) : Prop :=
  Legal market h ∧ changes h = 2 * k ∧
    ∀ g : Holdings n, Legal market g → changes g = 2 * k → gain market g ≤ gain market h
```

The first conjunct is about exactly `t` transactions: either `a.1 = none` and no legal schedule
has exactly `t` transactions, or `a.1 = some (v, h)`, where `h` is a legal schedule with exactly
`t` transactions, no such schedule gains more, and `v` is its gain. The second conjunct is about
at most `t` transactions: `a.2.2` is a legal schedule with `j ≤ t` transactions, `a.2.1` is its
gain, and no legal schedule with at most `t` transactions gains more. So `a.2.1 = f(t)` in the
special case of the claim.

The function computed is `stockTrading decode t`, which maps an input word to an answer. Its
definition is the library's own computation of the answer, shown in the
[appendix](#appendix-the-computed-answer-and-the-constant); for reading the theorems, only its
correctness matters. Correctness, then the query bound
([StockTrading/Unpadding.lean](../../QuantumQueryProblems/StockTrading/Unpadding.lean#L258)):

```lean
theorem stockTrading_correct (decode : σ → Quote) (t : ℕ) (x : Fin n → σ) :
    AnswerOK (decode ∘ x) t (stockTrading decode t x)
```

```lean
theorem qQuery_stockTrading [Fintype σ] [DecidableEq σ] (decode : σ → Quote) (t : ℕ) :
    (qQueryOn id (stockTrading (n := n) decode t) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + 104 * overhead *
        Real.sqrt ((n : ℝ) * (min t n : ℕ)))
```

Here `n : ℕ` and `σ : Type` are implicit arguments, from a `variable` line. `uniformExtractionConstant`
is the number `8192` (`uniformExtractionConstant_eq`), and `overhead` is a fixed real number
between `2.25 · 10³⁶` and `2.27 · 10³⁶` (`overhead_bounds`); its definition is in the
[appendix](#appendix-the-computed-answer-and-the-constant).

**Reading it.**
- `stockTrading_correct` holds for every alphabet `σ`, decoding `decode`, budget `t` and input
  word `x`: the answer that `stockTrading` gives on `x` is correct for the market `decode ∘ x`.
- In `qQuery_stockTrading`, the alphabet `σ` is finite, and `decode` and `t` are arbitrary.
  Together with `exists_stockTrading_algorithm` below, which rules out the empty set, the bound
  says that some algorithm computes `stockTrading decode t` with error at most `1/3` and at most
  `8192 · (1 + 104 · overhead · √(n · min(t, n)))` queries.
- That algorithm outputs the answer of `stockTrading`, which is correct. So it outputs `f(t)` with
  an optimal schedule, and also the optimum with exactly `t` transactions, or "infeasible". It
  must output this particular correct answer, not just some correct answer, which is if anything
  harder. Keeping only the part `a.2.1` of its output computes `f(t)` alone with the same number
  of queries; [Theorem 4](#theorem-4-the-best-profit-alone) states this bound for `f(t)`.
- The constant does not depend on `n`, `t`, `σ` or `decode`. In particular there is no factor
  depending on the size of the prices or of the alphabet.
- For `1 ≤ t ≤ n` the bound is at most `C √(tn)` with `C = 8192 · (1 + 104 · overhead)`, a number
  between `1.9 · 10⁴²` and `2 · 10⁴²` (`upper_sqrt_form`, `sqrt_form_constant_bounds`). This is
  the claim's `O(√(tn))`.

The algorithm itself, as a companion statement
([StockTrading/Unpadding.lean](../../QuantumQueryProblems/StockTrading/Unpadding.lean#L296)):

```lean
theorem exists_stockTrading_algorithm [Fintype σ] [DecidableEq σ]
    (decode : σ → Quote) (t : ℕ) :
    ∃ (q : ℕ) (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) σ (PhysicalAnswer n) W),
      ComputesWithErrorOn A q id (stockTrading decode t) (1 / 3) ∧
      (q : ℝ) ≤ uniformExtractionConstant * (1 + 104 * overhead *
        Real.sqrt ((n : ℝ) * (min t n : ℕ)))
```

This rules out the empty-set reading of `qQueryOn`: an algorithm with that many queries exists.

**Differences from the claim.**
- *More general markets.* The claim's prices are one integer per day. Lean allows separate
  buying and selling prices, negative prices, and flags that forbid buying or selling on some
  days. The claim's problem is the case `decode p = ⟨p, p, true, true⟩`, with `σ` the finite set
  of possible prices. The Lean statement is stronger.
- *More output.* The claim asks for `f(t)`. Lean also outputs an optimal schedule, and the optimum
  with exactly `t` transactions. Stronger again.
- *Small and large budgets.* For `t = 0` the bound is the constant `8192`. For `t > n` it is the
  bound for `t = n`, since `min t n` caps the budget. Both are covered.
- *The constant.* It is explicit, but about `1.9 · 10⁴²`. The claim is about the order of growth, so
  this does not matter for `Θ(√(tn))`, but the constant is far from practical.

**Companion: exact budgets above capacity.** A schedule has at most `⌊n/2⌋` transactions, and the
library proves that the exact part of the answer is then `none`
([StockTrading/LowerBound.lean](../../QuantumQueryProblems/StockTrading/LowerBound.lean#L224)):

```lean
theorem exact_none_above_capacity {n : ℕ} {σ : Type} (decode : σ → Quote)
    (t : ℕ) (ht : n / 2 < t) (x : Fin n → σ) : (stockTrading decode t x).1 = none
```

## Theorem 2: the lower bound

**Claim.** For `1 ≤ t ≤ n/2`, computing `f(t)` needs `Ω(√(tn))` queries, already when every price
is `0` or `1`.

Prices in `{0, 1}` are words over `σ = Bool`, decoded by `binaryQuote`
([StockTrading/BinaryFamily.lean](../../QuantumQueryProblems/StockTrading/BinaryFamily.lean#L16)):

```lean
def bit (x : Bool) : ℤ := if x then 1 else 0
```

```lean
def binaryQuote (x : Bool) : Quote := ⟨bit x, bit x, true, true⟩
```

This is the claim's problem: buying and selling prices agree, every day allows both, and the
price of day `i` is `1` if `x i = true` and `0` otherwise. For the exact budget, the profit is read
off the optional first part of the answer, with `0` for `none`
([StockTrading/LowerBound.lean](../../QuantumQueryProblems/StockTrading/LowerBound.lean#L19)):

```lean
def exactReadout {n : ℕ} (a : PhysicalAnswer n) : ℤ :=
  (a.1.map Prod.fst).getD 0
```

The two lower bounds, for at most `t` and for exactly `t` transactions
([StockTrading/LowerBound.lean](../../QuantumQueryProblems/StockTrading/LowerBound.lean#L159)):

```lean
theorem qQuery_cappedProfit_lower (n t : ℕ) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 408 ≤
      (qQueryOn id (fun x : Fin n → Bool => (stockTrading binaryQuote t x).2.1) (1 / 3) : ℝ)
```

```lean
theorem qQuery_exactProfit_lower {n t : ℕ} (ht : t ≤ n / 2) :
    Real.sqrt ((n : ℝ) * t) / 408 ≤
      (qQueryOn id (fun x : Fin n → Bool => exactReadout (stockTrading binaryQuote t x))
        (1 / 3) : ℝ)
```

**Reading it.**
- The function in `qQuery_cappedProfit_lower` is `x ↦ (stockTrading binaryQuote t x).2.1`. By
  `stockTrading_correct`, this is the largest gain of a legal schedule with at most `t`
  transactions, so it is `f(t)` for the prices `bit (x i)`. It is a single number, determined by
  the prices: every answer that satisfies `AnswerOK` has the same `a.2.1`, namely `maxProfit`
  (`maxProfit_eq` in [Theorem 4](#theorem-4-the-best-profit-alone)). So this bound applies to every
  algorithm that outputs `f(t)`. An algorithm that
  outputs more, such as a schedule as well, gives one that outputs only `f(t)` at no extra cost.
- The bound holds for all `n` and `t`: at least `√(n · min(t, ⌊n/2⌋)) / 408` queries. For
  `1 ≤ t ≤ ⌊n/2⌋` this is `√(tn)/408`, the claim's `Ω(√(tn))`. When `min(t, ⌊n/2⌋) = 0` it says
  nothing, as it should.
- `qQuery_exactProfit_lower` is the same for exactly `t` transactions, for `t ≤ ⌊n/2⌋`, the
  budgets for which such a schedule exists. Then `exactReadout` is the optimum with exactly `t`
  transactions.
- A lower bound on `qQueryOn` bounds every algorithm: if some algorithm computed the function
  with error at most `1/3` and `q` queries, then `q` would be in the set whose infimum is
  `qQueryOn`.

**The hard inputs.** The proof places the hidden bits on alternate days, with price `0` before
each: `0, x_1, 0, x_2, …`. Then each `1` is one transaction of profit `1`, and the best profit is
`min(t, |x|)`, where `|x|` is the number of ones. For a suitable `d` between `min(t, ⌊n/2⌋)/4`
and `min(t, ⌊n/2⌋)`, deciding whether the profit is at least `d` distinguishes `|x| = d − 1` from
`|x| = d + 1`, which takes `Ω(√(n d))` queries by the counting lower bound
`count_lower_of_isLocal`, proved in this repository for its minimum s–t cut lower bounds. The
[appendix](#appendix-the-hard-inputs) shows these definitions and the formula
`binary_capped_readout`. The general form of the argument applies to any algorithm, with
any output type, from whose output a function `pay` reads `min(t, |x|)` on these inputs
([StockTrading/LowerBound.lean](../../QuantumQueryProblems/StockTrading/LowerBound.lean#L71)):

```lean
theorem lower_of_binary_profit {n t q : ℕ} {O W : Type}
    [DecidableEq O] [Fintype W] [DecidableEq W]
    {A : QAlg (Fin n) Bool O W} {F : (Fin n → Bool) → O}
    (pay : O → ℤ)
    (hp : ∀ x : Fin (n / 2) → Bool, pay (F (binaryWord x)) = (min t (hw x) : ℕ))
    (hA : ComputesWithErrorOn A q id F (1 / 3)) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 408 ≤ q
```

**Differences from the claim.**
- *Only two prices.* The library states the lower bound for the alphabet `σ = Bool`, so for prices
  in `{0, 1}`. A lower bound for a larger set of prices, such as `{0, …, W}` with `W ≥ 1`, follows
  by running an algorithm for the larger set on inputs that use only the prices `0` and `1`; with
  the oracle above, each of its queries costs at most two queries to the Boolean input.
  The library proves this transfer from its alphabet simulation, in
  [Theorem 4](#theorem-4-the-best-profit-alone).
- *The range of `t`.* The claim covers `1 ≤ t ≤ n/2`; Lean covers every `t`, with `min(t, ⌊n/2⌋)`
  in the bound for at most `t` transactions. The constant `1/408` is explicit.

## Theorem 3: the two bounds together

**Claim.** `Θ(√(tn))` for `1 ≤ t ≤ n/2`.

On prices in `{0, 1}`, the library states both bounds for the same function, the full answer of
Theorem 1
([StockTrading/LowerBound.lean](../../QuantumQueryProblems/StockTrading/LowerBound.lean#L184)):

```lean
theorem qQuery_binaryStockTrading_tight {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    let q := (qQueryOn id (stockTrading (n := n) binaryQuote t) (1 / 3) : ℝ)
    let r := Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ))
    r / 408 ≤ q ∧ q ≤ uniformExtractionConstant * (1 + 208 * Preopened.overhead) * r
```

**Reading it.**
- The `let`s only name two numbers: `q` is the query complexity of computing the full answer on
  words over `Bool`, and `r = √(n · min(t, ⌊n/2⌋))`.
- For `n ≥ 2` and `t ≥ 1`, `r/408 ≤ q ≤ 8192 · (1 + 208 · overhead) · r`. Both constants are
  absolute, so `q = Θ(√(n · min(t, ⌊n/2⌋)))`: `Θ(√(tn))` for `t ≤ ⌊n/2⌋`, and `Θ(n)` for larger `t`.
- The hypotheses `n ≥ 2` and `t ≥ 1` make `r ≥ 1`, so that the constant `1` in Theorem 1's bound
  can be absorbed into `r`.

The upper half is Theorem 1 for `decode = binaryQuote`. The lower half is a lower bound for the
full answer, `qQuery_binaryStockTrading_lower`, proved like the bound for `f(t)` from
`lower_of_binary_profit`, with `pay` reading the part `a.2.1` of the answer.

## Theorem 4: the best profit alone

**Claim.** For `1 ≤ t ≤ n/2` and prices in `{0, …, W}` with `W ≥ 1`, computing `f(t)` takes
`Θ(√(tn))` queries, with constants that do not depend on `W`.

Theorems 1 to 3 are about the full answer of `stockTrading`. Theorem 4 is about `f(t)` alone,
defined directly from the definitions of [Markets and schedules](#markets-and-schedules)
([StockTrading/ProfitBound.lean](../../QuantumQueryProblems/StockTrading/ProfitBound.lean#L47)):

```lean
noncomputable def maxProfit (market : Fin n → Quote) (t : ℕ) : ℤ :=
  ((univ : Finset (Holdings n)).filter fun h => Legal market h ∧ changes h ≤ 2 * t).sup'
    ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _, legal_idle market, by
      rw [changes_idle]; omega⟩⟩ (gain market)
```

`univ` is the finite set of all schedules. `filter` keeps the legal ones with at most `2t` changes
of holding, and `sup'` takes the largest gain among them. `sup'` needs a nonempty set, and the
last two lines supply a member: the schedule that never holds a share is legal (`legal_idle`) and
makes no change (`changes_idle`). In the source, the definition is preceded by
`open Classical in`, which lets `filter` test the proposition `Legal market h`. This affects only
whether Lean can run the definition, not its value. A legal schedule makes an even number of
changes (`Legal.exists_changes_eq`), so at most `2t` changes means at most `t` transactions. For
the example market of [Markets and schedules](#markets-and-schedules), `maxProfit market 2 = 4`
(`example_maxProfit`).

`maxProfit` is the value `a.2.1` of every correct answer `a`, which links Theorem 4 to Theorems 1
to 3
([StockTrading/ProfitBound.lean](../../QuantumQueryProblems/StockTrading/ProfitBound.lean#L53)):

```lean
theorem maxProfit_eq {market : Fin n → Quote} {t : ℕ} {a : PhysicalAnswer n}
    (hok : AnswerOK market t a) : maxProfit market t = a.2.1
```

The theorem, first for any finite alphabet with two letters that decode to the prices `0` and `1`,
then for the claim's prices
([StockTrading/ProfitBound.lean](../../QuantumQueryProblems/StockTrading/ProfitBound.lean#L163)):

```lean
theorem qQuery_maxProfit_tight {t : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (decode : σ → Quote) (e : Bool → σ) (he : ∀ b, decode (e b) = binaryQuote b)
    (hn : 2 ≤ n) (ht : 1 ≤ t) :
    let q := (qQueryOn id (fun x : Fin n → σ => maxProfit (decode ∘ x) t) (1 / 3) : ℝ)
    let r := Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ))
    r / 816 ≤ q ∧ q ≤ uniformExtractionConstant * (1 + 208 * Preopened.overhead) * r
```

```lean
def priceQuote (p : ℕ) : Quote := ⟨p, p, true, true⟩
```

```lean
theorem qQuery_maxProfit_prices_tight {t W : ℕ} (hW : 1 ≤ W) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    let q := (qQueryOn id
      (fun x : Fin n → Fin (W + 1) => maxProfit (fun i => priceQuote (x i)) t) (1 / 3) : ℝ)
    let r := Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ))
    r / 816 ≤ q ∧ q ≤ uniformExtractionConstant * (1 + 208 * Preopened.overhead) * r
```

Here `n : ℕ` is an implicit argument, from a `variable` line.

**Reading it.**
- In `qQuery_maxProfit_prices_tight`, the input is a word `x` of `n` letters from
  `Fin (W + 1) = {0, …, W}`. Day `i` has price `x i`, and every day allows buying and selling at
  that price (`priceQuote`). One query returns one price. This is the claim's problem, and the
  function is `x ↦ maxProfit (fun i => priceQuote (x i)) t`, which is `f(t)`.
- For every `W ≥ 1`, `n ≥ 2` and `t ≥ 1`: `r/816 ≤ q ≤ C' r`, where `r = √(n · min(t, ⌊n/2⌋))` and
  `C' = 8192 · (1 + 208 · overhead)` lies between `3.8 · 10⁴²` and `3.9 · 10⁴²`
  (`tight_constant_bounds`). Neither constant depends on `W`, `n` or `t`.
- For `1 ≤ t ≤ ⌊n/2⌋`, `r = √(tn)`, so `√(tn)/816 ≤ q ≤ C' √(tn)` (`prices_tight_sqrt_form`). This
  is the claim.
- `W ≥ 1` is needed: with `W = 0` every price is `0`, so `f(t) = 0` and no query is needed.
- `qQuery_maxProfit_tight` is the same bound for every finite alphabet `σ` and decoding `decode`
  in which two letters, `e false` and `e true`, decode to `⟨0, 0, true, true⟩` and
  `⟨1, 1, true, true⟩` (the quotes `binaryQuote false` and `binaryQuote true` of Theorem 2). The
  other letters may have separate buying and selling prices, negative prices and flags.

**How it follows from Theorems 1 to 3.** For the upper bound, `qQuery_maxProfit_le`: running the
algorithm of Theorem 1 and keeping the part `a.2.1` of its output computes `maxProfit`, by
`maxProfit_eq` and `stockTrading_correct`, with the same number of queries (the library's lemma
`qQueryOn_postcomp_le`). For the lower bound, `qQuery_maxProfit_lower`: on words that use only the
letters `e false` and `e true`, `maxProfit` is the function of Theorem 2, and an algorithm for the
larger alphabet can be run on Boolean inputs at two queries per query (the library's
`qQueryOn_alphabetMap_le` and `qQueryOn_comp_read_le_qQuery`). This turns Theorem 2's `1/408`
into `1/816`.

## Other results

- `Lower.qQuery_binaryStockTrading_lower`: the lower bound `√(n · min(t, ⌊n/2⌋)) / 408` for the
  full answer of Theorem 1 on prices in `{0, 1}`.
- The proof of the upper bound is organized in the files of
  [StockTrading/](../../QuantumQueryProblems/StockTrading/); its README lists them.

## What is not formalized

- **Price sets without `0` and `1`.** The lower bound for a larger alphabet
  (`qQuery_maxProfit_tight`) needs two letters that decode to the prices `0` and `1`, on days that allow both buying and selling.
  Every set `{0, …, W}` with `W ≥ 1` has them. For other sets of two or more prices, such as
  `{5, 7}`, the bound follows by shifting and scaling the prices, which is not formalized.
- **Running time.** Only queries are counted; the statements say nothing about the time or the
  number of gates between queries.
- **Transactions as lists.** The page reads a legal schedule with `2k` changes as a list of `k`
  transactions (see [Markets and schedules](#markets-and-schedules)). Lean states the problem only
  with schedules, so this reading is not a theorem; it follows from the definitions shown above.

## Check it yourself

You do not need to trust this page. [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
restates each theorem shown above word for word, as `check_…`, together with
`qQuery_binaryStockTrading_lower`, `qQuery_maxProfit_le` and `qQuery_maxProfit_lower`, and proves
each by citing the library. If the file compiles,
the library proves exactly these statements. The file also proves the small facts this page
cites:
- the unfolded library definitions quoted in `text` blocks: `state_succ_unfold`,
  `oracleMap_some`, `oracleMap_none`, `prob_unfold`, `computesWithErrorOn_unfold`,
  `qQueryOn_unfold` and `uniformExtractionConstant_eq`;
- the upper bound in the form `C √(tn)`, `upper_sqrt_form`, and the size of the constants,
  `overhead_bounds` and `sqrt_form_constant_bounds`;
- the example market, and that no schedule with at most two transactions does better on it,
  `example_market_best`;
- Theorem 4's example and forms: `example_maxProfit`, `tight_constant_bounds` and
  `prices_tight_sqrt_form`;
- the XOR oracle and its equivalence with the library's oracle: `xorOracleMap_some`,
  `check_qQueryOn_le_two_mul_xorQQueryOn` and `check_xorQQueryOn_le_two_mul_qQueryOn`.

After every theorem, `#print axioms` lists the axioms its proof depends on, and `#guard_msgs`
makes the file fail to compile unless the list is exactly the one written there: Lean's three
standard axioms `propext`, `Classical.choice` and `Quot.sound`, or some of them. In particular
there is no `sorryAx` (an unfinished proof) and no extra assumption. Lean's kernel checked every
proof when `lake build` compiled the library, and `#print axioms` follows every dependency of a theorem down to the
axioms, so an unfinished proof anywhere beneath a theorem would show up there as `sorryAx`.

Lake fetches every dependency, `MonoidProduct` included, at the revision pinned in
`lake-manifest.json`. With Lean's toolchain manager [`elan`](https://github.com/leanprover/elan)
installed:

```sh
git clone https://github.com/troyjlee/quantum-query-problems.git
cd quantum-query-problems
git checkout <a revision that contains papers/stock-trading>
lake exe cache get        # download prebuilt Mathlib
lake build StockTrading QuantumQueryComplexity.Quantum.Simulation
lake env lean papers/stock-trading/VerifyHeadlineTheorems.lean
```

The last command should finish with no output.

## Appendix: the computed answer and the constant

**The computed answer.** `stockTrading` runs the library's computation of the answer, called
`stockPhysical`, with the budget capped at `n`, and keeps the exact part only when `t ≤ n`
([StockTrading/Unpadding.lean](../../QuantumQueryProblems/StockTrading/Unpadding.lean#L254)):

```lean
def stockTrading (decode : σ → Quote) (t : ℕ) (x : Fin n → σ) : PhysicalAnswer n :=
  let a := stockPhysical (Nat.min_le_right t n) decode x
  (if t ≤ n then a.1 else none, a.2)
```

`stockPhysical` pads the market to a power-of-two length and runs the computation that the
algorithm of Theorem 1 carries out with queries. Its details do not affect what the theorems mean:
`stockTrading` is some function of the input word, and `stockTrading_correct` says that its value
is a correct answer. When several schedules are optimal, it picks one of them, and the algorithm
of Theorem 1 must return that one.

**The constant.** `overhead` is a constant of the raw block computations
([StockTrading/NativePlan.lean](../../QuantumQueryProblems/StockTrading/NativePlan.lean#L126),
[StockTrading/RawTileQuery.lean](../../QuantumQueryProblems/StockTrading/RawTileQuery.lean#L111)):

```lean
abbrev overhead : ℝ := rawTileConstant
```

```lean
noncomputable def rawTileConstant : ℝ :=
  2000 + 32 * MonoidProduct.Tropical.WidthThree.pairDualConstant
```

`pairDualConstant` comes from the `MonoidProduct` library, where it is built from numbers by
arithmetic alone. These are its definitions, with namespaces omitted
([Tropical/WidthThreeQuery.lean](https://github.com/troyjlee/monoid-product/blob/2129078e9420ac85bdafc403cb2a75be0aa92976/MonoidProduct/Tropical/WidthThreeQuery.lean#L49),
[Stock/OptimizationUpper.lean](https://github.com/troyjlee/monoid-product/blob/2129078e9420ac85bdafc403cb2a75be0aa92976/MonoidProduct/Stock/OptimizationUpper.lean#L30),
[Stock/ColoredRecursion.lean](https://github.com/troyjlee/monoid-product/blob/2129078e9420ac85bdafc403cb2a75be0aa92976/MonoidProduct/Stock/ColoredRecursion.lean#L183)):

```text
noncomputable def pairDualConstant : ℝ := 8 * stockDualConstant coloredSqrtConstant

noncomputable def stockDualConstant (C : ℝ) : ℝ :=
  3*(2*strictPreparationCoefficient C+(784+32*C))

noncomputable def strictPreparationCoefficient (C : ℝ) : ℝ :=
  768*optimizerCapCoefficient C+2+1544*uniformExtractionConstant

noncomputable def optimizerCapCoefficient (C : ℝ) : ℝ :=
  crossoverCapCoefficient + 256*thresholdCapCoefficient C

thresholdCapCoefficient C = 64 * uniformExtractionConstant * (1 + 8 * C)
crossoverCapCoefficient = 48 * uniformExtractionConstant * (1 + crossoverConstant)
crossoverConstant = 192 * (24 * √(Fintype.card (Option (Trade 256))))
abbrev Trade (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

noncomputable def coloredSqrtConstant : ℝ := 10000 * coloredProfileConstant
noncomputable def coloredProfileConstant : ℝ := 10 * localCostConstant + 1
localCostConstant = 2 * (2 * augmentedCostConstant + 4096 * 320)
augmentedCostConstant = 2720000 * (49 * uniformExtractionConstant + 1) +
  4 * (480004 * queryConstant) + 1920 * (240001 * queryConstant)
queryConstant = 24 * (49 * uniformExtractionConstant + 1)
```

The lines with `=` show the values of definitions whose source is formatted differently. These
definitions use only arithmetic and one square root, so `overhead` is a definite number. `overhead_bounds` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
unfolds all of them and proves `2.25 · 10³⁶ ≤ overhead ≤ 2.27 · 10³⁶`.

## Appendix: the hard inputs

The hard inputs of Theorem 2 put the hidden bits on the odd days, with `false` on the even days
and on any days left over
([StockTrading/BinaryFamily.lean](../../QuantumQueryProblems/StockTrading/BinaryFamily.lean#L11)):

```lean
def atPair {m n : ℕ} {A : Type} (a₀ : A) (f : Fin m → A) (b : ℕ) (i : Fin n) : A :=
  if h : i.val % 2 = b ∧ i.val / 2 < m then f ⟨i.val / 2, h.2⟩ else a₀
```

```lean
def binaryWord {m n : ℕ} (x : Fin m → Bool) : Fin n → Bool := atPair false x 1
```

So day `2j + 1` carries `x j`, for `j < m`, and every other day is `false`. The Hamming weight
`hw x` is the number of `j` with `x j = true`
([MinimumCut/Lower/Counting.lean](../../QuantumQueryProblems/MinimumCut/Lower/Counting.lean#L57)):

```lean
def ones (x : U → Bool) : Finset U := univ.filter fun u => x u = true
```

```lean
def hw (x : U → Bool) : ℕ := (ones x).card
```

On these inputs the best profit with at most `t` transactions is `min(t, |x|)`
([StockTrading/LowerBound.lean](../../QuantumQueryProblems/StockTrading/LowerBound.lean#L13)):

```lean
theorem binary_capped_readout {m n : ℕ} (hn : 2 * m ≤ n) (x : Fin m → Bool) (t : ℕ) :
    (stockTrading binaryQuote t (binaryWord (n := n) x)).2.1 = (min t (hw x) : ℕ)
```

In `lower_of_binary_profit`, `m = ⌊n/2⌋`, so the hard inputs use all pairs of days.
