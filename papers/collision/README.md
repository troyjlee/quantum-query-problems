# Collision in Lean: the headline theorems

**Papers:**
- [Kut05] S. Kutin, *Quantum Lower Bound for the Collision Problem with Small Range*, Theory of
  Computing 1 (2005) 29–36, [doi:10.4086/toc.2005.v001a002](https://doi.org/10.4086/toc.2005.v001a002).
  Theorem numbers follow this journal version; the earlier preprint
  ([arXiv:quant-ph/0304162](https://arxiv.org/abs/quant-ph/0304162)) numbers them differently.
- [BHT98] G. Brassard, P. Høyer and A. Tapp, *Quantum cryptanalysis of hash and claw-free
  functions*, LATIN 1998, LNCS 1380, [doi:10.1007/BFb0054319](https://doi.org/10.1007/BFb0054319);
  the same authors' earlier arXiv paper *Quantum algorithm for the collision problem*
  ([arXiv:quant-ph/9705002](https://arxiv.org/abs/quant-ph/9705002)) contains the collision
  algorithm, and theorem numbers follow it.

In the collision problem, a function on `n` points is promised to be one-to-one or two-to-one.
[BHT98] gives a quantum algorithm that finds a collision in a two-to-one function with `O(n^{1/3})`
queries. [Kut05] proves that even deciding which of the two cases holds needs `Ω(n^{1/3})` queries,
when the range has `n` elements. This page shows the Lean statements of both bounds, and of the
two-sided bound they give together, and explains how to read them. The Lean upper bound is not
[BHT98]'s algorithm: it is a certificate for the dual of the adversary bound, which a general
theorem of the library turns into an algorithm. It is also a bound for the decision problem, not
for finding a collision.

You do not need to read any Lean proofs. Lean's kernel checks those, so what matters is whether
the *statements* say what the papers say. With the reading guide below, you can compare each
statement with the papers in a few minutes. At the end we explain how to confirm that the proofs
are complete.

| Paper | Lean theorem (namespace `QuantumQueryProblems.Collision`) |
| --- | --- |
| [Kut05] Theorem 1.1, two-to-one case: the lower bound | [`queries_lower`](#theorem-1-the-lower-bound-kut05-theorem-11) |
| [BHT98] Theorem 1, decision version: the upper bound | [`qQuery_upper`](#theorem-2-the-upper-bound-after-bht98) |
| The two together: the bound is `Θ(n^{1/3})` | [`qQuery_sandwich`](#theorem-3-the-bound-is-tight) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted. The model of quantum
algorithms comes from the `QuantumQueryComplexity` library, which this repository uses as a
dependency; its definitions are quoted in `text` blocks (with comments omitted), with links to the
library's source at the pinned revision.

## How to read the statements

### Inputs and the collision problem

| Paper | Lean | Meaning |
| --- | --- | --- |
| a function `f : [n] → [N]` | `x : ι → σ` | any finite set of positions `ι`, with `n = Fintype.card ι`, and any finite alphabet `σ`, with `N = Fintype.card σ` |
| one-to-one | `Function.Injective x` | distinct positions carry distinct values |
| two-to-one | `IsTwoToOne x` | every value taken by `x` is taken at exactly two positions |
| the promise | `x : Promise ι σ` | an input together with a proof that it is one-to-one or two-to-one; `x.1`, or `Subtype.val x`, is the input |
| the decision problem | `collFun x : Bool` | `true` on two-to-one inputs |
| `δ_{i,j}(f)`, which is `1` when `f(i) = j` | `oneHot x (i, j) : Bool` | `true` iff `x i = j` |
| a polynomial in the `δ_{i,j}` | `p : MvPolynomial (ι × σ) ℝ` | one real variable for each pair `(i, j)` |
| its value at `f` | `evalBool p (oneHot x)` | `p` evaluated with `δ_{i,j} = 1` if `x i = j` and `0` otherwise |
| `deg p` | `p.totalDegree` | the total degree |
| `n^{1/3}` | `(Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3)` | a real power, with `0^{1/3} = 0` |
| `Q_{1/3}` | `qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3)` | the bounded-error query complexity on the promise |

The problem, from
[Defs.lean](../../QuantumQueryProblems/Collision/Defs.lean#L30):

```lean
def IsTwoToOne (x : ι → σ) : Prop := ∀ i, #{j | x j = x i} = 2
```

```lean
abbrev Promise : Type := {x : ι → σ // Function.Injective x ∨ IsTwoToOne x}
```

```lean
def collFun (x : Promise ι σ) : Bool := decide (IsTwoToOne x.1)
```

The file declares `variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]`,
so `ι` and `σ` are any finite types with decidable equality. `Promise` is preceded by
`variable (ι σ) in`, which makes `ι` and `σ` explicit: it is written `Promise ι σ`.

`#{j | x j = x i}` is the number of positions `j` with `x j = x i`. So `IsTwoToOne x` says that the
value at each position is taken at exactly two positions: every element of the image has exactly
two preimages, which is the papers' definition of two-to-one. `Promise ι σ` is the set of inputs
that are one-to-one or two-to-one; inputs outside it are never asked about. `collFun x` is `true`
when `x` is two-to-one. When there is at least one position, no input is both
(`not_isTwoToOne_of_injective`, restated as `check_not_isTwoToOne_of_injective` in this folder's
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)), so `collFun x` is `false` exactly on
the one-to-one inputs. With no position, the empty input is both (`empty_input_both`) and
`collFun` calls it two-to-one; this case plays no role below. For example,

```lean
example : IsTwoToOne (![0, 0, 1, 1] : Fin 4 → Fin 4) := by decide

example : ¬ (Function.Injective (![0, 0, 1, 2] : Fin 4 → Fin 4) ∨
    IsTwoToOne (![0, 0, 1, 2] : Fin 4 → Fin 4)) := by decide
```

Here `![a, b, c, d]` is the input with values `a, b, c, d` at positions `0, 1, 2, 3`. The input
`(0, 0, 1, 2)` has one collision and two values taken once, so it is outside the promise. The
examples are checked in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean).

### Algorithms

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
and it does nothing when no query is made. This is the **value oracle**. Measuring the final state
gives output `o` with probability
([Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L95),
[Quantum/Measurement.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Measurement.lean#L40))

```text
def prob (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) (o : O) : ℝ :=
  qProb A.readout (A.state a t) o

def qProb (p : H → O) (ψ : H → ℂ) (o : O) : ℝ :=
  ∑ h, if p h = o then Complex.normSq (ψ h) else 0
```

the total squared amplitude on basis states that the readout sends to `o`. `state_succ_unfold`,
`oracleMap_some`, `oracleMap_none`, `oracleMat_unfold`, `prob_unfold` and
`check_oracleMat_mulVec_apply` (a query moves the amplitude of each basis state `p` to
`oracleMap a p`) in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) check these
descriptions. Only queries
are counted; the unitaries between them are free.

**Success and query complexity.** An algorithm computes `f` on a promise when it is right with
probability at least `1 − ε` on every promised input, and the query complexity is the least number
of queries with which some algorithm does so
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

Here the inputs form a type `X`, and `read x` is the string that the oracle answers from. For
collision, `X = Promise ι σ` and `read = Subtype.val`, so the oracle answers from the input itself
and only promised inputs are considered (`computesWithErrorOn_unfold`, `qQueryOn_unfold`). The
library's `variable` lines add instance arguments that the blocks do not show: `X` is a finite
type (`[Fintype X]`) and the outputs have decidable equality (`[DecidableEq O]`). Both hold here,
since `Promise ι σ` is finite and the output type is `Bool`. In
statements such as `∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg …), …`, the unnamed
binders say that the workspace `W` is a finite type with decidable equality. `qQueryOn` is an
`sInf` of a set of natural numbers, and Lean sets `sInf ∅ = 0`; so an upper bound on `qQueryOn`
means something only together with the existence of an algorithm, which
[Theorem 2](#theorem-2-the-upper-bound-after-bht98) provides.

**Kutin's oracle.** [Kut05] (§2.1) queries `f` through `O_f|i, j, z⟩ = |i, f(i) + j mod N, z⟩`,
an additive oracle over `Z_N`. The library's additive oracle over a finite abelian group `G` keeps
the "no query" index and the blank answer, on which it acts as the identity
([Quantum/AddOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/AddOracle.lean#L57)):

```text
def addOracleMap (a : ι → G) : QBasis ι G W → QBasis ι G W
  | (some i, t, w) => (some i, t.map (· + a i), w)
  | p => p
```

`AddComputesWithErrorOn` is `ComputesWithErrorOn` with this oracle in place of the value oracle
(`addOracleMap_some`, `addState_succ_unfold`, `addComputesWithErrorOn_unfold`). The library
simulates either oracle by the other at two queries per query, with the same output distribution
(`prob_simAddAlg` and `prob_simTransAddAlg`), so that an algorithm computing `f` with error `ε`
in one model gives one in the other (`AddComputesWithErrorOn.simAddAlg` and
`ComputesWithErrorOn.simTransAddAlg`); all four are restated in the verification file with the
prefix `check_`. An
algorithm of [Kut05]'s form, `T + 1` unitaries alternating with `T` oracle calls and then a
measurement, is a `QAlg` with the additive oracle over `Z_N` that never uses the "no query" index or
the blank answer and puts the basis change of its measurement into its last unitary. So a bound for
every such `QAlg` covers [Kut05]'s algorithms. (This embedding is an observation about the two
models, not a Lean theorem.)

### Polynomials

The lower bound goes through polynomials in the variables `δ_{i,j}`
([Polynomial/Boolean.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Polynomial/Boolean.lean#L32),
[Quantum/AlphabetPolynomialMethod.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/AlphabetPolynomialMethod.lean#L45)):

```text
def bit (b : Bool) : ℝ := if b then 1 else 0

noncomputable def evalBool (p : MvPolynomial ι ℝ) (a : ι → Bool) : ℝ :=
  MvPolynomial.eval (fun i => bit (a i)) p

def oneHot (a : ι → σ) : ι × σ → Bool := fun q => decide (a q.1 = q.2)
```

`oneHot x (i, j)` is `δ_{i,j}(x)`, and `evalBool p (oneHot x)` is the value of `p` when each
variable `δ_{i,j}` is set to `1` if `x i = j` and to `0` otherwise (`bit_unfold`,
`evalBool_unfold`, `oneHot_unfold`). In `evalBool` the variables are indexed by any type, here
`ι × σ`. `p.totalDegree` is the total degree of `p` as a formal polynomial
([`MvPolynomial.totalDegree`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/MvPolynomial/Degrees.html#MvPolynomial.totalDegree)).

[Kut05] cites the polynomial method (Beals, Buhrman, Cleve, Mosca and de Wolf; Aaronson for the
variables `δ_{i,j}`): the acceptance probability of a `T`-query algorithm is a polynomial of degree
at most `2T` in the `δ_{i,j}`, with values in `[0, 1]` at every input. The library proves it for
the value oracle
([Quantum/AlphabetPolynomialMethod.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/AlphabetPolynomialMethod.lean#L192)):

```text
def OneHotApproximatesOn (p : MvPolynomial (ι × σ) ℝ) (read : X → ι → σ) (f : X → Bool)
    (ε : ℝ) : Prop :=
  ∀ x, |evalBool p (oneHot (read x)) - bit (f x)| ≤ ε

theorem ComputesWithErrorOn.exists_approx_polynomial_oneHot {A : QAlg ι σ Bool W} {t : ℕ}
    {read : X → ι → σ} {f : X → Bool} {ε : ℝ} (h : ComputesWithErrorOn A t read f ε) :
    ∃ p : MvPolynomial (ι × σ) ℝ, p.totalDegree ≤ 2 * t ∧ OneHotApproximatesOn p read f ε ∧
      ∀ a : ι → σ, 0 ≤ evalBool p (oneHot a) ∧ evalBool p (oneHot a) ≤ 1
```

(restated as `check_exists_approx_polynomial_oneHot`, with `oneHotApproximatesOn_unfold`).

### The shape of the theorems

A **lower bound** has this form:

```text
∀ [sizes meeting the hypotheses] (W : Type) [finite W] (A : QAlg ι σ Bool W) (t : ℕ),
  ComputesWithErrorOn A t Subtype.val collFun (1 / 3) →
  [explicit function of n] ≤ t
```

An **upper bound** bounds `qQueryOn`, the least `t` for which such an `A` exists:

```text
[sizes meeting the hypotheses] →
  qQueryOn Subtype.val collFun (1 / 3) ≤ [explicit function of n]
```

Check these points when reading one:

1. **Quantifier order.** In a lower bound the algorithm is arbitrary: every finite workspace and
   every `A`. In an upper bound, the algorithm behind `qQueryOn` is one algorithm that works for
   every promised input; it may depend only on `ι` and `σ`.
2. **The algorithm sees the input only through queries.** This is built into `QAlg`: `init`,
   `step` and `readout` do not mention the input.
3. **Worst case.** `ComputesWithErrorOn` asks for success probability at least `2/3` on every
   promised input, not on average.
4. **The promise.** The inputs are those of `Promise ι σ`: one-to-one or two-to-one. Nothing is
   asked on other inputs.
5. **Numbers.** `t` and `qQueryOn` are natural numbers; the bounds are real inequalities, with
   explicit casts `(n : ℝ)`. `1 / 3` and `(1 : ℝ) / 3` are divisions of real numbers.
6. **The sizes.** The lower bounds assume that `n` is even and `|σ| ≥ n`; the upper bound assumes
   `n ≥ 2`.

## Theorem 1: the lower bound ([Kut05], Theorem 1.1)

**Paper.** *Theorem 1.1.* Let `n > 0` and `r ≥ 2` be integers with `r | n`, and let a function
from `[n]` to `[n]` be given as an oracle with the promise that it is either one-to-one or
`r`-to-one. Then any quantum algorithm for distinguishing these two cases must evaluate the
function `Ω((n/r)^{1/3})` times. The oracle is the additive one of §2.1. The paper does not
define "distinguishing"; its §3 uses that the algorithm accepts one-to-one functions with
probability at most `1/3` and `r`-to-one functions with probability at least `2/3`. Lean formalizes
the case `r = 2`.

The theorem,
[Lower.lean](../../QuantumQueryProblems/Collision/Lower.lean#L315):

```lean
theorem queries_lower (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3)) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤ t
```

**Reading it.**
- The hypotheses on the sizes: `n` is even (the paper's `r | n` with `r = 2`) and `|σ| ≥ n`.
- `A` is any algorithm, on any finite workspace `W`, that queries `x : ι → σ` through the value
  oracle and outputs a bit. `t` is its number of queries.
- `hA`: on every promised input, `A` outputs `collFun x` with probability at least `2/3`. This is
  the paper's condition: since the two output probabilities sum to `1`
  (`prob_true_add_prob_false`), `A` accepts one-to-one inputs with probability at most `1/3` and
  two-to-one inputs with probability at least `2/3`.
- The conclusion: `t ≥ n^{1/3}/200`. So `t = Ω(n^{1/3})`, with the constant written out.
- The hypothesis `hA` can be met: some algorithm decides collision with error at most `1/3`
  (`queries_lower_hypothesis_satisfiable`), and for `n ≥ 2` one with at most `57344 n^{1/3}`
  queries (`upper_bound_algorithm`, under [Theorem 2](#theorem-2-the-upper-bound-after-bht98)).

**Differences from the paper.**
- *Two-to-one only.* The paper treats every `r ≥ 2`; Lean only `r = 2`. See
  [what is not formalized](#what-is-not-formalized).
- *The range.* The statement of Theorem 1.1 has functions from `[n]` to `[n]`; its proof fixes
  any range of size `N ≥ n` (§2.2). Lean, like the proof, allows any alphabet with `|σ| ≥ n`.
- *The size hypotheses are needed.* For odd `n` no input is two-to-one, and for `|σ| < n` no input
  is one-to-one; either way the problem is constant on the promise and its query complexity is `0`
  (`qQuery_eq_zero_of_odd`, `qQuery_eq_zero_of_card_lt`). So neither hypothesis can be dropped.
- *The oracle.* `queries_lower` uses the value oracle. For [Kut05]'s additive oracle over `Z_N`,
  with `N ≥ n`, `kutin_oracle_lower` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
  gives `t ≥ n^{1/3}/400`: an additive query costs two value queries, so the constant halves. With
  [the embedding above](#algorithms), this covers the paper's algorithms.
- *Explicit constant, every even `n`.* The paper's `Ω` hides a constant. Lean's holds for every
  even `n` with the constant `1/200`; for `n = 0` it says only `t ≥ 0`. The bound is weak for
  moderate `n`: up to `n = 200³ = 8 000 000` the right side is at most `1`
  (`lower_bound_le_one`), so there it says only `t ≥ 1`.
- *What the paper cites.* The polynomial method is proved in the library (see
  [polynomials](#polynomials)). Paturi's theorem ([Kut05], Theorem 2.1) is cited in the paper
  without proof and with hidden constants; the library proves the two special cases the argument
  needs, with explicit constants
  ([Polynomial/IntegerGrid.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Polynomial/IntegerGrid.lean#L206)):

  ```text
  theorem sq_natDegree_ge_of_endpoint_jump {p : ℝ[X]} {K : ℕ} (hK : 2 ≤ K) {B c : ℝ}
      (hc : 0 < c) (hB : ∀ i : ℕ, 1 ≤ i → i ≤ K → |p.eval (i : ℝ)| ≤ B)
      (hjump : c ≤ |p.eval 2 - p.eval 1|) :
      min (((K : ℝ) - 1) / 4) (c * ((K : ℝ) - 1) / (8 * B)) ≤ (p.natDegree : ℝ) ^ 2

  theorem natDegree_ge_of_center_bump {p : ℝ[X]} {L : ℕ}
      (hB : ∀ i : ℕ, i ≤ L → |p.eval (i : ℝ)| ≤ 1) {ξ : ℝ} (hξ : |ξ - (L : ℝ) / 2| ≤ 2)
      (hbig : 5 ≤ |p.eval ξ|) : (L : ℝ) ≤ 2000 * p.natDegree
  ```

  The first says that a polynomial bounded by `B` at `1, …, K` whose values at `1` and `2` differ
  by `c` has degree `Ω(√K)`; the second, that a polynomial bounded by `1` at `0, …, L` that
  reaches `5` near `L/2` has degree at least `L/2000` (restated as
  `check_sq_natDegree_ge_of_endpoint_jump` and `check_natDegree_ge_of_center_bump`).
- *A step of the paper's proof.* In Case I, the paper applies Paturi's theorem to
  `g(x) = Q(M, 1, 2x)` at `ξ = 1/2`. As stated, the theorem then needs a bound on `g` at the
  integer `0`, but `g(0) = Q(M, 1, 0)` is not a valid triple, so no bound is known there. Case II
  has the same gap, with `g(0) = Q(M, 0, 2)`. The gap is local and easy to repair: the Lean proof
  uses instead the jump of `x ↦ Q(M, 1, x)` (in Case II, `x ↦ Q(M, x, 2)`) between the integers `1`
  and `2`, with the endpoint form above, and the threshold `5` instead of the paper's `2`. This
  changes the proof, not the statement.

**Companion statements.** The same bound for the query complexity
([Lower.lean](../../QuantumQueryProblems/Collision/Lower.lean#L349)):

```lean
theorem qQuery_lower (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤
      (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ)
```

The core of the proof is a bound on the degree of polynomials, which the paper proves inside the
proof of Theorem 1.1 ("`deg Q = Ω(n^{1/3})`")
([Lower.lean](../../QuantumQueryProblems/Collision/Lower.lean#L282)):

```lean
theorem degree_lower (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ)
    (p : MvPolynomial (ι × σ) ℝ)
    (hbound : ∀ x : ι → σ, 0 ≤ evalBool p (oneHot x) ∧ evalBool p (oneHot x) ≤ 1)
    (hinj : ∀ x : ι → σ, Function.Injective x → evalBool p (oneHot x) ≤ 1 / 3)
    (htwo : ∀ x : ι → σ, IsTwoToOne x → 2 / 3 ≤ evalBool p (oneHot x)) :
    Fintype.card ι ≤ 10 ^ 6 * p.totalDegree ^ 3
```

- The hypotheses are [Kut05]'s conditions on the acceptance polynomial: values in `[0, 1]` at every
  input `x : ι → σ` (its (2.1)), at most `1/3` on one-to-one inputs and at least `2/3` on two-to-one
  inputs. The conclusion `n ≤ 10⁶ d³` is `d = Ω(n^{1/3})`, with the constant written out.
- `hbound` is required at every input, not only on the promise; the polynomial method provides it.
- The bound holds for every polynomial with these values, so it bounds the least degree of such a
  polynomial, whatever the formal degree of a particular `p`.
- The hypotheses can be met when there is a position: the acceptance polynomial of an algorithm
  that decides collision satisfies them (`degree_lower_hypotheses_satisfiable`). With no position they cannot be
  met, since the empty input is both one-to-one and two-to-one, but then the conclusion `0 ≤ …` is
  trivial.
- `queries_lower` follows from `degree_lower` and the polynomial method, with `d ≤ 2t`:
  `n ≤ 10⁶ (2t)³ = (200 t)³`.

**[Kut05] Lemma 2.2, symmetrization.** The paper averages the acceptance polynomial over all
relabellings `Γ_{στ}(f) = τ ∘ f ∘ σ` of the positions and values. Lean writes the average as
([Symmetrize.lean](../../QuantumQueryProblems/Collision/Symmetrize.lean#L54)):

```lean
noncomputable def symAvg (p : MvPolynomial (ι × σ) ℝ) (x : ι → σ) : ℝ :=
  (∑ π : Equiv.Perm ι, ∑ τ : Equiv.Perm σ, evalBool p (oneHot (τ ∘ x ∘ π))) /
    ((Fintype.card (Equiv.Perm ι) : ℝ) * Fintype.card (Equiv.Perm σ))
```

the average of `p` at `τ ∘ x ∘ π` over all permutations `π` of the positions and `τ` of the
values. The paper evaluates it at the function `f_{m,a,b}`, which is `a`-to-one on `m` points and
`b`-to-one on the other `n − m`. Lean's version of it
([Symmetrize.lean](../../QuantumQueryProblems/Collision/Symmetrize.lean#L97)):

```lean
noncomputable def kutinFun {q₁ a q₂ b : ℕ} (h : q₁ * a + q₂ * b = Fintype.card ι)
    (hσ : q₁ + q₂ ≤ Fintype.card σ) : ι → σ :=
  fun i => kutinValues hσ (Sum.map Prod.fst Prod.fst (kutinEquiv h i))
```

`kutinEquiv h` splits the positions into `q₁` blocks of size `a` and `q₂` blocks of size `b`, and
`kutinValues hσ` gives each block its own value (both in the
[appendix](#appendix-kutins-inputs)). So `kutinFun h hσ` is constant on each block, with distinct
values on distinct blocks: for `a, b ≥ 1` it is `a`-to-one on `m = q₁ a` positions and `b`-to-one
on the others, which is `f_{m,a,b}` up to relabelling. The relabelling does not matter, because
`symAvg` is unchanged when its input is relabelled (`symAvg_relabel`). With blocks of size one the
input is one-to-one, and with blocks of size two it is two-to-one (`kutinFun_injective`,
`kutinFun_isTwoToOne`, restated as `check_kutinFun_injective`, `check_kutinFun_isTwoToOne`).

The lemma
([Symmetrize.lean](../../QuantumQueryProblems/Collision/Symmetrize.lean#L501)):

```lean
theorem exists_symm_polynomial (p : MvPolynomial (ι × σ) ℝ) :
    ∃ R : MvPolynomial (Fin 3) ℝ, R.totalDegree ≤ p.totalDegree ∧
      ∀ (q₁ a q₂ b : ℕ) (h : q₁ * a + q₂ * b = Fintype.card ι)
        (hσ : q₁ + q₂ ≤ Fintype.card σ),
        MvPolynomial.eval ![(q₁ : ℝ) * a, (a : ℝ), (b : ℝ)] R = symAvg p (kutinFun h hσ)
```

- One polynomial `R` in three variables, of total degree at most that of `p`, is chosen before the
  parameters. At every `q₁ a + q₂ b = n` with `q₁ + q₂ ≤ |σ|`, its value at `(m, a, b) = (q₁ a, a, b)`
  is the average `Q(m, a, b)` of the paper.
- The paper's valid triples `(m, a, b)`, with `a | m` and `b | n − m`, are the points
  `(q₁ a, a, b)` with `q₁ = m/a` and `q₂ = (n − m)/b`. The condition `q₁ + q₂ ≤ |σ|` says that the
  blocks have enough distinct values; the paper gets it from `N ≥ n`. Lean also allows block sizes
  `0`, which give empty blocks.
- The paper asserts the probabilities `Pr(A_U)` and conditional expectations `Q_U` in its proof;
  the Lean proof counts them. This changes the proof, not the statement.

## Theorem 2: the upper bound (after [BHT98])

**Paper.** Here `N` is the number of points of the domain, the `n` of this page (not the size of
the range). *Theorem 1.* Given a two-to-one function `F : X → Y` with `N = |X|` and an integer
`1 ≤ k ≤ N`, algorithm `Collision(F, k)` returns a collision after an expected number of
`O(k + √(N/k))` evaluations of `F` and uses space `Θ(k)`. In particular, when `k = ∛N`,
`Collision(F, k)` evaluates `F` an expected number of `O(∛N)` times and uses space `Θ(∛N)`. The
algorithm reads the values on a set `K` of `k` points and, if they contain no collision, uses
Grover's search for a point outside `K` whose value occurs in `K`.

Lean proves a bound for the decision problem, one-to-one or two-to-one, with any range
([Upper.lean](../../QuantumQueryProblems/Collision/Upper.lean#L342)):

```lean
theorem qQuery_upper (hn : 2 ≤ Fintype.card ι) :
    (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
      57344 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3)
```

**Reading it.**
- For every finite set of positions with `n ≥ 2` and every finite alphabet `σ`, of any size.
- `qQueryOn … ≤ 57344 n^{1/3}`: some algorithm, on some finite workspace, decides on every promised
  input whether it is one-to-one or two-to-one, with error at most `1/3`, using at most
  `57344 n^{1/3}` value queries. So the query complexity is `O(n^{1/3})`, with the constant written
  out.
- `upper_bound_algorithm` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) states this
  as the existence of an algorithm, so the bound is not an artifact of `sInf ∅ = 0`. It uses the
  library's `exists_computes_qQueryOn_of_det` (restated as `check_exists_computes_qQueryOn_of_det`):
  since `collFun` is determined by the input (`collFun_det`, restated as `check_collFun_det`), some
  algorithm attains the least budget.

**Differences from the paper.**
- *Deciding, not finding.* [BHT98]'s algorithm finds a collision in a two-to-one function. Lean's
  algorithm only decides whether the input is one-to-one or two-to-one, and the statement says
  nothing about finding a collision. In this respect Lean is weaker than the paper. (An algorithm
  that finds a collision with probability at least `2/3` within a fixed number of queries gives a
  decision procedure: run it, and check the pair it returns with two more queries. The converse
  does not follow directly.) The search version is not formalized.
- *Bounded error, worst case.* The paper bounds the expected number of evaluations of an algorithm
  that always returns a collision. Lean bounds, for every promised input, the number of queries of
  an algorithm that errs with probability at most `1/3`. This is the measure that the lower bound
  uses.
- *The route.* Lean does not formalize the paper's algorithm. It proves a certificate for the dual
  of the adversary bound (`hasDualOn_upper` below), and turns it into an algorithm with the
  library's general theorem that a dual solution of cost `c` gives an algorithm with
  `8192 (1 + c)` queries. That theorem (the direction of `Q = Θ(ADV±)` due to Reichardt, and to Lee,
  Mittal, Reichardt, Špalek and Szegedy) is proved in the library, not assumed.
- *The range.* No condition on `|σ|`, as in the paper.
- *The size of the constant.* `57344 = 7 · 8192` is large: up to `n = 239³ = 13 651 919` the bound
  is at least `n` (`upper_bound_ge_n`), the cost of reading the whole input. The theorem is an
  asymptotic statement with a checked constant, not a practical bound.
- *The oracle.* With [Kut05]'s additive oracle over `Z_N`, `kutin_oracle_upper` gives an algorithm
  with at most `2 · 57344 n^{1/3}` queries.

**Companion statement: the certificate.** For the adversary bound on a promise, a dual solution of
cost `c` assigns to each promised input `x` and position `i` two real vectors `u_{x,i}` and
`v_{x,i}` in `ℝ^K`, for some finite `K`, such that `Σ_{i : x_i ≠ y_i} ⟨u_{x,i}, v_{y,i}⟩` is `1`
when `f(x) ≠ f(y)` and `0` when `f(x) = f(y)`, for all promised `x, y`, and
`Σ_i ‖u_{x,i}‖² ≤ c` and `Σ_i ‖v_{x,i}‖² ≤ c` for every `x`
([Promise/HasDual.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Promise/HasDual.lean#L93),
[Promise/Defs.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Promise/Defs.lean#L94)):

```text
def HasDualOn {ι : Type} [Fintype ι] {σ : Type} [DecidableEq σ] {X : Type}
    [Fintype X] {O : Type} [DecidableEq O] (read : X → ι → σ) (f : X → O)
    (c : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (P : DualPairOn read K f), P.IsCostLe c

structure DualPairOn {ι : Type*} [Fintype ι] {σ : Type*} [DecidableEq σ]
    {X : Type*} [Fintype X] {O : Type*} [DecidableEq O]
    (read : X → ι → σ) (K : Type*) [Fintype K] (f : X → O) where
  u : X → ι → K → ℝ
  v : X → ι → K → ℝ
  constraint : ∀ x y : X,
    (∑ i, if read x i = read y i then 0 else ∑ k, u x i k * v y i k)
      = if f x = f y then 0 else 1

def IsCostLe (P : DualPairOn read K f) (c : ℝ) : Prop :=
  (∀ x, ∑ i, ∑ k, P.u x i k * P.u x i k ≤ c) ∧
  (∀ x, ∑ i, ∑ k, P.v x i k * P.v x i k ≤ c)
```

(`hasDualOn_unfold`, `dualPairOn_constraint`, `isCostLe_unfold`). The certificate
([Upper.lean](../../QuantumQueryProblems/Collision/Upper.lean#L239)):

```lean
theorem hasDualOn_upper {k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card ι)
    (h8 : Fintype.card ι ≤ 8 * k ^ 3) :
    HasDualOn (Subtype.val : Promise ι σ → ι → σ) collFun (6 * (k : ℝ))
```

For `1 ≤ k` and `2k ≤ n ≤ 8k³`, collision has a dual solution of cost at most `6k`. These
hypotheses can be met for every `n ≥ 2`, by the largest `k` with `k³ ≤ n`
(`hasDualOn_upper_parameters`); then `6k ≤ 6 n^{1/3}`. The extraction theorem
([Quantum/UniformHasDual.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/UniformHasDual.lean#L45)):

```text
theorem qQueryOn_third_le_of_hasDualOn_uniform [Nonempty O] {c : ℝ}
    (h : HasDualOn read f c) (hc : 0 ≤ c) :
    (qQueryOn read f (1 / 3) : ℝ)
      ≤ uniformExtractionConstant * (1 + c)
```

with `uniformExtractionConstant = 8192` (`uniformExtractionConstant_eq`; restated as
`check_qQueryOn_third_le_of_hasDualOn_uniform`). So `Q_{1/3} ≤ 8192 (1 + 6k) ≤ 57344 n^{1/3}`.

The certificate follows [BHT98]'s idea. In the proof, a two-to-one input `x` is certified by the
pairs `(S, j)` where `S` is a set of `k` positions, `j ∉ S`, and the other position with the value
`x j` lies in `S`: first load `S`, then load `j`, which completes a collision. These are the two
stages of `Collision(F, k)`, reading `K = S` and then searching for `j`. The proof builds the
dual solution from these loading steps with a general learning-graph construction of the
library, and checks its constraint and its cost.

## Theorem 3: the bound is tight

The two bounds together
([Sandwich.lean](../../QuantumQueryProblems/Collision/Sandwich.lean#L28)):

```lean
theorem qQuery_sandwich (hn : 2 ≤ Fintype.card ι) (heven : Even (Fintype.card ι))
    (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤
        (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ∧
      (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
        57344 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3)
```

**Reading it.**
- The hypotheses are those of both bounds: `n ≥ 2` even and `|σ| ≥ n`.
- `n^{1/3}/200 ≤ Q_{1/3}(collision) ≤ 57344 n^{1/3}`, so the bounded-error query complexity of
  deciding collision is `Θ(n^{1/3})`, with explicit constants.
- The theorem matches the exponent, not the leading factor: the two constants are
  `200 · 57344 = 11 468 800` apart (`sandwich_constant_ratio`).
- Neither paper states this theorem; [Kut05] presents its bound as the lower bound matching
  [BHT98]'s algorithm. It is a statement about the decision problem; see the differences under
  Theorem 2.

**Companion statement: the one-hot oracle.** The library also has a one-hot oracle, in which the
answer register holds one bit for each letter, and a query to `i` adds the indicator vector of
`x i` to it, bit by bit modulo `2`
([Quantum/OneHot.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/OneHot.lean#L56)):

```text
abbrev Hot (σ : Type) : Type := σ → Bool

def hotCode (a : σ) : Hot σ := fun b => decide (b = a)

def oneHotOracleMap (a : ι → σ) : QBasis ι (Hot σ) W → QBasis ι (Hot σ) W
  | (none, t, w) => (none, t, w)
  | (some i, t, w) => (some i, optHotXor t (hotCode (a i)), w)
```

Here `optHotXor t s` adds `s` to the answer `t` bit by bit, and leaves a blank answer alone
(`oneHotOracleMap_some`, `oneHotOracleMap_blank`). `oneHotQQueryOn` is `qQueryOn` with this oracle (`oneHotQQueryOn_unfold`).
The library shows that the one-hot oracle and the value oracle simulate each other at two queries
per query, so a lower bound halves and an upper bound doubles
(`half_le_oneHotQQueryOn_of_le_qQueryOn`, `oneHotQQueryOn_le_two_mul_of_qQueryOn_le`, restated with
the prefix `check_`). The sandwich in the one-hot model
([Sandwich.lean](../../QuantumQueryProblems/Collision/Sandwich.lean#L58)):

```lean
theorem oneHotQQuery_sandwich (hn : 2 ≤ Fintype.card ι) (heven : Even (Fintype.card ι))
    (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 400 ≤
        (oneHotQQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ∧
      (oneHotQQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
        114688 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3)
```

## Other results

The library proves more than this page shows:

- The two halves of the one-hot sandwich: `oneHotQQuery_lower` (`n^{1/3}/400`, for `n` even and
  `|σ| ≥ n`) and `oneHotQQuery_upper` (`114688 n^{1/3}`, for `n ≥ 2`).
- Facts used in [Kut05] §3: `symAvg_le` and `le_symAvg` (bounds at every relabelling bound the
  average), `injective_perm_comp` and `IsTwoToOne.perm_comp` (relabelling preserves the two
  classes), `collFun_of_injective` and `collFun_of_isTwoToOne`.
- The counting behind Lemma 2.2: `card_embedding_mul_sum_perm` (averaging over permutations is
  averaging over embeddings), `card_embedding_mem_disjoint` (embeddings into disjoint targets
  number a product of falling factorials) and `cast_descFactorial_eq_prod`.

The repository's [paper correspondence](../../docs/collision/PAPER_CORRESPONDENCE.md) maps the
steps of both papers to Lean.

## What is not formalized

- **[Kut05] for `r ≥ 3`.** Theorem 1.1 bounds `r`-to-one collision by `Ω((n/r)^{1/3})` for every
  `r ≥ 2`. Lean proves only `r = 2`.
- **Finding a collision.** [BHT98]'s Theorems 1 and 2 are about finding a collision, with an
  expected number of evaluations. Lean proves only the bounded-error decision bound above, by a
  different route; the algorithm `Collision(F, k)` itself is not formalized.
- **The rest of [BHT98]'s Theorem 1.** Its bound `O(k + √(N/k))` for every `k`, and its space
  bounds `Θ(k)` and `Θ(∛N)`, are not formalized. The library's model has no measure of space, and
  `hasDualOn_upper` is a certificate for `k` near `n^{1/3}` only, not a tradeoff.
- **The rest of [BHT98].** The `r`-to-one bound `O((N/r)^{1/3})` (Theorem 2), the space–time
  tradeoff (Corollary 3) and the claw-finding algorithms (Theorems 4 and 5) are not formalized.
- **Paturi's theorem in general.** Only the two special cases above are proved.
- **The embedding of [Kut05]'s algorithms into `QAlg`** with the additive oracle is an observation,
  not a Lean theorem (see [Kutin's oracle](#algorithms)).

The proofs assume no result that the papers cite: the axiom check below shows that they use
nothing beyond Lean's standard axioms.

## Check it yourself

You do not need to trust this page. [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
restates each theorem shown above word for word, as `check_…`, and proves each by citing the
library. If the file compiles, the library proves exactly these statements. The file also proves
the small facts this page cites:
- the unfolded library definitions quoted in `text` blocks: `state_succ_unfold`, `oracleMap_some`,
  `oracleMap_none`, `oracleMat_unfold`, `prob_unfold`, `prob_true_add_prob_false`,
  `computesWithErrorOn_unfold`,
  `qQueryOn_unfold`, `bit_unfold`, `evalBool_unfold`, `oneHot_unfold`,
  `oneHotApproximatesOn_unfold`, `hasDualOn_unfold`, `dualPairOn_constraint`, `isCostLe_unfold`,
  `uniformExtractionConstant_eq`, `addOracleMap_some`, `addState_succ_unfold`,
  `addComputesWithErrorOn_unfold`, `oneHotOracleMap_some`, `oneHotOracleMap_blank`,
  `oneHotQQueryOn_unfold`;
- the library results cited by name, with the prefix `check_`: `oracleMat_mulVec_apply`,
  `exists_computes_qQueryOn_of_det`,
  `exists_approx_polynomial_oneHot`, `sq_natDegree_ge_of_endpoint_jump`,
  `natDegree_ge_of_center_bump`, `qQueryOn_third_le_of_hasDualOn_uniform`,
  `prob_simAddAlg`, `prob_simTransAddAlg`, `addComputesWithErrorOn_simAddAlg`,
  `computesWithErrorOn_simTransAddAlg`,
  `half_le_oneHotQQueryOn_of_le_qQueryOn`, `oneHotQQueryOn_le_two_mul_of_qQueryOn_le`,
  `not_isTwoToOne_of_injective`, `collFun_det`, `kutinFun_injective`, `kutinFun_isTwoToOne`,
  `card_kutinFun_fibre`;
- the bounds with [Kut05]'s oracle, `kutin_oracle_lower` and `kutin_oracle_upper`;
- that the hypotheses can be met and the upper bound is attained:
  `queries_lower_hypothesis_satisfiable`, `degree_lower_hypotheses_satisfiable`,
  `upper_bound_algorithm`, `hasDualOn_upper_parameters`;
- `empty_input_both`, `symAvg_relabel`, and that the size hypotheses of the lower bound are needed:
  `even_of_isTwoToOne`, `qQuery_eq_zero_of_odd`, `qQuery_eq_zero_of_card_lt`;
- the numbers: `lower_bound_le_one`, `upper_bound_ge_n`, `sandwich_constant_ratio`.

It also contains the page's examples. The Lean blocks on this page are copied verbatim from the
linked source files, so the definitions they show are the ones the theorems use.

After every theorem, `#print axioms` lists the axioms its proof depends on, and `#guard_msgs`
makes the file fail to compile unless the list is exactly the expected one: Lean's three standard
axioms `propext`, `Classical.choice` and `Quot.sound`, or a subset of them. In particular there is
no `sorryAx` (an unfinished proof) and no extra assumption. Lean's kernel checked every proof when
`lake build` compiled the library, and `#print axioms` follows every dependency of a theorem down
to the axioms, so an unfinished proof anywhere beneath a theorem would show up there as `sorryAx`.

To run the checks, install Lean's toolchain manager [`elan`](https://github.com/leanprover/elan),
then:

```sh
git clone https://github.com/troyjlee/quantum-query-problems.git
cd quantum-query-problems
lake exe cache get        # download prebuilt Mathlib
lake build QuantumQueryProblems.Collision.Sandwich \
  QuantumQueryComplexity.Quantum.AddSimulation
lake env lean papers/collision/VerifyHeadlineTheorems.lean
```

The last command should finish with no output.

## Appendix: Kutin's inputs

`kutinFun` is built from two choices
([Symmetrize.lean](../../QuantumQueryProblems/Collision/Symmetrize.lean#L84)):

```lean
noncomputable def kutinEquiv {q₁ a q₂ b : ℕ} (h : q₁ * a + q₂ * b = Fintype.card ι) :
    ι ≃ (Fin q₁ × Fin a) ⊕ (Fin q₂ × Fin b) :=
  Fintype.equivOfCardEq (by simp [h])
```

```lean
noncomputable def kutinValues {q₁ q₂ : ℕ} (hσ : q₁ + q₂ ≤ Fintype.card σ) :
    Fin q₁ ⊕ Fin q₂ ↪ σ :=
  (Function.Embedding.nonempty_of_card_le (by simpa using hσ)).some
```

`kutinEquiv h` is a bijection between the positions and `q₁` blocks of `a` slots plus `q₂` blocks
of `b` slots; it exists because both sides have `n` elements, and
[`Fintype.equivOfCardEq`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/EquivFin.html#Fintype.equivOfCardEq)
picks one. `kutinValues hσ` is an injective map from the `q₁ + q₂` block labels to `σ`, picked by
[`Nonempty.some`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Logic/Nonempty.html#Nonempty.some)
from the fact that one exists. `kutinFun h hσ i` is the value of the block of position `i`
(`Sum.map Prod.fst Prod.fst` forgets the slot). Both choices are definite but not computed; by
`symAvg_relabel`, `symAvg p (kutinFun h hσ)` does not depend on them. The fibre over the value of a
block has the block's size
([Symmetrize.lean](../../QuantumQueryProblems/Collision/Symmetrize.lean#L109)):

```lean
theorem card_kutinFun_fibre {q₁ a q₂ b : ℕ} (h : q₁ * a + q₂ * b = Fintype.card ι)
    (hσ : q₁ + q₂ ≤ Fintype.card σ) (w : Fin q₁ ⊕ Fin q₂) :
    #{i | kutinFun h hσ i = kutinValues hσ w} = Sum.elim (fun _ => a) (fun _ => b) w
```
