# k-distinctness in Lean: the headline theorems

**Papers:**
- [Bel26] A. Belovs, *Tight Quantum Lower Bound for k-Distinctness*,
  [arXiv:2604.05133](https://arxiv.org/abs/2604.05133) (v2).
- [Bel12] A. Belovs, *Learning-graph-based quantum algorithm for k-distinctness*, FOCS 2012,
  [arXiv:1205.1534](https://arxiv.org/abs/1205.1534) (v2).

The k-distinctness problem asks whether some `k` of the `n` letters of an input string are equal,
or, in the search version, to find `k` equal letters. [Bel12] gives a quantum algorithm with
`O(n^β)` queries, `β = 3/4 − 1/(4(2^k − 1))`. [Bel26] proves that this is optimal. This page shows
the Lean statements of both main theorems, and of the two-sided bound they give together, and
explains how to read them. You do not need to read any Lean proofs. Lean's kernel checks those,
so what matters is whether the *statements* say what the papers say. With the reading guide
below, you can compare each statement with the papers in a few minutes. At the end we explain how
to confirm that the proofs are complete.

| Paper | Lean theorem (namespace `QuantumQueryProblems.KDistinctness`) |
| --- | --- |
| [Bel26] Theorem 6.16 (Theorem 1.1, search version): the lower bound | [`Lower.theorem_6_16_zq`](#theorem-1-the-lower-bound-bel26-theorem-616) |
| [Bel12] Theorem 8: the upper bound | [`Upper.theorem_8`](#theorem-2-the-upper-bound-bel12-theorem-8) |
| The two together: the bound is tight | [`theorem_6_16_tight`](#theorem-3-the-bound-is-tight) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted. The model of quantum
algorithms comes from the `QuantumQueryComplexity` library, which this repository uses as a
dependency; its definitions are quoted in `text` blocks (with comments omitted), with links to the
library's source at the pinned revision.

## How to read the statements

### Inputs and k-distinctness

| Paper | Lean | Meaning |
| --- | --- | --- |
| input string `x ∈ Z_q^n` ([Bel26]) | `x : Fin n → ZMod q` | `n` letters from `Z_q = {0, …, q − 1}`; `Fin n = {0, …, n − 1}` |
| input `x ∈ [m]^n` ([Bel12]) | `x : ι → σ` | any finite index type `ι` with `n = Fintype.card ι`, any finite alphabet `σ` |
| k-distinctness | `kdFun k x : Bool` | `true` iff `k` distinct indices carry equal letters |
| a set of `k` equal elements | `IsKEqual k x r` | `r : Finset (Fin n)` has `k` indices and `x` is constant on `r` |
| exactly one `k`-tuple of equal elements | `IsUniqueKEqual k x` | exactly one such `r` |
| `β = (3·2^{k−2} − 1)/(2^k − 1)` | `(3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)`, `Upper.beta k` | the exponent |
| `n^β` | `(n : ℝ) ^ β` | a real power, with `0^β = 0` |
| `⌈y⌉` | `⌈y⌉₊` | the least natural number `≥ y` |

The two set-valued predicates, from
[Lower/EqualElement.lean](../../QuantumQueryProblems/KDistinctness/Lower/EqualElement.lean#L154)
and [Lower/Orbit.lean](../../QuantumQueryProblems/KDistinctness/Lower/Orbit.lean#L662):

```lean
def IsKEqual (k : ℕ) (x : Fin n → ZMod q) (r : Finset (Fin n)) : Prop :=
  r.card = k ∧ ∀ i ∈ r, ∀ j ∈ r, x i = x j
```

```lean
def IsUniqueKEqual (k : ℕ) (x : Fin n → ZMod q) : Prop := (univ.filter (IsKEqual k x)).card = 1
```

`univ.filter (IsKEqual k x)` is the set of all `k`-subsets of indices on which `x` is constant,
so `IsUniqueKEqual k x` is [Bel26]'s Definition 4.8: exactly one block of `k` equal elements, and
no larger block (a larger block would contain several `k`-subsets).

The decision function comes from the library
([KD/Defs.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/KD/Defs.lean#L24)):

```text
def kdFun (k : ℕ) (x : ι → σ) : Bool :=
  decide (∃ a : Fin k → ι, Function.Injective a ∧
    ∀ i j : Fin k, x (a i) = x (a j))
```

`kdFun k x` is `true` exactly when some injective `a : Fin k → ι` picks `k` distinct indices
with equal letters (`kdFun_unfold` in this folder's
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)). For example,

```lean
example : kdFun 2 ![(0 : ZMod 5), 1, 0] = true := by decide

example : kdFun 2 ![(0 : ZMod 5), 1, 2] = false := by decide
```

```lean
example : IsUniqueKEqual 2 ![(0 : ZMod 9), 1, 0] := by decide

example : ¬ IsUniqueKEqual 2 ![(0 : ZMod 9), 0, 0] := by decide
```

Here `![a, b, c]` is the string with letters `a, b, c` at indices `0, 1, 2`. The string `(0, 0, 0)`
has three pairs of equal elements, so it is not an input of the unique version. The examples are
checked in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean).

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
The final measurement is in the basis of `QBasis`; a measurement in another basis can be folded
into the last unitary. Nothing in a `QAlg` depends on the input. The input enters only through the queries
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

the total squared amplitude on basis states that the readout sends to `o` (`prob_unfold`).
`state_succ_unfold` checks the recursion above. Only queries are counted; the unitaries between
them are free.

**The phase oracle.** [Bel26] states its model with a query "in the phase",
`O_x|i⟩|c⟩ = ω_q^{c·x_i}|i⟩|c⟩` (its equation (3.3)). The library's version multiplies the basis
state `(some i, some c, w)` by `ω_q^{c·x_i}`, with `ω_q = e^{2πi/q}`, and leaves the other basis
states alone
([Quantum/ZqOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/ZqOracle.lean#L122)):

```text
noncomputable def phaseZqSign (a : ι → ZMod q) : QBasis ι (ZMod q) W → ℂ
  | (some i, some c, _) => zqChar c (a i)
  | _ => 1
```

Here `zqChar c x = ω_q^{c·x}` with `ω_q = e^{2πi/q}`. The phase oracle is the diagonal matrix
with these entries, and `zqState A a t` is the state after `t` phase queries, defined like `state`
with this matrix in place of `oracleMat a`. `oracleMap_some`, `oracleMap_none`, `phaseZqSign_some`,
`zqChar_unfold` and `zqState_succ_unfold` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
check these descriptions.

[Bel26]'s model (its (3.2) and (3.6)) starts every algorithm in a fixed state `|0⟩`, has no "no
query" index or blank answer, and ends with any projective measurement. A `QAlg` may start in any
unit vector, may use the extra basis states, on which the phase oracle acts as the identity, and
measures in the basis of `QBasis` before its readout. An algorithm of [Bel26]'s form is therefore a
`QAlg` with the phase oracle: one that starts in `|0⟩`, never uses the extra basis states, and puts
the basis change of its measurement into its last unitary. So a lower bound for every `QAlg` with
the phase oracle covers [Bel26]'s algorithms. (This embedding is an observation about the two
models, not a Lean theorem.)

**Success.** A decision algorithm is judged by `ComputesWithErrorOn`, and a search algorithm by
the probability of a valid output
([Quantum/Algorithm.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Algorithm.lean#L113),
[Quantum/Relation.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Relation.lean#L80),
[Quantum/ZqOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/ZqOracle.lean#L266)):

```text
def ComputesWithErrorOn (A : QAlg ι σ O W) (q : ℕ) (read : X → ι → σ) (f : X → O)
    (ε : ℝ) : Prop :=
  ∀ x : X, 1 - ε ≤ A.prob (read x) q (f x)

def successProbOn (A : QAlg ι σ O W) (q : ℕ) (read : X → ι → σ) (Good : X → O → Prop)
    [∀ x, DecidablePred (Good x)] (x : X) : ℝ :=
  goodProb A.readout (Good x) (A.state (read x) q)

noncomputable def zqSuccessProbOn (A : QAlg ι (ZMod q) O W) (t : ℕ) (read : X → ι → ZMod q)
    (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (x : X) : ℝ :=
  goodProb A.readout (Good x) (zqState A (read x) t)
```

`ComputesWithErrorOn A q read f ε` says that after `q` queries `A` outputs `f x` with probability
at least `1 − ε` on every input `x` (`computesWithErrorOn_unfold`). `successProbOn A t read Good x`
is the total squared amplitude, after `t` value queries on `x`, on basis states whose readout `o`
satisfies `Good x o` (`successProbOn_unfold`); `zqSuccessProbOn` is the same after `t` phase
queries (`zqSuccessProbOn_unfold`). In the theorems below, `read` is `id` (the input is the string
itself) and `Good` is `IsKEqual k`, so success means outputting a set of `k` equal elements.

**Query complexity.** For a total function `f`, `boundedErrorQQuery f` is the least `q` for which
some algorithm, on some finite workspace, computes `f` with error at most `1/3` in `q` queries
(`boundedErrorQQuery_unfold`; library
[Quantum/Complexity.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/Complexity.lean#L34)).
It is an `sInf` of a set of natural numbers, and Lean sets `sInf ∅ = 0`; so an upper bound on
`boundedErrorQQuery f` means something only together with the existence of an algorithm, which
Theorem 2 provides.

In statements such as `∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg …), …`, the
binders `(_ : Fintype W)` and `(_ : DecidableEq W)` say that the workspace `W` is a finite type
with decidable equality; they are unnamed because only `A` refers to them.

**Other oracles.** Many texts use the additive oracle `|i, c⟩ ↦ |i, c + x_i⟩`, for an alphabet
that is a finite abelian group. The library's version, like the others, keeps the "no query" index
and the blank answer, on which it acts as the identity
([Quantum/AddOracle.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/AddOracle.lean#L57)):

```text
def addOracleMap (a : ι → G) : QBasis ι G W → QBasis ι G W
  | (some i, t, w) => (some i, t.map (· + a i), w)
  | p => p
```

`addSuccessProbOn` and `AddComputesWithErrorOn` are defined like `successProbOn` and
`ComputesWithErrorOn`, with the additive oracle in place of the value oracle
(`addOracleMap_some`, `addSuccessProbOn_unfold`, `addComputesWithErrorOn_unfold`). The library
shows that the additive and value oracles simulate each other at two queries per query, with the
same output distribution
([Quantum/AddSimulation.lean](https://github.com/troyjlee/quantum-query-complexity/blob/194b3f5a8c45eb43015ef85f451d37b61cac4e84/QuantumQueryComplexity/Quantum/AddSimulation.lean#L351)),
and that the additive oracle over `Z_q` is the phase oracle conjugated by a Fourier transform on
the answer register (`additive_is_fourier_phase`). `lower_bound_additive_oracle` and
`upper_bound_additive_oracle` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
restate both bounds for the additive oracle, each through the value oracle at a factor `2`.

### The shape of the theorems

A **lower bound** has this form:

```text
∀ [sizes meeting the hypotheses] (W : Type) [finite W] (A : QAlg …) (t : ℕ),
  (∀ x, [x is a promised input] → 2/3 ≤ [success probability of A after t queries on x]) →
  [explicit function of n and k] ≤ t
```

An **upper bound** has this form:

```text
∃ (W : Type) [finite W] (A : QAlg …),
  ∀ x, 1 − 1/3 ≤ [probability that A outputs kdFun k x after B queries on x]
```

Check these points when reading one:

1. **Quantifier order.** In a lower bound the algorithm is arbitrary: every finite workspace and
   every `A`. In an upper bound, `W` and `A` come before the input, so one algorithm works for
   every input; it may depend only on what is listed before it (`k`, the index type, the alphabet).
2. **The algorithm sees the input only through queries.** This is built into `QAlg`: `init`,
   `step` and `readout` do not mention the input.
3. **Worst case.** Success is required on every promised input, not on average.
4. **The promise.** For the lower bound, the inputs are those with exactly one `k`-tuple of equal
   elements, `IsUniqueKEqual k x`; the upper bound has no promise.
5. **Numbers.** `t` and the budgets are natural numbers; the bounds are real inequalities, with
   explicit casts `(n : ℝ)`. Every division in the bounds is division of real numbers. The
   subtractions `k - 2` and `k - 1` in exponents are subtractions of natural numbers, which stop
   at `0`; they are exact here because every theorem assumes `k ≥ 2`.

## Theorem 1: the lower bound ([Bel26], Theorem 6.16)

**Paper.** *Theorem 6.16 (k-Distinctness Lower Bound).* Assuming `q = Ω(n²)`, any quantum
algorithm solving the search version of the k-Distinctness problem with constant success
probability makes `Ω(n^{(3·2^{k−2}−1)/(2^k−1)}) = Ω(n^{3/4 − 1/(4(2^k−1))})` queries. The lower
bound holds even if the algorithm knows that there is exactly one `k`-tuple of equal elements and
is given in advance the precise number of `ℓ`-tuples of equal elements in the input string for
every `ℓ ∈ [k − 1]`. The introduction states it as Theorem 1.1, for bounded error, with
`k = O(1)` and alphabet size `Ω(n²)`.

The theorem, with the phase oracle of the paper's model,
[Lower/KDistinctness.lean](../../QuantumQueryProblems/KDistinctness/Lower/KDistinctness.lean#L1277):

```lean
theorem theorem_6_16_zq {k : ℕ} (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
      ≤ t
```

The file declares `variable {n q : ℕ} [NeZero q]`, so `n` and `q` are implicit arguments and
`q ≠ 0`.

**Reading it.**
- The hypotheses on the sizes: `k ≥ 2`, `n ≥ (8k)^{3k}` and `q ≥ n²`.
- `A` is any algorithm, on any finite workspace `W`, that reads strings `x : Fin n → ZMod q` with
  the phase oracle and outputs a set of indices. `t` is its number of queries.
- `hA`: on every input with exactly one `k`-tuple of equal elements, `A` outputs a set of `k`
  equal elements, which on such inputs is the unique one, with probability at least `2/3`.
- The conclusion: `t ≥ n^β / D^{k+1}` with `D = k·2^{k+3}`, a constant depending only on `k`.
  So `t = Ω(n^β)`, with the constant written out.
- The exponent is the paper's: `(3·2^{k−2} − 1)/(2^k − 1) = 3/4 − 1/(4(2^k − 1))`, which is
  `kd_exponent_eq`
  ([Lower/KDistinctness.lean](../../QuantumQueryProblems/KDistinctness/Lower/KDistinctness.lean#L1345)):

```lean
theorem kd_exponent_eq {k : ℕ} (hk : 2 ≤ k) :
    (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1) = 3 / 4 - 1 / (4 * (2 ^ k - 1))
```

- The theorem is not vacuous: some algorithm meets `hA` for some budget `t`. This is the
  nonemptiness of `phaseSearchBudgets` in [Theorem 3](#theorem-3-the-bound-is-tight).

**Differences from the paper.**
- *Search, not decision.* This is the search version, as in Theorem 6.16. Theorem 1.1 is phrased
  for "solving the k-Distinctness problem", and the paper gets the decision version from the
  search version "by the standard reduction". That reduction is not formalized, so Lean has no
  lower bound for deciding k-distinctness. See [what is not formalized](#what-is-not-formalized).
- *The success probability is `2/3`.* The paper allows any constant success probability. Lean
  fixes `2/3`; an algorithm with higher success also satisfies `hA`, but the theorem says nothing
  about an algorithm that succeeds with a smaller constant probability. (The orbit forms listed
  under "Other results" bound the average success for every `t`, on one orbit of inputs.)
- *The alphabet.* As in the paper, the alphabet is `Z_q`. The paper assumes `q = Ω(n²)`, that is,
  `q ≥ c n²` for some constant `c > 0`. Lean takes `c = 1`: it says nothing for `c n² ≤ q < n²`.
- *Explicit thresholds and constants.* The paper's `Ω` assumes `k = O(1)` and large `n`. Lean
  holds for every `k ≥ 2` and every `n ≥ (8k)^{3k}`, with an explicit constant. Below the threshold
  it says nothing, which an asymptotic statement allows. Both numbers are large. For `k = 2` the
  threshold is `16^6 = 2^24`, and there the value-oracle bound below gives only `t ≥ 1/8`
  (`lower_bound_value_at_threshold_k2`); the bound is meaningful only for much larger `n`.
- *The model.* The phase oracle is the paper's (3.3), and the class of algorithms contains the
  paper's (see [the phase oracle](#algorithms) above).

**Companion statements.** With the value oracle, the bound loses a factor `2`
([Lower/KDistinctness.lean](../../QuantumQueryProblems/KDistinctness/Lower/KDistinctness.lean#L1325)):

```lean
theorem theorem_6_16_std {k : ℕ} (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ successProbOn A t id (IsKEqual k) x) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
      ≤ t
```

The library proves it from `theorem_6_16_zq`: it simulates `t` value queries with `2t` phase
queries at the same success probability (`QAlg.simStdToZq`, restated as
`value_to_phase_simulation`). The value oracle is not the paper's; it is the oracle the upper bound
uses, and Theorem 3 compares both. For the additive oracle, `lower_bound_additive_oracle` gives
`t ≥ n^β/(4 D^{k+1})`. That proof goes through the value oracle; the Fourier relation
`additive_is_fourier_phase` would give the phase-oracle constant `1/D^{k+1}`, but that transfer is
not stated in Lean.

The "even if" part of Theorem 6.16 is a statement about one orbit of inputs: the strings whose
level sets have prescribed sizes. A partition `P₀` of the indices is **hard** when it has exactly
one block of size `k`, all blocks of size at most `k`, and at least `m` blocks of each size
`1, …, k − 1`. The strict inputs for `P₀` are the strings whose classes of equal letters have the
block sizes of `P₀`
([Lower/Orbit.lean](../../QuantumQueryProblems/KDistinctness/Lower/Orbit.lean#L134),
[Lower/Orbit.lean](../../QuantumQueryProblems/KDistinctness/Lower/Orbit.lean#L655)):

```lean
structure IsKDPart (k m : ℕ) (P₀ : Part n) : Prop where
  two_le : 2 ≤ k
  pos : 0 < m
  numBlocks_k : P₀.numBlocks k = 1
  card_le : ∀ B ∈ P₀.parts, B.card ≤ k
  le_numBlocks : ∀ ℓ ∈ Icc 1 (k - 1), m ≤ P₀.numBlocks ℓ
```

```lean
def IsStrictFor (P₀ : Part n) (x : Fin n → ZMod q) : Prop := (levelPart x).profile = P₀.profile
```

(`Part`, `levelPart`, `profile` and `numBlocks` are in the
[appendix](#appendix-partitions-and-profiles).) An algorithm that knows `P₀` knows the number of
`ℓ`-tuples of equal elements for every `ℓ`, since these numbers are determined by the block sizes,
and that there is exactly one `k`-tuple. The bound
([Lower/KDistinctness.lean](../../QuantumQueryProblems/KDistinctness/Lower/KDistinctness.lean#L1172)):

```lean
theorem theorem_6_16_profile_zq_two_thirds {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    (hm : 4 * k ≤ m) (hq : n ^ 2 ≤ q) (hnm : 13 * k * (4 * k) ^ k * n ^ (k - 1) ≤ m ^ k)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsStrictFor P₀ x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x) :
    (m : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (5 * (k * 2 ^ (k + 3) : ℝ) ^ k)
      ≤ t
```

Success on the strict inputs of one hard partition already forces `t ≥ m^β/(5 D^k)`. The
hypothesis `hnm`, `m^k ≥ 13k(4k)^k n^{k−1}`, says that `m` is nearly linear in `n`: there must be
many blocks of every size below `k`. The library proves `theorem_6_16_zq` from this form: for
`2k² ≤ n` there is a hard partition with `n ≤ 2k²m` (`exists_isKDPart`, restated as
`check_exists_isKDPart`); for `n ≥ (8k)^{3k}` it meets `hm` and `hnm` (checked inside the proof of
`theorem_6_16_zq`); and its strict inputs have exactly one `k`-tuple of equal elements
(`IsStrictFor.isUniqueKEqual`, restated as `check_isStrictFor_isUniqueKEqual`).

## Theorem 2: the upper bound ([Bel12], Theorem 8)

**Paper.** *Theorem 8.* For arbitrary but fixed integer `k ≥ 2`, the k-distinctness problem can
be solved by a quantum computer in `O(n^{1−2^{k−2}/(2^k−1)})` queries with a bounded error.
Here the k-distinctness function is `f : [m]^n → {0, 1}`.

The budget is `⌈C'_k n^β⌉`, with
([Upper/Restriction.lean](../../QuantumQueryProblems/KDistinctness/Upper/Restriction.lean#L45),
[Upper/Main.lean](../../QuantumQueryProblems/KDistinctness/Upper/Main.lean#L44)):

```lean
noncomputable def totalConst (k : ℕ) : ℝ := 2 ^ 60 * 128 ^ k * dualConst k
```

```lean
noncomputable def totalBudget (k n : ℕ) : ℕ := ⌈totalConst k * (n : ℝ) ^ beta k⌉₊
```

```lean
noncomputable def beta (k : ℕ) : ℝ := (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)
```

```lean
noncomputable def dualConst (k : ℕ) : ℝ := (4 * k : ℝ) ^ (4 * k ^ 2)
```

So `C'_k = 2^60 · 128^k · (4k)^{4k²}`, a number that depends only on `k`. `beta k` is literally
the exponent of the lower bound (`beta_eq_lower_exponent`), and for `k ≥ 2` it equals [Bel12]'s
`1 − 2^{k−2}/(2^k − 1)` (`beta_eq_bel12_exponent`).

The theorem,
[Upper/Restriction.lean](../../QuantumQueryProblems/KDistinctness/Upper/Restriction.lean#L90):

```lean
theorem theorem_8 {k : ℕ} (hk : 2 ≤ k) (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ Bool W),
      ComputesWithErrorOn A (totalBudget k (Fintype.card ι)) (id : (ι → σ) → ι → σ) (kdFun k)
        (1 / 3)
```

**Reading it.**
- For each `k ≥ 2`, each finite index type `ι` (with `n = Fintype.card ι` elements) and each
  finite alphabet `σ`, there is a finite workspace `W` and one algorithm `A`. `A` may depend on
  `k`, `ι` and `σ`, but not on the input.
- `ComputesWithErrorOn A (totalBudget k n) id (kdFun k) (1/3)`: after exactly
  `⌈C'_k n^β⌉` value queries, `A` outputs `kdFun k x` with probability at least `2/3`, on every
  input `x : ι → σ`. There is no promise on `x`.
- For `n ≥ 1`, the bounded-error query complexity is at most `2 C'_k n^β`, which is the paper's
  `O(n^β)` (`theorem_8_real` below).

**Differences from the paper.**
- *Explicit constant, every `k`, every `n`.* The paper fixes `k` and hides the constant. Lean
  holds for every `k ≥ 2` with `C'_k` written out, and for every `n`, including `n = 0` and
  `n < k`, where every input is negative (`kdFun_eq_false_of_card_lt`).
- *Any index type and alphabet.* The paper's inputs are strings in `[m]^n`. Lean allows any
  finite index type and any finite alphabet, with no group structure on the alphabet.
- *The oracle.* The theorem uses the value oracle. For the additive oracle over `Z_m`,
  `upper_bound_additive_oracle` gives one algorithm with `2⌈C'_k n^β⌉` queries.
- *The size of the constant.* `C'_k` is enormous: `C'_2 = 2^122` (`totalConst_two`), so for `k = 2`
  the budget `⌈C'_2 n^{2/3}⌉` is at least `n`, the cost of reading the whole input, for every
  `n ≤ 2^366` (`theorem_8_budget_vs_trivial_k2`). The theorem is an asymptotic statement with a
  checked constant, not a practical bound.
- *What the paper cites.* The paper turns its dual adversary solution into an algorithm by the
  theorem `Q = Θ(ADV±)`, which it cites (its Theorem 2). The library proves the direction needed,
  with explicit constants, so no cited result is assumed (see [Check it yourself](#check-it-yourself)).
  The paper's reduction from arbitrary inputs to inputs with a unique `k`-tuple is only sketched,
  with a probability `1/2` that the repository's
  [paper correspondence](../../docs/kdistinctness/PAPER_CORRESPONDENCE.md) shows to be wrong by an
  explicit counterexample (a remark there, not a Lean theorem). The Lean proof uses its own random
  restriction. This changes the proof, not the statement.

**Companion statements.** The query complexity, and the same bound with the ceiling absorbed
([Upper/Restriction.lean](../../QuantumQueryProblems/KDistinctness/Upper/Restriction.lean#L111)):

```lean
theorem theorem_8_boundedErrorQQuery {k : ℕ} (hk : 2 ≤ k) :
    boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) ≤ totalBudget k (Fintype.card ι)
```

```lean
theorem theorem_8_real {k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ Fintype.card ι) :
    (boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) : ℝ)
      ≤ 2 * totalConst k * (Fintype.card ι : ℝ) ^ beta k
```

Here `ι` and `σ` come from the file's `variable` line: any finite types with decidable equality.

## Theorem 3: the bound is tight

[Bel26] proves that its lower bound matches the upper bound of [Bel12]. Lean states this as one
theorem about the search problem of [Bel26]. Neither paper states it in this form, and it needs a
search algorithm, which [Bel12] does not give: the library builds one from the decision algorithm
for inputs in which every value occurs at most `k` times (`Upper.theorem_8_kBounded`), by deleting
parts of the index set while the decision algorithm still accepts (`Upper.search_uniqueKEqual`,
restated as `check_search_uniqueKEqual`).

The theorem compares the least number of queries with which some algorithm finds the unique
`k`-tuple, once for each oracle
([Tight.lean](../../QuantumQueryProblems/KDistinctness/Tight.lean#L43)):

```lean
def valueSearchBudgets (n q k : ℕ) [NeZero q] : Set ℕ :=
  {t | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W),
      ∀ x : Fin n → ZMod q, IsUniqueKEqual k x → 2 / 3 ≤ successProbOn A t id (IsKEqual k) x}
```

```lean
def phaseSearchBudgets (n q k : ℕ) [NeZero q] : Set ℕ :=
  {t | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W),
      ∀ x : Fin n → ZMod q, IsUniqueKEqual k x → 2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x}
```

A budget `t` is in `valueSearchBudgets n q k` when some algorithm, after `t` value queries, finds
the unique `k`-tuple with probability at least `2/3` on every input that has one. The upper bound
uses the budget of the search algorithm
([Upper/Search.lean](../../QuantumQueryProblems/KDistinctness/Upper/Search.lean#L37)):

```lean
noncomputable def searchConst (k : ℕ) : ℝ := 2 ^ 40 * (k + 1 : ℝ) ^ 4 * dualConst k
```

```lean
noncomputable def searchBudget (k n : ℕ) : ℕ := ⌈searchConst k * (n : ℝ) ^ beta k⌉₊
```

The theorem,
[Tight.lean](../../QuantumQueryProblems/KDistinctness/Tight.lean#L60):

```lean
theorem theorem_6_16_tight {n q k : ℕ} [NeZero q] (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n)
    (hq : n ^ 2 ≤ q) :
    (valueSearchBudgets n q k).Nonempty ∧
      (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
        ≤ ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ) ∧
      sInf (valueSearchBudgets n q k) ≤ Upper.searchBudget k n ∧
    (phaseSearchBudgets n q k).Nonempty ∧
      (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
        ≤ ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ) ∧
      sInf (phaseSearchBudgets n q k) ≤ 2 * Upper.searchBudget k n
```

**Reading it.**
- The hypotheses are those of Theorem 1: `k ≥ 2`, `n ≥ (8k)^{3k}`, `q ≥ n²`.
- Both sets of budgets are nonempty, so their least elements `sInf …` are real budgets, not the
  value `0` that Lean assigns to the least element of an empty set of natural numbers.
- Value oracle: the least budget lies between `n^β/(2D^{k+1})` and `⌈C''_k n^β⌉`, with
  `D = k·2^{k+3}` and `C''_k = 2^40 (k+1)^4 (4k)^{4k²}`.
- Phase oracle: between `n^β/D^{k+1}` and `2⌈C''_k n^β⌉`.
- Both bounds are constants (depending on `k`) times `n^β`, so the least budget is `Θ(n^β)` for
  each fixed `k`, with explicit constants. The theorem matches the exponent, not the leading
  factor, and the two constants are very far apart: for `k = 2` the upper constant `C''_2` is
  `81 · 2^107 ≈ 2^113` times the lower one `1/(2D^3)` (`tight_constant_ratio_k2`).

The same with the ceilings absorbed
([Tight.lean](../../QuantumQueryProblems/KDistinctness/Tight.lean#L88)):

```lean
theorem theorem_6_16_tight_real {n q k : ℕ} [NeZero q] (hk : 2 ≤ k)
    (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
        ≤ ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ) ∧
      ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ)
        ≤ 2 * Upper.searchConst k * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) ∧
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
        ≤ ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ) ∧
      ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ)
        ≤ 4 * Upper.searchConst k * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))
```

**Differences from the papers.** The two-sided bound is for the search problem on inputs with a
unique `k`-tuple of equal elements, over `Z_q` with `q ≥ n²`. A two-sided bound for deciding
k-distinctness would also need the decision lower bound, which is not formalized.

## Other results

The library proves more of both papers than this page shows:

- [Bel26] Theorem 6.10, Element Distinctness (`k = 2`) with explicit constants:
  `Lower.theorem_6_10_zq`, `Lower.theorem_6_10_std` (average success `σ` with
  `√σ ≤ (8 + 6t^{3/2})/n`, or `17` for the value oracle), and the two-thirds forms
  `Lower.theorem_6_10_zq_two_thirds`, `Lower.theorem_6_10_std_two_thirds`.
- [Bel26] Theorem 6.16 on one orbit with average success, for every `t`:
  `Lower.theorem_6_16_profile_zq`, `Lower.theorem_6_16_profile_std`, and the value-oracle
  two-thirds form `Lower.theorem_6_16_profile_std_two_thirds`.
- [Bel12] Section 6, on the promise that every value occurs at most `k` times: the feasibility of
  the dual adversary solution, `Upper.feasible`; a dual of cost `(4k)^{4k²} n^β`,
  `Upper.hasDualOn_kBounded`; an algorithm with error `1/16`, `Upper.theorem_8_kBounded`; and the
  search algorithm, `Upper.search_kBounded`.

The repository's [paper correspondence](../../docs/kdistinctness/PAPER_CORRESPONDENCE.md) maps the
intermediate results of both papers to Lean.

## What is not formalized

- **The decision lower bound.** [Bel26]'s Theorem 1.1 speaks of solving k-distinctness with
  bounded error, and the paper derives the decision version from the search version by "the
  standard reduction". Lean proves only the search lower bound. The search algorithm in this
  repository runs a decision algorithm on shorter inputs, so it does not give that reduction.
- **Other constant success probabilities, and `q` between `cn²` and `n²`**, in the uniform
  lower bound; see the differences under Theorem 1.
- **The translation of "given the number of `ℓ`-tuples".** The page reads the paper's "given in
  advance the precise number of `ℓ`-tuples" as "the input lies in one orbit". When every class of
  equal letters has at most `k` elements, the block sizes determine the counts of `ℓ`-tuples and
  conversely; this equivalence is a remark, not a Lean theorem.
- **Other parts of the papers.** [Bel12]'s graph-collision algorithm (Section 4, Theorem 7) and
  its first, infeasible attempt (Section 5) are not formalized. The general framework of [Bel26]
  (Section 3) is proved in the library, which the lower-bound proofs use; this page does not
  restate it. Section 6.4 (a first attempt at 3-distinctness, which only motivates Section 6.5) is
  not formalized.

The proofs assume no result that the papers cite: the axiom check below shows that they use
nothing beyond Lean's standard axioms.

## Check it yourself

You do not need to trust this page. [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
restates each theorem shown above word for word, as `check_…`, and proves each by citing the
library. If the file compiles, the library proves exactly these statements. The file also proves
the small facts this page cites:
- the unfolded library definitions quoted in `text` blocks: `state_succ_unfold`, `oracleMap_some`,
  `oracleMap_none`, `prob_unfold`, `phaseZqSign_some`, `zqChar_unfold`, `zqState_succ_unfold`,
  `computesWithErrorOn_unfold`, `successProbOn_unfold`, `zqSuccessProbOn_unfold`, `kdFun_unfold`,
  `boundedErrorQQuery_unfold`, `addOracleMap_some`, `addSuccessProbOn_unfold`,
  `addComputesWithErrorOn_unfold`;
- the relations between oracles: `value_to_phase_simulation`, `additive_is_fourier_phase`,
  `lower_bound_additive_oracle`, `upper_bound_additive_oracle`;
- the two forms of the exponent, `beta_eq_lower_exponent` and `beta_eq_bel12_exponent`, and
  `kdFun_eq_false_of_card_lt`;
- the results cited by name: `check_exists_isKDPart`, `check_isStrictFor_isUniqueKEqual`,
  `check_search_uniqueKEqual`;
- the numbers for `k = 2`: `lower_bound_value_at_threshold_k2`, `totalConst_two`,
  `theorem_8_budget_vs_trivial_k2`, `tight_constant_ratio_k2`.

It also contains the page's examples. The Lean blocks on this page are copied verbatim from the
linked source files, so the definitions they show are the ones the theorems use.

After every theorem, `#print axioms` lists the axioms its proof depends on, and `#guard_msgs`
makes the file fail to compile unless the list is exactly the expected one: Lean's three standard
axioms `propext`, `Classical.choice` and `Quot.sound`. In particular there is no `sorryAx` (an
unfinished proof) and no extra assumption. Lean's kernel checked every proof when `lake build`
compiled the library, and `#print axioms` follows every dependency of a theorem down to the
axioms, so an unfinished proof anywhere beneath a theorem would show up there as `sorryAx`.

To run the checks, install Lean's toolchain manager [`elan`](https://github.com/leanprover/elan),
then:

```sh
git clone https://github.com/troyjlee/quantum-query-problems.git
cd quantum-query-problems
lake exe cache get        # download prebuilt Mathlib
lake build QuantumQueryProblems.KDistinctness.Lower.KDistinctness \
  QuantumQueryProblems.KDistinctness.Upper.Restriction \
  QuantumQueryProblems.KDistinctness.Tight \
  QuantumQueryComplexity.Quantum.AddSimulation
lake env lean papers/kdistinctness/VerifyHeadlineTheorems.lean
```

The last command should finish with no output.

## Appendix: partitions and profiles

The orbit form of Theorem 1 uses partitions of the indices
([Lower/Partition.lean](../../QuantumQueryProblems/KDistinctness/Lower/Partition.lean#L32),
[Lower/Orbit.lean](../../QuantumQueryProblems/KDistinctness/Lower/Orbit.lean#L62),
[Lower/Orbit.lean](../../QuantumQueryProblems/KDistinctness/Lower/Orbit.lean#L650)):

```lean
abbrev Part (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))
```

```lean
def Part.profile (P : Part n) : Multiset ℕ := P.parts.val.map Finset.card
```

```lean
def Part.numBlocks (P : Part n) (ℓ : ℕ) : ℕ := (P.parts.filter fun B => B.card = ℓ).card
```

```lean
def levelPart (x : Fin n → ZMod q) : Part n :=
  @Finpartition.ofSetoid _ _ _ (Setoid.ker x) (fun i j => decEq (x i) (x j))
```

A [`Finpartition`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/Partition/Finpartition.html)
of `univ` is a set of disjoint nonempty blocks covering all indices. `P.profile` is the multiset
of block sizes, and `P.numBlocks ℓ` is the number of blocks of size `ℓ`. `levelPart x` is the
partition of the indices into classes of equal letters
([`Setoid.ker x`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Setoid/Basic.html#Setoid.ker)
relates `i` and `j` when `x i = x j`). So `IsStrictFor P₀ x` says that the classes of equal letters
of `x` have the same sizes, with multiplicity, as the blocks of `P₀`. Two partitions with the same
profile differ by a permutation of the indices (a standard fact, not stated in Lean), so the strict
inputs for `P₀` are the inputs of the orbit of `P₀` in [Bel26]'s Definition 4.2.
