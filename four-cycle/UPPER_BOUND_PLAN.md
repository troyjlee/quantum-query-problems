# Lean plan for the log-free four-cycle upper bound

> **Historical working plan.** Written before and during the formalization and kept as a
> record; it is not maintained, so statuses, dates and file names in it may be out of date. For
> what is formalized, see [`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md).
> The manuscript it cites, *A log-free quantum query upper bound for four-cycle detection*, was
> later merged into T. Lee, *A superlinear quantum query lower bound for four-cycle detection*,
> manuscript in progress, 2026, where its Theorem 1 is Theorem 2. The correspondence uses the
> merged manuscript's numbering.

Prove Theorem 1 of the upper-bound manuscript by formalizing the bound under a degree promise first. A bound on the root-mean-square degree of **negative** inputs gives a decision algorithm using $O(N\sqrt D)$ queries. A counting lemma for four-cycle-free graphs then gives $O(N^{5/4})$ on all graphs. Positive inputs may have arbitrary degrees and any number of four-cycles. Manuscript: *A log-free quantum query upper bound for four-cycle detection*, Theorem 1 (manuscript of 19 November 2026, not in this repository) · [Four-cycle project layout](FORMALIZATION_PLAN.md#directory-and-build-target)

## Public theorems

Let $K=8192(1+\sqrt{55})$. Use unordered Boolean adjacency queries, success probability at least $2/3$ on every promised input, and a single algorithm and finite workspace chosen before the input. The proposed declarations in `QuantumQueryProblems.FourCycle.Upper` give the following explicit bounds for every $N$.

| Declaration | Hypotheses | XOR queries | Value queries in the `_std` version |
| --- | --- | --- | --- |
| `detection_upper_rms` | $D\in\mathbb R$, $D\ge1$, and $\sum_v d_G(v)^2\le ND^2$ for every negative $G$ satisfying the promise $P$ | $2K N\sqrt D$ | $K N\sqrt D$ |
| `detection_upper` | All simple graphs on $\mathrm{Fin}\,N$ | $2K\,2^{1/4}N^{5/4}$ | $K\,2^{1/4}N^{5/4}$ |

For the first statement, take `P : SimpleGraph (Fin N) → Prop` and `X := {G : SimpleGraph (Fin N) // P G}`. With `detects G := decide (HasFourCycle G)`, its Lean conclusion has the form

```lean
(xorQQueryOn (fun x : X => adjRead x.val) (fun x => detects x.val) (1 / 3) : ℝ)
  ≤ 2 * K * (N : ℝ) * Real.sqrt D
```

For the second statement use the graph itself as the input and write the exponent as `((5 : ℝ) / 4)`. Internally, prove the promise certificate for a graph map `g : X → SimpleGraph (Fin N)` from a finite type. Taking `g := Subtype.val` or `g := id` supplies the two public domains. Use the repository's Lean `v4.35.0-rc2` and `QuantumQueryComplexity` revision `0214083a7c0f`. The proposed modules below live under `four-cycle/QuantumQueryProblems/FourCycle/`. [Dependency pin](../lakefile.toml)

## 1. Define four-cycles and the two scans

In `Basic.lean`, use the existing `Triangle.Lower.adjRead` on `Sym2 (Fin N)`. Diagonal reads are always false. Define `HasFourCycle` by two distinct vertices $v,u$ with two distinct common neighbors. Prove the equivalence to four distinct vertices joined by the four cyclic edges. Looplessness gives all the cross-inequalities, and the definition allows chords. A negative graph consequently satisfies `Fintype.card (G.commonNeighbors v u) ≤ 1` whenever $v\ne u$. [Repository adjacency oracle](../QuantumQueryProblems/Triangle/Lower/Main.lean) · [Mathlib common neighbors](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Combinatorics/SimpleGraph/Basic.lean)

In `Upper/Histories.lean`, fix the library's ordering `idxRank` on `V := Fin N` and represent a prefix by `prefixOf`. Use two constructors for a finite type of query nodes. Each node determines its queried edge.

| Node data | Queried edge | When a scan visits it |
| --- | --- | --- |
| Row $(v,w,\text{prefix})$ | $\{v,w\}$ | Scan every $w$ in the row of $v$. |
| Continuation $(v,S,u,w,\text{prefix})$ | $\{u,w\}$ | The completed neighborhood is $S$, $u\ne v$, $w\in S\setminus\{u\}$, and fewer than two earlier answers were true. |

Use `V → Option Bool` for the prefix, and `Finset V` for $S$. In a continuation, form a Boolean row on all of $V$ by putting false at positions outside $S\setminus\{u\}$. Only eligible positions produce query nodes. A negative graph visits every row and every continuation. On each positive graph choose one ordered pair of opposite vertices and use its single path. The choice belongs to the witness. Keeping $u$ out of the row constructor charges the first row exactly once per $v$.

## 2. Prove the first disagreement lemma

The first proof milestone is `existsUnique_firstDisagreement`. Given a negative $x$ and a positive $y$, exactly one node is visited by both witnesses and reads different bits. Split on the completed row at the vertex $v$ selected by $y$.

- **Different rows.** Apply `card_firstDiffSet` to the two row functions. Its unique position has equal prefixes and a different bit. The completed neighborhoods differ, so no continuation labels match.
- **Equal rows.** The continuation for the chosen $u$ uses the same eligible positions on both graphs. The positive masked row has at least two ones and the negative row has at most one. Apply `card_firstDiffSet` again. At its unique position, `prefixOf_eq_iff` makes every earlier positive one a negative one too. Thus the position is reached before the positive scan has stopped. A differing bit is necessarily eligible. Other continuations have a different $(v,S,u)$ label. [Pinned first-difference lemmas](https://github.com/troyjlee/quantum-query-complexity/blob/0214083a7c0f6909190971b63be2a733a49263a0/QuantumQueryComplexity/FirstDiff.lean)

In `Upper/Dual.lean`, take arbitrary positive node weights. Give a visited negative node $q$ the coefficient $\sqrt{w_{x_e}(q)}$ and a visited positive node $1/\sqrt{w_{1-y_e}(q)}$, at $e=\mathrm{edge}(q)$. Set all other entries to zero. Exchange the finite sums over edges and nodes. The sum over differing edge bits retains precisely the shared nodes whose answers differ. The unique such node contributes one because its two weights coincide. This proves the manuscript's filtered inner-product identity. [Carette, Laurière and Magniez, §2](https://arxiv.org/pdf/1609.07786#page=3)

## 3. Bound the two witness sizes

In `Upper/WitnessCosts.lean`, sum squared coefficients over visited nodes using their unique edge. Write $d=|S|$, take $t\ge1$, and set $h(k)=(t+k)(t+k+1)/t$ for the number $k$ of preceding ones. The following are the bounds to prove for $N\ge1$.

| Stage | $(w_0,w_1)$ | Negative squared norm | Positive squared norm |
| --- | --- | --- | --- |
| One row | $(h(k),N)$ | $\le Nh(d)+Nd$ | $\le 2$ |
| One continuation | $(1,\max(1,d))$ | $\le 2d$ | $\le 3$ |

For a positive row each zero costs $1/N$. Each one decreases the potential $t/(t+k)$ by exactly $1/h(k)$, so the ones together cost $1-t/(t+d)\le1$. For a negative row use monotonicity of $h$. In a positive continuation the zeros together cost at most one and the two ones cost one each. On a negative continuation there is at most one true answer. When $d=0$ the continuation is empty.

There are at most $N$ continuations per negative row. Use $h(d)\le4(t+d^2/t)$, set $t=D$, and apply `sq_sum_le_card_mul_sum_sq` to the real degrees to obtain $\sum_v d_v\le ND$. For each promised negative graph $x$, with degrees $d_v$, this gives

$$
\sum_e\lVert a_{x,e}\rVert^2
\le 4N^2D+\frac{4N}{D}\sum_v d_v^2+3N\sum_v d_v \le 11N^2D.
$$

Every positive graph uses one row and one continuation, giving $\sum_e\lVert b_{y,e}\rVert^2\le2+3=5$.

## 4. Build the promise dual and extract the algorithm

The pinned library's `hasDual_of_oriented` takes a total function `f : (ι → σ) → Bool`. In `Upper/Dual.lean`, adapt its two-copy construction to `DualPairOn read NodeDim detectsOn`, with `read x := adjRead (g x)`, `detectsOn x := detects (g x)` and `NodeDim := Bool × Node`. Parameterize the construction by two positive bounds on the unscaled witness sizes. Then `Upper/Main.lean` can supply the bounds from `Upper/WitnessCosts.lean` on the chosen promise. [Oriented dual](https://github.com/troyjlee/quantum-query-complexity/blob/0214083a7c0f6909190971b63be2a733a49263a0/QuantumQueryComplexity/Oriented.lean) · [Promise dual and cost fields](https://github.com/troyjlee/quantum-query-complexity/blob/0214083a7c0f6909190971b63be2a733a49263a0/QuantumQueryComplexity/Promise/Defs.lean)

For $N\ge1$, take $A=11N^2D$, $B=5$ and $s=\sqrt{\sqrt A/\sqrt B}$. Multiply each positive vector by $s$ and divide each negative vector by $s$. Put the resulting vector in tag `detectsOn x` for the library's `u` field and in the complementary tag for its `v` field. The tags give zero for equal outputs. For opposite outputs the scales cancel and the first disagreement lemma gives one in either order. Both cost fields are bounded by $s^2B=A/s^2=\sqrt{55}\,N\sqrt D$. The fixed positive bounds $A,B$ also work for empty and single-output promises.

In `Upper/Main.lean`, bundle the certificate as `HasDualOn`. The library's `qQueryOn_third_le_of_hasDualOn_uniform` gives the value-oracle inequality. For the XOR theorem, apply `exists_algorithm_of_dualPairOn_uniform` to obtain `q ∈ QueryCounts read detectsOn (1 / 16)` with $q\le8192(1+\sqrt{55}\,N\sqrt D)$. Use `queryCounts_mono` for error $1/3$ and `two_mul_mem_xorQueryCounts_of_std` for an XOR algorithm with $2q$ queries. Then `Nat.sInf_le` bounds `xorQQueryOn`. Since $N\sqrt D\ge1$ for $N\ge1$, the additive constant fits in $K N\sqrt D$. For $N<4$, `computesWithErrorOn_const` gives the constant-false algorithm with zero queries, including $N=0$. [Uniform extraction](https://github.com/troyjlee/quantum-query-complexity/blob/0214083a7c0f6909190971b63be2a733a49263a0/QuantumQueryComplexity/Quantum/UniformExtraction.lean) · [Boolean oracle simulation](https://github.com/troyjlee/quantum-query-complexity/blob/0214083a7c0f6909190971b63be2a733a49263a0/QuantumQueryComplexity/Quantum/Simulation.lean)

## 5. Deduce the bound for all graphs

`Upper/DegreeMoment.lean` depends only on `Basic.lean`. Count ordered length-two walks, including those with equal endpoints. The bijection $(v,a,b)\mapsto((a,b),v)$ sends a center and two of its neighbors to an endpoint pair and a common neighbor. Applying `Fintype.card_congr` gives

$$
\sum_v d_v^2=\sum_{a,b} |\mathrm{commonNeighbors}_G(a,b)|.
$$

Simplify the cardinalities with `Fintype.card_sigma`, `Fintype.card_prod` and `SimpleGraph.card_neighborSet_eq_degree`. On a negative graph, the diagonal contributes $\sum_a d_a$ and the $N(N-1)$ off-diagonal pairs each contribute at most one. Since $d_a\le N-1$, the result is $\sum_v d_v^2\le2N(N-1)$. This is the ordered-pair form of the manuscript's count. For $N\ge4$, apply the promise result with $D=\sqrt{2N}$ and use $N\sqrt{\sqrt{2N}}=2^{1/4}N^{5/4}$. The same zero-query branch covers the smaller graphs.

## Build and acceptance

Register the `FourCycle` Lake target with `srcDir = "four-cycle"` as specified in the joint plan, and import `Upper.Main` from the target root. Restate the two endpoints in both oracle models in `Test/Endpoints.lean`. Instantiate the RMS theorem at $D=1$ on the promise consisting of the edgeless four-vertex graph and $K_4$. This checks both the treatment of chords and the freedom to admit a dense positive input. A star exercises a high-degree negative row, and $N=0$ exercises the zero-query branch. Audit the proof modules and endpoints in `Test/Axioms.lean` against the repository's axiom list. Wire both checks into the default build and CI. [Repository checks](../README.md#checking)

From the repository root, the implementation is complete when these commands pass and each public bound has the stated constant and domain.

```sh
lake build FourCycle
lake build
lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/Endpoints.lean
lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/Axioms.lean
```
