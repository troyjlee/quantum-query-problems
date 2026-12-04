# Formalizing the log-free triangle upper bound

> **Historical working plan.** Written before and during the formalization and kept as a
> record; it is not maintained, so statuses, dates and file names in it may be out of date. For
> what is formalized, see [`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md#the-log-free-upper-bound-clm).

The target is the $O(N^{5/4})$ bounded-error adjacency-query upper bound of Carette, Laurière and Magniez (CLM). Prove their Boolean detection bound by a dual adversary witness, then obtain an algorithm that returns three triangle vertices using the finder already proved in this project. The new proof belongs under `QuantumQueryProblems/Triangle/Upper/` in the existing `Triangle` Lake target. This plan uses problems revision `22053ea`, its library pin `6690a50` and Lean `v4.35.0-rc2`. [CLM, Theorem 5.1 and Appendix A](https://arxiv.org/pdf/1609.07786#page=12) · [Le Gall’s original upper bound](https://arxiv.org/abs/1407.0085) · [Repository conventions at the target revision](https://github.com/troyjlee/quantum-query-problems/blob/22053ea099407970e1b3835fb4e48ec7f60f9f7d/README.md#conventions)

## Public statements

Use the existing `Triangle.Lower` definitions throughout. `triDetect N` acts on **all** bit strings `Sym2 (Fin N) → Bool`. Its `graphOf` discards diagonal bits. On `adjRead G`, detection is equivalent to `¬ G.CliqueFree 3`. `detCost N` counts library XOR queries at error $1/3$. [Detection cost and graph interpretation](../../QuantumQueryProblems/Triangle/Lower/DetectCost.lean) · [Existing endpoint statements](../../QuantumQueryProblems/Test/TriangleEndpoints.lean)

| Proposed theorem in `Triangle.Upper` | Statement to check |
| --- | --- |
| `detCost_upper` | For every $N$, `(Lower.detCost N : ℝ) ≤ detUpperConst * (N : ℝ) ^ ((5 : ℝ) / 4)`. Give `detUpperConst` an explicit value. |
| `finding_upper` | For $N\ge1$, exhibit a finite workspace, a value-oracle algorithm and a query count $q\le K_F N^{5/4}$. On every input graph containing a triangle it returns a triple satisfying `Lower.IsTriangleOut` with probability at least $2/3$. Use the quantifier order of `Lower.exists_finder`. |
| `detection_upper_plain` and `finding_upper_plain` | For $N\ge2$, exhibit the detector and finder in the standard XOR model on unordered pairs of **distinct** vertices. Detection succeeds with probability at least $2/3$ on every graph. The finder has the same success condition as `finding_upper`. |

The Boolean certificate is the main new theorem. The highest-risk implementation step is sharing a loaded subset across many positive paths while preserving the **average** continuation cost. Prove this once for the two marked vertices used in both subset stages.

## 1. Fix the predicate and prove the sampling bound

**`Upper/Candidates.lean`.** Write $C_{uv}=N_G(u)\cap N_G(v)$. For a sample $X$, a vertex set $B$ and a vertex $w$, let $\Delta_G(X,B,w)$ contain the unordered distinct pairs $\{u,v\}\subseteq B$ with $w\in C_{uv}$ and $X\cap C_{uv}=\varnothing$. Membership can be decided from the edges between $X$ and $B$ and the edges between $w$ and $B$. Whether $uv$ is an edge is the final query. Prove that every physical query is off the diagonal, so the certificate applies to arbitrary diagonal bits in the total input.

For **each** $X$, prove that a graph has a triangle iff it has a triangle meeting $X$, or some $\Delta_G(X,V,w)$ contains an edge. If the first branch is false, an edge of any triangle has no common neighbor in $X$, since such a neighbor would itself complete a triangle meeting $X$. This implication is important when an outside triangle shares an edge with one meeting $X$. [CLM, Section 5.1](https://arxiv.org/pdf/1609.07786#page=11)

**`Upper/Sampling.lean`.** Fix $B$ before averaging. Take $X$ uniform among the $s$-subsets of $V$ and $w$ independently uniform in $V$. For a pair with common-neighbor set $T$ of size $t$, the number of favorable choices is $t\binom{n-t}{s}$. The map $(X,w)\mapsto X\cup\{w\}$ injects them into the $(s+1)$-subsets of $V$. Its inverse on the image recovers $w$ as the unique element of $T$, then erases it. For $1\le s\le n$ this gives

$$
\Pr[\{u,v\}\in\Delta_G(X,B,w)]
\le \frac{\binom{n}{s+1}}{n\binom ns}
= \frac{n-s}{n(s+1)}.
$$

Sum indicators over the unordered pairs of $B$ to get `mean_delta_le`, with right side $|B|^2/s$. Use `Finset.powersetCard` and `Nat.choose_succ_right_eq`. The count works for $t=0$, $t=n$ and $s=n$. This supplies a without-replacement proof of CLM’s Lemma A.1. The Lean proof of the injection is at the end of this plan. [CLM, Appendix A](https://arxiv.org/pdf/1609.07786#page=16)

## 2. Express the query paths as an arc system

**`Upper/Arcs.lean`.** Use the pinned `QuantumQueryComplexity.ArcSystem` with `read := id`, `f := Lower.triDetect n` and one scalar component per arc. It already provides `Feasible`, `cost_le_sum_stages` and `hasDualOn`. The triangle construction needs amplitudes that depend on previously read bits at the final candidate search. `LGFlow.ω` is input-independent. [Arc system and conversion to the dual](https://github.com/troyjlee/quantum-query-complexity/blob/6690a50464d51692545d5677e31502451a42cd35/QuantumQueryComplexity/LearningGraph/ArcSystem.lean) · [CLM, Theorem 3.3](https://arxiv.org/pdf/1609.07786#page=5)

Index each physical arc by its stage, public subset or vertex choices, and queried edge. Record the assignment on the already loaded set with `setMask`. Give incompatible arcs amplitude zero. At a shared subset, merge paths using the subset and its loaded assignment. A private witness pair or the order used to reach the subset must stay out of that state. Retain every loaded bit along a path, including the outer cache while running the inner search.

On positive input $y$, choose the certifying triangle separately for each $X$. Route to a triangle meeting $X$ whenever one exists. Otherwise use any triangle in the residual branch. Let $p_y(e)$ be the total mass of the resulting paths through arc $e$. For an active arc of conductance $g>0$, use amplitudes $\sqrt g$ on a negative input and $p_y(e)/\sqrt g$ on a positive one. The conductance is determined by the public arc and the incoming record, so it agrees at a first disagreement.

Prove `cross_eq_one` for any such family of certifying paths of total mass one. Each path certifies three true edges, hence has exactly one first disagreement with any negative input. The matching records at that query give a contribution equal to the path mass. Summing gives one. For a block extending the loaded set $D$ to $D'$, the first-disagreement indicator sum equals the agreement indicator on $D$ minus the one on $D'$. This identity also covers an empty update. Step 4 will supply the path family and apply this lemma to prove `ArcSystem.Feasible`. [Pinned first-difference lemmas](https://github.com/troyjlee/quantum-query-complexity/blob/6690a50464d51692545d5677e31502451a42cd35/QuantumQueryComplexity/FirstDiff.lean)

Use positive squared cost at most one as the interface between stages. Loading $d>0$ known positions in a fixed order with conductance $d$ costs at most $d^2$ negatively and one positively. An empty block passes its incoming mass through for free. An OR routes positive flow to one successful child and pays the sum of child costs negatively. When every sample $X$ gives a correct detector, send equal mass to **every** $X$ and scale each child’s conductances by the reciprocal of the number of samples. The negative cost is then the arithmetic mean. These rules follow by summing the squared amplitudes. [CLM, Lemmas 3.7 and 4.1](https://arxiv.org/pdf/1609.07786#page=8)

## 3. Prove the subset-stage bound with two marked vertices

**`Upper/SubsetStages.lean`.** Both occurrences select a $k$-subset of an $m$-vertex universe, with $2\le k$ and $2k\le m$. Fix two distinct marked vertices of a positive witness, in a fixed order. Send equal mass through the $P=\binom{m-2}{k-2}$ starting subsets that avoid them both. Load the starting $(k-2)$-subset, add the first marked vertex, add the second, then use the continuation shared by the resulting $k$-subset. Every final subset containing the pair admits the chosen continuation. In particular, the outer cached table only needs to enable that continuation. The three queried triangle edges will certify the final sink. [CLM, Theorem 4.2](https://arxiv.org/html/1609.07786#S4.SS2)

| Stage | Number of possible blocks $T$ | Bound on $T/P$ |
| --- | ---: | ---: |
| Setup | $\binom m{k-2}$ | $4$ |
| First addition | $\binom m{k-2}(m-k+2)$ | $2m$ |
| Second addition | $\binom m{k-1}(m-k+1)$ | $2m^2/k$ |
| Continuation | $\binom mk$ | $2(m/k)^2$ |

Prove the ratios by clearing $P>0$ in natural-number binomial identities. The library already has `choose_ratio_identity` and the stage counts in `ED.Count`. Each positive block carries $1/P$. Scaling block conductances by $1/P$ gives positive cost at most one per stage and charges a negative input $(T/P)$ times the uniform mean of its block costs. Multiply all four stages’ conductances by four to bring the total positive cost back to one. [Pinned binomial counts](https://github.com/troyjlee/quantum-query-complexity/blob/6690a50464d51692545d5677e31502451a42cd35/QuantumQueryComplexity/ED/Count.lean)

The deliverable is a bound **for each fixed negative input and incoming outer record**. For setup length at most $S$, update length at most $U$ and normalized continuation cost $H(A)$, the negative cost is at most

$$
16\left[S^2+(m/k)^2\left(kU^2+\mathbb E_{|A|=k} H(A)\right)\right].
$$

Keep $H(A)$ inside the finite sum. Replacing it by a worst-case bound here loses the sampling saving. As a first integration test, instantiate the stage with a one-edge continuation and check both the cross sum and the four stage costs.

## 4. Assemble the triangle certificate and balance its costs

**`Upper/Dense.lean`.** For fixed $X$ of size $s$, the branch for triangles meeting $X$ has at most $s n^2$ choices of a triple and loads at most three bits per choice. Its negative cost is at most $9s n^2$. For the other branch, instantiate the preceding stage twice.

| Choice | Universe and subset size | Bits to load | Setup and update lengths |
| --- | --- | --- | --- |
| Outer $A$ | $m=n$, $k=a$ | Edges between $X$ and $A$ | $S\le as$, $U\le s$ |
| Inner $B$, after choosing $w$ by OR | $m=a$, $k=b$, $B\subseteq A$ | Edges between $w$ and $B$ | $S\le b$, $U\le1$ |

The inner continuation is an OR over edges of $\Delta_G(X,B,w)$, with negative cost at most its cardinality. Use finsets of unordered off-diagonal edges. Overlaps and previously loaded edges can shorten a block. On a fixed negative graph, interchange the finite averages over $X,w$ with those over $A$ and $B\subseteq A$, then apply `mean_delta_le` for that fixed $B$. The normalized positive cost is at most one. The target negative bound, with the constants above, is

$$
9sn^2+16\left[(as)^2+(n/a)^2\left(as^2+
16n\left(b^2+(a/b)^2(b+b^2/s)\right)\right)\right].
$$

**`Upper/Parameters.lean`.** First take $n=L^4$, $a=L^3$, $b=s=L^2$ with integer $L\ge2$. Both subset stages satisfy $2k\le m$. The displayed bound becomes $793L^{10}+16L^9\le809L^{10}\le1024L^{10}$. Set $R=32L^5$, divide the negative amplitudes by $\sqrt R$ and multiply the positive amplitudes by $\sqrt R$. Products across disagreements are preserved and both squared costs are at most $R$. Applying `ArcSystem.hasDualOn` now gives a certificate of cost $32L^5$. [CLM’s stage calculation](https://arxiv.org/html/1609.07786#A1)

## 5. Extract the algorithms on every graph size

**`Upper/Main.lean`.** Apply `exists_algorithm_of_dualPairOn_uniform` to the certificate. Its value algorithm has error $1/16$ and uses at most $8192(1+32L^5)$ queries. Relax the error to $1/3$ with `queryCounts_mono`, then use `two_mul_mem_xorQueryCounts_of_std` and `Nat.sInf_le` to bound `detCost (L^4)`. For $N>0$ take $L=\max(2,\lceil N^{1/4}\rceil)$. Then $N\le L^4$ and $L^5\le32N^{5/4}$. The existing `Lower.detCost_mono` transfers the bound from $L^4$ to $N$. A zero-query constant-false detector covers $N<3$, including $N=0$. One explicit target is $K_D=2\cdot8192\cdot1025$. [Uniform extraction](https://github.com/troyjlee/quantum-query-complexity/blob/6690a50464d51692545d5677e31502451a42cd35/QuantumQueryComplexity/Quantum/UniformExtraction.lean) · [Padding and attainment](../../QuantumQueryProblems/Triangle/Lower/DetectCost.lean)

Use `Lower.detCost_mem` to recover an actual XOR detector, and `Lower.triDetect_adjRead` to state its guarantee on graphs. For finding, `Lower.exists_finder` already constructs a value-oracle algorithm using at most $10^{11}\,\mathrm{detCost}(N)+1200$ queries. Substitution gives $K_F=10^{11}K_D+1200$ for $N\ge1$. Its value-to-XOR simulation costs at most $2K_F N^{5/4}$. [Existing finder and success predicate](../../QuantumQueryProblems/Triangle/Lower/Finder.lean)

For the standard XOR statements, restrict the native XOR algorithms to the off-diagonal indices by sending each diagonal to a known zero, then apply `QAlg.toPlain`. For $N\ge2$ the pair $\{0,1\}$ provides the required parking index. This translation preserves the XOR query count. For the finder, sum `Plain.qProb_toPlain_state` over the triples accepted by `IsTriangleOut`. This transfers success for the relation even when a graph has several triangles. [Four-cycle model translation](https://github.com/troyjlee/quantum-query-problems/blob/22053ea099407970e1b3835fb4e48ec7f60f9f7d/four-cycle/QuantumQueryProblems/FourCycle/PlainEndpoints.lean) · [Pinned simulation](https://github.com/troyjlee/quantum-query-complexity/blob/6690a50464d51692545d5677e31502451a42cd35/QuantumQueryComplexity/Quantum/PlainSimulation.lean)

## Acceptance

Import `Upper.Main` from `QuantumQueryProblems/Triangle.lean`. Extend the existing `TriangleEndpoints.lean` with full statements showing the constants, error, oracle, output type and quantifier order. Add all new modules and headline declarations to `TriangleAxioms.lean`. The repository audit allows `propext`, `Classical.choice` and `Quot.sound`. Record the completed declarations against CLM’s Theorems 3.3, 4.2 and 5.1 and Lemmas 4.1 and A.1 in the triangle paper correspondence. Identify the finite counting argument and the fourth-power padding as proof choices. [Existing axiom audit](../../QuantumQueryProblems/Test/TriangleAxioms.lean) · [Triangle paper correspondence](PAPER_CORRESPONDENCE.md)

Exercise four cases in addition to the full endpoint restatements. Use a raw three-vertex input with only diagonal bits set, $K_3$ with a sample meeting the triangle, a triangle plus an isolated sampled vertex for the residual branch, and $K_4$ with a singleton sample to check that a triangle disjoint from the sample can have all three edges filtered. Check the standard oracle at $N=2$ and the native zero-query detector at $N=0$.

```sh
lake build Triangle
lake build
lake env lean --trust=0 QuantumQueryProblems/Test/TriangleEndpoints.lean
lake env lean --trust=0 QuantumQueryProblems/Test/TriangleAxioms.lean
```

<details>
<summary>Lean proof of the finite sampling count</summary>

This proof can be used as the first lemma in `Upper/Sampling.lean`. At the target revision, Lean also checked the parameter substitution, the padding inequality, extraction from an assumed dual certificate, and the finder bound conditional on `detCost_upper`. The arc construction and its stage estimates remain to be formalized.

```lean
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

open Finset

example {α : Type} [DecidableEq α] (U T : Finset α) (hTU : T ⊆ U) (s : ℕ) :
    T.card * (U.card - T.card).choose s ≤ U.card.choose (s + 1) := by
  classical
  have H : (((U \ T).powersetCard s) ×ˢ T).card ≤ (U.powersetCard (s + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p : Finset α × α => insert p.2 p.1)
    · rintro ⟨X, w⟩ hp
      obtain ⟨hX, hw⟩ := Finset.mem_product.mp hp
      obtain ⟨hsub, hsize⟩ := Finset.mem_powersetCard.mp hX
      have hn : w ∉ X := fun hm => (Finset.mem_sdiff.mp (hsub hm)).2 hw
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, by simpa [hn] using hsize⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hTU hw
      · exact (Finset.mem_sdiff.mp (hsub hv)).1
    · rintro ⟨X, w⟩ hp ⟨Y, v⟩ hq h
      change insert w X = insert v Y at h
      obtain ⟨hX, hw⟩ := Finset.mem_product.mp hp
      obtain ⟨hY, _⟩ := Finset.mem_product.mp hq
      have hwX : w ∉ X :=
        fun hm => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hX).1 hm)).2 hw
      have hwY : w ∉ Y :=
        fun hm => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hY).1 hm)).2 hw
      have hw' : w ∈ insert v Y := h ▸ Finset.mem_insert_self w X
      obtain rfl : w = v := (Finset.mem_insert.mp hw').resolve_right hwY
      have he := congrArg (fun Z : Finset α => Z.erase w) h
      have hXY : X = Y := by simpa [hwX, hwY] using he
      exact Prod.ext hXY rfl
  simpa [Finset.card_powersetCard, Finset.card_sdiff_of_subset hTU, Nat.mul_comm] using H
```

</details>

## Status

Implemented in `QuantumQueryProblems/Triangle/Upper/`, at library pin `dbdbee7`. That revision only
adds modules unrelated to this plan on top of `6690a50`. The plan's step files map to modules as
follows:

- *Arcs*: the block arc systems and `hasDualOn_of_paths`, first in `Arcs.lean`; since the library pin `a43a2fb` they are the library's `LearningGraph/BlockSys.lean`, generalized to promise problems.
- *Candidates*: `Candidates.lean`.
- *Sampling*: `Sampling.lean`.
- *SubsetStages*: `SubsetStages.lean`.
- *Dense*: three modules. `Construction.lean` holds the blocks, witnesses, paths and weights;
  `NegCost.lean` holds `negCost_le`; `PosCost.lean` holds `posCost_le_one`.
- *Parameters*: `Parameters.lean`.
- *Main*: `Main.lean` and `PlainEndpoints.lean`.

The endpoints are `detCost_upper` (`K_D = 16793600`), `detection_upper` and `finding_upper`
(`K_F = 10¹¹ K_D + 1200`), plus `Plain.detection_upper_plain` and `Plain.finding_upper_plain`.
[`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md#the-log-free-upper-bound-clm) maps them to
[CLM].

