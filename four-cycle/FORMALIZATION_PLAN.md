# Four-cycle detection in Lean

> **Historical working plan.** Written before and during the formalization and kept as a
> record; it is not maintained, so statuses, dates and file names in it may be out of date. For
> what is formalized, see [`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md).
> The two drafts it cites, of 19 November 2026, were later merged into one paper,
> *A Superlinear Quantum Query Lower Bound and a Log-Free Upper Bound for Four-Cycle Detection*
> (draft, December 2026); the correspondence uses the merged paper's numbering.

The first priority is Theorem 1 of *A superlinear quantum query lower bound for four-cycle detection* (`four-cycle-lower-bound.tex`). It gives a two-sided bounded-error **decision** lower bound of `Ω(N^{19/18})` for adjacency queries, even when the bipartition is public and the input contains at most one four-cycle.

A second track formalizes Theorem 1 of *A log-free quantum query upper bound for four-cycle detection* (`four-cycle-upper-bound.tex`). Its worst-case bound is $O(N^{5/4})$, removing the logarithmic factors in the Childs–Kothari bound. Both drafts are dated 19 November 2026 and both tracks use the same graph predicate and adjacency read.

The plan uses the repository at `cbe6400258f4`, Lean `v4.35.0-rc2` and the `QuantumQueryComplexity` dependency pinned at `0214083a7c0f`. New declaration and module names below are proposed.

## Directory and build target

The top-level directory `quantum-query-problems/four-cycle/` owns the proof, its tests and its documentation. Keep the existing Lean module prefix `QuantumQueryProblems.FourCycle` by giving the new library its own source directory in the parent `lakefile.toml`.

```toml
[[lean_lib]]
name = "FourCycle"
srcDir = "four-cycle"
roots = ["QuantumQueryProblems.FourCycle"]
globs = ["QuantumQueryProblems.FourCycle.*"]
```

```text
four-cycle/
  FORMALIZATION_PLAN.md
  PAPER_CORRESPONDENCE.md
  QuantumQueryProblems/
    FourCycle.lean
    FourCycle/
      Basic.lean
      Lower/
      Upper/
      Test/
        Endpoints.lean
        Axioms.lean
```

The tree shows the intended implementation. Paths beginning with `Lower/` or `Upper/` are relative to `four-cycle/QuantumQueryProblems/FourCycle/`. Build from the parent project with `lake build FourCycle` and its existing dependency pins.

## Lower-bound endpoints

| Proposed declaration in `QuantumQueryProblems.FourCycle.Lower` | Input supplied to the algorithm | Required conclusion |
| --- | --- | --- |
| `unique_bipartite_detection_lower` | The cross-edge bits of a graph on two fixed, publicly known parts of sizes `N / 2` and `N - N / 2`. The promise is zero or one rectangle. | Every Boolean XOR decider correct with probability at least `2/3` on each promised input satisfies `(N : ℝ) ^ ((19 : ℝ) / 18) / C ≤ (t : ℝ)` for `N₀ ≤ N`. |
| `detection_lower` | An arbitrary `SimpleGraph (Fin N)`, through unordered adjacency on `Sym2 (Fin N)`. | The same inequality for every decider correct on every graph. A four-cycle means four distinct vertices with the four cyclic edges present. Chords are allowed. |

Both statements quantify over every finite workspace `W`, every algorithm and its query count `t`. Use `XorComputesWithErrorOn` at error `1/3`, with the promised graphs as an input subtype. Give each endpoint a native value-oracle corollary using `QAlg.simToXor`, with the denominator doubled. Define positive numerical constants `C` and `N₀` from the proof. Keep the distribution, hidden rectangle label and analytic hypotheses out of the public statements. The existing graph read and the triangle endpoint give the precise oracle conventions. [Graph read](../QuantumQueryProblems/Triangle/Lower/Main.lean) · [Triangle decision endpoint](../QuantumQueryProblems/Triangle/Lower/Detection.lean)

## Lower-bound implementation order

Start with the rectangle representation in milestone 1. Then prove the outside-star interaction bound in milestone 3 and the coherent mask reduction in milestone 6. Both can be checked before constructing the large comparison matrix. Milestones 2–5 give a planted **finding** lower bound. Combining it with milestone 6 gives the claimed decision result.

### 1. Define rectangles and their counts

In `FourCycle/Basic.lean` and `Lower/Rectangles.lean`, take the square instance to have coordinates `I = Fin n × Fin n`. Represent a rectangle by an unordered pair of rows and an unordered pair of columns, for example two finsets of cardinality two. Its edge set is their Cartesian product. Prove that it has four edges, determines its row and column pairs, and that the label count is $M=\binom n2^2$. Establish the equivalence between a present rectangle and a four-cycle of the embedded bipartite graph. This counts every cycle once, including on the smallest host $K_{2,2}$.

Prove the overlap and multiplicity counts as finite combinatorics. For fixed $C$ and $n\ge2$, exactly $4(n-2)^2$ other rectangles share one edge with $C$, and $4(n-2)$ share two. Two shared opposite edges determine $C$. For a fixed query $e$, there are $(n-1)^2$ rectangles through $e$. The four assignment multiplicities in the draft's table are $n-1,1,(n-1)(n-2),n-2$. These lemmas feed both planting and the sums in milestone 4.

### 2. Build the input laws and the five-point comparison map

In `Lower/Distributions.lean`, instantiate `CondBern` with the forbidden sets equal to the rectangle edge sets. Write $\mu$ for its law, and $G_C$ for the event that filling $C$ produces exactly that rectangle. Define the positive law for label $C$, prove that all-zero outside coordinates give it positive normalizing mass, and mix over uniform labels. The positive oracle reads only the graph. Use `CondBern.probOf_le_prior` on the increasing outside-edge events and the overlap counts to prove

$$
\mu(G_C)\ge 1-4(n-1)^2p^3-4(n-1)p^2 .
$$

In `Lower/LocalComparison.lean`, on a good outside configuration evaluate $f$ on the empty filling and the four singleton fillings. Prove the support and mass identities, including $r_C=(1-p^4)/((1-p)^4\mu(G_C))$. For $T_C f=\sum_{i\in C}f_i-3f_0$, prove constant preservation, both bounds in the draft's equation (local), and the phase-commutator estimate. For $e\in C$ the commutator reduces to $-2\sum_{i\in C\setminus\{e\}}(f_i-f_0)$, and for $e\notin C$ it vanishes. In the library's weighted coordinates, constant preservation sends the negative distribution ket to the positive one. The triangle files illustrate the support-weighted matrices and the finite-workspace norm statements. [Distributions](../QuantumQueryProblems/Triangle/Lower/Distributions.lean) · [Local comparison](../QuantumQueryProblems/Triangle/Lower/LocalComparison.lean)

### 3. Discharge the resampling hypotheses

In `Lower/Interactions.lean`, take $D=\lceil4np\rceil$ and $b=\Pr_\mu[\max_w\deg(w)>D]$. Use domination and the binomial exponential-moment estimate to get $b\le 2n\exp(-c_0np)$ with an explicit $c_0>0$. The triangle degree proof gives the pattern for this calculation. [Degree tail](../QuantumQueryProblems/Triangle/Lower/Degrees.lean)

Prove the following two statements directly against the library's `CondBern.Interact` and `blockInteract`.

- Under the maximum-degree bound on the whole graph, a fixed edge interacts with at most $3D^2$ other edges. Split them into its row, its column, and the disjoint edges. The four-star weights $h_C(j)=|V(j)\cap V(C)|$ are at most two and sum to $4n$, so the interacting weight is at most $6D^2$.
- For a star $B_w$, measure degrees after erasing $B_w$. This good event depends only on outside coordinates and fails with probability at most $b$. A same-star interaction requires a present two-edge path entirely outside $B_w$, giving at most $D^2$ partners under *every* reassignment of the star. This is the hypothesis needed by `CondBern.lemma_4_5`.

In `Lower/StarAverages.lean`, apply `FinDist.lemma_4_2`, `CondBern.lemma_4_5` and `CondBern.lemma_4_6` to the star and four-star resolvents. Prove $pD^2\le1/10$, $6D^2\le4n$, and $6pD^2\le2/5$ in the chosen parameter range. Retain the exceptional coefficient $64p^2(4n)^2 b/R^2$ until it is safely bounded. The output is the pair of inequalities (block) and (move) for an arbitrary finite workspace. [Triangle star averages](../QuantumQueryProblems/Triangle/Lower/StarAverages.lean)

### 4. Bound the discrepancy of one query

In `Lower/RectangleSums.lean`, fix $e=(u,v)$ and sum first over rectangles through $e$, then over those touching only $u$ or only $v$. Assign each pair of a rectangle and one of its edges to a star using milestone 1. Prove the two estimates (sa) and (sb), including their respective $n^4b$ and $n^5b$ terms. Transposition gives the second one-endpoint case. [Triangle sum organization](../QuantumQueryProblems/Triangle/Lower/TriangleSums.lean)

In `Lower/QueryBound.lean`, assemble $\Upsilon_C=T_CF_C$, including the uniform mixture weight in the ket representation. Prove `Υ *ᵥ ρ₋.ket = ρ₊.ket` and the library's `CompBound` for every finite auxiliary space. Rectangles avoiding both endpoints contribute zero. For a rectangle touching just one endpoint, use the conditional-variance bound on $T_C$ from milestone 2. Applying the coarse operator-norm bound here loses a factor of $1/p$. Record explicit numerical coefficients $K_1,K_2$ satisfying

$$
 M\alpha \le K_1\bigl(nR/p+n^2/R+n^2/R^2+n^3p/R^2\bigr),
 \qquad M\beta \le K_2 n^6 b .
$$

This is where the four-cycle analysis departs from the triangle estimates. [Mixture and commutators](../QuantumQueryProblems/Triangle/Lower/QueryError.lean) · [Query bound structure](../QuantumQueryProblems/Triangle/Lower/QueryBound.lean)

### 5. Derive a planted finding bound with constants

In `Lower/Parameters.lean`, set $p=n^{-2/3}/100$ and $R=(np)^{2/3}$. For $n\ge10^6$, $np\ge1$, $D\le5np$, and $1/p\le n$. The powers of $n$ in the four terms of $M\alpha$ are respectively $17/9,16/9,14/9,17/9$. Use $M\ge n^4/16$ for $n\ge2$. For the tail, `Real.pow_div_factorial_le_exp` at degree 24 gives $b\le K_3 n^{-7}$ from milestone 3, since $np=n^{1/3}/100$. Thus $n^2\beta\le 16K_2n^4b$ and an explicit $K$ satisfies $\alpha+n^2\beta\le K n^{-19/9}$. [Triangle parameter calculations](../QuantumQueryProblems/Triangle/Lower/Parameters.lean)

In `Lower/Finding.lean`, implement a `Verifier` that reads the four proposed rectangle edges. Prove acceptance of valid witnesses on positive support and rejection of every witness on negative support. Apply `QuantumQueryComplexity.theorem_4_1` at that verifier's workspace to obtain $\sqrt\sigma\le(t+4)\sqrt{K}\,n^{-19/18}$, where $\sigma$ is average XOR finding success under the positive mixture. Keep the value-oracle version from `theorem_4_1_std`, whose query factor is $2t+4$. [Verifier example](../QuantumQueryProblems/Triangle/Lower/Verifier.lean) · [Comparison theorem application](../QuantumQueryProblems/Triangle/Lower/Theorem51.lean)

### 6. Turn a promised decider into a finder at constant query cost

In `Lower/MaskedFinder.lean`, let $S$ be the four vertices of the unique rectangle. Masking vertices leaves zero or one rectangle, and the correct decision on mask $s$ is $a_S(s)=\prod_{v\in S}s_v$. Prove this identity on the original vertex set, keeping erased vertices as isolates.

1. For each fixed $s$, let `φₛ` send a surviving query index to itself and every erased edge to `none`. Given a $t$-query XOR decider `A`, use `A.restrictIdx φₛ` and `xorSuccessProbOn_restrictIdx` for an exact $t$-query simulation. Then `QAlg.simToStd` gives a $2t$-query value routine. All mask sectors have the same initial vector and readout. This lets them interfere after uncomputation.
2. Amplify with 168 coherent copies using `powRoutine` and `maj_twelve_le` at 14. The error is at most $\eta=2^{-14}$. Apply a sign to the majority bit and uncompute with `QRoutine.conjFixed`. Select these equal-length routines coherently over masks with `QRoutine.sig`. The resulting finder uses at most $2\cdot168\cdot2t=672t$ value queries. The number of masks only affects the workspace.
3. In each sector the state has distance at most $2\sqrt\eta$ from $(-1)^{a_S(s)}$ times its clean initial state. Use sector orthogonality on the uniform superposition. Apply the Walsh transform to the mask and decode its support into a rectangle. The coefficient at $S$ is $-1/8$, since the parity of the four bits has mean zero and is $+1$ when all four are set. The remaining coordinates factor out. The probability of finding $S$ on *each* positive input is at least $(1/8-1/64)^2=49/4096>1/100$. The pinned library's `Quantum/Records/ZqFourier.lean` supplies character orthogonality at $q=2$.

**Acceptance criterion.** Produce an actual finite-workspace finder with the stated query count and success guarantee. Applying milestone 5 to this value finder gives $1/10\le(1344t+4)\sqrt K\,n^{-19/18}$. This step converts the distributional finding statement into a worst-case decision lower bound while preserving the promise.

### 7. Transport to all graph sizes

In `Lower/Main.lean`, set $n=\lfloor N/2\rfloor$. Embed the hard $n\times n$ instance into the public bipartition, with one isolated vertex for odd $N$. For the graph endpoint, map each unordered query to its cross-edge coordinate or to `none` for known zeros. Prove equality of reads via `padRead`, preservation of the predicate, and restriction of an arbitrary decider with its full query budget.

Once milestone 5 supplies $K\ge1$ and a threshold $n_0$, take $N_0=2\max(n_0,\lceil80\sqrt K\rceil)$. Then $4\le n^{19/18}/(20\sqrt K)$ absorbs the verifier cost, and $n\ge N/3$ gives the XOR endpoint with $C=26880\cdot3^{19/18}\sqrt K$. Record the final constants and the oracle conversions in `four-cycle/PAPER_CORRESPONDENCE.md`.

## Log-free upper bound

Use the shared four-cycle predicate and unordered adjacency read from `Basic.lean`. The upper track can start once these definitions are available. Its public statements in `QuantumQueryProblems.FourCycle.Upper` use error at most $1/3$. [Detailed upper-bound implementation plan](UPPER_BOUND_PLAN.md)

| Proposed declaration | Input domain | Query upper bound |
| --- | --- | --- |
| `detection_upper_rms` | Any promise of simple graphs on $N$ vertices for which $\sum_v d_v^2\le ND^2$ on each four-cycle-free input, with $D\ge1$. Positive inputs may have arbitrary degrees and any number of four-cycles. | $O(N\sqrt D)$ |
| `detection_upper` | All simple graphs on $N$ vertices. | $O(N^{5/4})$ |

For the promise endpoint, take the graph input to have type `{G : SimpleGraph (Fin N) // P G}`. Its oracle reads only the adjacency of `G`. State the moment hypothesis for every member of this subtype satisfying `¬ HasFourCycle G`.

### U1. Encode query histories and prove dual feasibility

In `Upper/Histories.lean`, prove that the shared four-cycle predicate is equivalent to two distinct vertices having two distinct common neighbors. Scan the full adjacency row of $v$ once in a fixed vertex order to obtain its neighborhood $S$. Each choice $u\ne v$ continues by querying $uw$ for $w\in S\setminus\{u\}$ and stops at the second present edge or at exhaustion. A negative input includes every such continuation. A positive input chooses one ordered pair $(v,u)$ with two common neighbors. Label each query node by its history. A row-node label includes $v$ and the answer prefix, and a continuation label also includes the completed row and $u$. This charges the row once for each $v$.

In `Upper/Dual.lean`, assign coefficients $\sqrt{w_{x_e}}$ at visited negative nodes and $1/\sqrt{w_{1-y_e}}$ along the selected positive path. For an opposite-output pair, prove that exactly one shared node has different answers. Agreement through the final positive answer would give two common neighbors in the negative graph. At the first disagreement the two coefficients multiply to one, and all later prefixes differ. Build a library `DualPairOn` by putting the first vector for input $x$ in the sector tagged by its output and the second vector in the sector tagged by its complementary output. Equal-output inner products then vanish, and both orders of an opposite-output pair satisfy the constraint.

### U2. Prove the witness costs

In `Upper/WitnessCosts.lean`, give a row node with $k$ preceding ones the weights $w_0=h(k)=(t+k)(t+k+1)/t$ and $w_1=N$, with $t\ge1$ and $N\ge1$. On a positive row the reciprocals for the ones telescope because $1/h(k)=t(1/(t+k)-1/(t+k+1))$. The zeros contribute at most one, so the whole row costs at most two. With continuation weights $w_0=1$, $w_1=\max(1,|S|)$, the positive continuation costs at most three. Thus $C_1\le5$ with no degree restriction on a positive graph.

On a negative graph $x$ a continuation has at most one present edge, so its cost is at most $2d_v$, including $d_v=0$. Using $h(d)\le4(t+d^2/t)$ bounds the squared norm of its witness by

$$
\sum_e\lVert a_{x,e}\rVert^2\le4N^2t+\frac{4N}{t}\sum_v d_v^2+3N\sum_v d_v .
$$

Take $t=D$ and apply Cauchy–Schwarz to get $\sum_v d_v\le ND$. This gives $C_0\le11N^2D$ uniformly over the negative inputs. Balance the positive and negative vectors by reciprocal scaling to get a `HasDualOn` certificate of cost at most $\sqrt{55}\,N\sqrt D$.

### U3. Extract the algorithm and specialize to all graphs

In `Upper/Main.lean`, apply `exists_algorithm_of_dualPairOn_uniform` to obtain a finite-workspace value-oracle algorithm of error at most $1/16$. The library's extraction bound is $8192(1+c)$ for dual cost $c$. The bounded-error complexity wrapper is `qQueryOn_third_le_of_hasDualOn_uniform`. Use the Boolean oracle simulation for an XOR upper bound of $16384(1+\sqrt{55}\,N\sqrt D)$, with an absolute constant independent of the promise domain. [Algorithm extraction in this library](QuantumQueryProblems/FourCycle/Upper/Main.lean)

For the unrestricted theorem, count unordered pairs of neighbors by their central vertex. In a four-cycle-free graph a pair has at most one common neighbor, hence $\sum_v\binom{d_v}{2}\le\binom N2$ and $\sum_v d_v^2\le2N(N-1)$. Substitute $D=\sqrt{2N}$ to obtain an explicit constant times $N^{5/4}$ for $N\ge1$. The empty graph uses the zero-query decider. Record the promise and total endpoints in XOR and native value models.

## Build and audit both tracks

Add the library configuration above to the parent `lakefile.toml`, apply the other targets' Lean options, and add `FourCycle` to the default targets. Add the problem to the parent README when the endpoints are proved. Restate the two lower-bound and two upper-bound decisions, with their native variants, in `FourCycle/Test/Endpoints.lean`. In the adjacent `Axioms.lean`, audit every new proof module containing declarations and pin each endpoint. Include both drafts in `four-cycle/PAPER_CORRESPONDENCE.md`. Import both tests in `QuantumQueryProblemsChecks.lean` and extend the existing CI loop to run `four-cycle/QuantumQueryProblems/FourCycle/Test/*.lean` directly. The repository permits only `propext`, `Classical.choice`, and `Quot.sound`. [Repository conventions](../README.md)

```sh
lake build FourCycle
lake build
lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/Endpoints.lean
lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/Axioms.lean
```

## Checks performed while planning

The pinned toolchain built a temporary example using the exact Lake configuration above, including an import from the parent source tree and both direct test commands. For the lower bound, Lean probes checked the four-bit Fourier coefficient, the success threshold, and equality of the initial states and readouts across mask sectors after oracle conversion. Exhaustive enumeration for $2\le n\le7$ reproduced the rectangle overlap and assignment counts.

For the upper bound, Lean probes checked the row-weight inequality, its reciprocal telescoping identity, and the signatures of the promise-dual extraction and oracle-conversion theorems. Exhaustive enumeration on four and five vertices checked that all 261,388 opposite-output pairs have exactly one shared query node with different answers. The general history lemma and the complexity endpoints remain proof milestones.
