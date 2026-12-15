# Graph collision in $\widetilde O(n^{13/21})$ queries and a tree lower bound

The graph $G$ is known. A query reads the mark of one vertex. The problem
is to decide whether an edge has two marked endpoints. Write $Q(G)$ for
the minimum number of value queries at worst-case error at most $1/3$.
Logarithms are natural.

For **every** graph on $n$ vertices the upper bound is

$$
Q(G) \le C n^{13/21} (1+\ln(n+1))^{14102}.
$$

For **one bipartite graph $G_n$ at each sufficiently large size**, write
$L(n)=\sqrt n\,\exp((1/(8\ln 2)-\delta(n))(\ln\ln n)^2)$, where
$\delta(n)\ge 0$ tends to zero. The lower bounds on that same family are

$$
L(n)\le \mathrm{Adv}^{\pm}(\mathrm{GC}_{G_n}^{\le 1}),
\qquad
L(n)\le Q(\mathrm{GC}_{G_n}^{\le 1})\le Q(G_n).
$$

Here the promise permits at most one edge with both endpoints marked.
The lower bound rules out $O(\sqrt n\,(\ln n)^a)$ for every fixed $a$.
The gain over $\sqrt n$ is still subpolynomial.

## Lean statements

Import `QuantumQueryProblems.GraphCollision` and use the namespace
`QuantumQueryProblems.GraphCollision`. The theorems in this table have
no unproved algorithmic or matrix hypotheses.

| Statement | Lean declaration |
| --- | --- |
| Algorithm with error $1/16$ on every input, including the empty graph | `Upper.exists_thirteenTwentyFirsts` |
| Query bound on every known graph | `Upper.thirteenTwentyFirsts_real` |
| Bipartite algorithm and query bound | `Upper.exists_thirteenTwentyFirsts_rectangular` and `Upper.thirteenTwentyFirsts_rectangular` |
| XOR algorithm and bound with twice the budget | `Upper.thirteenTwentyFirsts_xor` and `Upper.thirteenTwentyFirsts_xor_real` |
| Arbitrary positive error or error $(n+1)^{-a}$ for natural $a$ | `Upper.thirteenTwentyFirsts_error` and `Upper.thirteenTwentyFirsts_high_probability` |
| A bipartite family with $\delta(n)\to0$ | `Lower.TreeGrowth.family_bipartite`, `loss_nonneg` and `loss_tendsto` |
| Signed adversary, promised and unrestricted query bounds on this family | `Lower.TreeGrowth.family_adversary`, `family_asymptotic` and `family_unrestricted` |
| For each $c<1/(8\ln 2)$, the bound with coefficient $c$ for all sufficiently large $n$ | `Lower.TreeGrowth.tree_promise` and `tree_lower` |
| Exclusion of all fixed polylogarithmic factors | `Lower.TreeGrowth.tree_superpolylog` |

The [upper endpoints](../../QuantumQueryProblems/GraphCollision/Upper/ThirteenTwentyFirsts/Public.lean)
give the same bound for bipartite graphs with $n^{13/21}$ replaced by

$$
T(X,Y)=\max\{\sqrt X,\;X^{8/21}Y^{5/21}\}.
$$

The side sizes must fit $X\ge Y\ge1$ in either orientation. Vertices
outside the two sides may be isolated. The logarithm uses the ambient
number of vertices. The [budget proof](../../QuantumQueryProblems/GraphCollision/Upper/ThirteenTwentyFirsts/Main.lean)
takes $C=3\cdot 10^{14}\cdot 65536^{4700}$. The constant and the
logarithmic exponent $3(4100+600)+2=14102$ are loose upper bounds.
For $0<\varepsilon\le1$ amplification costs a factor of at most
$8(1+\ln(1/\varepsilon))$ on the real bound. The inverse polynomial
version uses one extra power of the logarithm.

## Upper bound proof

The files are in [`Upper/ThirteenTwentyFirsts`](../../QuantumQueryProblems/GraphCollision/Upper/ThirteenTwentyFirsts/)
and [`Upper/ActiveVolume`](../../QuantumQueryProblems/GraphCollision/Upper/ActiveVolume/).

1. **Orient each piece freely.** Two signed isolation steps in
   `Matching.lean` reduce the positive inputs to those whose marked edges
   form a matching. This condition survives edge deletions and switching
   sides. The bipartite double cover reuses the mark of each original
   vertex. In `Rectangular.lean` the balanced target $T(n,n)$ equals
   $n^{13/21}$ for $n\ge1$.
2. **Recurse on smaller rectangles.** `Recurrence.lean` and `Shape.lean`
   track the product of the side sizes. For $X\ge Y$ the identity
   $(X^{8/21}Y^{5/21})^{21}=X^3(XY)^5$ lets a recursive call shrink
   either side. Local procedures may set aside exceptional vertices for
   later tests. `NonDense.lean` and `FromBucket.lean` supply the three
   local procedures used by the induction.
3. **Fit the column predictions.** For a column with $K$ marked row
   neighbours and prediction $z$, the cubic identity
   $z^3-K^3-3K^2(z-K)=(z-K)^2(z+2K)$ bounds the error weighted by $K$.
   `CubicFit.lean` uses estimates of a quadratic gradient. A preliminary
   least-squares fit controls the contribution of large codegrees to
   the variance. `CubicEstimator.lean`, `CubicTest.lean` and the two
   `Pruned` procedures turn these bounds into tests with query budgets.
4. **Reduce active volume in dense pieces.** `BucketMethod.lean` tests
   deleted edges, filters marked rows, estimates the remaining quantities
   and fits the next subgraph. In `VolumeLoop.lean` the allowed sum of
   degrees at active marked rows on negative inputs is $2^j t^2$ with
   $j$ halvings left. The final pass at $j=0$ either detects a collision
   or confines it to exceptional original rows. The recursive call on
   those rows uses the original marks.
5. **Pay for the active predicates.** The Lean proof uses a two-level
   signed adversary construction for the sampling step in place of the
   tuple walk in the draft. `SeedAgreement.lean` and `SeedFactor.lean`
   account for agreement of the sampled seeds and the correction from
   conditioning on a particular seed. `ActiveEnumeration.lean` charges
   the support of a row predicate only for sampled marks. The proofs
   track how this support grows across rounds and how buckets combine.
   The resulting algorithm has a fixed query budget and a finite
   workspace chosen before the marks are given.

## Lower bound proof

The [finite tree construction](../../QuantumQueryProblems/GraphCollision/Lower/Tree/)
and the [size and growth estimates](../../QuantumQueryProblems/GraphCollision/Lower/TreeGrowth/)
are separate so that the finite matrix bounds can be used independently.

1. **Build a bipartite graph.** Each point selects $z$ children at
   each of $k$ levels and $d$ terminal labels. Its neighbours are the
   selected paths paired with selected labels. The construction shares
   the choices of a point among all parents at the same level.
   `TreeGrowth/Existence.lean` proves existence of all the required
   sparsity bounds at once. `Sizes.lean` computes the common side size
   $N=z^{300(k+1)(2^{k+1}-1)}$.
2. **Define the two input sets.** `Tree/Hidden.lean` describes negative
   marks using a tree of activation bits. A positive input plants one
   edge and clears conflicting marks at its endpoints. The algorithm
   reads only vertex marks. Hidden bit strings can index the same
   marking several times. `Tree/Promise.lean` pulls back a dual solution
   along this indexing, so the signed adversary bound holds on the
   actual promised markings, even after padding by isolated vertices.
3. **Control the matrix.** `Tree/Physical.lean` stacks one block for
   each planted edge. `Weights.lean` uses a separate cutoff for each
   prefix. Cancellation, removal of deleted subtrees, movement of the
   prefix counts and the direct query term are combined in
   `TreeGrowth/Local.lean`. The norm after masking by any one vertex
   query is at most $16$. The resulting lower bound, including the
   constant for conversion to queries, is
   $\sqrt{N(\ln z/10)^{k+1}}/1000$.
4. **Fit every large size.** `TreeGrowth/Depth.lean` takes
   $k=\lfloor\ln\ln n/(2\ln 2)\rfloor$ and rounds the base $z$
   to fit $2N\le n$. `Gain.lean` compares the gain with the target for
   each fixed coefficient $c<1/(8\ln2)$. The contribution
   $(k+1)\ln(\ln z/10)/2$ gives the leading coefficient $1/(8\ln2)$.
5. **Fix one family.** [`Family.lean`](../../QuantumQueryProblems/GraphCollision/Lower/TreeGrowth/Family.lean)
   nonconstructively chooses a bipartite graph on `Fin n` maximizing
   the promised adversary bound divided by $36$. The padded trees
   witness lower bounds on this maximum. Comparing its logarithm with
   the target defines `loss n` and proves convergence to zero.
   `family_xor` transfers the lower bound to the unrestricted XOR
   model with a factor of two.

## Verification

Run these commands at the repository root with the pinned Lean toolchain.

```sh
lake build GraphCollision QuantumQueryProblems.Test.GraphCollisionAxioms \
  QuantumQueryProblems.Test.GraphCollisionEndpoints QuantumQueryProblems.Test.GraphCollisionExamples
lake env lean --trust=0 QuantumQueryProblems/Test/GraphCollisionAxioms.lean
lake env lean --trust=0 QuantumQueryProblems/Test/GraphCollisionEndpoints.lean
lake env lean --trust=0 QuantumQueryProblems/Test/GraphCollisionExamples.lean
```

The [endpoint tests](../../QuantumQueryProblems/Test/GraphCollisionEndpoints.lean)
restate the quantifiers, powers and oracle guarantees. The
[axiom audit](../../QuantumQueryProblems/Test/GraphCollisionAxioms.lean)
checks every declaration in the graph collision modules and accepts
only `propext`, `Classical.choice` and `Quot.sound`. The
[five-eighths algorithm](FIVE_EIGHTHS.md) and the
[CGKLPZ26 results](PAPER_CORRESPONDENCE.md) remain available under their
original names.
