# A five-eighths upper bound for graph collision

For every known simple graph on $n$ vertices, a quantum algorithm decides whether
an edge has two marked endpoints using $\widetilde O(n^{5/8})$ queries. A query
returns the mark on one vertex. The algorithm is fixed before the marks are given.
The bound counts queries and allows arbitrary finite work space.

For a bipartite graph with side sizes bounded by $X\ge Y\ge1$, the leading term is

$$
T(X,Y) = \max\{\sqrt X, X^{3/8}Y^{1/4}\}.
$$

The logarithms in the rectangular theorem use the size of the ambient vertex type.
Both orientations of the side bounds are allowed. Isolated vertices may lie outside
the two sides. Neither final theorem imposes a promise on the marking.

## Reading the Lean statements

Import `QuantumQueryProblems.GraphCollision`. The public theorems below are in
`QuantumQueryProblems.GraphCollision.Upper`.

| Theorem | What it guarantees |
| --- | --- |
| [`exists_fiveEighths`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Main.lean) | A finite workspace and one algorithm with error at most $1/16$ on **every** input, including the empty graph |
| [`fiveEighths_real`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Main.lean) | $Q_2(G)\le C n^{5/8}(1+\ln(n+1))^{2101}$ |
| [`fiveEighths_xor_real`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Main.lean) | The same bound times two in the XOR model |
| [`fiveEighths_error` and `fiveEighths_high_probability`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Main.lean) | Arbitrary positive error or error $(n+1)^{-a}$ |
| [`exists_rectangular` and `fiveEighths_rectangular`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Rectangular.lean) | An algorithm and the bound $C T(X,Y)(1+\ln(n+1))^{2101}$ |

The [budget calculation](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Public.lean) takes
$C=15\cdot10^6\cdot65536^{700}$. Both this constant and the logarithmic exponent
are loose. They make the statement valid for every input size without an asymptotic
cutoff. The earlier [proof of the 11/17 bound](PAPER_CORRESPONDENCE.md) remains
available under its original theorem names.

## Proof guide

The files in [`Upper/FiveEighths`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/) use the namespace
`Upper.FiveEighths` inside the graph collision development. The formalization
makes several choices that simplify the analysis of the two-volume method.

### From unrestricted inputs to a hereditary promise

On the bipartite double cover the two copies of each vertex share one mark.
The algorithm therefore queries the original oracle without increasing the query
count. In [`SignedIsolation.lean`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/SignedIsolation.lean),
a row is active if it is marked and has a marked neighbor. At one dyadic sampling
rate a row restriction retains exactly one active row with probability at least
$1/8$. Every marked column then has at most one marked row neighbor. This
condition, called `Thin`, survives all further edge deletions.

The weighted signed witness in `Signed.weightedTests` combines these restrictions
with a square root of a logarithm in the cost. In particular, the proof needs
neither a column restriction nor a separate uniqueness assumption on the final
algorithm.

### The two volumes

For each residual graph the algorithm maintains separate caps $U,V$ on the
degrees summed over marked vertices on each side. The caps need to hold on
negative inputs. On a positive input the invariant requires detection or retention
of a colliding edge. The [`Procedure` lemmas](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Procedure.lean)
compose actual finite quantum experiments and account for their errors and
worst-case budgets.

1. [Preprocessing](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Preprocess.lean) cuts the remaining
   edge count to $(XY)^2/t^4$. A partition by degrees lets the two volume caps
   imply separate bounds on the number of marked rows and columns.
2. [Rectangle deletion](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/RectanglesTest.lean) tests overlapping
   families of rectangles and sets aside an exceptional set of rows. It bounds the
   sum of squared codegrees and the tail of large codegrees in the remaining graph.
   The [average-mark test](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Average.lean) charges the sum of
   column mark counts over the lists. Its negative witness selects one valid
   dyadic count per list. Its positive witness uses all count guesses for one
   colliding list. The two selections meet in exactly one block.
3. [A weighted estimator](../../QuantumQueryProblems/GraphCollision/Upper/Estimation.lean)
   finds a second small set of exceptional rows. For a truncated marked sum of
   squares $Z_i$, the proof divides its row by $1+Z_i/F$ to control the second
   moment. The program never needs this input-dependent scale.
   [`exists_exceptionalRows`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Exceptional.lean) proves
   that all retained rows satisfy the hypothesis of the prediction estimator.
4. [Least squares](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Split.lean) predicts marked row-neighbor
   counts at all columns. Low columns reduce the row volume. On a negative input
   a marked high column has true count zero, so a high prediction there consumes
   squared error. Depending on the larger of two tolerances, the algorithm can
   either defer the high columns with a smaller column cap or run the
   [signed adversary test](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Signed.lean) on them.
   The [scale inequalities](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Parameters.lean) work in either
   orientation, so the same side remains the row side throughout the recursion.
5. [`exists_piece`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Piece.lean) combines the experiments.
   [`regular_piece`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Regular.lean) enforces the count and
   neighbor bounds and handles the small parameter cases. Except for the
   exceptional rows, the two child caps are $(U/P^{10},V)$ and $(U,V/P^{10})$.

### Merging and recursion

After $r$ rounds the proof keeps $r+1$ groups indexed by the number $i$ of
reductions of the row cap. If the initial common cap is $M$, the assigned caps
in group $i$ are

$$
\frac{M(2P)^r}{P^{10i}},\qquad
\frac{M(2P)^r}{P^{10(r-i)}}.
$$

Each group merges children of at most two previous groups. The factor $P$ pays for
the degree partition, and subadditivity of volume suffices for merging. Since
$\max(i,r-i)\ge r/2$, one cap becomes small enough for a cover test in logarithmically
many rounds. See [`StepsCaps.lean`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/StepsCaps.lean) and
[`Sides.exists_steps`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Steps.lean).

The two exceptional sets together contain at most $2|A|/P^{400}$ rows.
[`Geometry.lean`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Geometry.lean) proves that the query target
of each recursive call can decrease by a factor $P^{50}$, unless one side is
already small enough for an elementary test. The induction on the row count in
[`Sides.decides_rect`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Recurrence.lean) charges error in
proportion to the number of rows. [`Recursion.lean`](../../QuantumQueryProblems/GraphCollision/Upper/FiveEighths/Recursion.lean)
specializes it to $t=P^{100}T(X,Y)$ with $P=1024(1+\lfloor\log_2(n+1)\rfloor)^3$.
The pre-isolation query bound is $\lceil P^{700}T(X,Y)\rceil$.

## Verification

From the repository root, run

```sh
lake build GraphCollision QuantumQueryProblems.Test.GraphCollisionAxioms
lake env lean --trust=0 QuantumQueryProblems/Test/GraphCollisionAxioms.lean
lake env lean --trust=0 QuantumQueryProblems/Test/GraphCollisionEndpoints.lean
lake env lean --trust=0 QuantumQueryProblems/Test/GraphCollisionExamples.lean
```

The [axiom audit](../../QuantumQueryProblems/Test/GraphCollisionAxioms.lean)
covers every declaration in the graph collision modules. It permits only
`propext`, `Classical.choice`, and `Quot.sound`. The
[statement checks](../../QuantumQueryProblems/Test/GraphCollisionEndpoints.lean)
spell out the algorithm quantifiers, the exponents, the error guarantees, and the
bipartite hypotheses.
