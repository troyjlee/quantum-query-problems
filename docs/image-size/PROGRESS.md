# Approximate degree of image-size predicates

The [ImageSize library](../../QuantumQueryProblems/ImageSize.lean) studies lists
$x\in[R]^N$. Let $h(x)=R-|\operatorname{im}x|$ count the missing labels.
For a Boolean function $g$, write $D_\varepsilon(g)$ for the minimum total
degree of a real polynomial in the indicators $[x_i=a]$ approximating
$g(h(x))$ to absolute error $\varepsilon$ on every list. There is no constraint
outside valid encodings.

## The classification

[`profile_tight`](../../QuantumQueryProblems/ImageSize/Tight.lean) proves the
two-sided estimate for **every** Boolean profile whenever $2R\le N$ and
$0\le\varepsilon\le1/3$. For positive error put
$k=\min(N,\lfloor\log_3(1/\varepsilon)\rfloor)$, and set $k=N$ at zero error.
For each $t$ with $t+1<R$ and $g(t)\ne g(t+1)$, put $r_t=R-1-t$. Define

$$
S=\max_t\left\{\sqrt{Nk}+\sqrt N\,[r_t\min(t+1+k,r_t)]^{1/4}\right\}.
$$

An empty maximum is zero. In the namespace `QuantumQueryProblems.ImageSize`
the definition is `profileScale N R g (accuracyIndex N ε)`. Lean proves

$$
2^{-347} S \le D_\varepsilon(g) \le 2^{19} S .
$$

The constants are explicit and uniform. The lower bound uses the actual
degree in the [list model](../../QuantumQueryProblems/ImageSize/Basic.lean).
The theorem has no conditional lower-bound hypothesis. The
[endpoint tests](../../QuantumQueryProblems/Test/ImageSizeEndpoints.lean)
expand both the indicator representation and the formula for $S$.

## Consequences for thresholds

[`threshold_all_errors`](../../QuantumQueryProblems/ImageSize/Tight.lean) specializes
the formula to $g(h)=[h\le t]$ with $t+1<R$. Only the specified change contributes.

* At error $1/3$ and $2(t+1)\le R$, [`threshold_first_half`](../../QuantumQueryProblems/ImageSize/Regimes.lean)
  gives degree $\Theta(\sqrt N\,[R(t+1)]^{1/4})$.
* For $N=2R$, $R\ge16$ and $t=\lfloor\sqrt R\rfloor$,
  [`sqrt_threshold_tight`](../../QuantumQueryProblems/ImageSize/Regimes.lean)
  gives $2^{-346}R^{7/8}\le D_{1/3}(g)\le 2^{18}R^{7/8}$.
  The [worked example](SQRT_THRESHOLD.md) also describes a direct choice
  of parameters for this special case.
* When $t\le k$, [`threshold_tight`](../../QuantumQueryProblems/ImageSize/Threshold.lean)
  gives better explicit constants by restriction to surjectivity. Its scale
  is $\sqrt N\,((R+1+k)k)^{1/4}$.

## Upper bound

[`profile_upper_bound`](../../QuantumQueryProblems/ImageSize/Profile.lean)
works for $N>0$ without the restriction $2R\le N$. Profiles with no changes
have degree zero by `degree_zero`. Split the profile into a constant and
two corrections, one supported on few missing labels and one on few
present labels. [`Upper.layer`](../../QuantumQueryProblems/ImageSize/Upper/Layer.lean)
isolates a single index on a geometric grid by multiplying a polynomial by
its coefficient reversal and a power. [Random masks](../../QuantumQueryProblems/ImageSize/Upper/Masks.lean)
implement powers of the grid variable through surjectivity approximants.

## Lower bound

1. [`Lower.constant_dual_obstruction`](../../QuantumQueryProblems/ImageSize/Lower/Constant.lean)
   reduces error $1/3$ to $1/10000$ with degree factor $3^{16}$. The
   [reduction to counts](../../QuantumQueryProblems/ImageSize/Counts.lean),
   [signed laws](../../QuantumQueryProblems/ImageSize/Lower/Laws.lean),
   [orthogonality](../../QuantumQueryProblems/ImageSize/Lower/Orthogonality.lean)
   and [layer bounds](../../QuantumQueryProblems/ImageSize/Lower/LayerBounds.lean)
   yield polynomials $P_i$ of degree at most $\lfloor 3^{16}D_{1/3}(g)/(b+1)\rfloor$.
   Their suprema on $[0,1/64]$ are bounded by $2\cdot66^i/\sqrt{\binom mi}$.
   One family must satisfy the dual inequalities for every admissible node set.
2. [`Lower.coeff_interval`](../../QuantumQueryProblems/ImageSize/Lower/Taylor.lean)
   bounds the $j$th coefficient of a degree-$d$ polynomial bounded by $M$
   on the interval by $M(1152d^2/j^2)^j$ for $j>0$. The geometric sum in
   [`Lower.finite_lower`](../../QuantumQueryProblems/ImageSize/Lower/Finite.lean)
   eliminates the unknown polynomials. For a proposed degree $D$, set
   $d=\lfloor3^{16}D/(b+1)\rfloor$. If $1152d^2h/(mq^2)\le\rho<1$ at
   each node, the Taylor cost is at most $2\cdot132^c\rho^q/(1-\rho)$.
   Here $c$ denotes the shifted center, called `k` in the lower-bound modules.
3. When $2^{50}(c+1)\le m$, [`Lower.correction_weighted`](../../QuantumQueryProblems/ImageSize/Lower/Correction.lean)
   bounds the other error at node $h$ by
   $10^{-3}\exp((h-c)^2/(1024(c+1)))$. The proof squares the signed binomial
   recurrence and sums the low orders using the exponential series. The high
   orders have ratio at most $1/256$.
4. [`Lower.exists_weighted_nodes`](../../QuantumQueryProblems/ImageSize/Lower/WeightedNodes.lean)
   gives correlation at least $1/4$ with **any** Boolean profile changing at
   $c$. The symmetric [nodes](../../QuantumQueryProblems/ImageSize/Lower/Nodes.lean)
   have absolute mass at most $3$ and mass at most $8$ even after weighting
   by that exponential. At $c=0$ the two nodes are $0,1$.
   [`Lower.profile_from_nodes`](../../QuantumQueryProblems/ImageSize/Lower/Separation.lean)
   sets $\rho=2^{-540}$. The combined error is at most $11/1000<1/4$.
5. For $r_t\ge2^{60}$ choose $m=\lfloor r_t/1024\rfloor$,
   $c=\min(t,\lfloor m/2^{50}\rfloor-1)$, and fix $t-c$ labels absent.
   [`Lower.block_parameters`](../../QuantumQueryProblems/ImageSize/Lower/Parameters.lean)
   takes $b=\lfloor\sqrt{N/\sqrt{m(c+1)}}\rfloor$. A two-label
   [restriction](../../QuantumQueryProblems/ImageSize/Restrictions.lean)
   handles smaller $r_t$. [`Lower.constant_lower`](../../QuantumQueryProblems/ImageSize/Lower/General.lean)
   proves the constant-error cost of each change. Finally
   [`lower_from_constant`](../../QuantumQueryProblems/ImageSize/Transfer.lean)
   transfers it to every smaller error by finding either a nearby change or
   a surjectivity restriction.

## Verification

```sh
lake build ImageSize QuantumQueryProblems.Test.ImageSizeAxioms QuantumQueryProblems.Test.ImageSizeEndpoints
lake env lean --trust=0 QuantumQueryProblems/Test/ImageSizeAxioms.lean
lake env lean --trust=0 QuantumQueryProblems/Test/ImageSizeEndpoints.lean
```

The [axiom audit](../../QuantumQueryProblems/Test/ImageSizeAxioms.lean) checks every
declaration in the implementation modules, with the public results pinned by name.
