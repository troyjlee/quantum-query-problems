# A parameter choice for the square-root threshold

[`sqrt_threshold_tight`](../../QuantumQueryProblems/ImageSize/Regimes.lean)
proves both bounds in Lean as consequences of the general profile theorem.
The calculation below gives an alternative paper proof of the lower bound
directly from [`Lower.finite_lower`](../../QuantumQueryProblems/ImageSize/Lower/Finite.lean).
It illustrates a simpler choice of center specific to this threshold.

Suppose $N=2R$, $t=\lfloor\sqrt R\rfloor$ and $g(h)=[h\le t]$ for the number
$h$ of missing labels. We derive $D_{1/3}(g)=\Omega(R^{7/8})$ for large $R$.
Two simplifications are useful. We move the change to a sufficiently small
multiple of $\sqrt m$ by fixing some labels absent. The correction costs
then form geometric sums uniformly at every node. Symmetry gives the
correlation with the threshold exactly.

## Parameters

Use the following integers, with $k$ the center of the nodes.

$$
m=\lfloor R/1024\rfloor,\quad u=\left\lfloor\sqrt m/2^{25}\right\rfloor,
\quad k=u-1,\quad a=t-k,\quad l=R-m-a-1,\quad L=512m.
$$

For sufficiently large $R$, $k\ge1$, $a,l\ge0$, $L+l<N$ and $m\ge 2^{50}u^2$.
The shifted function $g(a+h)$ is exactly $[h\le k]$. Put

$$
b=\lfloor (m/u)^{1/4}\rfloor,\quad K=528b,\quad \lambda=1/(132b),
\quad D=\lfloor 2^{-325}b\sqrt{mu}\rfloor.
$$

The real parameter called `t` in `finite_lower` is $\lambda$. We have
$132\lambda b=1$, $\lambda K=4$, and $64m\lambda\ge40$, giving the size
condition $448m\lambda\le L\lambda-40$. Since $b^2\sqrt{mu}\le m$,
$3^{16}DK\le 2^{26-325}\cdot528m\le L$.
Also $D=\Theta(m^{3/4}u^{1/4})=\Theta(R^{7/8})$.

## Nodes and weights

Take $J=\lfloor k/2\rfloor$, $s=\lfloor k/64\rfloor$, $q=2s+2$ and

$$
\mathcal H = k+\{0,-1,1\}\ \cup\ \{k\pm32j:1\le j\le s\}.
$$

There are $q+1$ nodes. All are between $J$ and $2u\le m$, so
$q\le m-J+1$. We have $q\ge u/32$. Let $w_x$ denote
`dualWeight` at node $k+x$. For
$P(y)=y(y^2-1)\prod_{j=1}^s(y^2-32^2j^2)$ the definition gives
$w_x=P'(0)/P'(x)$. Hence $w_0=1$ and $w_x=w_{-x}$.
The weights sum to zero by the already formalized annihilation of constants.
It follows immediately that

$$
\sum_{k+x\in\mathcal H} w_x g(a+k+x)=\frac12.
$$

For $1\le j\le s$, cancellation of the paired factors gives

$$
|w_{32j}|=\frac{1}{32^2j^2-1}\frac{(s!)^2}{(s-j)!(s+j)!}
\le \frac{1}{1023j^2}.
$$

Indeed, $\prod_{i\ne j,\,1\le i\le s}|j^2-i^2|=(s-j)!(s+j)!/(2j^2)$,
and $(s!)^2\le(s-j)!(s+j)!$ by termwise comparison.
The two tails have total absolute mass below $4/1023$ using
$1/j^2\le1/(j-1)-1/j$ for $j\ge2$. Since the weights sum to zero and the
two unit offsets have equal weights, the full absolute mass is below $3$.

## Uniform error bound

Fix a node $h$. Write $v_j=66^j/\sqrt{\binom{m-h+j}{j}}$ for $0\le j\le h$.
Thus $v_0=1$. For $j<h$,

$$
\frac{v_{j+1}}{v_j}=66\sqrt{\frac{j+1}{m-h+j+1}}
\le 132\sqrt{u/m}\le 2^{-17}.
$$

For $0\le j<J$, the generalized binomial recurrence gives

$$
\left|\binom{h-k}{j+1}\right|v_{j+1}
=\frac{66|h-k-j|}{\sqrt{(j+1)(m-h+j+1)}}
 \left|\binom{h-k}{j}\right|v_j
\le 2^{-16}\left|\binom{h-k}{j}\right|v_j.
$$

Here $|h-k-j|\le3u$ and $m-h\ge m/2$. This identity also holds when
the binomial coefficient vanishes. The low orders, including order zero,
sum to less than $2$. For the high orders $J+1\ge u/2$, so
$2^{k+h}\sum_{j=J+1}^h v_j\le 2^{3u+1-17u/2}<1$.
Consequently [`correctionBudget`](../../QuantumQueryProblems/ImageSize/Lower/LayerBounds.lean)
is less than $3/5000$ at every node.

Finally let $d=\lfloor 3^{16}D/(b+1)\rfloor\le 2^{-299}\sqrt{mu}$.
Using $q\ge u/32$ and $h\le2u$ gives

$$
\frac{1152d^2h}{mq^2}\le 2^{-576}\le \rho=2^{-540}.
$$

The Taylor cost is at most $2\cdot132^k\rho^q/(1-\rho)\le 4\cdot2^{8k-16u}<1/1000$.
The combined cost, summed with absolute weights, is therefore below
$3(3/5000+1/1000)<1/2$. This is the strict inequality required by
`finite_lower`, proving $D<D_{1/3}(g)$.
