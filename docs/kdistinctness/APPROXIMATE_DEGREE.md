# Approximate degree of k-distinctness

Given a list $x\colon [n]\to[R]$, does some value occur at least $k$ times?
The decision problem allows **every list**, including lists with several collisions
or with a value occurring more than $k$ times.

For fixed $k\ge 2$ and fixed signed error $0<\varepsilon<1$, uniformly for $R\ge n\ge k$,
the formalization proves

$$
\operatorname{deg}_{\varepsilon}(k,n,R)
  = \Theta_{k,\varepsilon}(n^{\beta_k}),
\qquad
\beta_k = 1-\frac{2^{k-2}}{2^k-1}
        = \frac{3\cdot 2^{k-2}-1}{2^k-1}.
$$

The polynomial has real coefficients and variables $X_{i,a}=[x(i)=a]$.
The target is $+1$ if every multiplicity is below $k$ and $-1$ otherwise.
The error bound is pointwise on all lists. There is no symmetry, multilinearity
or additional range hypothesis on the approximant. The lower bound also holds
at error zero.

## Lean statements

```lean
import QuantumQueryProblems.KDistinctness

open QuantumQueryProblems.KDistinctness.ApproxDegree

#check k_distinctness_lower
#check k_distinctness_tight
#check two_distinctness_tight
#check two_distinctness_capped
#check two_distinctness_gap
#check degree_lower
#check qQuery_tight
```

The [lower bound](../../QuantumQueryProblems/KDistinctness/ApproxDegree/Lower.lean)
can be imported on its own with `import QuantumQueryProblems.KDistinctness.ApproxDegree.Lower`.
This part of the proof uses only Mathlib and the polynomial modules in this folder.

| Statement | What Lean checks |
| --- | --- |
| `k_distinctness_lower` | Every approximating `MvPolynomial` has total degree at least $c n^{\beta_k}$ for one $c>0$ independent of $n,R$. |
| `approxDegreeK_attained`, `k_distinctness_approxDegree` | A polynomial attains the minimum `approxDegreeK k n R ε`, and the minimum satisfies the lower bound. |
| `k_distinctness_dual` | Below the bound, there is a witness on lists of $\ell_1$ norm one, correlation greater than $\varepsilon$, and zero inner product with every polynomial up to the specified degree. |
| `k_distinctness_tight` | A single pair of positive constants bounds the minimum degree from below and above. |
| `degree_lower` | In the Boolean convention, every polynomial approximating `kdFun k` with error $0\le\delta<1/2$ has degree at least `lowerConst k (2 * δ)` times $n^{\beta_k}$. |
| `queries_lower`, `qQuery_tight` | A value-query algorithm for total decision needs at least half the Boolean degree bound. At error $1/3$ the query bound is tight up to a factor depending only on $k$. |

[Instances.lean](../../QuantumQueryProblems/KDistinctness/ApproxDegree/Instances.lean)
gives the following five specializations.

| $k$ | $\beta_k$ | Lower bound | Two-sided bound |
| --- | --- | --- | --- |
| 2 | $2/3$ | `two_distinctness_lower` | `two_distinctness_tight` |
| 3 | $5/7$ | `three_distinctness_lower` | `three_distinctness_tight` |
| 4 | $11/15$ | `four_distinctness_lower` | `four_distinctness_tight` |
| 5 | $23/31$ | `five_distinctness_lower` | `five_distinctness_tight` |
| 6 | $47/63$ | `six_distinctness_lower` | `six_distinctness_tight` |

## How the lower bound works

### Element distinctness ($k=2$)

Let $p$ be a degree-$d$ polynomial in the indicators. Assume $|p|\le M$ with
$M>0$ on lists in which each label occurs at most $B$ times, where $B\ge2$.
Write $U$ and $V$ for its uniform means on injective lists and lists with a
single equal pair, respectively. We will bound $\Delta=|V-U|$.

Take $m=\lfloor n/8\rfloor$ counts $x_i$
with $\sum_i x_i\le n$ and fill the remaining positions with fresh singletons.
Averaging over positions and label names gives a polynomial $f$ of degree at
most $d$ in the counts. [Singleton.lean](../../QuantumQueryProblems/KDistinctness/ApproxDegree/Singleton.lean)
proves this by expressing the average of each monomial in terms of power sums.
For $j>0$ the completed counts $a$ satisfy $\sum_\ell a_\ell^j=n+\sum_i(x_i^j-x_i)$.
Only positive counts need labels, so the construction works even for $R=n$.

[PairAverages.lean](../../QuantumQueryProblems/KDistinctness/ApproxDegree/PairAverages.lean)
counts the equal pairs as $t=\sum_\ell\binom{a_\ell}{2}$. For $t=0$ or $1$,
all counts are at most two and their positive power sums are $n+t(2^j-2)$.
Permuting positions and labels preserves each uniform mean. These facts
identify the two values of $f$ with $U$ and $V$, even for an asymmetric $p$.

For each count independently, draw $Y\sim\mathrm{Bin}(b,z)$ and set $X=Y+1$ with
probability $1/(Y+1)$, and $X=0$ otherwise. Then $\mathbb E(X^{j+1})=\mathbb E((Y+1)^j)$,
so $P(z)=\mathbb E f(X_1,\ldots,X_m)$ has degree at most $d$. At $z=0$ all counts
equal one. To first order, one count can become zero or two. A zero is replaced by a singleton, leaving the
average at $U$. A two changes it to $V$. The theorem `iid_pair_deriv` in
[PairLaw.lean](../../QuantumQueryProblems/KDistinctness/ApproxDegree/PairLaw.lean)
gives the exact identity

$$
P'(0)=\frac{mb}{2}(V-U).
$$

If $4d(b+1)\le n$ and $b+1\le B$, [PairEstimate.lean](../../QuantumQueryProblems/KDistinctness/ApproxDegree/PairEstimate.lean)
uses finite differences and an exponential moment estimate to show
$|P(z)|\le 2M$ on $[0,1]$, including the contribution from samples of total
size greater than $n$. Markov's inequality gives $mb\Delta\le 8Md^2$.

[PairReduction.lean](../../QuantumQueryProblems/KDistinctness/ApproxDegree/PairReduction.lean)
takes $b=\min\{B-1,\lfloor n^{1/3}\rfloor\}$. Every count is at most $B$.
The finite differences at $x$ use only vectors $y\le x$ coordinatewise, so
the bound on $p$ is used only within the promise. Combining the slope
estimate with the case $4d(b+1)>n$ yields `two_distinctness_gap` for every $R\ge n\ge2$.

$$
d\ge\frac{\sqrt{\Delta/M}}{16}\min\{n^{2/3},\sqrt{nB}\}.
$$

For signed error $\varepsilon<1$ we have $M=1+\varepsilon$ and
$\Delta\ge2(1-\varepsilon)$. Thus $\Delta/M\ge1-\varepsilon$, giving
`two_distinctness_capped` with prefactor $\sqrt{1-\varepsilon}/16$.
Taking $B=n$ gives the unrestricted lower bound.

### Thresholds $k\ge3$

1. **Average over positions.** `Symmetry` and `Lists` turn a degree-$d$ approximant into
   a polynomial of degree at most $d$ in $m=\lfloor n/2\rfloor$ counts whose sum is at
   most $m$. The remaining $n-m$ labels each occur once or twice. This padding preserves
   the answer for $k\ge 3$ and uses only $n$ labels.
2. **Vary the distribution of one count.** `Interpolation` and `Transport` split the
   signed weights on a quadratic grid into positive measures with matching moments.
   `Binomial`, `Kernels`, `Layers`, `Weights` and `Chain` combine $s=k-2$ such layers.
   `law` in `Multiplicity` produces a family indexed by $z\in[0,1]$. Its $j$th moment has
   degree at most $j$ in $z$. At zero all counts are below $k$, and near zero the chance
   of reaching $k$ grows fast enough to change the answer on the list.
3. **Apply a univariate degree bound.** By `Moments`, independently averaging the $m$
   counts gives a polynomial in $z$ of degree at most $d$. Finite differences and an
   exponential moment bound control the contribution from count vectors whose sum
   exceeds $m$. The Chebyshev estimate in `Degree` then gives $1\le 16d^2z$ when
   the answer changes by the amount in `Lists`, theorem `threshold_lower`.
4. **Choose the scale.** In `Scale`, put $v=3\cdot2^s-1$ and $u=v+2^s$. For the
   largest power of two $q$ with $q^u\le m$, the degree scale is $D=q^v$.
   Taking $z$ proportional to $D^{-2}$ forces $d=\Omega_k(D)$, hence the exponent
   $v/u=\beta_k$. The proof handles small sizes separately.
5. **Extend the error range.** `Lower` halves the approximant and iterates
   $t\mapsto(3t-t^3)/2$ to reach signed error $1/3$. The degree cost is included
   in `lowerConst`. `Separation` yields the dual witness by separating the closed
   error ball from the low-degree subspace on the original list space.

## Matching upper bound and Boolean convention

[The upper bound](../../QuantumQueryProblems/KDistinctness/ApproxDegree/Tight.lean)
uses the existing total decision algorithm `Upper.theorem_8_fin`. Its acceptance
polynomial has degree at most twice the number of queries. The map $p\mapsto1-2p$
converts the collision bit to our sign and doubles the error. With $2r$ repetitions,
`k_distinctness_upper_polynomial` gives signed error at most $2(8/9)^r$ and degree
at most `4 * r * totalBudget k n` for any alphabet.

[Decision.lean](../../QuantumQueryProblems/KDistinctness/ApproxDegree/Decision.lean)
renames the indicator variables to handle arbitrary finite index and alphabet types.
The lower bound on the Boolean acceptance polynomial gives the value-query lower
bound for total decision, including $R=n$. The
[unique-collision search bounds](PAPER_CORRESPONDENCE.md) have their own promise
and alphabet assumptions.

## Checking the statements and proofs

```sh
lake build KDistinctness
lake env lean --trust=0 QuantumQueryProblems/Test/KDistinctnessEndpoints.lean
lake env lean --trust=0 QuantumQueryProblems/Test/KDistinctnessAxioms.lean
lake env leanchecker --verbose QuantumQueryProblems.KDistinctness.ApproxDegree
```
