# Approximate degree of k-distinctness

Given a list $x\colon [n]\to[R]$, does some value occur at least $k$ times?
The decision problem allows **every list**, including lists with several collisions
or with a value occurring more than $k$ times.

For fixed $k\ge 3$ and fixed signed error $0<\varepsilon<1$, uniformly for $R\ge n\ge k$,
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
specializes the same argument to four thresholds.

| $k$ | $\beta_k$ | Lower bound | Two-sided bound |
| --- | --- | --- | --- |
| 3 | $5/7$ | `three_distinctness_lower` | `three_distinctness_tight` |
| 4 | $11/15$ | `four_distinctness_lower` | `four_distinctness_tight` |
| 5 | $23/31$ | `five_distinctness_lower` | `five_distinctness_tight` |
| 6 | $47/63$ | `six_distinctness_lower` | `six_distinctness_tight` |

## How the lower bound works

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
