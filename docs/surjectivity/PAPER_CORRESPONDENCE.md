# Surjectivity on lists

This guide follows the working draft *The approximate degree of surjectivity for every range size*. The namespace is `QuantumQueryProblems.Surjectivity`. Import `QuantumQueryProblems.Surjectivity` for all results.

## Statements and scope

An input is a list $x:\operatorname{Fin} N\to\operatorname{Fin} R$. A real polynomial in the $NR$ variables $[x_i=a]$ must approximate the bit that every label occurs. The domain consists of all lists. Its values on other arrays are unrestricted. Write $D$ for the minimum total degree at absolute error $1/3$ and $u=\min(N-R,R)$.

For every $2\le R\le N$, [`approxDegree_tight`](../../QuantumQueryProblems/Surjectivity/Tight.lean) proves

$$
\frac{R^{2/3}+\sqrt{N}\,u^{1/4}}{2^{46}}\le D
\le 2^{11}\left(R^{2/3}+\sqrt{N}\,u^{1/4}\right).
$$

`polynomial_lower` gives the inequality for each admissible polynomial. `polynomial_upper` gives a polynomial meeting the upper bound. `approxDegree_attained` gives a minimizing polynomial for every nonnegative error. The main theorem concerns Boolean error $1/3$. The dependence on smaller errors in Sections 7–8 remains open in this formalization.

[Regimes](../../QuantumQueryProblems/Surjectivity/Regimes.lean) gives the following consequences. In each row Lean proves that $D$ is between $2^{-47}$ and $2^{12}$ times the stated scale.

| Theorem | Conditions | Scale |
| --- | --- | --- |
| `small_alphabet` | $2\le R$, $2R\le N$ | $\sqrt N R^{1/4}$ |
| `near_square` | $2\le R\le N\le 2R$, $N-R\le N^{2/3}$ | $N^{2/3}$ |
| `intermediate_range` | $N\ge64$, $R=N-\lfloor N^{5/6}\rfloor$ | $N^{17/24}$ |

## Lower bound, Sections 1–4

| Step | Lean file and result |
| --- | --- |
| List model and minimum | [Basic](../../QuantumQueryProblems/Surjectivity/Basic.lean) defines `surjFun`, `approxDegree` and `scale`. `represents` converts a degree certificate to an actual polynomial. |
| Elementary cases | [Restrictions](../../QuantumQueryProblems/Surjectivity/Restrictions.lean) proves `square_lower`, `element_lower` and `or_lower`. The last two cover small $u$ and the region $(N-R)^3<N^2$. |
| Count simplex | [Counts](../../QuantumQueryProblems/Surjectivity/Lower/Counts.lean) leaves one padding label. [Amplify](../../QuantumQueryProblems/Surjectivity/Lower/Amplify.lean) reduces the error with a degree factor $3^{14}$. |
| Compression | [PairedDeletion](../../QuantumQueryProblems/Surjectivity/Lower/PairedDeletion.lean) uses the sum and product of the two retention probabilities to bound their power sums. [Mixture](../../QuantumQueryProblems/Surjectivity/Lower/Mixture.lean) proves `experiment_poly` of degree at most $\lfloor d/(b+1)\rfloor$. |
| Overflow | [Overflow](../../QuantumQueryProblems/Surjectivity/Lower/Overflow.lean) handles the conditional deletion experiment. [Tails](../../QuantumQueryProblems/Surjectivity/Lower/Tails.lean) handles the remaining large totals. [Separation](../../QuantumQueryProblems/Surjectivity/Lower/Separation.lean) applies the endpoint inequality. |
| Numerical conditions | [Laws](../../QuantumQueryProblems/Surjectivity/Lower/Laws.lean) and [Window](../../QuantumQueryProblems/Surjectivity/Lower/Window.lean) supply the moment and deletion bounds for [Finite](../../QuantumQueryProblems/Surjectivity/Lower/Finite.lean). |
| Count laws | [Grid](../../QuantumQueryProblems/Surjectivity/Lower/Grid.lean) proves `exists_count_laws` for $b\ge1$, $t>0$, $132tb\le1$. |
| Choosing parameters | [Parameters](../../QuantumQueryProblems/Surjectivity/Lower/Parameters.lean) reduces the proof to integer inequalities. [Scale](../../QuantumQueryProblems/Surjectivity/Lower/Scale.lean) balances them. [Main](../../QuantumQueryProblems/Surjectivity/Lower/Main.lean) includes the boundary cases. |

### Differences in the proof

The count laws use the existing KDistinctness interpolation theorem `transport` with parameters $3,11,b$ and rate $2t$. [Correction](../../QuantumQueryProblems/Surjectivity/Lower/Correction.lean) replaces a mass at $x\ge3$ with two kernels. One puts weights $2/((x-1)(x-2))$ and $2/(x-1)$ at $x$ and $1$. The other puts weight $2/(x-2)$ at $2$. They have equal mass and first moment. Applying their difference to $(X-1)(X-2)f$ gives $2f(x)$, so the correction preserves the required moment identities. [CorrectionBounds](../../QuantumQueryProblems/Surjectivity/Lower/CorrectionBounds.lean) controls the normalization. The second law misses a label with probability at least $1/16$ and both laws have $\mathbb E[X^2 e^{2tX}]\le128$.

There are two uses of extrapolation. The first controls the polynomial when the retained labels overflow the available space. After averaging both branches, the second starts from the smaller simplex of active counts. Neither step assumes the original polynomial is bounded outside valid inputs.

For $u\ge 2^{40}$ and $N^2\le (N-R)^3$, Lean uses $\lfloor u/2^{30}\rfloor$ active labels, cutoff $\lfloor N/1024\rfloor$, and $t=1/(132b)$. Two integer square roots give $b^4u\le N^2\le(b+1)^4u$. The resulting bound $N^2u\le(2^{45}D)^4$ combines with the elementary restrictions. The constants allow slack for rounding.

## Upper bound, Sections 5–6

[Chebyshev](../../QuantumQueryProblems/Surjectivity/Upper/Chebyshev.lean) uses Mathlib's Chebyshev polynomial $T_d$. [Zeros](../../QuantumQueryProblems/Surjectivity/Upper/Zeros.lean) and [Filter](../../QuantumQueryProblems/Surjectivity/Upper/Filter.lean) prove `integer_filter`. The result is a polynomial equal to one at zero, bounded by $e^{-M}$ at each integer from $1$ to $N$, of degree at most $9\sqrt{NM}$.

[SubsetSum](../../QuantumQueryProblems/Surjectivity/Upper/SubsetSum.lean) and [SubsetDegree](../../QuantumQueryProblems/Surjectivity/Upper/SubsetDegree.lean) use a sum over label subsets. For a label of multiplicity $a$ the weights in [Weights](../../QuantumQueryProblems/Surjectivity/Upper/Weights.lean) are $-t$ for small alphabets and $t(a-1)$ for large ones. A missing label contributes a factor $1-t$ in either case. For large alphabets this cancellation bounds the full error by $e^{-M+t(N-R)}$. For small alphabets the bound is $e^{-M+tR}$.

[Outer](../../QuantumQueryProblems/Surjectivity/Upper/Outer.lean) combines the resulting approximations to powers. [Finite](../../QuantumQueryProblems/Surjectivity/Upper/Finite.lean) uses $M=48k$ and, only in the large-alphabet case, a cutoff $J=\lceil128(N/k+k)\rceil$. [Main](../../QuantumQueryProblems/Surjectivity/Upper/Main.lean) takes $k=\lceil\sqrt R\rceil$ for $2R\le N$ and $k=\lceil\max(N^{1/3},\sqrt{N-R})\rceil$ otherwise.

### Differences in the proof

- The inner filter uses one bounded Chebyshev factor per initial zero. For $1\le i\le\min(M,N)$ set $d_i=\lceil 2\sqrt{N/i}\rceil$ and choose $c_i$ so $1-c_i i=\cos(\pi/(2d_i))$. The factor $T_{d_i}(1-c_i x)$ vanishes at $i$. Its absolute value is at most one throughout the grid. If $M\le N$, a single normalized Chebyshev polynomial raised to the power $M$ controls the tail. The sum of the degrees telescopes using the increments of the square root.
- The subset sum uses an integer offset. When a label is absent, both subsets in the recurrence have the same offset. Combining them before taking absolute values accounts for the cancellation. Doubling the absolute weights in a second product expansion bounds the discarded tail by $2^{-J}e^{4tN}$.
- The outer polynomial uses $A=1+8/k^2$ and $y=A^{-h}$ for $h$ missing labels. Its value is $T_k(Ay)/T_k(A)$. The denominator is at least nine. The sample at index $j$ uses $t=1-A^{-j}$. The recurrence approximates $y^j T_m(Ay)$ for $j+m\le k$ directly, with error amplification at most $20^m$. Every step only adds and rescales the sample polynomials, preserving their degree bound.

## Verification

```sh
lake build Surjectivity
lake env lean --trust=0 QuantumQueryProblems/Test/SurjectivityEndpoints.lean
lake env lean --trust=0 QuantumQueryProblems/Test/SurjectivityAxioms.lean
```

The endpoint checks expand the list predicate and indicator evaluation. The audit covers each proof module. The default build includes both checks.
