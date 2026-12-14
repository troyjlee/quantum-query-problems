# Surjectivity on lists

This guide follows the working draft *The approximate degree of surjectivity for every range size*. The namespace is `QuantumQueryProblems.Surjectivity`. Import `QuantumQueryProblems.Surjectivity` for all results.

## Statements and scope

An input is a list $x:\operatorname{Fin} N\to\operatorname{Fin} R$. A real polynomial in the $NR$ variables $[x_i=a]$ must approximate the bit that every label occurs. The domain consists of all lists. Its values on other arrays are unrestricted. Write $D$ for the minimum total degree at absolute error $1/3$ and $u=\min(N-R,R)$.

For every $2\le R\le N$, `approxDegree_lower` proves

$$
\frac{R^{2/3}+\sqrt{N}\,u^{1/4}}{2^{46}}\le D.
$$

`polynomial_lower` gives the inequality for each admissible polynomial. `approxDegree_attained` gives a minimizing polynomial for every nonnegative error. `exact_polynomial` gives the elementary upper bound $N$. The matching upper bound and the smaller-error extension are pending.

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

## Verification

```sh
lake build Surjectivity
lake env lean --trust=0 QuantumQueryProblems/Test/SurjectivityEndpoints.lean
lake env lean --trust=0 QuantumQueryProblems/Test/SurjectivityAxioms.lean
```

The endpoint checks expand the list predicate and indicator evaluation. The audit covers each proof module. The default build includes both checks.
