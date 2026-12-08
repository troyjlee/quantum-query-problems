# Collision: correspondence with the papers

This document maps the `Collision` library target to the papers it formalizes:

- **[Kut]** S. Kutin, *Quantum lower bound for the collision problem with small range*, Theory of
  Computing 1 (2005) 29–36, [doi:10.4086/toc.2005.v001a002](https://doi.org/10.4086/toc.2005.v001a002).
  Theorem 1.1 for two-to-one inputs (`r = 2`), Theorem 2.1 (Paturi) in two special cases,
  Lemma 2.2 and Section 3.
- **[BHT]** G. Brassard, P. Høyer and A. Tapp, *Quantum cryptanalysis of hash and claw-free
  functions*, LATIN 1998, LNCS 1380, [doi:10.1007/BFb0054319](https://doi.org/10.1007/BFb0054319);
  preprint *Quantum algorithm for the collision problem*,
  [arXiv:quant-ph/9705002](https://arxiv.org/abs/quant-ph/9705002). The
  `O(n^{1/3})` upper bound.
- **[BBCMW]** R. Beals, H. Buhrman, R. Cleve, M. Mosca and R. de Wolf, *Quantum lower bounds by
  polynomials*, J. ACM 48 (2001). The polynomial method, in the library's one-hot form with
  Aaronson's variables `δ_{i,j}` ([Kut], §2.1).

Each row is classed as one of:

- **As in the paper:** same statement, same argument.
- **Explicit constant:** the paper's unspecified constant is a number.
- **Change of statement:** the statement differs from the paper's; the difference is explained.
- **Change of proof:** the statement follows the paper, the argument does not.

Unqualified Lean names are in `QuantumQueryProblems.Collision`, in the modules under
[`QuantumQueryProblems/Collision/`](../../QuantumQueryProblems/Collision/). Names from the
`QuantumQueryComplexity` library are written without the `QuantumQueryComplexity.` prefix. The
library ([github.com/troyjlee/quantum-query-complexity](https://github.com/troyjlee/quantum-query-complexity))
is pinned at `194b3f5`, which includes pull request #15 (it added the one-hot polynomial method,
Markov's and Bernstein's inequalities, the integer-grid lemmas and block arc systems for promise
problems for this formalization). The plan is [`PLAN.md`](PLAN.md).

## The problem

An input is `x : ι → σ` with `n = |ι|` positions over an alphabet `σ`, read through the library's
value oracle (`oracleMap`). It is promised to be one-to-one or two-to-one: `Promise ι σ`, the
subtype of `ι → σ` cut out by `Function.Injective x ∨ IsTwoToOne x`, observed through
`Subtype.val`. `IsTwoToOne x` says that every value of `x` is taken by exactly two positions, and
`collFun` is `true` on the two-to-one inputs. With no position the single input is both; for
`n ≥ 1` the classes are disjoint (`not_isTwoToOne_of_injective`).

## Endpoints

| Statement | Lean | Class |
| --- | --- | --- |
| [Kut] Theorem 1.1, `r = 2`, degree form: an approximating polynomial for collision has degree `Ω(n^{1/3})` when `\|σ\| ≥ n` | `degree_lower`: `n` even, `n ≤ \|σ\|`, `p` with values in `[0, 1]` at every input, `≤ 1/3` on injective and `≥ 2/3` on two-to-one inputs ⟹ `n ≤ 10⁶ d³` | Explicit constant |
| [Kut] Theorem 1.1, `r = 2`: `Q₂(Coll) = Ω(n^{1/3})` | `queries_lower` (every algorithm, `n^{1/3}/200 ≤ t`), `qQuery_lower` (`n^{1/3}/200 ≤ Q_{1/3}`) | Explicit constant |
| [BHT] Theorem 1: a collision of a two-to-one function after an expected `O(n^{1/3})` queries | `qQuery_upper`: `Q_{1/3} ≤ 57344 n^{1/3}` for `n ≥ 2`, any range | Explicit constant; change of statement: Lean decides whether the input is one-to-one or two-to-one, with error at most `1/3` and a worst-case query count, while [BHT] find a collision, with an expected count. Finding a collision is not formalized. Change of proof: a dual adversary certificate, not BHT's algorithm |
| Both | `qQuery_sandwich`; one-hot: `oneHotQQuery_lower` (`n^{1/3}/400`), `oneHotQQuery_upper` (`114688 n^{1/3}`), `oneHotQQuery_sandwich` | Explicit constant |

The lower bounds need `n` even (otherwise no input is two-to-one and the problem is constant on
the promise) and `|σ| ≥ n`, Kutin's range. All statements are restated in full in
[`Test/CollisionEndpoints.lean`](../../QuantumQueryProblems/Test/CollisionEndpoints.lean).

## The correspondence

| [Kut] / [BHT] | Lean | Class |
| --- | --- | --- |
| [Kut] §2.1, the polynomial method in the variables `δ_{i,j}` ([BBCMW], Aaronson) | library `ComputesWithErrorOn.exists_approx_polynomial_oneHot`: a `t`-query algorithm gives a polynomial of degree `≤ 2t` in the one-hot variables, within `ε` on the promise and in `[0, 1]` at every input | As in the paper (Kutin's oracle is additive, `\|i, j⟩ ↦ \|i, f(i) + j⟩`; the library's swaps a blank and the value; the degree argument is the same) |
| [Kut] Theorem 2.1 (Paturi), cited without proof and with hidden constants | library `sq_natDegree_ge_of_endpoint_jump` (bounded by `B` at `1, …, K`, jump `c` between `1` and `2` ⟹ `min((K−1)/4, c(K−1)/(8B)) ≤ d²`) and `natDegree_ge_of_center_bump` (bounded by `1` at `0, …, L`, `\|p(ξ)\| ≥ 5` at a real `ξ` within `2` of `L/2` ⟹ `L ≤ 2000 d`), from Markov's and Bernstein's inequalities | Change of statement: the two special cases used, with explicit constants |
| [Kut] Lemma 2.2: `Q(m, a, b)` is a polynomial of degree `≤ d` at valid triples | `exists_symm_polynomial`, with `symAvg` (average over `Perm ι × Perm σ`) and `kutinFun` (`q₁` blocks of size `a`, `q₂` of size `b`, `m = q₁ a`) | Change of proof: the paper asserts the two probabilities; here they are counted (`card_embedding_mul_sum_perm`, `card_embedding_mem_disjoint`, `cast_descFactorial_eq_prod`) |
| [Kut] §3, facts at valid triples: `0 ≤ Q ≤ 1`, `Q(m,1,1) ≤ 1/3`, `Q(m,2,2) ≥ 2/3` | `symAvg_le`, `le_symAvg`, `kutinFun_injective`, `kutinFun_isTwoToOne`, `injective_perm_comp`, `IsTwoToOne.perm_comp` | As in the paper |
| [Kut] §3, Case I (`Q(M,1,2) ≥ 1/2`) and Case II | inside `degree_lower`, with `M = 2⌊n/4⌋` and threshold `\|g(k)\| ≥ 5` | Change of proof (below) |
| [BHT] algorithm: sample `k ≈ n^{1/3}` values, then Grover search for a partner | `hasDualOn_upper`: a block arc system (library `hasDualOn_of_paths`) of cost `6k` for `1 ≤ k`, `2k ≤ n ≤ 8k³`; `qQuery_upper` via the library's extraction `qQueryOn_third_le_of_hasDualOn_uniform` (`8192(1 + c)`) | Change of proof: a dual adversary certificate, not BHT's algorithm |

## Changes of proof

- **Step (3.1) of [Kut].** The paper compares `g(1/2)` with `g(1)` for `g(x) = Q(M, 1, 2x)`. But
  `g` is only known to be bounded at positive integers, and `g(0) = Q(M, 1, 0)` is not a valid
  triple, so `1/2` lies outside the range where Paturi's hypothesis holds. The formalization uses
  the jump between the integers `1` and `2` of `x ↦ Q(M, 1, x)` (Case I) or `x ↦ Q(M, x, 2)`
  (Case II), which is at least `1/6`, and the endpoint lemma.
- **Case II.** The centre line is `h(i) = Q(2ki, k, 2)`, so that odd `k` also gives valid triples
  (`n − 2ki` is even).
- **Threshold.** `5` instead of the paper's `2`, to fit the centre lemma's constants.
- **Existence of `k`.** The least positive integer `k` with `|g(k)| ≥ 5` exists because a
  nonconstant polynomial is unbounded on `ℕ` (implicit in the paper).
- **Constants.** In both cases `k − 2 ≤ 240 d²` (endpoint lemma with `B = 5`, `c = 1/6`) and
  `n < 2k(2000 d + 1)` (centre lemma), so `n < 968484 d³ ≤ 10⁶ d³`. With `d ≤ 2t` this gives
  `n^{1/3}/200 ≤ t`.
- **Upper bound.** With `K = C(n, k)` and `Z = n C(n − 2, k − 1)`: a setup block for each `S`
  with `|S| = k` (loads `S`, conductance `2k²/Z`) and a final block for each such `S` and `j ∉ S`
  (loads `j` after `S`, conductance `2/Z`). A two-to-one input uses the `Z` paths
  `[setup S, final S j]` with the other preimage of `x j` in `S`, each of weight `1/Z`; against an
  injective input each path telescopes to `1`. With budget `1/2` per block the positive cost is at
  most `1` (library `posCost_le_of_budget`); the negative cost is `K(2k³ + 2(n − k))/Z ≤ 36k²`,
  since `K/Z = (n − 1)/(k(n − k)) ≤ 2/k` and `n ≤ 8k³`. So the dual cost is at most `6k`, and
  with `k` the largest integer with `k³ ≤ n` the extraction gives at most
  `8192(1 + 6k) ≤ 57344 n^{1/3}` queries.

## Scope

- `r = 2` only: Kutin's general `r`-to-one bound is not formalized.
- The upper bound holds over every range; the lower bound needs `|σ| ≥ n`.

## Checks and reproducibility

- [`Test/CollisionEndpoints.lean`](../../QuantumQueryProblems/Test/CollisionEndpoints.lean):
  every endpoint restated in full.
- [`Test/CollisionAxioms.lean`](../../QuantumQueryProblems/Test/CollisionAxioms.lean): every
  declaration of the `Collision` modules and of the examples uses only `propext`,
  `Classical.choice` and `Quot.sound`, with pins on the statements above.
- [`Test/CollisionExamples.lean`](../../QuantumQueryProblems/Test/CollisionExamples.lean): small
  instances (the promise at `n = 2`, Kutin's inputs, direct averages of one variable and of
  `δ_{0,0} δ_{1,0}` at the mixed input `(0, 1, 2, 2)`, the counting formula against enumeration, constants excluded by the degree bound, the certificate at
  `n = 2` and `n = 8`).

Build with `lake build Collision QuantumQueryProblemsChecks`; CI runs every check with
`lake env lean --trust=0`.
