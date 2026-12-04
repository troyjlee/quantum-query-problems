# Formalizing the collision problem

> **Historical working plan.** Written before and during the formalization and kept as a
> record; it is not maintained, so statuses, dates and file names in it may be out of date. For
> what is formalized, see [`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md).

The target is the $\Theta(n^{1/3})$ bounded-error query complexity of the collision problem: given $x : \iota \to \sigma$ with $|\iota| = n$, promised to be one-to-one or two-to-one, decide which. The lower bound follows Kutin's polynomial-method proof, which works for range $|\sigma| \ge n$. The upper bound is Brassard–Høyer–Tapp (BHT), proved here as a dual adversary certificate. The problem gets a new Lake target `Collision` under `QuantumQueryProblems/Collision/`. Generic tools go to the library first (step 1). This plan is written against problems revision `94e477f`, library pin `dbdbee7` and Lean `v4.35.0-rc2`. [Kutin, Theory of Computing 1 (2005) 29–36](https://theoryofcomputing.org/articles/v001a002/) · [Aaronson–Shi, J. ACM 51 (2004)](https://doi.org/10.1145/1008731.1008735) · [BHT, arXiv:quant-ph/9705002](https://arxiv.org/abs/quant-ph/9705002)

## Approach

- **The library's element-distinctness bound does not help.** Collision reduces to ED, not the reverse. Restricting a two-to-one input to a random $\Theta(\sqrt n)$-subset leaves a collision with constant probability, so $\mathrm{ED}(m) \ge \mathrm{Coll}(\Theta(m^2))$. Lower bounds therefore flow from collision to ED (`advPM_edFun_sandwich` is Belovs' adversary proof).
- **The adversary route is not taken.** The known adversary proof of collision (Belovs–Rosmanis) uses the representation theory of the symmetric group. Belovs' ED matrix does not adapt: its negative inputs have one collision, while a two-to-one input differs from every injective one in $n/2$ positions.
- **The polynomial method needs three pieces:**
  1. an alphabet version of the library's Beals et al. lemma;
  2. Kutin's symmetrization, which is finite combinatorics;
  3. two explicit special cases of Paturi's theorem.

  The third piece reduces to Markov's inequality. Markov's inequality follows from Mathlib's Chebyshev extremal theorem, `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`.

## Public statements

Definitions (`Collision/Defs.lean`):
- `IsTwoToOne x`: every value in the range of `x` has exactly two preimages.
- `Promise ι σ := {x : ι → σ // Function.Injective x ∨ IsTwoToOne x}`, read by `Subtype.val`.
- `collFun x := decide (IsTwoToOne x.1)`, so `true` means two-to-one.
- `oneHot x : ι × σ → Bool` (library, step 1a): `oneHot x (i, j) = decide (x i = j)`.

| Proposed theorem in `Collision` | Statement to check |
| --- | --- |
| `degree_lower` | Assume `Even (card ι)` and `card ι ≤ card σ`. Let `p : MvPolynomial (ι × σ) ℝ` satisfy, for every `x : ι → σ` (not only promise inputs), `evalBool p (oneHot x) ∈ [0, 1]`; also `≤ 1/3` on injective `x` and `≥ 2/3` on two-to-one `x`. Then `card ι ≤ C_deg * p.totalDegree ^ 3`. This is Kutin's Theorem 1.1 for $r = 2$, in degree form. |
| `qQuery_lower` | For `2 ≤ card ι` even and `card ι ≤ card σ`: `(card ι : ℝ) ^ (1/3 : ℝ) / C_L ≤ qQueryOn Subtype.val collFun (1/3)` (native oracle `oracleMap`). |
| `qQuery_upper` | For `2 ≤ card ι`, with no range hypothesis: `qQueryOn Subtype.val collFun (1/3) ≤ C_U * (card ι : ℝ) ^ (1/3 : ℝ)`. |
| `oneHotQQuery_lower`, `oneHotQQuery_upper` | The same bounds for `oneHotQQueryOn`, with constants `2 C_L` and `2 C_U`. They follow from `half_le_oneHotQQueryOn_of_le_qQueryOn` and `oneHotQQueryOn_le_two_mul_of_qQueryOn_le`, as `ed_oneHotQQuery_sandwich` does. |
| `qQuery_sandwich` | Both bounds together. |

All constants are explicit numbers. The estimates below give $C_{\mathrm{deg}} \approx 10^{10}$, $C_L \approx 5000$ and $C_U \approx 4\cdot 10^4$. The final values are fixed during the proofs.

## 1. Library PR: generic tools

**1a. Alphabet polynomial method** (`Quantum/AlphabetPolynomialMethod.lean`). The native oracle sends `(some i, t, w)` to `(some i, swap none (some (x i)) t, w)`. In the one-hot variables, the new amplitude is $\sum_j X_{(i,j)}\,\Phi(p_j)$, one degree higher. The value is right on one-hot points, where exactly one $X_{(i,j)}$ is $1$.

Generalize `Represents`/`HasAmpPoly` to agreement on the one-hot points, without changing the existing Boolean API. Then prove `QAlg.exists_event_polynomial_oneHot`: there is `p : MvPolynomial (ι × σ) ℝ` with `p.totalDegree ≤ 2 * t` and `evalBool p (oneHot x)` equal to the output probability for every `x`. Also prove the `ComputesWithErrorOn` corollary. The $\delta_{i,j}$ variables are Aaronson's, as cited in Kutin §2.1. Kutin's oracle is additive ($|i,j\rangle \mapsto |i, f(i)+j \bmod N\rangle$), but the degree argument is the same.

**1b. Markov and Bernstein inequalities** (`Polynomial/Markov.lean`). Both are stated for real polynomials of degree at most `d`.
- **Endpoint Markov.** Assume $|P| \le 1$ on $[-1,1]$. Mathlib's theorem with $k=1$, $x=1$, together with `T_derivative_eq_U` and `U_eval_one`, gives $|P'(1)| \le d^2$. Apply it also to $-P$.
- **Markov on an interval.** Assume $|p| \le B$ on $[\alpha,\beta]$. Rescaling $[\alpha,x]$ and $[x,\beta]$ onto $[-1,1]$ gives $|p'(x)| \le 4d^2B/(\beta-\alpha)$ for every $x \in [\alpha,\beta]$.
- **Centred Bernstein.** Assume $|p| \le B$ on $[c-r,c+r]$. Then $|p'(c)| \le 3dB/r$.
  - Normalize to $c=0$, $r=1$, $B=1$. Write the odd part as $(P(y)-P(-y))/2 = y\,S(y^2)$, so $\deg S = e \le (d-1)/2$ and $|S(u)| \le 1/\sqrt u$ on $(0,1]$.
  - At a maximum point $u^*$ of $|S|$ on $[0,1]$: if $u^* \ge \varepsilon$, then $|S| \le 1/\sqrt\varepsilon$. Otherwise Markov moves the maximum to $\varepsilon$ at cost $4\varepsilon e^2 \max|S|$.
  - Taking $\varepsilon = 1/(8e^2)$ gives $\max|S| \le 2\sqrt8\,e \le 3d$, and $P'(0) = S(0)$.

**1c. Integer-grid lemmas** (`Polynomial/IntegerGrid.lean`). These are the two shapes of Paturi's theorem (Kutin, Theorem 2.1) that the proof uses, with explicit constants.

- **Endpoint jump.**
  - *Statement:* if $|p(i)| \le B$ for all integers $1 \le i \le K$ (with $K \ge 2$) and $|p(2)-p(1)| \ge c > 0$, then $\min\bigl((K-1)/4,\ c(K-1)/(8B)\bigr) \le d^2$.
  - *Proof:*
    1. Take the maximum of $|p|$ on $[1,K]$. It lies within $1/2$ of an integer, so Markov gives $\max \le 2B$ once $4d^2 \le K-1$.
    2. The jump then forces $c \le 8d^2B/(K-1)$.
- **Bump near the centre.**
  - *Statement:* if $|p(i)| \le 1$ for all integers $0 \le i \le L$, and $|p(\xi)| \ge 5$ for some real $\xi$ with $|\xi - L/2| \le 2$, then $L \le 1000\,d$.
  - *Proof:*
    1. **Crude bound.** Lagrange interpolation at $0,\dots,d$ gives $|p| \le B_0 = (2L)^d/d!$ on $[0,L]$ (only needed when $d \le L$).
    2. **Damping.** Set $q = p\,W^m$ with $W(x) = 4x(L-x)/L^2$, so $W \le 1/4$ on the outer sixteenths. Take $m = \lceil \log B_0/\log 4\rceil$; then $|q| \le 1$ there.
    3. **Middle.** Elsewhere, centred Bernstein moves a maximum of $|q|$ to an integer when $d + 2m \le (L/16 - 1/2)/3$. This holds for $d \le L/1000$, by $d! \ge (d/e)^d$. So $|q| \le 2$.
    4. **Conclusion.** $W(\xi)^m \ge 1 - 16m/L^2 \ge 1/2$, so $|p(\xi)| \le 4$.
  - Small $L$ is trivial, since $p$ is nonconstant.

Both shapes are needed. The endpoint shape alone gives only $n^{1/4}$, Shi's small-range bound. The degree that is linear in $L$ at the centre is what gives $n^{1/3}$.

**1d. Block arc systems for promise problems** (D2). Move `QuantumQueryProblems/Triangle/Upper/Arcs.lean` into the library. Generalize it from `read = id`, `f : (ι → σ) → Bool` to `read : X → ι → σ`, `f : X → Bool`. The proofs do not depend on `id`; `hasDualOn_of_paths` then concludes `HasDualOn read f (√(N Q))`. Per the Conventions, the pin commit on `main` deletes the triangle's copy and switches the triangle to the library version.

Then the user merges the PR, `main` gets a "Pin the library at X" commit, and `collision` merges `main`.

## 2. Symmetrization (Kutin, Lemma 2.2): `Collision/Symmetrize.lean`

**Setup.**
- A triple $(m,a,b)$ is *valid* if $m \le n$, $a,b \ge 1$, $a \mid m$ and $b \mid n-m$.
- `kutinFun m a b : ι → σ` is $a$-to-one on $m$ points and $b$-to-one on the other $n-m$, with disjoint images. Build it from `ι ≃ Fin n` and an embedding `Fin n ↪ σ`, which needs $n \le |\sigma|$.
- $Q(m,a,b)$ is the average of $p(\mathrm{oneHot}(\tau \circ \mathtt{kutinFun} \circ \pi))$ over $(\pi,\tau) \in \mathrm{Perm}\,\iota \times \mathrm{Perm}\,\sigma$.

**Theorem `exists_symm_polynomial`.** There is `R : MvPolynomial (Fin 3) ℝ` with `R.totalDegree ≤ p.totalDegree` and `R(m,a,b) = Q(m,a,b)` at every valid triple.

**Proof, by monomials.** The paper asserts the two probabilities below; we derive them by counting.
- **Reduction.** On one-hot points, $X^e_{(i,j)} = X_{(i,j)}$, and $X_{(i,j)}X_{(i,j')} = 0$ for $j \ne j'$. So each monomial either vanishes or becomes $I = \prod_{k\le t}\prod_{i\in S_k} X_{(i,j_k)}$, with:
  - the $S_k$ disjoint and the $j_k$ distinct;
  - $s_k = |S_k| \ge 1$ and $\sum s_k = d' \le d$.
- **Averaging.** The average of $I$ is a number of pairs of injections divided by $n^{\underline{d'}}N^{\underline t}$, where $N = |\sigma|$. The injections say where $\pi$ sends the $d'$ points and where $\tau^{-1}$ sends the $t$ values.
- **Counting.** Sum over $U \subseteq [t]$, the indices whose value lands on an $a$-fibre. Each term is
  $$
  (m/a)^{\underline u}\,((n-m)/b)^{\underline{t-u}} \prod_{k\in U} a^{\underline{s_k}} \prod_{k\notin U} b^{\underline{s_k}} .
  $$
- **Polynomiality.** Pair each factor $(m/a - l)$ with one factor $a$ of $a^{\underline{s_k}}$, giving $(m/a-l)\,a = m - la$; likewise $n - m - lb$. Each term becomes
  $$
  \prod_{l<u}(m-la)\,\prod_{k\in U}(a-1)^{\underline{s_k-1}}\ \prod_{l<t-u}(n-m-lb)\,\prod_{k\notin U}(b-1)^{\underline{s_k-1}},
  $$
  a polynomial of total degree $d'$.

## 3. Kutin's argument: `Collision/Lower.lean`

**Setup.** Let $d$ be the total degree of $p$ and $Q = R$ from step 2. Only univariate restrictions of $R$ are used; each has degree at most $d$.
- **Facts at valid triples:**
  - $0 \le Q \le 1$;
  - $Q(m,1,1) \le 1/3$, since the input is injective;
  - $Q(m,2,2) \ge 2/3$ for even $m$, since the input is two-to-one ($n$ is even).
- **Parameters.** Let $M = 2\lfloor n/4\rfloor$ and threshold $\theta = 5$; the paper's $\theta = 2$ is raised to fit the centre lemma.

**Case I: $Q(M,1,2) \ge 1/2$.**
- Let $g(x) = Q(M,1,x)$. Then $g(2) - g(1) \ge 1/6$, so $g$ is nonconstant and unbounded on $\mathbb N$.
- Let $k$ be the least positive integer with $|g(k)| \ge 5$; then $k \ge 3$. The endpoint lemma (with $K = k-1$, $B = 5$, $c = 1/6$) gives $k - 2 \le 240\,d^2$.
- Let $h(i) = Q(n - ki, 1, k)$ for $0 \le i \le L = \lfloor n/k\rfloor$; these triples are valid. With $\xi = (n-M)/k$, we have $|\xi - L/2| \le 1/2 + 2/k \le 2$ and $|h(\xi)| = |g(k)| \ge 5$. The centre lemma gives $L \le 1000\,d$.

**Case II: $Q(M,1,2) < 1/2$.**
- Let $g(x) = Q(M,x,2)$. Then $g(2) = Q(M,2,2) \ge 2/3$, so $g(2) - g(1) \ge 1/6$. Choose $k$ and apply the endpoint lemma as in Case I.
- Let $h(i) = Q(2ki, k, 2)$ for $0 \le i \le L = \lfloor n/(2k)\rfloor$, which are valid because $n - 2ki$ is even. The centre point is $\xi = M/(2k)$.

**Combine.**
- If $k \ge n^{2/3}$, the endpoint bound gives $n \le 242^{3/2}d^3$.
- Otherwise $L \ge n^{1/3}/2 - 1$, so $n \le (2002\,d)^3$.
- Either way $n \le C_{\mathrm{deg}}\,d^3$. With $d \le 2T$ (step 1a), this gives `qQuery_lower`. Small $n$ is covered by $T \ge 1$.

**Departures from the paper**, to record in the correspondence:
- **Theorem 2.1 (Paturi)** is cited without proof and with hidden constants. We prove the two special cases above.
- **Step (3.1)** compares $g(1/2)$ with $g(1)$ for $g(x) = Q(M,1,2x)$. But $g$ is only known to be bounded at positive integers, and $g(0) = Q(M,1,0)$ is not a valid triple. So $\xi = 1/2$ lies outside the range where the theorem's hypothesis holds. We use the jump between the integers $1$ and $2$ instead, and $h(i) = Q(2ki,k,2)$ so that odd $k$ gives valid triples.
- **Existence of $k$** is implicit in the paper. It holds because a nonconstant polynomial is unbounded on $\mathbb N$.
- **Lemma 2.2's probabilities** are derived by counting.
- **Scope:** $r = 2$ only (D3).

## 4. Upper bound (BHT): `Collision/Upper.lean`

The certificate is a block arc system (step 1d), with $k \le n/2$ and conductances that do not depend on the input.

**Blocks:**
- `setup S` for $|S| = k$: incoming set $\varnothing$, load $S$, conductance $\alpha/K$, where $K = \binom nk$;
- `final S j` for $j \notin S$: incoming set $S$, load $\{j\}$, conductance $\beta/K$.

**Positive paths.** For a two-to-one $x$, write $\bar j$ for the other preimage of $x_j$. The paths are `[setup S, final S j]`, one for each valid pair (with $\bar j \in S$ and $j \notin S$), each with weight $1/Z$, where $Z = n\binom{n-2}{k-1}$.
- **Telescoping.** Each path telescopes to $1 - \mathrm{agree}(S \cup \{j\}) = 1$ against every injective $y$, because $y$ cannot agree with $x$ at both $j$ and $\bar j$.

**Costs:**
- **Negative cost:** at most $k\alpha + n\beta$.
- **Positive cost:**
  - The setup masses are $m_S = \#\{\text{valid } j\}/Z \le k/Z$, with $\sum m_S = 1$, so $\sum m_S^2 \le k/Z$.
  - $K/Z = (n-1)/(k(n-k)) \le 2/k$.
  - So the positive cost is at most $2(k/\alpha + 1/(k\beta))$.
- **Choice of parameters:**
  - With $\alpha = 1$ and $\beta = 1/\sqrt{nk}$, the dual cost is $\sqrt{NQ} \le \sqrt2\,(k + \sqrt{n/k})$.
  - With $k = \lfloor n^{1/3}\rfloor$ (so $1 \le k \le n/2$ for $n \ge 2$), this is at most $(2+\sqrt2)\,n^{1/3}$.

**Algorithm.** `qQueryOn_third_le_of_hasDualOn_uniform` turns the certificate into an algorithm with at most $8192(1 + 3.5\,n^{1/3})$ queries. This is a change of proof: BHT's algorithm (classical sampling followed by Grover search) is not built.

## Acceptance

- **Build setup.** `lakefile.toml` gets a `Collision` lean_lib, added to `defaultTargets`. `QuantumQueryProblems/Collision.lean` imports `Collision.Lower` and `Collision.Upper`.
- **`Test/CollisionEndpoints.lean`** restates every public statement in full, with literal constants, and the sandwich.
- **`Test/CollisionAxioms.lean`** audits every `Collision` module and the examples module, and pins the headline declarations.
- **`Test/CollisionExamples.lean`** covers:
  - $n = 2$: both promise classes and their `collFun` values;
  - `kutinFun` for $(4,2,2)$ (two-to-one), $(4,1,1)$ (injective) and $(2,1,2)$ (mixed);
  - the symmetrization formula checked against a direct average for one small monomial;
  - a constant polynomial cannot satisfy the hypotheses of `degree_lower`;
  - the BHT certificate's cost at a small $n$.
- **Library PR.** It carries its own tests: Markov on $T_d$ with equality at $1$, centred Bernstein on $\sin$-type examples, and both integer-grid lemmas on explicit polynomials.
- **Documentation and CI.**
  - The CI check loop and the README problem row are updated.
  - `docs/collision/PAPER_CORRESPONDENCE.md` maps Kutin's Theorems 1.1 and 2.1, Lemma 2.2 and the Section 3 cases, plus Beals et al. and BHT, and lists the departures above.

## Order of work

1. Freeze statement skeletons in both repos, as in TRI-UP.
2. **Loop A** (library) covers 1a–1d and ends in a PR. After the user merges it, the pin commit lands on `main`.
3. **Loop B** (problems, branch `collision`):
   - Step 2 can start alongside loop A, since it needs only Mathlib.
   - Steps 3 and 4 and the acceptance items follow after merging `main` (step 4 needs the library's block arc systems, D2).

**Risks:**
- **Step 2 is the largest piece:** sums over $\mathrm{Perm}\,\iota \times \mathrm{Perm}\,\sigma$, the reduction of monomials on one-hot points, and the falling-factorial algebra. Prove the single-monomial counting identity first, in injection form, and check it on small cases with `decide`.
- **The centre lemma's constants** need $d! \ge (d/e)^d$ and some log estimates. Keep the constants generous.

## Status (2026-11-23)

Steps 2–4 and the acceptance items are formalized in the `Collision` target (loop B). The
correspondence with the papers is [`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md). The final
statements differ from the estimates above as follows:
- **Constants:** `n ≤ 10⁶ d³` (`C_deg`), `n^{1/3}/200` (`C_L = 200`), `57344 n^{1/3}`
  (`C_U = 7 · 8192`); one-hot `n^{1/3}/400` and `114688 n^{1/3}`.
- **`qQuery_lower`** needs only `n` even and `n ≤ |σ|` (for `n = 0` the bound is `0`); the sandwich
  keeps `2 ≤ n`.
- **Kutin's inputs** are parametrized by `(q₁, a, q₂, b)` with `q₁ a + q₂ b = n`, so a valid triple
  (`a, b ≥ 1`) is `(q₁ a, a, b)`; `exists_symm_polynomial` evaluates `R` at `(q₁ a, a, b)`. The
  parameters also allow a block size `0` (empty blocks, labels not taken); the lower bound uses
  only `a, b ≥ 1`.
- **The certificate** (`hasDualOn_upper`, for `1 ≤ k`, `2k ≤ n ≤ 8k³`) has cost `6k`. Its
  conductances are `2k²/Z` (setup) and `2/Z` (final), `Z = n C(n − 2, k − 1)`, so that the positive
  cost is at most `1` by budgets and the negative cost at most `36k²`.
- **The combination step** needs no case split on `k`: both cases give `k − 2 ≤ 240 d²` and
  `n < 2k(2000 d + 1)`, hence `n < 968484 d³`.

## Decisions (settled 2026-11-22)

- **D1.** The generic tools (1a–1d) go to the library as a PR first, matching the pin policy.
- **D2.** The block arc systems move to the library, generalized to `read`. The pin commit on `main` switches the triangle to the library version and deletes its copy.
- **D3.** Scope is $r = 2$ with $|\sigma| \ge n$. Kutin's general $r$-to-one bound is out of scope.
