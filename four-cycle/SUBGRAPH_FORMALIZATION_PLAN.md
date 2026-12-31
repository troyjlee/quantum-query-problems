# Lean plan for subgraph detection lower bounds

**30 December 2026 · proposed work in the `FourCycle` library**

Start with the quadratic bound for $K_{2,3}$. It tests the first new exponent, the
one-copy promise for an asymmetric pattern, and the interaction estimate beyond
rectangles. Then derive $K_{3,3}$ from the same biclique theorem. Use $C_6$ to test
the fourth-order analysis before taking on the Heawood graph.

Use $C_4$ as the reference case throughout. The companion `LOWER_BOUND_13_12_PLAN.md`
covers The-Anh Ta's Theorem 1 and proposes modules under `Quadratic/`. Its milestones
Q0–Q9 can proceed independently. This plan gives the extensions their own namespace
`QuantumQueryProblems.FourCycle.Subgraph`. The high-girth certificate construction
has a separate dependency on a search theorem and can proceed independently too.

## 1. Scope and deliverables

| Pattern | $v$ | $m$ | $\theta$ | Degree $d$ | Resolvent power $b$ | Target exponent | Proposed theorem under `Subgraph` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| $C_4$ | 4 | 4 | $2/3$ | 2 | 1 | $13/12$ | Cross-check with `Quadratic.unique_bipartite_detection_lower` |
| $K_{2,3}$ | 5 | 6 | $3/5$ | 2 | 1 | $11/10$ | `k23_detection_lower` |
| $K_{3,3}$ | 6 | 9 | $1/2$ | 2 | 1 | $9/8$ | `k33_detection_lower` |
| $C_6$ | 6 | 6 | $4/5$ | 4 | 2 | $16/15$ | `c6_detection_lower` |
| Heawood | 14 | 21 | $3/5$ | 4 | 2 | $17/15$ | `heawood_detection_lower` |

Each target is a **bounded-error decision bound**. Prove it first on inputs with
at most one copy, then restrict any unrestricted decider to that domain. For the
bipartite targets also give the public cross-edge version on parts of sizes
$N/2$ rounded down and up. Keep the known bipartition out of the unrestricted statement.

The general target `interpolation_lower` has the following hypotheses. Fix a finite
simple connected graph $H$ of minimum degree at least two with $v$ vertices and $m$
edges. Put $\theta=(v-2)/(m-1)$ and require $0<\theta<1$. For each proper subset $J$
of at least two edges, with $v(J)$ counting only incident vertices, require
$(v(J)-2)(m-1)>(v-2)(|J|-1)$. Require $1\le d<m$ and that every set of at most
$d+1$ edges is acyclic. This last condition holds for $d\le g-2$ at girth $g$.
The claimed exponent is

$$
r(H,d)=1+\frac{(1-\theta)d}{2(d+2)}.
$$

For fixed $H,d$ give explicit positive constants $C$ and $N_0$, independent of the
workspace, algorithm and graph size. Export the bound $N^{r(H,d)}/C\le t$ for all
$N\ge N_0$, plus an existential corollary. Keep finite counts exact and state all
analytic inequalities with constants. The asymptotic notation below describes proof goals.

**Sources and status.** The baseline is `e7ce999` with Lean `v4.35.0-rc2` and
`QuantumQueryComplexity` at `194b3f5a8c45`. See the
[existing correspondence](PAPER_CORRESPONDENCE.md) for the proved $19/18$ lower
and $5/4$ upper bounds. The new names and estimates below are proposals. The working
notes dated 30 December live outside this checkout in `output/pdf/` beside the repository.

- `subgraph-interpolation.tex`, pp. 1–8, equations (1)–(16), supplies the proof to check.
  The obstruction on pp. 9–11 concerns a restricted class of comparisons. It is a separate project.
- `subgraph-novelty.tex` motivates the examples. Comparisons with earlier papers and
  priority claims are outside the Lean statements. Ta's 29 December draft mentions
  longer cycles without giving their exponents.
- `high-girth-certificates.tex`, pp. 1–3, supplies the independent construction in section 8 below.

## 2. Freeze the statements first

In [Basic.lean](QuantumQueryProblems/FourCycle/Basic.lean) and
[Lower/Main.lean](QuantumQueryProblems/FourCycle/Lower/Main.lean) the read is
`Lower.adjRead` on unordered pairs, with diagonal entries zero. Keep that convention.
Use Mathlib's `H ⊑ G` for ordinary subgraphs. Extra edges are allowed. Count copies
by **distinct image edge sets**, including both embeddings of the two parts when
they give different edge sets. The decision oracle never sees the planted label.

The following standalone specification is a type check against the baseline.
`C4PublicAt` checks compatibility with the proposed Ta endpoint. `DetectionAt`
specifies the unrestricted XOR endpoint for every new pattern. Keep the complete
statements in the endpoint tests so that a change to a helper predicate is visible.

```lean
import QuantumQueryProblems.FourCycle.Lower.Main
import Mathlib.Combinatorics.SimpleGraph.Copy

open QuantumQueryComplexity
open scoped SimpleGraph

namespace QuantumQueryProblems.FourCycle.Subgraph

def C4PublicAt (C : ℝ) (N₀ : ℕ) : Prop :=
  ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
    XorComputesWithErrorOn A t (fun x : Lower.PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => Lower.fourCycleAnswer (bipGraph x.1)) (1 / 3) →
    (N : ℝ) ^ ((13 : ℝ) / 12) / C ≤ t

noncomputable def answer {V : Type} (H : SimpleGraph V) {N : ℕ}
    (G : SimpleGraph (Fin N)) : Bool := by
  classical
  exact decide (H ⊑ G)

def DetectionAt {V : Type} (H : SimpleGraph V) (r C : ℝ) (N₀ : ℕ) : Prop :=
  ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
    XorComputesWithErrorOn A t Lower.adjRead (answer H) (1 / 3) →
    (N : ℝ) ^ r / C ≤ t

end QuantumQueryProblems.FourCycle.Subgraph
```

Define `copies H G` by imaging injective maps of $V(H)$ into the host, retaining edge
sets contained in $G$. Prove `answer H G = true ↔ (copies H G).Nonempty`. Form
`UniqueInput H N` by restricting to `(copies H G).card ≤ 1`. For the public input
replace `G` with `bipGraph x` and read only `x`. Check that the $C_4$ specialization
agrees with `fourCycles` and `Lower.PromisedBip`, including the padded odd-$N$ case.
Check that $K_{2,3}$ occurs once in $K_{2,3}$ and six times in $K_{3,3}$. A count
of three in the latter test would expose a missing orientation.

## 3. Reuse and module boundaries

All proposed files below are relative to `four-cycle/QuantumQueryProblems/FourCycle/Subgraph/`.
Use the existing `FourCycle` target and manifest. Import individual dependencies in
proof files and export completed modules from [FourCycle.lean](QuantumQueryProblems/FourCycle.lean).

| Existing code | Reuse | New obligation |
| --- | --- | --- |
| `Lower/Rectangles`, `Lower/Distributions` | `Rect.edges`, `negCB`, `posDist`, `posMix`, `rC_le` for the reference case | Parameterize the forbidden family by image edge sets and prove uniform planting cost |
| `Lower/LocalComparison`, `Lower/QueryError`, `Lower/QueryBound` | Weighted coordinates of `fiveMap` and assembly of `upsilon` | Truncated differences, cancellation and the mixed norm bound for arbitrary degree |
| `Lower/Interactions`, `Lower/StarAverages` | `card_interact_le`, `negDist_probOf_maxDegIn_gt`, `rectAvg`, `rectAvg_mulVec_ket` for rectangles | General interaction tail, occupied pivotal count and powers of partial star sums |
| QQC `Quantum/Records` | `CondBern`, `FinDist.lemma_4_2`, `CondBern.lemma_4_3`, `commutator_resolvent` | Ordered products of differences and power comparisons |
| QQC `Quantum/Transfer` | `CompBound`, `jNorm_jointXorState_sub_le` and the acceptance projection | Two-sided decision transfer with bounded supremum norm |
| `Lower/Finding`, `Lower/MaskedFinder`, `Lower/Main`, `PlainEndpoints` | Four-query verifier, `maskedFinder_successProbOn`, `Lower.promised_of_bip`, `Lower.adjRead_liftBip`, `Plain.offRead` | Graph-independent transfer and promise-preserving padding |

QQC denotes the pinned `QuantumQueryComplexity` library. Check which proposed
`Quadratic/` modules have actually landed at implementation time. Reuse Q1–Q2
for the two-slot algebra and resolvent identities where the hypotheses match.
Compare the restriction of `Local.lean` to Q3's eleven-point map and the two-child
sums to Q4–Q7. Keep the generic files independent of rectangle-specific constants.
The $C_4$ check can import both developments in a single test module.

**Proof order**

```text
S0  Copies, statement checks and exponent arithmetic
 ├─ S1  Local map and decision transfer
 ├─ S2  Planting, overlap counts and tails
 └─ S3  Two-slot analysis under explicit good-event hypotheses
       S1 + S2 + S3 → S4  Two-star sums and quadratic query bound
                        → S5  Bicliques, K₂,₃ and K₃,₃
       S3 + S4      → S6  Powers and rooted forests
       S1 + S2 + S6 → S7  General theorem, C₆ and Heawood
S0 + separate certificate search theorem → G1–G3  High-girth patterns
```

## 4. First proofs and the two main risks

### S0. Copy families and parameters — `Copies.lean`, `Parameters.lean`

Separate an abstract family of distinct $m$-element subsets of a finite address type
$I$ from its graph realization. Use `Fin n × Fin n` in the public bipartite host
and `Plain.OffDiag n` in the complete host. Prove distinct image sets determine their
incident vertices, that each has between one and $v!$ realizing injections, and that
the number $M$ of copies lies between explicit positive multiples of $n^v$ for
$n\ge 2v$. These inequalities suffice for sums. Use uniform **edge-set** labels
even when bounding a sum by a sum over injections.

Set $p=c_H n^{-\theta}$, $D=np$, $R=D^{(d+1)/(d+2)}$ and $b=\lceil d/2\rceil$.
Choose $c_H$ from the overlap bound in S2. Compute exponents over `ℚ`, then prove
one conversion to `Real.rpow` for $n>0$. Establish $1\le R\le D$ eventually and
$R^{d+2}=D^{d+1}$. In the reference case reuse `qOf`, but give $R$ a new name.
`ROf` has exponent $2/3$ on $D$ for the old affine proof. At $d=2$ we need $3/4$.

**First change to implement.** Add `Copies.lean` with the presence and multiplicity
lemmas, the two $K_{2,3}$ tests and an explicit small host with zero copies. In
`Parameters.lean` prove the five table entries by `norm_num` and include
$r(C_4,1)=19/18$, $r(C_6,3)=53/50$ as regression checks. This can land before any
new operator analysis.

### S1. The local map and the decision step — `Local.lean`, `Decision.lean`

For a planted edge set $C$ and valid exterior $z$, write $h(z,J)$ for restoring
exactly $J\subseteq C$. Define the following expressions using finite sums.

$$
\partial_A h=\sum_{J\subseteq A}(-1)^{|A|-|J|}h(z,J),\qquad
P_C h=\sum_{A\subseteq C,\ |A|\le d}\partial_A h .
$$

1. Prove the coefficients sum to one. For $d=1,m=4$ recover `fiveMap`. For
   $d=2,m=4$ recover coefficients $3,-2,1$ on the empty set, four singletons and
   six pairs, with absolute sum $17$. For $Q_e=(-1)^{x_e}$ prove (16) exactly.
   The discrepancy $Q_e^+P_C-P_CQ_e$ vanishes off $C$. On $C$ it is
   $-2\sum_{A\subseteq C\setminus\{e\},\,|A|=d}\partial_A$.
2. Work on `FinDist.Supp` and transfer the formulas to `JVec` using `wvec`.
   Use the weight $\sqrt{\nu(y)/\mu(x)}$ on each coefficient from input $x$ to
   output $y$. Always restrict to positive masses. Prove (5) for **any ordered list**
   of the slots of $A$. On the fiber with $C\setminus A$ zero, the $A$ bits are
   free and independent. Its exact contribution to the squared norm of the ordered
   product of differences is $p^{|A|}\mu(z,\varnothing)\|\partial_A h\|^2$.
   Sum over $z$ using S2 to obtain
   $\|\partial_A h\|_{\nu_C}^2\le K_H p^{-|A|}\|\mathcal D_A h\|_\mu^2$.
3. Let $D_i$ be `condDiff i`, $L_u=\sum_{i\ni u}D_i$,
   $B_C=\sum_{u\in V(C)}L_u$, $F_C=(I+B_C/R)^{-1}$. Stack the slices
   $P_CF_C^b$ with the mixture weights. For the resulting matrix $\Upsilon$ prove
   `Υ *ᵥ μ.ket = ν.ket` and
   `ν.infNormSq (Υ * f) ≤ L ^ 2 * μ.infNormSq f` with
   $L=\sum_{j=0}^d\binom mj2^j$. Use the library's supremum contraction for each
   resolvent. The absolute coefficient bound applies in function coordinates.
4. Prove the two-sided decision lemma once. With `CompBound` for every finite
   workspace, put $\epsilon^2=\sup_e\alpha_e+\sum_e\beta_e$. Use
   `jNorm_jointXorState_sub_le`, `FinDist.goodMask_const` and
   `FinDist.jNormSq_le_infNormSq`. Project onto acceptance and commute that workspace
   projection through $\Upsilon$. For amplified error $\eta$, derive
   $\sqrt{1-\eta}\le L\sqrt\eta+t_{\rm amp}\epsilon$.
   Use `powRoutine` and `maj_twelve_le` with $12k$ copies and
   $2^{-k}\le 1/(16L^2)$. Prove the conversion costs in the chosen oracle model,
   so $t_{\rm amp}\le c_{H,d}t$. The amplification cost must be independent of $n$.

**Check.** Test this transfer with the old comparison. The existing
`theorem_4_1_std` is a finding theorem with a verifier. The existing $C_4$ proof
can continue to use its finder at $672t$ value queries and success at least $49/4096$.
A generic proof must also handle patterns whose vertices alone do not specify the edges.

### S2. Planted laws and tails — `Planting.lean`, `Overlap.lean`, `Tails.lean`

Take independent Bernoulli bits of density $p$. Condition on no copy for $\mu$.
Choose a label $C$ uniformly, then condition on $C$ being the unique copy for
$\nu_C$. The input read drops the label. Every proper restoration is negative.
For a second copy sharing $a$ vertices and $\ell\ge1$ edges, count extensions by
a constant times $n^{v-a}$. Its probability cost under domination is $p^{m-\ell}$.
The net exponent $2-a+\theta(\ell-1)$ is nonpositive. Sum the finite overlap types
and choose $c_H$ so that planting succeeds with probability at least $1/2$ under
$\mu$. Derive the mass ratio needed by S1.

For each slot $i$, bound the number of possible interactions by

$$
Y_i=\sum_{C\ni i}\sum_{j\in C\setminus\{i\}}
          \prod_{\ell\in C\setminus\{i,j\}}x_\ell .
$$

**Risk 1.** For any requested integer $A>0$ prove that, except with probability
at most $n^{-A}$, degrees are $O(D)$ and all $Y_i=O(1/p)$. Transfer increasing
events by `CondBern.probOf_le_prior`. Expand product-law moments with
$q=\lceil(\log n)^2\rceil$. After a prefix, a new factor sharing $s>0$ required
slots and spanning $a$ vertices together with $i$ costs at most
$Kp^{-1}q^v n^{-(a-2-\theta s)}$. Use the minimum positive gap from strict
2-balance. Treat $s=0$ separately. Iterate to get $(K'/p)^q$, then use Markov
at $2K'/p$ and a union bound. A fixed raw moment gives insufficient decay here.
For $C_4$, `card_interact_le` and the exponential degree tail already control the
number of partners directly. Avoid requiring a general moment proof for that test.

### S3. Pivotal edges — `TwoSlot.lean`, `Pivotal.lean`, `Energy.lean`

**Risk 2.** Establish (6)–(7) before starting the forest induction. For a sum
$B=\sum a_iD_i$ of at most $v$ distinct stars we have $0\le a_i\le2$ and
$\sum a_i\le vn$. Prove the squared bounds on arbitrary finite workspaces.

- On free fibers show $\|D_i-X_i\|\le\sqrt p$ for $X_i$ multiplication by $x_i$.
  On forced-zero fibers both vanish. Use the degree event to bound the energy
  by $O(D)\|h\|^2$ and $\|Bh\|^2$ by $O(D^2)\|h\|^2$, with explicit tail errors.
- Define $\Lambda_{ij}$ by the allowed settings being exactly $00,10,01$.
  Prove it implies `CondBern.Interact`. Keep the stronger event for the next step.
  Off it the projections commute. On it the overlap of the two unit normals is $p$.
- For fixed $i$ at most $m-1$ such $j$ are occupied. If any exists then inserting
  $i$ creates a copy. Every such copy must use every occupied pivotal $j$, since
  deleting any one makes insertion legal. Fix one new copy to bound the count.
- Split $\sum_{j\ne i}a_j\Lambda_{ij}D_jD_i h$ by occupancy. For the empty part use
  $\|(I-X_j)u_j\|^2=p\|u_j\|^2$ with $u_j=\Lambda_{ij}D_jD_i h$. Bound the reverse
  order by Cauchy–Schwarz and the energy estimate. The target is
  $\|[B,D_i]h\|^2\lesssim pD\|h\|^2$ plus the tail error. Track the factor $p$.

Keep every estimate homogeneous in `jNormSq f` and `μ.infNormSq f`. For a bad event
of mass $\delta$, record every term $K n^u\delta\|f\|_\infty^2$ separately. Bound
the growth of the supremum norm under differences, star sums and resolvents. Choose
the tail exponent in S2 **after** counting the losses. The old `tail_le` with power
$7$ is specific to the old proof.

## 5. Finish the quadratic case first

### S4. Two successive star sums — `Powers.lean`, `TwoStars.lean`, `QueryBound.lean`

First prove the $d=2$ cases of (9) and (11) for partial sums of stars $L\le B$.
Write $M_B=I+B/R$, $F_B=M_B^{-1}$ and $J_k(B,h)=\langle h,M_B^k h\rangle$.
For $k=1$ the resolvent order is available in QQC. Squaring that order is invalid
in general. Instead expand

$$
J_2(B,h)-J_1(B,h)
 = R^{-1}\sum_i a_i\,\mathrm{Re}\langle D_i h,D_i M_B h\rangle .
$$

Commute $D_i$ past $M_B$ and apply S3. The main term is
$R^{-1}\sum_i a_i J_1(B,D_i h)$. The relative error has scale
$D/R^{3/2}=D^{-1/8}$. Absorb it for large $D$, compare $J_2(L,h)$ to $J_2(B,h)$,
then use Cauchy–Schwarz with $z=F_B^2h$ to compare inverse powers.
For the star sum expand $F_BD_i=D_iF_B-R^{-1}F_B[B,D_i]F_B$.
Prove the $k=1,2$ instances of the sum estimate in S6 with explicit errors.

Implement ordered pairs with the first edge in a fixed star and the second star
determined after the first edge. Prove the $s=0,1,2$ bounds in S6, including the
query commutator. Test both a two-edge path and two disjoint edges. For $C_4$
check $\sup_e\alpha_e+n^2\beta=O(n^{-13/6})$ for uniform $\beta$. The generic and
Ta plans may differ by a constant factor in $R$. Compare the conclusions without
identifying the smoothing matrices.

### S5. First two public results — `Bicliques.lean`, `Transport.lean`

For $2\le a\le b$ prove strict 2-balance of $K_{a,b}$ by bounding the number
of edges on $u,w$ occupied vertices on the two sides by $uw$. Treat a one-sided
star and a proper edge subset on all vertices separately. For $u,w\ge2$ use the
strict decrease of $(u+w-2)/(uw-1)$ in each variable. Every three edges form a forest.
Instantiate S4 and the query accounting in section 7 to obtain

$$
r(K_{a,b},2)=1+\frac{(a-1)(b-1)}{4(ab-1)} .
$$

Export $11/10$ and $9/8$ first. Check $13/12$ for $K_{2,2}$, $31/28$ for $K_{2,4}$
and $23/20$ for $K_{4,4}$. Padding by isolated vertices preserves every image edge
set since $H$ has no isolated vertices. Use `QAlg.restrictIdx` to simulate the public
input inside the full graph, with $n=\lfloor N/2\rfloor$ and $N\le3n$ for $N\ge2$.
Prove both directions of the promise correspondence. Vertex duplication can create
several copies and is unsuitable for this step.

## 6. Extend the degree

### S6. Powers and forest sums — `Powers.lean`, `Forests.lean`, `Mixed.lean`, `Smoothing.lean`

Extend S4 in stages, testing $d=3$ and $4$ before proving the induction for arbitrary
$d$. Parameterize by the maximum number of stars, the interaction and tail constants,
and the integer degree. For $1\le k\le d$ prove (9) and (11), up to the recorded errors.

$$
\langle h,F_B^k h\rangle\lesssim\langle h,F_L^k h\rangle,\qquad
\sum_i a_i\langle D_i h,F_B^kD_i h\rangle
 \lesssim R\langle h,F_B^{k-1}h\rangle.
$$

- For (10) split $k$ as $\lfloor k/2\rfloor+\lceil k/2\rceil$ and expand the
  two commutators. Use integer powers and positive quadratic forms where possible.
  The squared error factor $D^2R^{-3}(D/R)^{k-1}=D^{(k-d)/(d+2)}$ tends to zero
  for $k<d$. At $k=d$ it is one. Only use small-error absorption in the strict range.
  Check every occurrence of a fractional power stays in a Hilbert norm estimate.
- For (11) use the resolvent identity from S4 and induction in steps of two. Supply
  the inequality $\|h\|^2\lesssim(D/R)^{k-1}\langle h,F_B^{k-1}h\rangle$
  from the energy bound, with its tail term. Verify the $k=1$ base separately.
- Encode a rooted forest as a parent-before-child list. Each step selects one fresh
  child. The parent and all previous choices are already fixed. For $s$ varying
  children divide the squared sum by $n^s$ even on a restricted family. Extend
  nonnegative sums to whole stars only after replacing $B_C$ by the sum of the
  distinct parent stars known at that step. Remove one resolvent power per child.
- For an ordered sublist $A$, write $\mathcal D_A$ for its product of differences,
  earliest factor acting first. Expand $D_i=X_i+Z_i$ and use
  $\|Z_i\|\le\sqrt p$. Commute $X_j$ only past distinct slots. Prove the two
  inequalities in (13), including the cost $\|[X_j,[B,D_i]]\|\le4p$ for $j\ne i$.
  The argument must preserve sublist order.
- Put $h_a=F_C^a f$ and $q_a=[Q_e,F_C^a]f$. Prove (12)–(15) by induction on
  $a$ and then sublist size. For $s=|A|\le d$, the two final squared averages
  for unit input, before tail errors, must satisfy

$$
\|\mathcal D_A h_b\|_{\rm av}^2\lesssim(R/n)^s,\qquad
\|\mathcal D_A q_b\|_{\rm av}^2\lesssim p^{s+1}/R^2\quad(e\notin A).
$$

**Stopping point.** If the general power comparison remains open, retain the proved
quadratic endpoints. If the proof works through $k=4$, expose a theorem for $d\le4$
and use it for the two remaining examples. State the precise proved range.

## 7. Assemble the bound and check the patterns

### S7. Query accounting — `QueryBound.lean`, `Main.lean`, `Cycles.lean`, `Heawood.lean`

Use this assembly already for S4 with the forest estimates restricted to two slots.
For a fixed query $e$, split the error as
$(Q_e^+P_C-P_CQ_e)h_b+P_Cq_b$. Prove the following squared costs **before** dividing
by the number of labels $M$. Keep the bad-event coefficient in a separate column in Lean.

| Contribution | Labels fixed before the forest sum | Bound up to constants |
| --- | --- | --- |
| Local discrepancy, $e\in C$ | Fix both endpoints of $e$, delete it from the forest, root at those endpoints | $n^{v-2}(R/D)^d$ |
| Query error, $e\notin C$ | Fix one incident vertex of $C$. Allow both endpoints in $V(C)$. Disjoint queries cost zero | $n^{v-1}p/R^2$ |
| Query error, $e\in C$ | Fix both endpoints. When $e\in A$, apply $D_e$ last in (5) and drop it by contraction | $n^{v-2}(1+p)/R^2$ |

The family counts for $s$ varying children are $O(n^{v-2-s})$ with two fixed
endpoints and $O(n^{v-1-s})$ with one. Derive them by fixing the other free labels.
After mixture averaging and the tail choice, prove `CompBound` with nonnegative
coefficients, uniformly in the address and workspace, and prove

$$
\sup_e\alpha_e+\sum_e\beta_e
 \lesssim n^{-2}\left((R/D)^d+D/R^2\right)
 =2n^{-2}D^{-d/(d+2)}.
$$

Taking the square root and applying S1 gives $r(H,d)$. Export XOR, value-oracle
(`QAlg.simToXor`, cost factor two) and standard XOR on distinct pairs, following
[PlainEndpoints.lean](QuantumQueryProblems/FourCycle/PlainEndpoints.lean).

**Pattern checks**

- For $C_\ell$ every proper subset of edges is a forest. At $d=\ell-2$ simplify to
  $1+(\ell-2)/(2\ell(\ell-1))$. For $C_6$ test degree two, three and four in order,
  giving $21/20$, $53/50$ and $16/15$. The first degree-six test is $C_8$ at $59/56$.
- Define the Heawood graph by incidence of the seven points and seven lines of the
  Fano plane. A concrete model uses two copies of `ZMod 7` with incidence
  $y-x\in\{0,1,3\}$. Check the six distinct nonzero differences, regularity,
  connectedness, bipartiteness and absence of four-cycles. For strict 2-balance
  it suffices to show $3e(U)<5|U|-7$ for $3\le|U|<14$, then handle a proper
  edge subset on all 14 vertices. Up to five vertices use acyclicity. On six or
  seven vertices the smaller side has at most three vertices, and counting their
  pairs gives $e(U)\le |U|$. For larger sets apply the small-set bounds to the
  complement to obtain at least three boundary edges, then use cubic regularity.
  This avoids a search through $2^{21}$ edge subsets.
- Further checks once the uncolored complete host is available are
  $\Theta(2,3,3)$ at $38/35$ for $d=3$ and $K_{2,2,2}$ at $73/66$ for $d=1$.
  The triangle at $d=1$ gives $13/12$. Degree three for $C_4$ falls outside the
  forest hypothesis. A claim of optimality requires the separate obstruction proof.

## 8. Independent track for high-girth patterns

The near-quadratic result uses a different argument. Keep it under `Subgraph/Certificates/`
and reuse the uncolored copy definition and host simulation from S0 and S5. The
interpolation formula alone always gives $r<3/2$.

**G1. Search theorem.** Check the hypotheses of [Gilani and Zhou (GZ), Corollary 3.2](https://arxiv.org/pdf/2609.40263#page=15)
against the library model and formalize the result for $m$-edge certificates with
product bias $p=|\mathcal F|^{-1/m}$. If the downward-closed low sets have size
at most $d_0$ and adding one edge to $S$ makes at most
$\delta\binom{|S|}{h-1}$ certificates cross the threshold, the needed average-success
search bound has order $(\delta p^{m-d_0+(h-1)/2})^{-1/(h+1)}$.
Audit the available compressed oracle results before estimating this work. Treat a
proof taking the search theorem as a hypothesis as an intermediate result. An
unconditional endpoint requires the search theorem itself.

**G2. Random host and uniqueness.** Given a connected, strictly balanced bipartite
pattern of maximum degree $\Delta$, take $h\ge2$, $2h\le v$,
$d_0=(h-1)\Delta<m$, $0<B<v$ and $\alpha=(v-B)/m$. Check ordinary strict balance
$v e(U)<m|U|$ on nonempty proper vertex sets separately from
$|U|-\alpha e(U)\ge B$ for $|U|\ge2h$.

1. In a random bipartite host of cross density $n^{-\alpha}$ prove concentration
   of the copy count at order $n^B$ and a polylogarithmic bound on the number
   of copies extending each $h$-matching. Use the prefix moment argument from S2
   with the new overlap inequality. Bound the weighted sum over overlapping pairs
   at the same time, then fix one host satisfying all three estimates.
2. Declare subsets of matching number below $h$ low. Apply König's theorem for
   the size bound and count crossings by choosing $h-1$ old edges. Thin each
   input edge independently with retention $2^{-1/m}$. For the surviving copy
   count $Z$ prove $\mathbb E Z=1/2$ and $\mathbb E[Z(Z-1)]\le1/4+o(1)$.
   Hence $\Pr[Z=1]\ge1/4-o(1)$. Convert a promise decider to a finder by capped
   binary splitting with amplified tests, charging all queries on every input.
   Average over the masks or fix one by averaging.
3. Export the bound for every fixed loss $\xi>0$ at exponent
   $\gamma-\xi$, where
   $\gamma=\frac{B}{h+1}(1-\frac{(h-1)(\Delta-1/2)}m)$.
   Check the balanced biclique specialization against GZ Theorem 5.4, then
   for $K_{a,b}$ with $2\le h<a\le b$ check the unbalanced specialization at
   $\alpha=(a+b-2h)/(ab-h^2)$ and $B=a+b-\alpha ab$. Bound $xy$ for
   $x+y=t$ by $t^2/4$ through $t=2a$ and by $a(t-a)$ thereafter.

**G3. Choose a fixed pattern.** For prescribed girth $g\ge4$ and $\varepsilon>0$,
take $B=2h-1$. Construct a bipartite graph of girth at least $g$ with arbitrarily
large average degree by deleting short cycles. Maximize $e(U)/(|U|-B)$ over sets
of size at least $2h$. Prove both balance properties, connectedness, and
$\Delta/m\le2/\lambda$ for sufficiently large maximum $\lambda$. Choose $h$ first,
then $\lambda$ and $\xi$ with $\gamma-\xi>2-\varepsilon$. The endpoint must choose
one $H$ **before** quantifying over all sufficiently large $N$. The target is
$\Omega_H(N^{2-\varepsilon})$ with a public bipartition and at most one copy.

## 9. Acceptance checks

For each milestone, put the new proof modules in the explicit module list in
[Test/Axioms.lean](QuantumQueryProblems/FourCycle/Test/Axioms.lean) and add pins for
its main statements. Restate public endpoints without abbreviating the algorithm
or promise in [Test/Endpoints.lean](QuantumQueryProblems/FourCycle/Test/Endpoints.lean).
If adding separate drivers, import them in `QuantumQueryProblemsChecks.lean`.
Keep existing statements, tests and constants intact. Document each finished result
and its source equations in `PAPER_CORRESPONDENCE.md`.

From the repository root run the following checks after each complete milestone.

```sh
set -e
lake build FourCycle
for driver in four-cycle/QuantumQueryProblems/FourCycle/Test/*.lean
do
  lake env lean --trust=0 "$driver"
done
lake env lean --trust=0 papers/four-cycle/VerifyHeadlineTheorems.lean
git diff --check
```

Reject local warnings, unfinished proofs, `native_decide` and unlimited heartbeats.
Allow only `propext`, `Classical.choice` and `Quot.sound` in the audit.
If changing the dependency pin, also run the full `lake build` and all repository
drivers. No pin change is planned.

**Release check.** Each of the four results must have a closed proof of the stated
exponent and the promised and unrestricted decision statements. Check both yes and
no inputs exist above the size threshold. No hypothesis about comparison matrices,
tail events, search success or the choice of a good host may remain. Report the
general theorem and G1–G3 separately with their actual proved scope.

## Checks performed while planning

- At `e7ce999`, `lake build FourCycle`, both existing test drivers and
  `papers/four-cycle/VerifyHeadlineTheorems.lean` passed. The baseline audit
  covered 1,118 declarations in 22 modules with 146 pins.
- Lean accepted the specification in section 2 and verified 14 substitutions in
  the rational exponent formula by `norm_num`. These checks used temporary input
  and did not add any theorem to the library.
- A separate finite enumeration checked connectedness, minimum degree, girth
  and the proper induced-subset inequalities for the five graphs in section 1.
  It covered all 16,384 vertex subsets of the Heawood graph. Enumerating images
  of $K_{2,3}$ and deduplicating their edge sets gave zero copies in the empty
  graph, one in $K_{2,3}$ and six in $K_{3,3}$.

The new decision lower bounds and the analytic estimates remain to be proved in Lean.
