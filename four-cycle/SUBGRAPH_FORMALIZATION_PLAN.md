# Lean plan for subgraph detection lower bounds

**30 December 2026, refreshed 31 December 2026 against `0ad341f` · work in the `FourCycle`
library, namespace `QuantumQueryProblems.FourCycle.Subgraph`**

**Status (1 January 2027).** Every milestone is merged: S0–S8 (the endpoints for $K_{2,3}$,
$K_{3,3}$, $C_6$ and the Heawood graph in all four forms, and the general theorem
`interpolation_lower`) and the certificate track G1–G3. Each milestone's **Done** note in
sections 6 and 7 says what landed, with the constants as proved, where they differ from the proposals of
section 2.3 (Decision S-D3); the
[correspondence](PAPER_CORRESPONDENCE.md#subgraph-detection-the-working-notes) maps the endpoints
to the working notes. The rest of the text is the plan as written; its proposals are kept for
comparison.

The working notes extend The-Anh Ta's quadratic interpolation from the four-cycle to every
strictly 2-balanced pattern of girth at least $d+2$, with exponent
$r(H,d)=1+(1-\theta)d/(2(d+2))$. Start with the quadratic bounds for $K_{2,3}$ and $K_{3,3}$.
They test the first new exponents, the one-copy promise for an asymmetric pattern and the
interaction tail beyond rectangles. Then use $C_6$ to test the fourth-order analysis before
the Heawood graph. The $C_4$ case is the reference throughout: its quadratic bound is proved
in `Quadratic/` (milestones Q1–Q9 of [LOWER_BOUND_13_12_PLAN.md](LOWER_BOUND_13_12_PLAN.md)).
The high-girth certificate construction of section 7 is an independent track.

**What the refresh changes.** The first draft was written against `e7ce999`, before the
`Quadratic/` modules landed. This version
- maps the plan onto the landed modules: what is reused as it is, what is a template to
  generalize and what is new (section 3);
- settles the final step: the finder of Q9, not a two-sided decision lemma (section 4);
- freezes the statements, type-checked at `0ad341f`, with proposed numerals (section 2);
- records a step-by-step check of both notes and the gaps a Lean proof must fill (section 5);
- re-cuts the milestones with their dependencies (section 6) and lists the decisions (section 9).

## 1. Scope and deliverables

| Pattern | $v$ | $m$ | $\theta$ | Gap $\gamma_H$ | $d$ | $b$ | Exponent | Proposed theorems |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| $C_4$ | 4 | 4 | $2/3$ | $1/3$ | 2 | 1 | $13/12$ | restatement of `Quadratic.unique_bipartite_detection_lower` |
| $K_{2,3}$ | 5 | 6 | $3/5$ | $1/5$ | 2 | 1 | $11/10$ | `k23_…` |
| $K_{3,3}$ | 6 | 9 | $1/2$ | $1/2$ | 2 | 1 | $9/8$ | `k33_…` |
| $C_6$ | 6 | 6 | $4/5$ | $1/5$ | 4 | 2 | $16/15$ | `c6_…` |
| Heawood | 14 | 21 | $3/5$ | $2/5$ | 4 | 2 | $17/15$ | `heawood_…` |

Here $\theta=(v-2)/(m-1)$, $b=\lceil d/2\rceil$ is the resolvent power, and $\gamma_H$ is the
least value of $v(J)-2-\theta(|J|-1)$ over proper edge sets $J$ with $|J|\ge2$ ($v(J)$ counts
endpoints). Strict 2-balance is $\gamma_H>0$; the gap enters the interaction tail (S2).

Each target is a **bounded-error decision bound** with explicit constants, in four forms
(section 2.3): a public bipartition with at most one copy, arbitrary graphs, the value oracle
and the standard oracle on distinct pairs. All four patterns are bipartite, so the analysis
runs on the square bipartite host $K_{n,n}$, and the arbitrary-graph forms follow by
restriction, as in `Lower.Main` and `Quadratic.Main`.

The general theorem `interpolation_lower` takes any finite simple graph $H$ with the hypotheses
of the notes (section 2.2, `InterpHyp`): connected, minimum degree at least two, strictly
2-balanced, $1\le d$, and every set of at most $d+1$ edges acyclic (girth at least $d+2$).
These give $m\ge v\ge3$, so $0<\theta<1$. Non-bipartite patterns need the complete host
$K_n$ (Decision S-D2).

**Sources and status.** The baseline is `0ad341f` on the branch `four-cycle-subgraph-plan`
(Lean `v4.35.0-rc2`, Mathlib `065356127b1d`, `QuantumQueryComplexity` (QQC) at `194b3f5`).
The [correspondence](PAPER_CORRESPONDENCE.md) records the proved $19/18$ and $13/12$ lower
bounds and the $5/4$ upper bound, and, since this plan's milestones landed, its endpoints. The working notes dated 30 December 2026 live outside this
checkout, in `output/pdf/` beside the repository; their SHA-256 are listed at the end.

- `subgraph-interpolation.tex`, pp. 1–8, equations (1)–(16): the proof to formalize.
  Pp. 9–11 (the obstruction (17), optimality, the full interpolant, projective planes and the
  families approaching $3/2$) are outside the Lean targets.
- `high-girth-certificates.tex`, pp. 1–3: the construction of section 7.
- `subgraph-novelty.tex`, `four-cycle-interpolation.tex`, `triangle-interpolation.tex`:
  motivation, comparisons and obstructions. They make no Lean claims. The triangle note's
  sparse finder (p. 2) is the vertex-mask finder of section 4 for $v=3$.

## 2. The statements

### 2.1 Conventions

The read is `Lower.adjRead` on `Sym2 (Fin N)` (diagonal pairs read `0`), the standard read is
`Plain.offRead` on `Plain.OffDiag N`, and the public bipartite input is the cross-edge bits
`x : Fin a × Fin b → Bool` of `bipGraph x` on `Fin a ⊕ Fin b` with $a=\lfloor N/2\rfloor$,
$b=\lceil N/2\rceil$. Containment is Mathlib's `H ⊑ G` (an injective homomorphism; extra edges
allowed). Copies are counted by **distinct image edge sets**, so both orientations of an
asymmetric bipartite pattern count, and automorphic labelings count once. The promise is at
most one copy. The planted label never enters a statement. Correctness is
`XorComputesWithErrorOn` (or `ComputesWithErrorOn`, `PlainComputesWithErrorOn`) at error
$1/3$ on every input of the domain, as in `Quadratic.Main`.

### 2.2 Frozen definitions

The following block was type-checked against `0ad341f` (section "Checks performed"), together
with the statements of 2.3–2.5, which were left as `sorry`. It is the content of the proposed
`Subgraph/Basic.lean` and `Subgraph/Patterns.lean`.

```lean
import QuantumQueryProblems.FourCycle.Quadratic.Main
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open scoped SimpleGraph

namespace QuantumQueryProblems.FourCycle.Subgraph
open Lower Plain

/-- `G` contains a copy of `H` (extra edges allowed). -/
noncomputable def answer {V U : Type} (H : SimpleGraph V) (G : SimpleGraph U) : Bool := by
  classical exact decide (H ⊑ G)

/-- The copies of `H` in `G`, counted by image edge sets. -/
noncomputable def copies {V U : Type} [Fintype V] [Fintype U] (H : SimpleGraph V)
    (G : SimpleGraph U) : Finset (Finset (Sym2 U)) := by
  classical
  exact (Finset.univ.filter fun f : V ↪ U => ∀ u w, H.Adj u w → G.Adj (f u) (f w)).image
    fun f : V ↪ U => H.edgeFinset.image (Sym2.map f)

/-- Public bipartite inputs with at most one copy of `H`. -/
abbrev PromisedCopies {V : Type} [Fintype V] (H : SimpleGraph V) (a b : ℕ) : Type :=
  {x : Fin a × Fin b → Bool // (copies H (bipGraph x)).card ≤ 1}

/-- The endpoints of a set of edges. -/
def support {V : Type} [Fintype V] [DecidableEq V] (J : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun u => ∃ e ∈ J, u ∈ e

/-- The hypotheses of the notes' theorem (2) at degree `d`, with (1) as `strict2bal`. -/
structure InterpHyp {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (d : ℕ) : Prop where
  connected : H.Connected
  two_le_degree : ∀ u, 2 ≤ H.degree u
  strict2bal : ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
    ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
      < ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)
  one_le : 1 ≤ d
  acyclic : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
    (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic

/-- `r(H, d) = 1 + (1 − θ) d / (2(d + 2))` with `θ = (v − 2)/(m − 1)`. -/
noncomputable def expo {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) : ℝ :=
  1 + (1 - ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1)) * d / (2 * (d + 2))

/-- Points and lines of the Fano plane: `x ~ y ↔ y − x ∈ {0, 1, 3}` in `ZMod 7`. -/
def heawoodRel : ZMod 7 ⊕ ZMod 7 → ZMod 7 ⊕ ZMod 7 → Prop
  | .inl x, .inr y => y - x ∈ ({0, 1, 3} : Finset (ZMod 7))
  | .inr y, .inl x => y - x ∈ ({0, 1, 3} : Finset (ZMod 7))
  | _, _ => False

def heawood : SimpleGraph (ZMod 7 ⊕ ZMod 7) where
  Adj := heawoodRel
  symm := ⟨by intro u w h; cases u <;> cases w <;> simp_all [heawoodRel]⟩
  loopless := ⟨by intro u h; cases u <;> simp [heawoodRel] at h⟩

abbrev K23 : SimpleGraph (Fin 2 ⊕ Fin 3) := completeBipartiteGraph (Fin 2) (Fin 3)
abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)
abbrev C6 : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6
```

The decidability instances (`heawoodRel` by cases; `heawood.Adj`, `K23.Adj` and `K33.Adj` by
`inferInstanceAs`) and the checks `expo K23 2 = 11/10`, `expo K33 2 = 9/8`, `expo C6 4 = 16/15` and
`expo heawood 4 = 17/15` (by `decide` on the edge counts, then `norm_num`) were part of the
checked file.

### 2.3 Endpoints

The shape is that of `Quadratic.Main`. For $K_{2,3}$, with the proposed numerals:

```lean
theorem k23_unique_bipartite_detection_lower {N : ℕ} (hN : 10 ^ 300 ≤ N) {W : Type}
    [Fintype W] [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies K23 (N / 2) (N - N / 2) => x.1)
      (fun x => answer K23 (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 60 ≤ t

theorem k23_detection_lower {N : ℕ} (hN : 10 ^ 300 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K23 G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 60 ≤ t

theorem k23_detection_lower_std ...   -- `ComputesWithErrorOn`, bound N^{11/10}/(2·10⁶⁰)
theorem k23_detection_lower_plain ... -- `PAlg (OffDiag N)`, `offRead`, bound N^{11/10}/10⁶⁰
```

The other targets have the same four forms, `k33_…`, `c6_…` and `heawood_…`:

| Pattern | Pattern term | $d$ | Exponent literal | Proposed $N_0$ | Proposed $C$ |
| --- | --- | ---: | --- | ---: | ---: |
| $K_{2,3}$ | `K23` | 2 | `(11 : ℝ) / 10` | $10^{300}$ | $10^{60}$ |
| $K_{3,3}$ | `K33` | 2 | `(9 : ℝ) / 8` | $10^{300}$ | $10^{60}$ |
| $C_6$ | `C6` | 4 | `(16 : ℝ) / 15` | $10^{400}$ | $10^{100}$ |
| Heawood | `heawood` | 4 | `(17 : ℝ) / 15` | $10^{400}$ | $10^{100}$ |

The value-oracle forms divide by $2C$; the standard-model forms keep $C$, as in
`Quadratic.Main`. **The numerals are proposals** (Decision S-D3). They are sized from the two
thresholds the proof imposes, with an assumed combinatorial constant $K_\circ=10^{10}$ (a count
of overlap types, not the small moment constant $K$ of S2) and $c_H=10^{-6}$:
- the moment tail (S2) needs $K_\circ q^v\le n^{\gamma_H}$ with about $A'\log_2n$ moments; at
  the illustrative $A'=2v+22$ and $q=\lceil A'\log_2n\rceil$ this gives about
  $n\ge10^{156}$ for $K_{2,3}$, $10^{67}$ for $K_{3,3}$, $10^{180}$ for $C_6$ and $10^{182}$
  for Heawood (an illustrative estimate written before S2: the moment count of S2 is
  $q=(A+3)\lceil\log_2n\rceil$, `momentOrder`, and its threshold is $(vq)^v\le n^\gamma$;
  see gap a);
- absorbing the errors $D^{(k-d)/(d+2)}$, $k<d$, of (8) against constants of size $10^6$ needs
  $D^{1/(d+2)}\ge10^6$ with $D=c_Hn^{1-\theta}$: about $10^{75}$, $10^{60}$, $10^{210}$ and
  $10^{105}$.

The same rule gives $10^{90}$ for $C_4$, where Q8 reached $n\ge10^{19}$, so these values are
conservative. The constant $C$ collects the finder factor $2^v\cdot192(v+2)$ of section 4,
$c_H^{-d/(2(d+2))}$, $\sqrt{K_H}$ for the constant $K_H$ of the closing condition (S4, S8) and
$3^r$ from $N\le3n$ (as in Q9, where $3^{13/12}\le4$); $10^{60}$ and $10^{100}$ leave room
for the unknown combinatorial constants of S2–S8. The $13/12$ plan proposed $10^{30}$ and
$10^{24}$ (its D3), and Q9 reached $10^{20}$ and $10^{12}$. The numerals become final, as
protected statements, when each endpoint lands (S5, S8).

### 2.4 The general theorem

```lean
theorem interpolation_lower {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (hH : InterpHyp H d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun G : {G : SimpleGraph (Fin N) // (copies H G).card ≤ 1} => adjRead G.1)
        (fun G => answer H G.1) (1 / 3) →
      c * (N : ℝ) ^ expo H d ≤ t
```

Its unrestricted corollary replaces the promise subtype by all graphs. The constants are
existential here (Decision S-D4): they depend on $H$ through $v$, $m$, $d$, $|\mathrm{Aut}\,H|$
and $\gamma_H$, and a closed form would have to be tracked through every estimate.

### 2.5 Statement checks (part of S0)

- `answer H G = true ↔ (copies H G).Nonempty`; copies are invariant under graph isomorphism,
  and padding by isolated vertices (as `Lower.padIdx` does) preserves every image edge set,
  since $H$ has no isolated vertices.
- `copies (cycleGraph 4) G = fourCycles G` (both are images of the labelled four-cycles under
  `cycleEdges`), hence `answer (cycleGraph 4) G = Lower.fourCycleAnswer G` and
  `PromisedCopies (cycleGraph 4) a b = Lower.PromisedBip a b`. The $C_4$ restatement
  `c4_unique_bipartite_detection_lower` follows from
  `Quadratic.unique_bipartite_detection_lower`; no new $C_4$ proof is planned.
- $K_{2,3}$ has one copy in $K_{2,3}$, six in $K_{3,3}$ (three for each placement of its
  2-side, so a count of three would expose a missing orientation) and none in the empty graph.
  In $K_{n,n}$ it has $2\binom n2\binom n3$ copies.
- Both yes and no instances exist above $N_0$ for every endpoint (the release check of
  section 8), and `InterpHyp` holds for each pattern at its degree.

## 3. What exists and what is new

All proposed files are relative to `four-cycle/QuantumQueryProblems/FourCycle/Subgraph/`. QQC
paths are relative to `QuantumQueryComplexity/Quantum/`. Every name below was checked at
`0ad341f` (QQC at `194b3f5`). Equation numbers without a prefix are those of
`subgraph-interpolation.tex`; [Ta, …] refers to the $13/12$ manuscript and CGZ to the library's
source for `CondBern`.

**Reused as they are.** These results are stated for an arbitrary `CondBern ι`, arbitrary
weights or an arbitrary comparison map, so they apply to the law of copies without change.

| Module | Declarations | Use |
| --- | --- | --- |
| QQC `Records/CondBern` | `CondBern` (any forbidden family of coordinate sets), `CondBern.Interact` (CGZ (4.16)), `CondBern.interactOp`, `CondBern.jNormSq_condDiff_mul_eq` | the law of copies, interactions, the fiber computation of (5) |
| QQC `Records/Domination` | `CondBern.probOf_le_prior` | degree and $Y_i$ tails under $\mu$ |
| QQC `Records/Resampling`, `Records/Resolvent` | `FinDist.varOp`, `resolvent`, `FinDist.lemma_4_2` (Hermitian with $0\le F^2\le F\le I$, $F\lvert\rho\rangle=\lvert\rho\rangle$, supremum contraction, order, the commutator identity, $\langle Ff,HFf\rangle\le\tfrac R4\Vert f\Vert^2$), `commutator_resolvent`, `mul_resolvent` | $F_C=(I+B_C/R)^{-1}$ |
| QQC `Records/Interaction`, `Records/PhaseCommutator` | `CondBern.lemma_4_3` ((4.17): $[D_i,D_j]^\dagger[D_i,D_j]\le p^2A_{ij}$), `FinDist.recordComm` ($K_e$), `CondBern.recordComm_sq_le` ($\Vert K_e\Vert\le2\sqrt p$), `CondBern.condDiff_comm_recordComm_sq_le` ($\Vert[D_i,K_e]\Vert\le2p$, $i\ne e$) | (13), (15) |
| QQC `Transfer/Sector`, `Transfer/Comparison`, `Transfer/Verifier` | `CompBound`, `theorem_4_1_std`, `Verifier`, `QAlg.appendVerifier` | the final step (section 4) |
| QQC `CoherentMajority`, `SelectRoutine`, `Routine`, `RobustSearch/Defs`, `JointState/Restrict`, `JointState/Success` | `powRoutine`, `majReadout`, `maj_twelve_le`, `QRoutine.sig`, `QRoutine.conjFixed`, `signMat`, `QAlg.restrictIdx`, `xorSuccessProbOn_restrictIdx`, `QAlg.simToStd`, `QAlg.simToXor` | the finder and the transport |
| `Quadratic/SecondOrder` (Q1) | `InteractionBound`, `InteractionBound.mono`, `xOp`, `zOp`, `zOp_sq_le` ($\Vert Z_i\Vert\le\sqrt p$), `commute_xOp_condDiff`, `condDiff_comm_zOp_of_ne`, `xOp_comm_varOp_comm` ($[X_j,A_i]=w_j[X_j,[D_j,D_i]]$), `jNormSq_xOp_comm_varOp_comm_le` ($\Vert[X_j,A_i]\Vert\le4p$), `sum_jNormSq_interactOp_le`, `sum_jNormSq_varOp_comm_condDiff_le`, `jNormSq_varOp_comm_condDiff_le` (CGZ (4.29)) and its simplified form `jNormSq_varOp_comm_condDiff_le'` | (6) with the degree event, (7) summed over a star, the $X/Z$ algebra of (13) |
| `Quadratic/Resolvents` (Q2) | `energy_resolvent_le_re_jInner`, `jNormSq_varOp_mul_resolvent_le` ([Ta, (21)]), `sum_jNormSq_resolvent_condDiff_le` ([Ta, Lemma 12, (22)]), `jNormSq_resolvent_le_partial` (Lemma 13′, the resolvent form of [Ta, Lemma 13]), `jNormSq_condDiff_condDiff_resolvent_le`, `energy_condDiff_resolvent_le` | (9) and (11) at $k=2$; (9) at $k=1$ is clause 4 of `FinDist.lemma_4_2`, and the generic (11) at $k=1$ is new (S3) |

In the notation of the notes: (9) at $k=1$ is clause 4 of `FinDist.lemma_4_2` (a larger
generator gives a smaller resolvent), and Lemma 13′ (`jNormSq_resolvent_le_partial`,
$\Vert F_Hv\Vert^2\le5\Vert F_Lv\Vert^2+\text{tail}$) is (9) at $k=2$. [Ta, Lemma 12]
(`sum_jNormSq_resolvent_condDiff_le`, $\sum_iw_i\Vert FD_ig\Vert^2\le3\,\mathcal E_H(Fg)+
\text{tail}$) followed by [Ta, (21)] (`energy_resolvent_le_re_jInner`, $\mathcal E_H(Fg)\le
R\langle g,Fg\rangle$, the step $S_0(Fh)\le R\langle h,Fh\rangle$ of (11)) is (11) at $k=2$.

(11) at $k=1$, $\sum_iw_i\langle D_if,FD_if\rangle\lesssim R\Vert f\Vert^2$, is **not** in Q2.
Its rectangle form is `starAvg_block` (`Lower/StarAverages`, from the $19/18$ formalization),
which Q5 reused (`Quadratic/Smoothing`). It goes through `CondBern.lemma_4_5`, which needs a
good event determined outside the star and $pd\le1/10$. That route does not generalize: for
$K_{2,3}$ a copy through two slots of the star of a degree-3 vertex uses a third slot of the
same star, so the interaction inside a star changes while its exterior is fixed. S3 proves the
generic form from `InteractionBound` alone (section 6); the audit of this plan checked it in
Lean from Q1 and the resolvent results: for $R\ge1$,
$\sum_iw_i\,\mathrm{Re}\langle D_if,FD_if\rangle$ is at most
$3R\Vert f\Vert^2+16p^2w_{\max}^3\delta R^{-2}\Vert f\Vert_\infty^2$, where $\delta$ bounds the
probability of the bad event.

**Templates to generalize.** These modules fix the rectangle family or $m=4$. The new files
copy their proofs with copies of $H$ in place of rectangles. No existing statement changes.

| Existing | Specific to rectangles through | New file |
| --- | --- | --- |
| `Lower/Distributions`: `negCB`, `posDist`, `posMix`, `posDist_mass_eq`, `rC_le` | the forbidden family and the overlap count of planting | `Laws` |
| `Lower/Interactions`: `maxDegIn`, `dThr`, `negDist_probOf_maxDegIn_gt`, `card_interact_le`, `hC`, `sum_hC_interact_le`; `Quadratic/RectHypotheses`: `interactionBound_hC` | the bound $6D^2$ on the interaction count. It holds for bicliques: any two edges of a copy of $K_{a,b}$, $a,b\ge2$, lie in a four-cycle of that copy, so `card_interact_le` applies. A quadratic degree bound fails in general: for $C_6$ there are inputs of maximum degree $D$ in which at least $D(D-1)^3$ slots interact with one slot ($320>150=6\cdot5^2$ at $D=5$); two disjoint depth-four trees hanging from the two ends of the slot, with $D$ children at each root and $D-1$ below, give $2D(D-1)^3$, since joining either root to a depth-four leaf of the other tree closes a six-cycle through the slot. Where it holds, $pD^2=c^3n^{2-3\theta}$ still grows for $K_{2,3}$ and $K_{3,3}$ ($\theta<2/3$), so $pd_{\rm int}\le2/5$ fails. S2 bounds the count through the $Y_i$ moments for every pattern | `Tails`, `Hypotheses` |
| `Quadratic/Interpolation` (Q3): `elevenMap`, `mixDiff`, `jNormSq_mixDiff_le`, `phaseComm_elevenMap_mul_of_mem` | $m=4$, $d=2$ | `Local` |
| `Quadratic/Families` (Q4): `AdmFamily`, `AdmFamily.sum_le_sum_star`, the classes of Lemma 18 | two slots of a rectangle | `Families`, then `Forests` |
| `Quadratic/Smoothing` (Q5): `vertWeight`, `varOp_vertWeight`, `vertAvg`, `vertAvg_le_starAvg`, `interactionBound_vertWeight` ($\lvert V\rvert\le4$), `famMixSq_smoothed_le` | `negCB n q` and four vertices | `Smoothing` |
| `Quadratic/QueryError` (Q6): `queryErr`, `queryErr_eq`, `famMixSq_queryErr_le` | the same | `QueryError` |
| `Quadratic/QueryBound` (Q7): `upsilonOf`, `upsilonOf_mulVec_ket`, `jNormSq_phaseComm_upsilonOf`, `queryBound13` | blocks indexed by rectangles, Lemma 18 | `QueryBound` |
| `Quadratic/Parameters`, `Quadratic/Main` (Q8, Q9) | the exponent $13/12$ | `Parameters`, `Main` |
| `Lower/Masks`, `Lower/MaskedFinder`, `Lower/Verifier`: `maskIn`, `maskIdx`, `hasRect_maskIn`, `walshCoeff_rectMask` ($-1/8$), `decode_rectMask`, `maskedFinder`, `maskedFinder_successProbOn`, `rectVerifier` | four vertices and a rectangle output | `Masks`, `Finder`, `Verifier` |
| `Lower/Main`: `widen`, `promised_of_bip`, `PromisedBip`, `hasFourCycle_map_iff` | rectangles and four-cycles (the generic part of the transport is reused as it is, below) | `Transport` |

**Transport reused as it is.** `Lower.padIdx`, `Lower.bipEmb`, `Lower.liftBip`,
`Lower.crossIdx`, `Lower.adjRead_liftBip`, `Lower.xorComputes_restrictIdx`, `Plain.OffDiag` and
`Plain.offRead` mention no four-cycle. Of the private helpers, `padRead_some_val` (the library
read restricted to distinct pairs is the standard read) gives the standard-model lower bounds and
is repeated, as `Quadratic.Main` already does (Decision D4 of the $13/12$ plan);
`padRead_offIdx` (the standard read padded with diagonal zeros) is the converse direction.

**New, without a template.** The $Y_i$ moment tail (S2); the generic (11) at $k=1$ (S3);
(9)–(11) for $3\le k\le d$ (S6);
rooted-forest families, the ordered-sublist algebra (13) and the smoothing estimates (12),
(14), (15) for $b\ge2$ (S7); pattern facts such as the strict 2-balance of the Heawood graph
(S0); and the complete host for the general theorem (S8).

**Abstract host.** S1–S4 and S6–S7 are stated over a finite host with a size parameter $n$: a
slot type `ι` (the addresses), a vertex type, the two distinct endpoints of each slot, stars,
and the family of copies as edge sets together with their labelings $V(H)\to$ vertices. Its
fields, proved once per host: there are at most $2n$ vertices, every star has at most $n$ slots
and there are at most $n^2$ addresses (the square host $K_{n,n}$ has side length $n$, $2n$
vertices, stars of $n$ slots and $n^2$ addresses; the complete host `OffDiag n` has $n$
vertices, stars of $n-1$ slots and $\binom n2$ addresses); a slot is determined by its endpoints
(so a child label is determined by its edge); the number $M$ of copies lies between explicit
multiples of $n^v$; the overlap types of planting; the prefix-extension counts of S2; and the
forest families. For a query $e$ the families are of two kinds (notes, p. 8): copies containing
$e$, with both endpoints fixed, $O(n^{v-2-s})$ families; and copies not containing $e$ that meet
a specified endpoint of $e$, $O(n^{v-1-s})$ families. In the second kind the other endpoint of
$e$ may also be a vertex of the copy (deleting a perfect matching of $K_{3,3}$ leaves a
six-cycle, and each deleted edge has both endpoints on it), so such a copy is counted at most
twice and $a_e=\lvert e\cap V(C)\rvert\le2$; the rectangle partition of Q4 does not carry over
literally. The square bipartite host is the first instance; the complete host `OffDiag n` is the
second (Decision S-D2).

## 4. The final step: a finder, not a decision lemma

The notes conclude by a two-sided decision argument ((3), checked in section 5): after
amplification to error $\eta$, $\sqrt{1-\eta}-L\sqrt\eta\le t\varepsilon$, where $L$ bounds the
absolute row sums of $U$. The first draft planned that route (its S1.4). It needs two things
the library does not have:
1. a supremum-norm bound `ν.infNormSq (Υ * f) ≤ L ^ 2 * μ.infNormSq f` for the comparison map,
   with the weights $\sqrt{\nu/\mu}$ and $L=\sum_{j\le d}\binom mj2^j$;
2. a two-sided transfer theorem: the library's `theorem_4_1` is one-sided, with exact
   verification (`FinDist.goodMask_const_mul_eq_zero`).

Amplification is available. `amplify` itself gives $2^k\varepsilon^{\lceil k/2\rceil}$, which
does not decay at $\varepsilon=1/3$, but `amplify_plurality`,
`fortythree_mem_queryCounts_sixteenth` (QQC `Plurality`) and `exists_alg_amplify` (QQC
`DualAlgorithm`), composed with the oracle simulations, turn a $q$-query XOR decider at error
$1/3$ into a finite-workspace XOR decider at error $2^{-s}$ with $688sq$ queries for every
$s\ge1$ (checked in Lean by the audit of this plan).

**Recommended (Decision S-D1): the finder route of Q9.** Lee's masked finder generalizes from
rectangles to any pattern, as the triangle note already observes for $v=3$:
- *Masks.* A mask $s$ keeps the vertices with $s_w=1$; the masked input keeps the slots whose
  endpoints are both kept. Masking removes edges, so it keeps the promise. If $C$ is the only
  copy, the masked answer is $\prod_{w\in V(C)}s_w$, because $H$ has no isolated vertex.
- *Walsh amplitude.* The coefficient at $1_{V(C)}$ of the signed uniform superposition is
  $\mathbb E_s(-1)^{\sum_{w\in V(C)}s_w}(1-2\prod_{w}s_w)=-2(-1)^v2^{-v}$, of size $2^{1-v}$
  ($-1/8$ at $v=4$, `walshCoeff_rectMask`).
- *Amplification.* With $12k$ copies (`powRoutine`, `maj_twelve_le`) the state is within
  $2^{1-k/2}$ of the ideal one, as in `qNormSq_signedRun_sub_le`. Taking $k=2v+4$ gives success
  at least $(2^{1-v}-2^{-1-v})^2=\tfrac94 4^{-v}$ on every input with exactly one copy, at
  $2\cdot12k\cdot2t=96(v+2)t$ value queries ($C_4$ used $k=14$: $672t$ and $49/4096$).
- *Verifier.* The output is the measured mask, read as a vertex set $S$. The verifier rejects
  unless $\lvert S\rvert=v$; otherwise it reads the slots joining two vertices of $S$ (at most
  $v^2$ ordered pairs, so `Verifier ι O (v ^ 2)`, with pairs that are not slots sent to a fixed
  slot whose bit is ignored) and accepts when the bits read contain a copy of $H$ on $S$. It
  accepts $S=V(C)$ on every input whose only copy is $C$ and rejects every output on copy-free
  inputs: the hypotheses `hcomplete` and `hsound` of `theorem_4_1_std`. A vertex set suffices
  even when the vertices do not determine the copy.
- *Conclusion.* `theorem_4_1_std` at $q=96(v+2)t$ value queries, whose factor is $2q+v^2$,
  gives $\tfrac32 2^{-v}\le(192(v+2)t+v^2)\sqrt{\sup_e\alpha_e+\sum_e\beta_e}$
  ($C_4$: $\tfrac7{64}\le(1344t+4)\sqrt{\cdots}$). Its full contract: the matrix $\Upsilon$ of
  the stacked map $f\mapsto(P_CF_C^bf)_C$ in ket coordinates maps $\lvert\mu\rangle$ to
  $\lvert\nu\rangle$ (`hΥ`, from $P_C1=1$ and $F_C\lvert\mu\rangle=\lvert\mu\rangle$, the
  generalization of `upsilonOf_mulVec_ket`); $\alpha,\beta\ge0$; the verifier hypotheses
  `hcomplete` and `hsound`; and `CompBound` on the verifier workspace `VerWS`. It needs neither
  $L$ nor a supremum-norm bound for $\Upsilon$, since the verifier never accepts on the negative
  side.

The finder is independent of the analysis: it needs only S0 and the laws of S1, so it can be
built in parallel (S5).

## 5. Check of the notes

### 5.1 `subgraph-interpolation.tex`, pp. 1–8

Every step was rechecked by hand; the exact rational claims were also checked by machine
(section "Checks performed"). **No error was found.** The table lists each step, its status
and what the Lean proof must add.

| Step | Status | Lean consequence |
| --- | --- | --- |
| (1), (2), the exponent table | All 20 entries of the table (six patterns, degree budgets 1–4) and the cycle, biclique, $\mathrm{PG}(2,q)$, $\Theta(2,3,3)$ ($38/35$) and $K_{2,2,2}$ ($73/66$) values agree with $r(H,d)$ under the degree budget; strict 2-balance holds for the twelve patterns enumerated | exponents by `norm_num` (done for the four targets) |
| Model: $M=(n)_v/\lvert\mathrm{Aut}H\rvert$, parameters, (4) | $(R/D)^d=D/R^2=D^{-d/(d+2)}$ at $R=D^{(d+1)/(d+2)}$; $1/\varepsilon\asymp n^{r(H,d)}$ | `Parameters` |
| (3), comparison and cost | Correct: the address components of one query are orthogonal, with squared norms summing to at most 1 and squared sup norms to at most $\binom n2$, so each query adds at most $\varepsilon$; $U$ acts on inputs only, so it commutes with the acceptance projection, and row sums at most $L$ bound the image of the negative accepting part by $L\sqrt\eta$ in sup norm | not used (section 4) |
| $U1=1$, row sums | $F_C$ is a convex combination of powers of a stochastic matrix; $\partial_A1=0$ for $A\ne\varnothing$; $L=\sum_{j\le d}\binom mj2^j$ | constant preservation only |
| Planting, $\nu_C(z)$ | Exponent $2-a+\theta(\ell-1)$ is negative for $\ell\ge2$ by (1) and $0$ only at $\ell=1$, $a=2$; the mass formula follows by comparing $\mu(G_C)$, $\mu(z,\varnothing)$ and $\pi_{\rm ext}$ | explicit $c_H$ and $r_C\le4$ |
| (5) | Exact: on the free fiber the contribution is $p^{\lvert A\rvert}\mu(z,\varnothing)\Vert\partial_Ah\Vert^2$ for every order of the differences | `Local` |
| $Y_i$ tail | $\mathbb E Y_i\asymp c^{m-1}/p$; the $s>0$ step costs $p^{-1}q^vn^{-(a-2-\theta s)}$ with $a-2-\theta s\ge\gamma_H$ | Risk 1; $q\asymp\log n$, not a fixed moment |
| (6) | $\Vert Z_i\Vert=\sqrt p$ (eigenvalues $\pm\sqrt p$); $\Vert Bh\Vert^2\le\mathcal E_B(Bh)^{1/2}\mathcal E_B(h)^{1/2}$ | reuse Q1 |
| $\Lambda_{ij}$, (7) | Off $\Lambda_{ij}$ the two projections commute (the allowed set is a down-set); on it the range vectors have overlap $p$ and $\Vert[D_i,D_j]\Vert=p\sqrt{1-p^2}$; at most $m-1$ occupied pivotal $j$; $\Vert(I-X_j)u\Vert^2=p\Vert u\Vert^2$ on the range of $D_j$ | (7) is stronger than CGZ (4.29) for a single slot (S-D6) |
| (8) | $D^2R^{-3}U_0^{k-1}=D^{(k-d)/(d+2)}$ | `Parameters` |
| (9), (10) | $J_{k+1}-J_k=\langle V^{(j)},V^{(l)}\rangle$; the error exponent of $U_0$ is at most $(k-1)/2$; the induction and the final Cauchy–Schwarz are correct | half powers replaced (gap c) |
| (11) | $FD_i=D_iF-R^{-1}FA_iF$; $S_0(Fh)\le R\langle h,Fh\rangle$; the Jensen step | Jensen replaced (gap d) |
| Forests, (12) | $2b\ge r$ gives $F^{2b}\preceq F^r$; $L_j$ is fixed before child $j$; the enlargement to a whole star is legitimate | encoding (gap e) |
| $W_A$, (13) | $X_j$ commutes with $D_i$, $i\ne j$; $[X_j,A_i]=a_j[X_j,[D_j,D_i]]$, norm at most $4p$; the sublists keep their order | `Forests` |
| (14), (15) | The resolvent identities are exact; $(\sqrt D/R)(D/R)^{s/2}\le1$ for $s\le d$; $q_a=Fq_{a-1}+a_eR^{-1}FK_eh_a$ | `Smoothing` |
| (16), counting, three costs | $-2\sum_{\lvert A\rvert=d}\partial_A$ is exact; $s+1<g$ makes $A\cup\{e\}$ a forest; the costs $n^{v-2}(R/D)^d$, $n^{v-1}p/R^2$, $n^{v-2}/R^2$ divided by $M$ give (4) | `QueryBound` |

### 5.2 `high-girth-certificates.tex`, pp. 1–3

The derivation is consistent; the external inputs are not checked here.
- With $p=\Theta(n^{-b/m})$, $\delta=(\log n)^{v+2}$ and $d=(h-1)\Delta$, the bound of GZ
  Corollary 3.2 becomes $n^{\gamma-o(1)}$ with $\gamma$ as in (2). The specialization to
  $K_{r,r}$ ($b=2hr/(r+h)$, $a=2/(r+h)$, (1) tight at $t=2h$ and $t=2r$) reproduces GZ
  Theorem 5.4, and $65821/42800$ at $r=100$, $h=7$ is exact. The unbalanced specialization
  of G2, $K_{r,s}$ with $2\le h<r\le s$, $\alpha=(r+s-2h)/(rs-h^2)$ and $B=r+s-\alpha rs$,
  satisfies (1): with $e(U)\le t^2/4$ for $t\le2r$ and $e(U)\le r(t-r)$ beyond, the bound is
  concave on $[2h,2r]$ and linear on $[2r,r+s]$, with equality at $t=2h$ and $t=r+s$ and
  excess $(s-r)(\alpha r-1)\ge0$ at $t=2r$, since $\alpha r\ge1$ is $(r-h)^2\ge0$.
- Host: the relative variance $n^{-t+a\ell}$, the prefix moment $z^vn^{b-\lvert U\rvert+ae(U)}$,
  the overlap sum $n^{-t+v\ell/m}$, and $\Pr[Z=1]\ge\mathbb E[Z(2-Z)]\ge1/4-W$ are correct;
  König bounds the low sets by $d$ edges, and each crossing uses $h-1$ edges of $S$.
- Pattern choice: maximality of $e(U)/(\lvert U\rvert-b)$ is (1) with $a=1/\lambda$; the minimum
  degree, $\Delta/m\le2/\lambda$ for $v\ge2b$, both balance properties and connectedness follow;
  the $\mathrm{PG}(2,q)$ estimate $t-ae(U)-b\ge(1-t/v)[(1-b/v)ct-b]$ is an identity after the
  spectral bound $2e(U)\le kt^2/v+\sqrt q\,t(1-t/v)$.
- Gap: the note's paraphrase of GZ Corollary 3.2 (lines 82–90) leaves two qualifications to
  the context. $d<m$ comes from line 67, not from the paraphrase itself, and the bound must be
  uniform in $\delta$, since $\delta=(\log n)^{v+2}$ grows with $n$. Read alone, the paraphrase is
  false without $d<m$ (the second counterexample of G1), and a bound that is not uniform in
  $\delta$ would not give the application. G1 states both, with $\delta\ge1$, which the
  application satisfies.
- **Not checked:** the hypotheses and constants of GZ Corollary 3.2, Lemma 5.5, Theorem 5.4 and
  Corollary 5.7 (arXiv 2609.40263) against the library model. Binary splitting costs a
  polylogarithmic factor, which the slack $\gamma-\xi>2-\varepsilon$ absorbs.

### 5.3 Gaps the Lean proof must fill

a. **Tails.** Replace $n^{-\omega(1)}$ by a failure probability $\delta\le n^{-A}$ (the letter
   $b$ is the resolvent power). The losses fix $A$: with $\beta_e\le K_2'n^u\delta/M$,
   $M\ge c_Mn^v$ and at most $n^2$ addresses, $\sum_e\beta_e\le(K_2'/c_M)n^{2+u-v-A}$, which is
   at most $(K_2'/c_M)n^{-3}\le(K_2'/c_M)n^{-2}D^{-d/(d+2)}$ once $A\ge u+5-v$ (as $D\le n$).
   Prove S2 for every requested $A$ and instantiate it after the exponents $u$ are tracked (the
   $13/12$ proof used $\delta\le n^{-20}$, `tail_le13`). Split the budget:
   $q=(A+3)\lceil\log_2n\rceil$ moments (`momentOrder`, as S2 implements it) and the union
   bound over at most $n^2$ slots use at most $n^{-A}/2$ for the $Y_i$, which leaves
   $n^{-A}/2$ for the degree tail, a union bound over at most $2n$ vertices of Chernoff bounds
   $e^{-\Omega(D)}$ (a threshold on $n$); the moment threshold is $K_\circ q^v\le n^{\gamma_H}$,
   in S2 $(vq)^v\le n^\gamma$ ($K_\circ=v^v$).
b. **Bookkeeping.** Every estimate is homogeneous, $\le a\Vert f\Vert^2+b'\Vert f\Vert_\infty^2$,
   with the bad-event terms $K'n^u\delta\Vert f\Vert_\infty^2$ in a separate column, as Q5–Q7 did.
   There is no normalization $\Vert f\Vert^2+n^{-10}\Vert f\Vert_\infty^2\le1$.
c. **Half powers in (10).** Use the weighted Cauchy–Schwarz inequality
   $\lvert\langle a,b\rangle\rvert^2\le\langle a,M^ka\rangle\langle b,F^kb\rangle$, together with
   $\langle g,Mg\rangle\le\Vert g\Vert\,\Vert Mg\Vert$; no matrix square root is needed.
d. **Jensen in (11).** Log-convexity $\langle h,F^jh\rangle^2\le\langle h,F^{j-1}h\rangle
   \langle h,F^{j+1}h\rangle$ (Cauchy–Schwarz for the forms $\langle\cdot,F\cdot\rangle$ and
   $\langle\cdot,\cdot\rangle$) and $\Vert h\Vert^4\le J_1\langle h,Fh\rangle$ give
   $\Vert h\Vert^2\le J_1^{k-1}\langle h,F^{k-1}h\rangle/\Vert h\Vert^{2(k-1)}$.
e. **Forest families.** A list of child edges, parents first; the parent of each child is a
   fixed vertex or an earlier child; labelings may be restricted (injective, side-respecting);
   the normalization is $n^{-r}$ even for restricted families.
f. **Constants.** Choose $c_H$ from the overlap sum so that $\mu(G_C)\ge1/2$ and so that the
   moment constant of S2 satisfies $K\le1/10$, which gives $p\,d_{\rm int}=4K\le2/5$ (the
   hypothesis of `InteractionBound`); choose $n$ so that $(1-p)^m\ge1/2$, giving $r_C\le4$.
g. **Single-slot (7).** CGZ (4.29) (`jNormSq_varOp_comm_condDiff_le`) bounds
   $\Vert A_ig\Vert^2$ by $(1+p)(pd_{\rm int})^2\Vert D_ig\Vert^2$ plus $(1+p)p^2d_{\rm int}
   \mathcal E_B(g)\lesssim pD\Vert g\Vert^2$ and a tail. Summed over a star this gives what (7)
   gives. In the single-slot use of (7) inside (13) the first term adds a term with $J=A$ and
   coefficient $O(s\,pd_{\rm int})$ to the first bound of (13); in (14) and (15) it appears with
   the factor $R^{-1}$ and is absorbed on the left. The notes' pivotal-edge proof avoids it
   (Decision S-D6).
h. **Workspaces.** Every bound holds for joint vectors on every finite workspace, as
   `CompBound` requires.

## 6. Milestones

```text
S0  statements, copies, patterns, generic transport
 └─ S1  host, laws, planting, local map
     ├─ S2  tails → InteractionBound            (Q1 and Q2 reused as they are)
     │   └─ S3  two-slot facts, (11) at k = 1
     └─ S5  finder and verifier (needs S0, S1 only)
S1 + S2 + S3 → S4  quadratic query bound
S4 + S5      → K₂,₃ 11/10, K₃,₃ 9/8 (end of S5)
S2 + S3 + Q2 → S6  powers (9)–(11) for k ≤ d
S4 + S6      → S7  forests and smoothing for r ≤ d
S5 + S7      → S8  degree-d query bound → C₆ 16/15, Heawood 17/15, interpolation_lower
S0 → G1 (search theorem) → G2 (host, uniqueness; also the S5 finder and verifier, so S1) → G3 (pattern)
```

Line counts are rough guides from the comparable `Quadratic/` and `Lower/` modules.

### S0. Statements, copies, patterns and transport — `Basic`, `Balance`, `Patterns`, `Copies`, `Transport`

The block of 2.2; labelings and copies (each copy has exactly $\lvert\mathrm{Aut}H\rvert$
labelings; $\sum_C\le\sum_\lambda$ for nonnegative sums); the number $M$ of copies in each host
between explicit multiples of $n^v$ for $n\ge2v$; the checks of 2.5; `InterpHyp` for the four
patterns. Proper edge sets that are forests have ratio $(v(J)-2)/(\lvert J\rvert-1)\ge1>\theta$,
which settles $C_6$ and stars. $K_{a,b}$: if $J$ occupies $x$ and $y$ vertices of the two sides,
then $\lvert J\rvert\le xy$, and $f(x,y)=(x+y-2)/(xy-1)$ has $\partial_xf=-(y-1)^2/(xy-1)^2$, so
it decreases strictly in $x$ when $y>1$ and in $y$ when $x>1$; at $(x,y)=(a,b)$ the set $J$ is
proper, so $\lvert J\rvert<ab$. Heawood ($\theta=3/5$): show $3e(U)<5u-7$ for every vertex set
of size $3\le u\le13$. Up to five vertices $U$ spans a forest, so $e(U)\le u-1$; a graph of
girth at least 6 on six or seven vertices has at most as many edges as vertices (a theta
subgraph has at least eight vertices, two cycles sharing at most one vertex at least eleven).
This settles $u\le7$. For $8\le u\le13$ cubic regularity gives $e(U)=3u-21+e(\bar U)$, so the
claim becomes $3e(\bar U)<4(14-u)$, which follows from $e(\bar U)\le\lvert\bar U\rvert\le6$.
Proper edge sets on all 14 vertices have at most 20 edges, and $3\cdot20<63$. No search over the
$2^{21}$ edge sets is needed. Tests: `Test/SubgraphStatements.lean` with the counts and the
regression values $19/18$, $13/12$ for $C_4$ and $21/20$, $53/50$ for $C_6$. The transport:
copies under injective vertex maps (the generalization of `hasFourCycle_map_iff`), padding to
the public parts and relabelling to arbitrary graphs (the generalization of `promised_of_bip`,
with `padIdx`, `liftBip` and `adjRead_liftBip` reused as they are), and the value-oracle and
standard-model forms. It depends on S0's definitions only, so the G-track can use it. About
1200 lines.

**Done** (loop SUB-S0, 31 December 2026). The modules are `Subgraph/Basic`, `Balance`,
`Patterns`, `Copies` and `Transport`, the statement driver `Test/SubgraphStatements.lean`. The
strict 2-balance of all four patterns is checked by kernel evaluation (`decide +kernel`, no
`native_decide`) over the vertex sets as bit masks below $2^v$, in `Subgraph/Balance`, a module
that imports no graph theory; the Heawood graph's $2^{14}$ masks take about a minute. The
reduction to vertex sets is proved: $\lvert J\rvert\le e(\operatorname{supp}J)$, and when
$\operatorname{supp}J$ is all of $V$, $\lvert J\rvert\le m-1$ suffices. This replaces the hand
arguments above for $K_{a,b}$ and the Heawood graph, which remain as the explanation. The forest
field follows from cycle lengths: a cycle in the graph of $J$ has length at most $\lvert
J\rvert$, even length for a bipartite pattern, and length four only through a four-cycle of $H$.
The transport is stated once through `BipLowerBound H N L`, the promised public-bipartition form
with parts $N/2$ and $N-N/2$. Its value-oracle form, its two standard-model forms and the three
forms on all $N$-vertex graphs are derived from it, and `BipLowerBound.of_square` derives it from
the square instance. Each of the four named targets of S5 and S8, all bipartite, therefore needs
only this form. `interpolation_lower` also covers patterns that are not bipartite, for which the
public-bipartition form is trivial (no bipartite graph contains a triangle, for example); it needs
the complete host of S-D2. For a nonempty, properly 2-coloured pattern without isolated vertices
on $v$ vertices, yes and no inputs exist in every form for $N\ge2v$ (`exists_yes_no`). The $C_4$ restatement is
`c4_unique_bipartite_detection_lower`, and `c4_bipLowerBound` gives its derived forms.

### S1. Laws, planting and the local map — `Host`, `Laws`, `Local`

The abstract host and the square bipartite instance (side length $n$, so $2n$ vertices). The law
`subCB` (a `CondBern` whose forbidden sets are the copies, $p=c_Hn^{-\theta}$), $\mu$, $\nu_C$
and the mixture, as in `Lower/Distributions`. Planting: $\mu(G_C)\ge1/2$ from the overlap types,
and the mass ratio $\nu_C(z)=r_C\,\mu(z,\varnothing)$ with $r_C\le4$. The local map:
$\partial_A$, $P_C=\sum_{\lvert A\rvert\le d}\partial_A$, $P_C1=1$, (16) exactly, and (5) for
every ordered list of $A$ by induction on $\lvert A\rvert$ with
`CondBern.jNormSq_condDiff_mul_eq`. Tests: $d=1$, $m=4$ gives the coefficients of `fiveMap`;
$d=2$, $m=4$ gives $3,-2,1$ of `elevenMap`. About 1200 lines.

**Done** (loop SUB-S1, 31 December 2026). The modules are `Subgraph/Host`, `Laws` and `Local`,
the statement driver `Test/SubgraphLaws.lean`. The host is the structure `Host ι W n` with the
fields of section 3 that do not depend on the pattern; the number $M$ of copies is bounded per
instance (`card_slotCopies_square_bounds` for the square host), and the overlap counts of
planting follow from the fields. The copies of $H$ in the host are the slot sets of its copies in
the full host graph (`slotCopies`), and the copies of $H$ in the graph of an input are exactly the
present slot copies (`copies_graph`), which ties the laws to the frozen `copies` and `answer`.
Planting is stated at a planting exponent $\theta$ passed as a parameter, through
`OverlapHyp H θ` of `BLOCK_TRANSFER_PLAN.md`: $\mu(G_C)\ge1-\sum_J v^{a_J}\lvert W\rvert^{v-a_J}
p^{m-\lvert J\rvert}$ over the overlap types $J$ (`one_sub_plantErr_le`), at most
$2^mv^v2^vc$ for $n\ge1$, $0\le c\le1$ and $0\le p\le cn^{-\theta}$ (`plantErr_le`), hence
$\mu(G_C)\ge1/2$ for $2^{m+v+1}v^vc\le1$ and $r_C\le4$ when also $mp\le1/2$; strict 2-balance is the case
$\theta=(v-2)/(m-1)$ (`InterpHyp.overlapHyp`). The law of $C_4$ on the square host is `negCB`
(`subCB_square_C4`). The local map is stated for every degree $d$; its coefficient on $f_J$,
$\lvert J\rvert\le d$, is $\sum_{k\le d-\lvert J\rvert}(-1)^k\binom{m-\lvert J\rvert}{k}$
(`wvec_localMap_mul_eq_coef`; the sets $J$ with $\lvert J\rvert>d$ do not occur).
(5) is proved for every ordering at once by computing the iterated differences on the fibre
with the two-point formula `CondBern.wvec_condDiff_mul` (`wvecAt_condDiffs_setC`, an induction on
the list), rather than by iterating `CondBern.jNormSq_condDiff_mul_eq`; its constant is $r_C$.

### S2. Tails and the interaction hypotheses — `Tails`, `Hypotheses` (Risk 1)

Degrees at most $K_1D$ except with probability $e^{-\Omega(D)}$ (domination and the binomial
tail, as `negDist_probOf_maxDegIn_gt`). For $Y_i=\sum_{C\ni i}\sum_{j\in C\setminus i}
\prod_{\ell\in C\setminus\{i,j\}}x_\ell$: for every slot set $S$ spanned by at most $q$ copies,
$\sum_{(C,j)}p^{\lvert\mathrm{req}(C,j)\setminus S\rvert}\le K/p$, by grouping the overlaps by
their pattern subgraph $J\ni i$ and using $\gamma_H$; then $\mathbb E_\pi Y_i^q\le(K/p)^q$ by
induction on $q$, Markov at $2K/p$, domination and a union bound. Since
$\sum_{j\ne i}w_j[\mathrm{Interact}\,i\,j\,x]\le2Y_i(x)$, the stars of any $V$ with
$\lvert V\rvert\le v$ satisfy `InteractionBound` with $w_{\max}=vn$ and $d_{\rm int}=4K/p$,
where the moment constant satisfies $K\le1/10$ for small $c_H$, so $pd_{\rm int}\le2/5$. The
failure probability is $\delta\le n^{-A}$ for every requested $A$, split between the $Y_i$ and
the degrees as in gap a. Built on S1's host and law. About 1500 lines. **Fallback:** state the
tail as a hypothesis of S4 and S8, and prove it last.

**Done** (loop SUB-S2, 31 December 2026). The modules are `Subgraph/Tails` and `Hypotheses`, the
statement driver `Test/SubgraphTails.lean`. The degree tail holds on every host, with the threshold
$D=\lceil4np\rceil$ of the rectangle and the bound $2ne^{-c_0np}$ (`negDist_probOf_degIn_gt`); on
the square host the degrees are those of `Lower.Interactions` (`Host.square_degIn`). The moment is
stated at the planting exponent $\theta$ of S1 with an explicit gap: `OverlapGap H θ γ` asks
$(v-a_J)+\gamma\le\theta(m-\lvert J\rvert)$ for the proper $J$ with $\lvert J\rvert\ge2$, and
`OverlapHyp H θ` gives some $\gamma>0$ (`OverlapHyp.exists_overlapGap`; at $\theta=(v-2)/(m-1)$
under `InterpHyp` the largest is $\gamma_H$). The prefix sums are bounded for every slot set $U$
such that $\{i\}\cup U$ spans at most $L$ vertices with $L^v\le n^\gamma$: $\Phi_i(U)\le K/p$ with
the moment constant $K=m^22^{m+v}c$, for $n\ge1$, $0\le c\le1$ and $0<p\le cn^{-\theta}$
(`prefixSum_le`), by grouping the labelled pairs by the pattern edge $e$ sent to $i$ and their type
$J\ni e$; $J=\{e\}$ uses `OverlapHyp`, $\lvert J\rvert\ge2$ the gap. The moment threshold is
$(vq)^v\le n^\gamma$ (so $K_\circ=v^v$); then $\mathbb E_\pi Y_i^q\le(K/p)^q$ (`prior_moment_le`)
and $\mu(\exists i,\ Y_i>2K/p)\le n^2/2^q$ (`negDist_probOf_yCount_gt`). For $K\le1/10$ the stars of
any $U$ with $\lvert U\rvert\le v$ satisfy `InteractionBound` with $w_{\max}=vn$, failure bound
$n^2/2^q+2ne^{-c_0np}$ and $d=\min(4K/p,vn)$ (`interactionBound_vertWeight`): the minimum makes the
field $d\le w_{\max}$ hold without a threshold, and $d\le d_{\rm int}=4K/p$. With
$q=(A+3)\lceil\log_2n\rceil$ moments (`momentOrder`), $n\ge2$ and the degree threshold $(A+1)\log
n+\log4\le np$, the failure bound is $n^{-A}$ (`interactionBound_vertWeight_pow`). The two
thresholds on $n$ stay hypotheses until the parameters are fixed (S4, S5, S8). The S1 MINORs are
folded in (the readings of `UniqueCopy`, `PlantOK` and `localCoef`, the qualified point-mass
formulas of `Laws`, and the parameters of `plantErr_le` in the S1 note), and `Laws` now exports the
overlap type of a labelling (`overlapType`, `card_pull_inter_eq_card_overlapType`,
`map_mem_verts_of_mem_support_overlapType`), which the prefix count reuses.

### S3. Two-slot facts — `TwoSlot`

(6) on the good event, with its tail term, from `zOp_sq_le` ($\Vert Z_i\Vert\le\sqrt p$) and
the degree event ($\sum_ia_ix_i=O(D)$); `energy_zOp_mul_le` ([Ta, (18)]) bounds a different
quantity. $\Vert[X_j,A_i]\Vert\le4p$ is already in Q1 (`xOp_comm_varOp_comm`,
`jNormSq_xOp_comm_varOp_comm_le`). The $X/Z$ expansion of ordered products and its reverse (the
comparability of $W_A$ with its $X$ form); the second bound of (13),
$\Vert\mathcal D_AK_eh\Vert\le c\sqrt p\,W_A(h)$, which needs no event. **(11) at $k=1$** in the
generic form of section 3, from `InteractionBound`, `sum_jNormSq_varOp_comm_condDiff_le`,
`energy_resolvent_le`, `mul_resolvent` and `commutator_resolvent`, with its tail term
$16p^2w_{\max}^3\delta R^{-2}\Vert f\Vert_\infty^2$: S4 uses it in place of Q5's
`starAvg_block`, and S6 starts from it. For (7), either CGZ (4.29) as it is or the pivotal-edge
proof with $\Lambda_{ij}$ (S-D6). About 900 lines.

**Done** (loop SUB-S3, 31 December 2026). The module is `Subgraph/TwoSlot`, the statement driver
`Test/SubgraphTwoSlot.lean`. (6) is stated on a degree event `DegreeBound` (weights $w\ge0$ of
total at most $w_{\max}$, an event failing with probability at most $b$, and on it the occupancy
$\sum_jw_jx_j\le\Lambda$): $\mathcal E_H(h)\le(2\Lambda+2pw_{\max})\Vert h\Vert^2+
2w_{\max}b\Vert h\Vert_\infty^2$ (`energy_le_of_degreeBound`) and, with
$a=2\Lambda+2pw_{\max}$ and $c=2w_{\max}b$, $\Vert Hh\Vert^2\le(a+1)^2\Vert h\Vert^2+
((a+1)c+2w_{\max}^2c)\Vert h\Vert_\infty^2$ (`jNormSq_varOp_mul_le_of_degreeBound`). For the stars
of a set $U$ of at most $v$ vertices, $\Lambda=\lvert U\rvert D$ with $D=\lceil4np\rceil$ and
$b=2ne^{-c_0np}$ (`degreeBound_vertWeight`), or the good event of S2 with its failure bound
(`degreeBound_vertWeight_good`). (7) is CGZ (4.29) with the energy bounded by (6)
(`jNormSq_varOp_comm_condDiff_le_of_degreeBound`, S-D6). The ordered products `ordProd` (head
leftmost, as `condDiffs`) give `wA`, the notes' $W_A$, and `wAX`, its $X$ form: for distinct slots
$\Vert D_Lg\Vert\le W^X_L(g)$ and $\Vert X_Lg\Vert\le W_L(g)$, hence
$W_L\le2^{\lvert L\rvert}W^X_L$ and $W^X_L\le2^{\lvert L\rvert}W_L$ (`wA_le_wAX`, `wAX_le_wA`),
and the second bound of (13), $\Vert D_LK_eh\Vert\le2^{\lvert L\rvert+1}\sqrt p\,W_L(h)$ for $L$
avoiding $e$, with no event (`sqrt_jNormSq_ordProd_recordComm_le`). (11) at $k=1$ follows from
`InteractionBound` alone: $\sum_iw_i\,\mathrm{Re}\langle D_if,FD_if\rangle\le3R\Vert f\Vert^2+
16p^2w_{\max}^3bR^{-2}\Vert f\Vert_\infty^2$ for $R\ge1$ (`sum_re_jInner_condDiff_resolvent_le`),
and on the law of copies for the stars of every $U$ with $\lvert U\rvert\le v$ under the
hypotheses of S2 (`sum_re_jInner_condDiff_resolvent_vertWeight_le`); for $U=\{w\}$ the weights
are the indicator of the star (`vertWeight_singleton`), the case of `starAvg_block`. The four
documentation MINORs of SUB-S2 are folded in: the mass identity off $G_C$ (`Laws`), the moment
count of gap a and the illustrative estimate of 2.3, the positive gap the thresholds need
(`Hypotheses`), and the empty family of `OverlapGap` (`Tails`).

### S4. The quadratic query bound — `Families`, `Smoothing`, `QueryError`, `QueryBound`

$d=2$, resolvent power $b=1$, $R=D^{3/4}$, along Q4–Q7 (Decision S-D5). The two kinds of
families of the abstract host (section 3, including copies that contain both endpoints of a
query outside them); the analogues of Props 16′ and 17′ of the $13/12$ plan (Q5, Q6) for copies
with $\lvert V\rvert\le v$, with (11) at $k=1$ from S3 in place of `starAvg_block`; the class
sums with (16) and (5); `CompBound` for $\Upsilon=(P_CF_C)_C$ with explicit nonnegative
coefficients, uniform in the address and the workspace, $\alpha_e\le K_1'n^{-2}D^{-1/2}$ and
$\beta_e\le K_2'n^u\delta/M$, and the **closing condition**
$\sup_e\alpha_e+\sum_e\beta_e\le K_Hn^{-2}D^{-1/2}$, which fixes $A$ by gap a. Check: at
$H=C_4$ the monomials agree with `queryBound13` up to constants. About 3000 lines.

**Done** (loop SUB-S4, 31 December 2026). The modules are `Subgraph/Families`, `Smoothing`,
`QueryError` and `QueryBound` (about 3700 lines), the statement driver
`Test/SubgraphQueryBound.lean`. **Families**: an admissible family (`AdmFamily`) is a set of
triples $(C,i,j)$ of a copy and two distinct slots of it with (a) every first slot at a vertex
$u$, (b) every second slot at a vertex $v(i)$ and (c) $(C,i,j)\mapsto(i,j)$ injective, so at most
$n^2$ triples (`AdmFamily.card_le`). The families of a queried slot $e$ are labelled by a role
(two distinct oriented edges $s(p_a,c_a)$, $s(p_b,c_b)$ of $H$, with roots $p_a,p_b$ and children
$c_a,c_b$), a pin set supplied separately (an edge of $H$ for the first kind, a vertex for the
second) and an assignment $V(H)\to W$ sending the children and the pin set to endpoints of $e$
(`labFamily`, `famIdx`); neither slot is $e$ (`labFamily_ne`). The
first kind (pin sets the edges of $H$) covers every pair of slots other than $e$ of every copy
through $e$ (`cover_classA`, for $H$ triangle-free, which `InterpHyp H d`, $d\ge2$, gives:
`InterpHyp.cliqueFree_three`); the second kind (singleton pin sets) every pair of slots of every
copy not through $e$ with a vertex at an endpoint of $e$, including the copies that contain both
endpoints (`cover_classB`). There are at most $16v^6\lvert W\rvert^{v-4}$ and
$8v^5\lvert W\rvert^{v-3}$ of them (`card_famIdx_pinsA_le`, `card_famIdx_pinsB_le`), and
$v\ge4$ for a triangle-free pattern with $m\ge3$ edges (`four_le_card_of_cliqueFree`).
**Smoothing** and **QueryError**: $F_C=(I+B_{V(C)}/R)^{-1}$ (`copyAvg`), and Propositions 16′
and 17′ for copies with the constants of Q5 and Q6 and $n^4$ replaced by $w^4$, under
`StarHyp T hE q w G b d` (`InteractionBound` for the stars of every $U$ with $\lvert U\rvert\le v$;
S2 gives it with $w=vn$, $b=n^{-A}$: `starHyp_of_pow`), $n\le w$ ($1\le n\le w$ for the mixed
estimates), $R\ge1$, $R^2\ge12$ and $(np)^2\le R^3$; no bound $R\le n$ is needed. The
positive-order estimates of 17′ also need $i,j\ne e$ for every triple $(C,i,j)$ of the family,
which admissibility alone does not give; `labFamily_ne` gives it for the labelled families. (11) at $k=1$ of S3 replaces `starAvg_block` in
(27′) and (26′). **QueryBound**: $\Upsilon$ is `upsilonS` $=$ `stackMap` of
$P_CF_C$ at $d=2$, with constant preservation for $m\ge3$; the split (45) (`copyErr_eq`) and its
vanishing for copies away from $e$ (`copyErr_eq_zero`); the per-copy bounds from (16) and (5) with
$r_C\le4$; the class sums over the two kinds of families (`sum_classA_le`, `sum_classB_le`,
`sum_copyErr_le_classes`) and the brackets per family (`famBracketA_le`, `famBracketB_le`). The
comparison bound `compBound_upsilonS`: under `StarHyp` with $n\le w$, $H$ triangle-free with
$m\ge3$ edges, $r_C\le4$ for every copy, $np\ge1$, $R\ge1$, $R^2\ge12$ and $(np)^2\le R^3$, on
every finite workspace and for every queried slot, `CompBound` holds with
$\alpha=10^7\,2^m2^vv^6n^{v-4}M^{-1}(R^2/p^2+n^2/R+n^3p/R^2)$ (`alphaS`) and
$\beta=10^9\,2^m2^vv^6n^{v-1}w^4b/M$ (`betaS`), both nonnegative and independent of the address and
the workspace. At $v=4$ the bracket of $\alpha$ is that of `alpha13` (`alphaS_card_four`). With
$w=vn$, $\beta=K_2'n^u b/M$ with $u=v+3$ and $K_2'=10^9\,2^m2^vv^{10}$. **The closing condition**
(`closing_le`): for a triangle-free $H$ with $m\ge3$ edges (so $v\ge4$), $M\ge c_Mn^v$ with
$c_M>0$, $D=np\ge1$, $R>0$ with $R^4=D^3$, $w=vn$ and $0\le b\le n^{-A}$ with $A\ge u+5-v=8$, $\sup_e\alpha_e+\sum_e\beta_e\le K_Hn^{-2}D/R^2$ with
$K_H=(3\cdot10^7+10^9v^4)2^m2^vv^6/c_M$ (`closingConst`), from $\alpha\le K_1'n^{-2}D/R^2$,
$K_1'=3\cdot10^7\,2^m2^vv^6/c_M$ (`alphaS_le_closing`), and the sum over at most $n^2$ slots
with $n^{-1}\le D/R^2$ (`sum_betaS_le_closing`). At $R=D^{3/4}$ (`radiusS`), $R^4=D^3$ and
$D/R^2=D^{-1/2}$ (`radiusS_pow_four`, `div_radiusS_sq`). `queryBound_closing` fixes $A=8$ by gap
a: from the hypotheses of S2 at $A=8$ (`starHyp_of_pow`, with the degree threshold
$9\log n+\log4\le np$, which gives $np\ge1$) and those of `rC_le_four_of`, at $R=D^{3/4}$ with
$R^2\ge12$ and $M\ge c_Mn^v$ with $c_M>0$, it returns the comparison bound with $w=vn$, $b=n^{-8}$ together
with $\sup_e\alpha_e+\sum_e\beta_e\le K_Hn^{-2}D^{-1/2}$. The five documentation MINORs of SUB-S3
are folded in: the exceptional $\Vert h\Vert_\infty^2$ term of $\Vert Hh\Vert^2$ in the summaries
of (6) (the S3 driver and the axiom audit), the unsquared form of the ordered-product estimates
and of (13) in the `TwoSlot` docstring, the page citations of $W_A$, the $X/Z$ algebra (p. 6) and
(13) (p. 7), the positional count of `sum_sublists_sublists_le`, and $r\ge0$ in the docstring of
`sublistNorm_le_two_pow`.

### S5. Finder and the quadratic endpoints

Files `Masks`, `Verifier`, `Finder`, `Parameters`, `Main`. The finder of section 4 for any $v$,
with the bound $\tfrac94 4^{-v}$ at $96(v+2)t$ value queries, and its verifier; the planted
finding bound by `theorem_4_1_std` with the full contract of section 4 (ket preservation from
S1); the promised square bound; the endpoints through S0's transport (side length
$n=\lfloor N/2\rfloor$, $N\le3n$). Parameters for $d=2$ and the numerals of $K_{2,3}$ and
$K_{3,3}$ (S-D3). Endpoints `k23_…`, `k33_…` and `c4_unique_bipartite_detection_lower`; tests
and axiom pins. The finder part can start right after S1. About 1600 lines.

**Done, the finder part** (loop SUB-S5F, 31 December 2026, track `subgraph-s5-finder`). The
modules are `Subgraph/Masks`, `Verifier` and `Finder`, the statement driver
`Test/SubgraphFinder.lean`; everything is stated for any host `T : Host ι W n` and any pattern
with an edge. A mask keeps a slot when it keeps both endpoints; masking keeps the promise, and on
an input whose only copy is $C$ the masked answer is $\prod_{w\in V(C)}s_w$ with $V(C)$ the
endpoints of the slots of $C$ (`Host.answer_maskIn`). The Walsh coefficient at $1_S$ is
$-2(-1)^{\lvert S\rvert}2^{-\lvert S\rvert}$ for every nonempty $S$ (`walshCoeff_vertMask`,
$-1/8$ at $\lvert S\rvert=4$). The finder with $12k$ copies costs $48kt$ value queries; at
$k=2v+4$, $96(v+2)t$ queries, and it outputs $V(C)$ with probability at least $\tfrac94 4^{-v}$
(`Host.maskedFinder_prob`, `Host.maskedFinder_successProbOn`); only $\lvert V(C)\rvert\le v$ is
used, so no hypothesis on isolated vertices is needed. The output is the measured mask read as a
vertex set (`Finset W`), and the valid outputs are the vertex sets of present copies
(`Host.VertsOut`). The verifier `Host.copyVerifier` makes $v^2$ queries: it reads the slots with
both endpoints in the output set $S$, at most $\lvert S\rvert^2$ of them, and accepts iff
$\lvert S\rvert\le v$ and they contain a copy of $H$ with its vertices in $S$; the test
$\lvert S\rvert\le v$ in place of the $\lvert S\rvert=v$ of section 4 agrees with it for $H$
without isolated vertices and keeps completeness for every $H$. The stacked map `stackMap` of a
family $\Phi_C$ (the generalization of `Quadratic.upsilonOf`) maps $\lvert\mu\rangle$ to
$\lvert\nu\rangle$ when each $\Phi_C$ maps $\lvert\mu\rangle$ to $\lvert\nu_C\rangle$, in
particular for $\Phi_C=P_CF_C^b$ with $d<m$ and $F_C\lvert\mu\rangle=\lvert\mu\rangle$
(`stackMap_localMap_mulVec_ket`), and its query error splits over the copies
(`jNormSq_phaseComm_stackMap`, `compBound_stackMap`). The planted finding bound holds for every
$\Upsilon$ with $\Upsilon\lvert\mu\rangle=\lvert\nu\rangle$ and `CompBound` (`finding_bound`,
`finding_bound_std`), and the promised bound is
$\tfrac32 2^{-v}\le(192(v+2)t+v^2)\sqrt{\sup_e\alpha_e+\sum_e\beta_e}$
(`promised_finding_bound`, and `promised_finding_bound_of_forall` for a workspace-uniform
`CompBound`). For the square host, `Host.xorComputes_square` turns a decider for the frozen
`PromisedCopies H n n` into one for the host's promised inputs. `Parameters`, `Main` and the
endpoints remain: they need S4's `CompBound` for $\Upsilon=(P_CF_C)_C$.

**Done, the endpoints** (loop SUB-S5, 1 January 2027, track `subgraph-s5-finder`). The modules
are `Subgraph/Parameters` and `Subgraph/Main`, the statement driver
`Test/SubgraphEndpoints.lean`. **Parameters** ($d=2$, square host $T=$ `Host.square n`): the
planting exponent $\theta=(v-2)/(m-1)$ (`thetaS`, so that $r(H,2)=1+(1-\theta)/4$:
`expo_two_eq`), the density $p=\kappa^4n^{-\theta}$ (`exists_density`), so that with the scale
$u=\kappa n^{(1-\theta)/4}$ one has $D=np=u^4$, $R=D^{3/4}=u^3$ and $D^{-1/2}=u^{-2}$
(`n_mul_p_eq`, `radiusS_eq`, `n_mul_p_rpow_eq`), and the closing bound becomes
$\sqrt{K_Hn^{-2}D^{-1/2}}=\sqrt{K_H}/(\kappa n^{r(H,2)})$ (`sqrt_closing_eq`). On the square host
$M\ge c_Mn^v$ with $c_M=(2^vv!)^{-1}$ (`card_slotCopies_square_bounds`), so
$K_H=$ `squareConst H` $=(3\cdot10^7+10^9v^4)2^m2^vv^6\cdot2^vv!$ (`squareConst_eq`). The
hypotheses at one $n$, beside `InterpHyp H 2` and a proper 2-colouring of $H$ (taken separately
by the theorems: the colouring gives the copies in the square host, and $C_5$ meets `InterpHyp`
and `QuadParams` with no copy there), are the structure `QuadParams H κ γ n`: $m\ge3$, gap a
(`OverlapGap H θ γ`), $\kappa>0$, planting $2^{m+v+1}v^v\kappa^4\le1$, the moment constant
$K(\kappa^4)\le1/10$, $n\ge2v$, the moment threshold $(v\,q_8)^v\le n^\gamma$ and the degree
threshold $9\log n+\log4\le u^4$. The thresholds for all large $n$ follow from one value:
`pow_mul_clog_le` ($(a\lceil\log_2n\rceil)^e\le n$ for $n\ge2^{k_0}$, given $k_0\ge1$,
$2e\le k_0$ and $(ak_0)^e\le2^{k_0-1}$, by
$(k+1)^e\le2k^e$ for $k\ge2e$), `moment_threshold` and `degree_threshold` (from
$\log n\le n^\rho/\rho$). `quad_contract` gives the contract of section 4 at the parameters
(constant preservation from S1, $\alpha,\beta\ge0$, `CompBound` on every finite workspace, and
$\sqrt{\sup_e\alpha_e+\sum_e\beta_e}\le\sqrt{K_H}/(\kappa n^r)$) from `queryBound_closing`;
the planted finding bound in both oracle models (`finding_bound_quad`, `finding_bound_quad_std`)
and the promised square bound $\tfrac32 2^{-v}\le(192(v+2)t+v^2)\sqrt{K_H}/(\kappa n^r)$
(`promised_square_bound_quad`) follow through S5F. **Main**: at $n=\lfloor N/2\rfloor$,
$N^r\le\tfrac72n^r$ ($3^r\le7/2$, `rpow_le_half`), and $t\ge1$ absorbs the verifier's $v^2$
(`endpoint_arith`). The numerals are fixed here (Decision S-D3), smaller than the proposals of
2.3, which follow from them (checked in the driver):

| Pattern | $\kappa$ | $\theta$ | $\gamma$ | $n\ge$ | $\sqrt{K_H}\le$ | $N_0$ | $C$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $K_{2,3}$ | $1/100$ | $3/5$ | $1/5$ | $2^{364}$ | $3\cdot10^{11}$ | $10^{110}$ | $10^{19}$ |
| $K_{3,3}$ | $1/250$ | $1/2$ | $1/2$ | $2^{165}$ | $10^{13}$ | $10^{50}$ | $10^{21}$ |

The endpoints are `k23_bipLowerBound` and `k33_bipLowerBound` (S0's `BipLowerBound` at
$N^{11/10}/10^{19}$ and $N^{9/8}/10^{21}$) and the four forms of 2.3 for each pattern
(`k23_unique_bipartite_detection_lower`, `k23_detection_lower`, `k23_detection_lower_std` with
$2C$, `k23_detection_lower_plain`, and the same for `k33`). `c4_unique_bipartite_detection_lower`
was S0's restatement of Ta's bound; its other three forms are `c4_detection_lower`, `_std` and
`_plain`, derived from `c4_bipLowerBound`. The verifier keeps its test $\lvert S\rvert\le v$.
The SUB-S5F and SUB-S4 documentation MINORs are folded in (docstrings and driver descriptions
only, plus the two energy identities pinned in `Test/SubgraphQueryBound.lean`).

### S6. Powers — `Powers` (Risk 2)

For $1\le k\le d$, with constants depending on $k$ and explicit tail terms: (10) for $k<d$, (9)
for $k\le d$, and (11), starting from the cases $k=1$ (S3) and $k=2$ (Q2). Gaps c and d replace
half powers and the spectral Jensen step. Test $d=3$ and $d=4$ before the induction for all $d$.
**Stopping point:** if the general induction stalls, prove $k\le4$ only and restrict S7–S8 to
$d\le4$, which covers $C_6$ and Heawood. About 1200 lines.

**Done** (loop SUB-S6, 31 December 2026, track `subgraph-s6`). The module is `Subgraph/Powers`,
the statement driver `Test/SubgraphPowers.lean`. The induction holds for every $k$, so the
stopping point is not needed; the driver evaluates the constants at $k=3,4$. The hypotheses are
S3's degree event `DegreeBound` (for (6)) and Q1's `InteractionBound` (for the summed commutator
bound [Ta, (15)], `Quadratic.sum_jNormSq_varOp_comm_condDiff_le`), with
$a=2\Lambda+2pw_{\max}$, $R\ge1$, a growth parameter $\nu\ge1+(a+1)/R$ and
the scale conditions $\nu^{k-1}\le R^2$ for (10) at $k$ and for $S_{k+1}$ in (11),
$\nu^{k-2}\le R^2$ for (9) at $k$, which the notes' (8) gives up to constants. This $\nu$ is
not the notes' $U_0=D/R$ up to an additive $1$: at the copies' parameters $w_{\max}=vn$ and
$D=np$, so $a=2\Lambda+2vD$, and a suitable $\nu$ is a pattern-dependent constant times $U_0$
for large $D$ (for example $(12v+2)U_0$, which is at least $1+(a+1)/R$ once $U_0\ge1$). With
$M=I+B/R$, $F=M^{-1}$, $J_k(h)=\langle h,M^kh\rangle$ (`jPow`) and
$S_k(h)=\sum_iw_i\langle D_ih,F^kD_ih\rangle$ (`sPow`), and the tail constants $\tau$
(`degTail`), $\Theta=\nu^2(2+8w_{\max}^2)$ (`powTheta`) and $Z$ (`powZ`):
(11) is $S_{k+1}(h)\le(2^{\lfloor k/2\rfloor+2}-1)R\langle h,F^kh\rangle+2^k(k+1)\nu^k
(32p^2w_{\max}^3b+2w_{\max}b')R^{-2}\Vert h\Vert_\infty^2$, with $b$ the failure bound
of `InteractionBound` and $b'$ that of the degree event (`sPow_succ_le_of_degreeBound`;
`sPow_succ_le` under any energy bound $\mathcal E\le a\Vert\cdot\Vert^2+
c\Vert\cdot\Vert_\infty^2$, with $1+a/R$ for $\nu$ and $c$ for $2w_{\max}b'$); (10) is
$J_{k+1}(h)\le2^{k+1}(J_k(h)+R^{-1}\sum_iw_iJ_k(D_ih))+\mathrm{tenTail}_k\Vert h\Vert_\infty^2$ and $J_k(h)+R^{-1}\sum_iw_iJ_k(D_ih)\le2^{k+2}
J_{k+1}(h)+\mathrm{tenTail}_k\Vert h\Vert_\infty^2$ with $\mathrm{tenTail}_k=(k+1)^22^{k+1}
Z\Theta^{k+1}$ (`jPow_succ_le`, `le_jPow_succ`); (9) is $\langle h,F_B^kh\rangle\le
2^{k(k+2)}\langle h,F_L^kh\rangle+k^3Z\Theta^{2k}\Vert h\Vert_\infty^2$ for weights
$0\le l\le w$ (`re_jInner_resolvent_pow_le_partial`, through `jPow_partial_le`); and on the law
of copies (9) for $U'\subseteq U$ and (11) for the stars of $U$, $\lvert U\rvert\le v$
(`re_jInner_resolvent_pow_vertWeight_le`, `sPow_succ_vertWeight_le`). Gap c: the weighted
Cauchy–Schwarz inequality $2\,\mathrm{Re}\langle a,Tb\rangle\le\varepsilon\langle a,Ta\rangle+
\varepsilon^{-1}\langle b,Tb\rangle$ for $T\ge0$ (`two_mul_re_jInner_mul_le`) and the
parities $J_{2j+e}(h)=J_e(M^jh)$ (`jPow_two_mul_add`) replace the half powers. Gap d departs
from the route above: in place of log-convexity, one power of $F$ costs at most the factor
$1+a/R$, $\langle h,F^sh\rangle\le(1+a/R)\langle h,F^{s+1}h\rangle+(c/R)\Vert h\Vert_\infty^2$
(`re_jInner_resolvent_pow_le_succ`, iterated in `re_jInner_resolvent_pow_le_add`), which needs
only the energy bound. In (10) the notes bound the commutator error slot by slot by (7); here the
star sum [Ta, (15)] bounds $\sum_iw_i\Vert A_ig\Vert^2\le\tfrac{12}{25}\mathcal E(g)+16p^2
w_{\max}^3b\Vert g\Vert_\infty^2$ directly. The cases $k\le2$ are the earlier ones with
other constants: (11) at $k=1$ is S3's, $S_2$ is Q2's, (9) at $k=2$ is Q2's Lemma 13′ (constant
$5$, here $2^8$). `DegreeBound.mono` is a new helper about S3's `DegreeBound`, in `Powers`; no
existing module changed.

### S7. Forests and smoothing for degree $d$ — `Forests`, `Mixed`, `SmoothingD` (Risk 3)

Rooted-forest families (gap e), (12) by summing one star at a time with (6), (9) and (11);
the first bound of (13) by the ordered expansion; (14) and (15) by induction on $a\le b$, then
on $\lvert A\rvert$. Test a two-edge path and two disjoint edges at $r=2$ against S4 before
$r=3,4$. About 2500 lines.

**Done** (loop SUB-S7, 1 January 2027, track `subgraph-s6`). The modules are `Subgraph/Mixed`,
`Subgraph/Forests` and `Subgraph/SmoothingD`, the statement driver `Test/SubgraphForests.lean`;
every estimate has explicit constants and tails and holds on every finite workspace. Notation:
$a=2\Lambda+2pw_{\max}$, $\tau=$ `mixTail` $=(1+p)p^2d\,(2w_{\max}b')+16p^2w_{\max}^2b$,
$c_1=(1+p)(pd)^2\le1$, `levSum` the sum over the ordered sublists of one length, `properSum`
$(L,h)=\sum_{J\sqsubset L,\,J\ne L}p^{\lvert L\rvert-\lvert J\rvert}\Vert D_Jh\Vert^2$.
Gap e: a `ForestFamily T H r` is a finite set of members $(C,L)$ with $L$ an admissible list of
length $r$ for a parent map `par : List ι → W` (`admLists`: each new slot is in the star of the
parent of the list so far, so the parent of a child is a fixed vertex or depends on the earlier
children), the slots of $L$ distinct slots of $C$, and $C$ determined by $L$; hence at most $n^r$
members (`ForestFamily.card_le`), the normalization $n^{-r}$ of the notes. `ForestHyp` is S4's
`StarHyp` with S3's degree events for all $\lvert U\rvert\le v$ (`forestHyp_of_pow` at the
parameters of S2–S3). The first bound of (13) is proved for the whole commutator,
$\Vert[B,D_L]h\Vert^2\le3\lvert L\rvert^28^{\lvert L\rvert}(c_1\Vert D_Lh\Vert^2+
\mathrm{mixConst}(a,\lvert L\rvert)\,\mathrm{properSum}(L,h))+3\lvert L\rvert^24^{\lvert L\rvert}
\tau\Vert h\Vert_\infty^2$ with $\mathrm{mixConst}(a,s)=1+2a+32s^2$
(`jNormSq_varOp_comm_ordProd_le`), from Lemma T′ for one $A_i$ behind $D_P$
(`sqrt_jNormSq_ordProd_varOp_comm_le`) and $W_A^2\le2^{\lvert L\rvert}\sum_{J\sqsubseteq L}
p^{\lvert L\rvert-\lvert J\rvert}\Vert D_Jg\Vert^2$ (`sq_wA_le`); the term $c_1\Vert D_Lh\Vert^2$ is
gap g's, absorbed in (14) and (15) under $12r^28^r\le R^2$. (12), first estimate
(`ForestFamily.sum_levSum_le`): $\sum_{\mathfrak F}\sum_{\lvert J\rvert=s}\Vert D_Jf\Vert^2\le
\binom rs n^{r-s}a^s\Vert f\Vert^2+\mathrm{levTail}\Vert f\Vert_\infty^2$, from (6) on the
singletons. (12), second estimate (`ForestFamily.sum_jNormSq_copyAvg_pow_le`): for $r\le v$,
$r\le2c$, $\nu\ge1+(a+1)/R$ and $\nu^{r-2}\le R^2$, $\sum_{\mathfrak F}\Vert F_C^cD_Lf\Vert^2\le
2^{r(r+1)(r+2)}R^r\Vert f\Vert^2+\mathrm{forestTail}\Vert f\Vert_\infty^2$: $\Vert F_C^cx\Vert^2\le
\langle x,F_C^rx\rangle$, (9) from $V(C)$ to the parents, and one generation at a time
(`sum_admLists_re_jInner_succ_le`) with (11) on the parents and (9) back. (14), first bound
(`ForestFamily.famLev_smooth_le`): $\mathrm{famLev}(F_C^lf,t)\le\mathrm{smoothY}_r^{\,l+t}
(2^rn^{r-t}a^t\Vert f\Vert^2+\mathrm{smoothTail}\Vert f\Vert_\infty^2)$, $\mathrm{smoothY}_r=5+
12r^316^r$, under $1\le n\le w_{\max}$, $R\ge1$, $12r^28^r\le R^2$ and $\mathrm{mixConst}(a,r)\le
R^2$ (the notes' $\sqrt D/R\le1$); the step is the identity $D_JF=FD_J+R^{-1}F[B,D_J]F$
(`ordProd_mul_resolvent_eq`, `jNormSq_ordProd_resolvent_mul_le`). (14), second bound
(`ForestFamily.sum_jNormSq_ordProd_smooth_le`): $\sum_{\mathfrak F}\Vert D_LF_C^cf\Vert^2\le
\mathrm{smoothConst}\Vert f\Vert^2+\mathrm{smoothTailB}\Vert f\Vert_\infty^2$, with
$\mathrm{smoothConst}=2\cdot2^{r(r+1)(r+2)}R^r+6c^2r^216^r(1+r\,\mathrm{mixConst}(a,r))
\mathrm{smoothY}_r^{\,c+r}a^r/R^2$, which is $O(R^r)$ when $\mathrm{mixConst}(a,r)\,a^r\lesssim
R^{r+2}$ (the notes' $R^{d+2}=D^{d+1}$, with $a=O(np)$). It is stated for the full list of a
family, which is how the notes use it (the local discrepancy takes the $s=d$ selected edges as
the children); a sublist is the full list of the family obtained by fixing the other children,
as in the notes' reduction of (12). (15) (`ForestFamily.famLev_queryErrPow_le`): for
$q_l=[Q_e,F_C^l]f$ (`queryErrPow`, with $q_1$ S4's `queryErr` and the recursion
$q_{l+1}=F_C(q_l+(h_C(e)/R)K_eh_{l+1})$, `queryErrPow_succ`) and lists avoiding $e$,
$\mathrm{famLev}(q_l,t)\le\mathrm{queryY}_r^{\,l+t}(p\cdot128(r+1)16^r\mathrm{smoothY}_r\,
\Phi_t+48r^28^rn^r\tau\Vert f\Vert_\infty^2)/R^2$, $\Phi_t$ the bracket of the first bound of
(14) and $\mathrm{queryY}_r=16+24r^316^r$; the second bound of (13) enters squared
(`jNormSq_ordProd_recordComm_le`). Tests: S4's admissible families are forest families with
$r=2$ (`AdmFamily.toForest`, lists $[j,i]$, with the family's own parent function); the driver
checks the two kinds of second parent of S4's labelled families (dependent, `pb = ca`; fixed,
`pb ≠ ca`; with distinct children a two-edge path rooted at an end, and two disjoint edges or two
edges with a shared root; a shared child is excluded by S4's `roleSet`), with concrete members of each
in the square host with $H=K_{2,2}$; (12) at levels 1 and 2 on S4's `famDiffSq` and `famMixSq`;
the second estimate of (12) at $r=2$ ($2^{24}R^2$) beside S4's (26′) ($45R^2$); the second
bound of (14) at $r=2$, $c=1$ beside S4's smoothed `famMixSq` bound at S4's radius
$R=D^{3/4}$: there the size condition $a^2(1+2\,\mathrm{mixConst}(a,2))\le R^4$ fails
(`sizeCond_fails`: $a\ge2D$ gives $a^2(259+4a)>32D^3$), and for $a\le MD$, $D\ge1$ the
constant is at most $(2^{25}+6144\cdot24581^3M^2(259+4M))R^2$ against S4's $2000R^2$ (pattern
dependent: $M=12v$ at the copy parameters of S2 and S3); (15) applied to every labelled family
beside S4's `famMixSq_queryErr_le` (main coefficients of order $p^3n^2/R^2$ for $a=O(np)$ and
$R=O(np)$, as at S4's radius: S4's is $p^3n^2/R^2\cdot(520000(R/D)^2+160000R/D+24000)$); and
the constants and the second estimate of (12) at $r=3,4$. Where the docstrings quote the notes'
rates for the normalized norms, these are the rates of the coefficient of $\Vert f\Vert^2$
divided by $n^r$ when $a=O(np)$ (for a unit vector, with the $\Vert f\Vert_\infty^2$ terms
separate). No existing declaration changed: `Powers.lean` has documentation changes only (the
SUB-S6 MINORs F1–F5), and the helpers about existing definitions (`DegreeBound.mono_occ`,
`sum_sublists_cons_eq`, a public copy of a private helper of `TwoSlot`) are in this track's
modules.

### S8. The degree-$d$ bound, $C_6$, Heawood and the general theorem

Files `QueryBoundD`, `Cycles`, `Heawood`, `General`. The three costs at degree $d$; `CompBound`
at $R=D^{(d+1)/(d+2)}$ with explicit nonnegative coefficients $\alpha_e\le K_1'n^{-2}D^{-d/(d+2)}$
and $\beta_e\le K_2'n^u\delta/M$ and the closing condition
$\sup_e\alpha_e+\sum_e\beta_e\le K_Hn^{-2}D^{-d/(d+2)}$ (gap a); endpoints `c6_…` and
`heawood_…` at $d=4$ through the finder of S5; the complete host instance (`OffDiag n`,
labelings into `Fin n`) and `interpolation_lower` with its unrestricted corollary. About 2000
lines.

**Done** (loop SUB-S8, 1 January 2027, track `subgraph-s6`). The modules are
`Subgraph/ForestCover`, `Subgraph/QueryBoundD`, `Subgraph/ParametersD`, `Subgraph/Cycles`,
`Subgraph/Heawood` and `Subgraph/General` (the four planned files, with the forest cover and the
parameters split out as in S4–S5), and the statement driver `Test/SubgraphQueryBoundD.lean`;
`Subgraph/Complete.lean` of A2 is the complete host, unchanged. *Forest cover*: for a queried slot
$e$ and $s\le d$, the copies through $e$ and their $s$-sets of other slots are covered by role
families of the first kind, whose pins are the two ends of the pattern edge sent to $e$, and the
copies not through $e$ that meet an endpoint of $e$, with their $s$-sets, by role families of the
second kind, whose single pin is the pattern vertex sent to that endpoint (`roleFamily`: the $s$
edges are listed by peeling leaves, so that each new slot lies in the star of a parent that is an
earlier child or a vertex that is no child of the role, a pin or a root whose label the
assignment fixes; such orders exist since every set of at most $d+1$ edges of $H$ is acyclic,
`exists_role`), at most $v^{2s+2}2^{s+2}\lvert W\rvert^{v-s-2}$ of the first kind and
$v^{2s+1}2^{s+1}\lvert W\rvert^{v-s-1}$ of the second (`card_forestIdxA_le`,
`card_forestIdxB_le`, `cover_forestA`, `cover_forestB`, `sum_coverForest_le`). *Query bound*:
$\Upsilon=(P_CF_C^b)_C$ with $b=\lceil d/2\rceil$ (`upsilonD`, `resPow`); `CompBound` with
explicit nonnegative $\alpha,\beta$ (`compBound_upsilonD`, from S7's (12), (14) and (15) summed
over the role families); at $D=u^{d+2}$, $R=D^{(d+1)/(d+2)}=u^{d+1}$, $a\le12vD$ and
$M\ge c_Mn^v$: $\alpha_e\le K_1'n^{-2}u^{-d}$ (`alphaD_le_closing`, $K_1'=$ `closingConstD`), and
for tails at most $n^{-A}$, $A=$ `tailExp d` $=11d+8$, $\sum_e\beta_e\le n^{-(d+2)}$ once
$n\ge$ `tailConstD` (`sum_betaD_le_closing`; the tails enter through `TailScale`); so
$\sup_e\alpha_e+\sum_e\beta_e\le(K_1'+1)n^{-2}D^{-d/(d+2)}$ (`queryBoundD_closing`, gap a, at the
parameters of S2–S3 through `forestHyp_of_pow`). SUB-S7 F1: the size condition of (14) at $r=2$
is not used; the constant `smoothConst a R d b` is bounded directly at $R=u^{d+1}$
(`smoothTerm_le`), and the absorption conditions of (14) and (15) hold for
$u\ge$ `scaleMin d v` $=12d^28^d+32d^2+38v+1$ (`closing_conds`). *Parameters*: `DegParams H d κ γ n`
(the counterpart of S5's `QuadParams`, with $p=\kappa^{d+2}n^{-\theta}$,
$u=\kappa n^{(1-\theta)/(d+2)}$, the moment threshold at `tailExp d`, the degree and scale
thresholds and $n\ge$ `tailConstD`); `deg_contract` on any host with $M\ge n^v/(2^vv!)$ copies,
`finding_bound_deg`, `finding_bound_deg_std`, `promised_bound_deg` (any host) and
`promised_square_bound_deg` (square host, with a proper 2-colouring), with
$K_H=$ `degConst H d` $=K_1'+1$ at $c_M=(2^vv!)^{-1}$. *Endpoints* ($d=4$, through the finder of
S5; four forms of 2.3 and `BipLowerBound`; numerals fixed by Decision S-D3):

| Pattern | $\kappa$ | $\theta$ | $\gamma$ | $n\ge$ | $\sqrt{K_H}\le$ | $N_0$ | $C$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $C_6$ | $2^{-5}$ | $4/5$ | $1/5$ | $2^{750}$ | $5\cdot10^{44}$ | $10^{227}$ | $10^{54}$ |
| Heawood | $2^{-15}$ | $3/5$ | $2/5$ | $2^{690}$ | $10^{56}$ | $10^{209}$ | $10^{74}$ |

The value-oracle forms divide by $2C$. The proposals of 2.3 ($N_0=10^{400}$, $C=10^{100}$, and
$2C$ for the value oracle) follow from these and are checked in the driver. The size of $C_6$ is
set by the scale ($u\ge2^{20}\ge$ `scaleMin 4 6`), that of the Heawood graph by the tails
(`tailConstD` $\approx2^{688}$) and the moments; the Heawood gap $\gamma=2/5$ of the table in
section 1 is proved by a kernel check over the $2^{14}$ vertex masks ($3e(U)+9\le5\lvert U\rvert$
for every proper $U$ spanning at least two edges, `heawood_gap_masks`), since strict 2-balance and
integrality give only $1/5$, with which the moment threshold would fail at the proposed
$10^{400}$ (`moment_threshold_order` at $e=70$ gives it for $n\ge2^{1405}$, a sufficient
threshold, not a necessary one). *General*
(complete host `Host.complete N`, Decision S-D2): `InterpHyp H d` gives $d+2\le v\le m$
(`InterpHyp.add_two_le_card`: a cycle of $H$ exists by minimum degree two and has at least
$d+2$ edges; `InterpHyp.card_le_card_edgeFinset`: the handshake lemma), so $0\le\theta<1$ and
$r(H,d)\ge1$; `InterpHyp.exists_degParams` gives $\kappa$, $\gamma$ and $n_0$ with
`DegParams H d κ γ n` for all $n\ge n_0$ ($\kappa=(10\cdot2^{m+v+1}v^vm^2)^{-1}$, $\gamma$ from S2,
$k_0$ from $k^e/2^k\to0$); `interpolation_lower` as stated in 2.4 (constants existential,
Decision S-D4) and its unrestricted corollary `interpolation_detection_lower`, through
`promised_bound_deg` on the complete host and `Lower.xorComputes_restrictIdx` along
`Plain.offIdx`. The driver instantiates the general theorem at $C_6$, Heawood, $K_{2,3}$ and
$K_{3,3}$. No existing declaration changed; the MINORs of SUB-S5 (F1–F6) and of the second SUB-S7
audit (F2, F5, F6) are documentation changes in `Parameters.lean`, `Main.lean`, `Verifier.lean`,
`Forests.lean`, `SmoothingD.lean`, the drivers `Test/SubgraphFinder.lean`,
`Test/SubgraphQueryBound.lean` and `Test/SubgraphForests.lean`, and the S5 and S7 notes above.

## 7. Independent track for high-girth patterns

The near-quadratic result uses a different argument. Keep it under `Subgraph/Certificates/`
and reuse the copy definitions and the transport of S0. The interpolation exponent is
always below $3/2$.

**G1. Search theorem.** Formalize GZ Corollary 3.2 for $m$-edge certificates with product bias
$p=\lvert\mathcal F\rvert^{-1/m}$, in the form the note uses (lines 82–90, with $d<m$ from line
67). *Hypotheses:* $h\ge2$ (as G2 was originally proposed to take it), $0<\sigma\le1$ and
$d_0<m$; the low subsets of each certificate form a **nonempty** downward-closed family (so the
empty set is low) of
sets with at most $d_0$ edges, so the certificate itself is high; and for every edge $j$ and
set $S$ avoiding $j$ at most $\delta\binom{\lvert S\rvert}{h-1}$ certificates switch from low
to high when $j$ is added to $S$, for some $\delta\ge1$ (the note's $\delta$, unrelated to the
failure probability of S2).
*Conclusion:* there are $c>0$ and $p_0>0$, depending only on $m$, $d_0$, $h$ and the success
probability $\sigma$, such that for $p\le p_0$ every algorithm with average success at least
$\sigma$ makes at least $c\,(\delta p^{m-d_0+(h-1)/2})^{-1/(h+1)}$ queries. The constants must
not depend on $\delta$ or on the family, because G2 as originally proposed takes
$\delta=(\log n)^{v+2}$, which grows with $n$ (the formalized G2 takes $\delta=n^{\xi_1}$, which
grows as well; see its **Done** note). The range $\delta\ge1$ costs only a constant factor: under
$d_0<m$ a maximal low subset $S$ of a certificate becomes high when one more of its edges is
added, so the hypotheses force $\delta\ge1/\binom{d_0}{h-1}$. The audit's two counterexamples show what the
qualifications exclude. Without nonemptiness nothing crosses when there are no low sets, yet
reading all $L$ bits of the family of all four-sets ($m=4$, $h=2$) succeeds with probability
tending to $e^{-24^{1/4}}>0$. With $d_0=m$ and $\delta$ unrestricted, every subset may be low,
so nothing crosses and every $\delta>0$ is allowed: for four blocks of $L$ slots with the
transversals as certificates ($m=d_0=4$, $h=2$, $p=1/L$), reading all $4L$ slots succeeds with
probability at least $1/16$, while $\delta=p^3$ would give the bound $L^{7/6}$. A third shows
why $\sigma>0$: with all pairs of $L$ slots as certificates ($m=2$, $d_0=1$, $h=2$,
$\delta=1$, the sets of at most one edge low) the crossing bound holds and
$p=\binom L2^{-1/2}\to0$, yet a zero-query algorithm meets the threshold $\sigma=0$ while the
bound is positive. QQC has compressed-oracle results for Search
(`Records/CompressedSearch`, [Ham25, Proposition 42]) and biased records
(`Records/BiasedBudget`), but not this theorem; check its hypotheses against the library model
first. A result taking the search theorem as a hypothesis is an intermediate step only.

**Done** (loop CERT-G1, 31 December 2026, branch `certificates-g1`). The modules are
`Subgraph/Certificates/Database`, `Conditioning` and `Search` (namespace
`Subgraph.Certificates`), the statement driver `Test/CertificateSearch.lean`; they use only the
library's records and joint states. GZ Theorem 3.1 is `certificate_search` (for $\delta\ge0$, with
$\mathcal F$ allowed empty) and Corollary 3.2 is `certificate_search_queries` ($\delta>0$), in the
library's XOR model with the Bernoulli law `FinDist.bern p` and success `Found F` (an output in
$\mathcal F$ all of whose bits are one). The G1 form is `certificate_search_lower`: for $d_0<m$,
$h\ge1$ and $\sigma_0>0$ there are $c=\bigl((h-1)!\,\sigma_0/(2^{h+3}\binom{m-1}{d_0})\bigr)^{1/(h+1)}$
and $p_0=(\sigma_0/2^{m+2})^{1/(m-d_0)}$, chosen before the coordinates, the family, $\delta>0$ and
the algorithm, such that $\lvert\mathcal F\rvert p^m=1$, $p\le p_0$ and average success at least
$\sigma_0$ give $t\ge c\,(\delta p^{m-d_0+(h-1)/2})^{-1/(h+1)}$; `certificate_search_lower_std` is
the value-oracle form, with $2t$ (two XOR queries per value query). The plan's $h\ge2$, $\delta\ge1$
and $\sigma\le1$ are not needed. The proof is GZ's: the database (record) basis `dbMat` with
Parseval and the moments $\langle\binom Nk\rangle\le\binom tk(2\sqrt{p(1-p)})^k$ (Lemma 3.4);
the conditioning map kept on the full input register as the diagonal $p^{-\lvert C\rvert/2}
1[x_C=1]$ (`condMat`), whose norm is that of GZ's (27) on database coefficients (`condDb`), with the
normalization of Lemma 3.5 and the averaging identity $\sum_C\lVert\Pi_C^{\mathrm{out}}T_Cf\rVert^2
=\sigma/p^m$; Lemma 3.6 (`sqrt_success_le`, `progress_succ_le`), Lemma 3.7 as an upper bound
(`jNormSq_condMat_lowProj_le`), and Lemma 3.8 (`sum_jNormSq_boundary_le`). GZ's phase query is the
Hadamard conjugate of the XOR query on the answer register, a workspace unitary that changes
neither the progress nor the moments. The hypotheses hold for every family with $i=0$,
$\delta=\lvert\mathcal F\rvert$ and the sets of at most $d_0$ elements as the low sets
(`lowFamilies_card_le`, `crossing_card_le_card`).

**G2. Random host and uniqueness.** (The original proposal; the **Done** note below records the
choices actually made.) For a connected, strictly balanced bipartite pattern of
maximum degree $\Delta$, take $h\ge2$, $2h\le v$, $d_0=(h-1)\Delta<m$, $0<B<v$ and
$\alpha=(v-B)/m$ (the note's $b$ and $a$). Check ordinary strict balance $v\,e(U)<m\lvert
U\rvert$ on nonempty proper vertex sets separately from $\lvert U\rvert-\alpha e(U)\ge B$ for
$\lvert U\rvert\ge2h$.
1. In a random bipartite host of cross density $n^{-\alpha}$: concentration of the copy count at
   order $n^B$, at most $(\log n)^{v+2}$ copies extending each $h$-matching (prefix moments with
   $z=\lceil\log n\rceil$, as in S2), and the overlap sum $W=o(1)$; then fix one host with all
   three.
2. Declare the subsets of matching number below $h$ low (König bounds them by $d_0$ edges) and
   count crossings by choosing $h-1$ old edges. Thin each edge independently with retention
   $2^{-1/m}$, so the surviving copy count $Z$ has $\mathbb EZ=1/2$ and $\Pr[Z=1]\ge1/4-W$.
   Convert a promise decider to a finder by capped binary splitting with amplified tests,
   charging all queries on every input.
3. Export the bound at exponent $\gamma-\xi$ for every fixed $\xi>0$, and check the balanced and
   unbalanced biclique specializations of 5.2.

**Done** (loop CERT-G2, 31 December 2026, branch `certificates-g1`). The modules are
`Subgraph/Certificates/Pattern`, `Konig`, `Readout`, `Uniqueness`, `RandomHost`, `Bicliques` and
`Girth` (namespace `Subgraph.Certificates`), the statement driver `Test/CertificateGirth.lean`.
The hypotheses are `GirthHyp H h Δ B`: $H$ bipartite, strictly balanced ($v\,e(U)<m\lvert U\rvert$
on nonempty proper $U$), $h\ge1$, every degree at most $\Delta$, $d_0=(h-1)\Delta<m$, $0<B\le v$
and (1) for $\lvert U\rvert\ge2h$ with $\alpha=(v-B)/m$ (`hostExpo`); $\gamma$ of (2) is
`girthExpo`, and `girthExpo_eq` writes it as $Be/(m(h+1))$ with $e=m-d_0+(h-1)/2$, G1's exponent.
The result is `girth_bipLowerBound`: for every $\xi>0$ there are $c>0$ and $N_0$ with
`BipLowerBound H N (c * N ^ (γ - ξ))` for all $N\ge N_0$ (public bipartition, at most one copy,
error $1/3$ on every promised input; the value-oracle form at half the bound is `.std`), from
`girth_square_lower` on the promised square instance $K_{n,n}$.
1. `eventually_exists_goodHost`: at $\rho=n^{-\alpha}$, for all large $n$ some host $g$ has
   $\lvert F(g)\rvert\ge n^B/(2^{v+1}v!)$ (`prob_few_le`, Chebyshev), at most $n^{\xi_1}$ present
   copies through each matching of $h$ slots (`prob_many_ext_le`: $k$ moments by the recursion
   `moment_le`, Markov and a union bound over $\le n^{2h}$ matchings) and $W\le1/8$ at
   $\tilde p=(2^{v+1}v!)^{1/m}n^{-B/m}$ (`prob_overlap_le`, Markov). All three rest on the
   counting lemma `sum_pow_sdiff_le` (copies grouped by the preimage $U$ of a vertex set).
2. The low sets are the sets without a matching of $h$ slots (`lowSets`); König's theorem
   (`exists_matching_cover`, from Hall's theorem) bounds them by $d_0$ slots
   (`card_le_of_forall_matching_lt`, `lowFamilies_lowSets`), and a crossing certificate contains a
   matching through $j$ whose other $h-1$ slots lie in $S$ (`card_crossing_le`). The thinning is
   `exists_mask_unique`: for $\lvert\mathcal F\rvert p^m=1$ a fixed retention set $y$, found by
   averaging over retention $2^{-1/m}$, keeps exactly one present certificate with probability at
   least $1/4-W$. The finder is `edgeFinder`: the masked finder of S5 (`Subgraph/Finder`) at
   $k=2v+4$, simulated in the XOR model, then the $v^2$ reads of its output (`appendRead`), with
   success $(9/4)4^{-v}$ after $192(v+2)t+v^2$ XOR queries on every input with exactly one copy
   (`edgeFinder_spec`), all queries charged on every input. G1 is applied with $q=m$, $d=d_0$,
   $\sigma_0=(9/4)4^{-v}/8$, $\delta=n^{\xi_1}$, $\xi_1=(h+1)\min(\xi,\gamma)/2$, to the edge
   finder masked to $g\wedge y$ (`le_avgXorSuccessProb_edgeFinder`).
3. `girthHyp_biclique`: $K_{r,s}$ with $1\le h<r\le s$ satisfies `GirthHyp` at $\Delta=s$,
   $\alpha=(r+s-2h)/(rs-h^2)$ and $B=r+s-\alpha rs$; at $r=s$ the exponent is GZ Theorem 5.4's
   (`girthExpo_biclique_self`), and $65821/42800$ at $r=100$, $h=7$ (`girthExpo_K100_7`); the
   bounds are `biclique_bipLowerBound`, `biclique_self_bipLowerBound` and
   `biclique_K100_7_bipLowerBound`.

Departures: the masked finder of S5 and the $v^2$-read verifier replace capped binary splitting
(a constant factor instead of a polylogarithmic one); $\delta=n^{\xi_1}$ with a fixed number of
moments replaces $(\log n)^{v+2}$ with $\lceil\log n\rceil$ prefix moments, absorbed by the slack
$n^{-\xi}$; and the proof needs only $h\ge1$, $0<B\le v$ and a degree bound $\Delta$, not $h\ge2$,
$2h\le v$, $B<v$, connectedness or $\Delta$ the maximum degree.

**G3. Choose a fixed pattern.** For girth $g\ge4$ and $\varepsilon>0$, take $B=2h-1$, a
bipartite graph of girth at least $g$ and large average degree (delete short cycles), and a
maximizer of $e(U)/(\lvert U\rvert-B)$. Fix $H$ before quantifying over $N$. Target:
$\Omega_H(N^{2-\varepsilon})$ with a public bipartition and at most one copy.

**Done** (loop CERT-G3, 1 January 2027, branch `certificates-g1`). The modules are
`Subgraph/Certificates/Deletion`, `Densest` and `HighGirth` (namespace `Subgraph.Certificates`), the
statement driver `Test/CertificatePattern.lean`. The result is `highGirth_bipLowerBound`: for every
$g$ and $\varepsilon>0$ there is a fixed pattern $H$ on `Fin v`, bipartite, connected, strictly
2-balanced (`StrictTwoBal`, the form of S0's `InterpHyp.strict2bal`) and of girth at least $g$
(`g ≤ H.egirth`), and there are $c>0$ and $N_0$ with `BipLowerBound H N (c * N ^ (2 - ε))` for all
$N\ge N_0$ (public bipartition, at most one copy, error $1/3$; the value-oracle and plain forms
follow from the `BipLowerBound` API). $H$ is chosen before $c$, $N_0$ and $N$.
`exists_highGirth_pattern` gives the pattern with $h\ge2$, `GirthHyp H h v (2h - 1)` and
$\gamma>2-\varepsilon$, and G2's `girth_bipLowerBound` at $\xi=\gamma-(2-\varepsilon)$ gives the bound.
1. `exists_bipGraph_girth` (the deletion method): for every $g$ and $L$ some `bipGraph x` on
   $2s$ vertices has girth at least $g$ and at least $2Ls$ edges. In the product law of bias
   $\rho=k/s$ on the $s^2$ slots, $s=k^{2(g+3)}$, $k=2L+g\,2^{g+3}+1$ (the note's density
   $s^{-1+1/(2g)}$ with $g+3$ for $g$), the expected edge count is $sk$; an injective closed
   sequence of $\ell+3$ vertices is present with probability at most $\rho^{\ell+3}$
   (`sum_bernMass_seqPresent_le`), so at most $\sum_{\ell<g}(2k)^{\ell+3}\le(k-2L)s$ short ones are
   present on average (`sum_bernMass_shortCount_le`). `delete` removes the slot of the first pair
   of each present short sequence (`card_filter_le_delete`), and no cycle shorter than $g+3$
   survives (`le_length_of_isCycle`, through `Walk.getVert`); some input does as well as the
   average.
2. `IsDensest B h U`: $U$ maximizes $\lambda=e(U)/(\lvert U\rvert-(2h-1))$ over
   $\lvert U\rvert\ge2h$ (`exists_isDensest`); `onFin B U` is $B[U]$ on `Fin |U|`. For
   $\lambda\ge16h^2$: `girthHyp_onFin` (`GirthHyp` with $\Delta=v$, (1) with $\alpha=1/\lambda$ by
   maximality; $e(U)\le\lvert U\rvert^2$ forces $v\ge2B$ and $m\ge\lambda v/2$),
   `girthExpo_onFin_ge` ($\gamma\ge(2h-1)/(h+1)-4h/\lambda$), `strictTwoBal_onFin` ($h\ge2$),
   `connected_of_strictBal`, `le_egirth_onFin` and `coloring_onFin`.
3. `exists_highGirth_pattern` takes $h\ge2$ with $6/\varepsilon<h$, then an integer
   $L\ge16h^2+8h/\varepsilon$, the graph of 1 and a densest set of it: $\lambda\ge e/(2s)\ge L$, as
   the whole vertex set competes.

Departures: $\Delta=v$ instead of the maximum degree (any degree bound is allowed by `GirthHyp`;
the cost is the constant in $4h/\lambda$); $\lambda\ge L\ge16h^2+8h/\varepsilon$ is the explicit form of
"$\lambda$ sufficiently large"; strict 2-balance is shown in S0's form over sets of at least
two edges; the statement holds for every $g$ ($g\ge4$ is not needed).

## 8. Acceptance checks

For each milestone, add the new modules to the explicit module list of
[Test/Axioms.lean](QuantumQueryProblems/FourCycle/Test/Axioms.lean) with pins for the main
statements, restate the endpoints in full (no abbreviation of the algorithm, read or promise)
in [Test/Endpoints.lean](QuantumQueryProblems/FourCycle/Test/Endpoints.lean) or a new driver,
import each new driver under `Test/` in the root `QuantumQueryProblemsChecks.lean`, add each
endpoint to the loop's `targets` when it lands, and record it in `PAPER_CORRESPONDENCE.md`.
Existing statements, tests and constants stay as they are. From the repository root:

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

Reject warnings, `sorry`, `native_decide` and unlimited heartbeats; allow only `propext`,
`Classical.choice` and `Quot.sound`. No dependency pin change is planned. **Release check:**
each endpoint has a closed proof of the stated exponent, yes and no inputs exist above $N_0$,
and no hypothesis on comparison maps, tails, search success or the choice of a host remains.

## 9. Decisions for the user

**Decided** by the user on 2026-12-31: S-D1–S-D7 as recommended (the finder route; the abstract
host, instantiated by the square bipartite host and then by the complete host; the proposed
numerals of 2.3 as working values, fixed when each endpoint lands; existential constants for
`interpolation_lower`, with explicit numerals for the four named targets; S4 along Q4–Q7;
CGZ (4.29) as the library states it; the four forms of 2.3 per target, with G1–G3 a separate
project after S8).

- **S-D1, final step.** *Recommended:* the finder route of section 4 (as D5 of the $13/12$
  plan): it needs neither a supremum-norm bound on the comparison map nor a two-sided transfer
  theorem. *Alternative:* the two-sided decision lemma of (3), which needs those two new results;
  amplification to small error is already in QQC.
- **S-D2, hosts.** *Recommended:* the abstract host of section 3, instantiated first by the
  square bipartite host (all four targets, both public and arbitrary-graph forms), then by the
  complete host for `interpolation_lower`. *Alternatives:* the complete host only (no public
  bipartite forms), or bipartite patterns only (a narrower general theorem).
- **S-D3, numerals.** *Recommended:* the proposed $N_0$ and $C$ of 2.3 as working values, fixed
  when each endpoint lands, as the $13/12$ plan's D3 values were improved when its endpoints
  landed. *Alternative:* fix them now.
- **S-D4, constants of the general theorem.** *Recommended:* existential, with explicit numerals
  for the four named targets. *Alternative:* explicit closed forms in $v,m,d,\lvert\mathrm{Aut}
  H\rvert,\gamma_H$.
- **S-D5, quadratic route.** *Recommended:* S4 along Q4–Q7 (two-slot sums), which secures
  $11/10$ and $9/8$ by audited templates before the general forest induction. *Alternative:*
  build S7 first and obtain $d=2$ as its instance, which avoids about 3000 lines but puts the
  first new result behind Risks 2 and 3.
- **S-D6, the single-slot estimate (7).** *Recommended:* CGZ (4.29) as the library states it,
  with the absorption of gap g. *Alternative:* the notes' proof with the stronger event
  $\Lambda_{ij}$ and the occupied pivotal count, which shortens S7.
- **S-D7, forms and scope.** *Recommended:* the four forms of 2.3 per target; the other forms
  of `Quadratic.Main` (the existential `theorem_1` forms and the bipartite value-oracle and
  standard-model forms) on request; G1–G3 as a separate project after S8. Note that the four
  forms give the named patterns no separate numerals for the full adjacency oracle under the
  at-most-one-copy promise (the analogue of `unique_bipartite_detection_lower_plain_offDiag`);
  the public bipartite bound and the existential `interpolation_lower` cover that claim.

## Checks performed while planning

- **Names.** Every Lean and QQC declaration named in sections 3 and 4 was located in the
  checkout at `0ad341f`, with its namespace and file. `negCB`, `posDist`, `posMix`, `rC_le`,
  `maxDegIn`, `fiveMap`, `maskIn` and the other `Lower/` analysis names live in
  `QuantumQueryProblems.FourCycle`; `padIdx`, `liftBip`, `PromisedBip` and `fourCycleAnswer`
  in `…FourCycle.Lower`; `OffDiag` and `offRead` in `…FourCycle.Plain`, where `padRead_offIdx`
  is private. The statements quoted for `theorem_4_1_std` (factor $2q+v$),
  `InteractionBound`, Lemmas 12 and 13′, (21), CGZ (4.29) and `FinDist.lemma_4_2` were read in
  the source.
- **Specification.** A scratch file with the block of 2.2, the four forms of 2.3 for $K_{2,3}$,
  `heawood_detection_lower`, `interpolation_lower` and the statement checks of 2.5
  (`copies (cycleGraph 4) G = fourCycles G`, the equality with `Lower.PromisedBip`,
  `InterpHyp` for the four patterns) compiled with `lake env lean` at `0ad341f`, with no error.
  The four exponent identities were proved; the 13 other declarations were left as `sorry`.
  The file did not enter the repository.
- **Local maps.** $P_C=\sum_{\lvert A\rvert\le d}\partial_A$ has the coefficients
  $\sum_{A\supseteq B,\lvert A\rvert\le d}(-1)^{\lvert A\setminus B\rvert}$ on $f_B$: $-3,1$ for
  $m=4$, $d=1$ (`fiveMap`) and $3,-2,1$ for $m=4$, $d=2$ (`elevenMap`), as the definitions in
  `Lower/LocalComparison` and `Quadratic/Interpolation` state.
- **Heawood density.** $3e(U)<5u-7$ for all $3\le u\le13$, and the maximal $e(U)$ for
  $u=0,\ldots,14$ ($0,0,1,2,3,4,6,7,9,10,12,14,16,18,21$), by enumerating the $2^{14}$ vertex
  sets, which confirms the argument of S0.
- **Enumeration** (Python, outside the repository). Girth, automorphism group, strict
  2-balance and $\gamma_H$ for $C_4$, $K_{2,3}$, $K_{3,3}$, $C_6$, Heawood (all $2^{21}$ edge
  subsets), $C_5$, $K_4$, $\Theta(2,3,3)$, $K_{2,2,2}$, $C_8$, $K_{2,4}$, $K_{4,4}$; exact
  exponents by `fractions`; copies by deduplicated image edge sets: $K_{2,3}$ once in itself,
  six times in $K_{3,3}$, none in the empty graph, $2\binom n2\binom n3$ in $K_{n,n}$ for
  $n=3,4$; $C_4$ has $\binom n2^2$ copies in $K_{n,n}$; $C_6$ has six copies in $K_{3,3}$.
- **Thresholds.** The estimates behind the proposed $N_0$ in 2.3.
- **Notes.** SHA-256 of the sources read, in `output/pdf/`:

  ```text
  76a12c937703f368c0a3997f0710ee8712dfaa69f3a3ba1fc17f6706540af529  subgraph-interpolation.tex
  a8932002f62380dc05b88dca1ee23d9b67ce02edd90bc370d24670d0f8c844d1  subgraph-interpolation.pdf
  a338cc0db3c7f73a5375f8946c19c89bfb6dffc5a7d826f84cef9764cf4a7df7  high-girth-certificates.tex
  c2dd72a7dbcfdff88e2c167cad2d055daaf42f2c462fce2de04a314b61ea557b  high-girth-certificates.pdf
  cdddfb68456030803591d7d5a8999283290e68e7e7be29b8f5dfa4897558da0c  subgraph-novelty.tex
  f7b79ae9becaff5ebc36edc7d8b494a749533f2668aaa2a9c143b8fb2ca492d1  triangle-interpolation.tex
  ```

All milestones of this plan are proved in Lean (see the status at the top).
