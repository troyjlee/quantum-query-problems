# Lean plan for lower bounds from two-connected blocks

**31 December 2026 · FourCycle library · baseline `5af01c8`**

**Status (1 January 2027).** Every milestone is merged: B0, B1, B2 (with A1), B3, B4a, B4b, B5
with all six rows of its table (section 4, B5) and the girth bridge, and A2 with the targets of
section 3 (`cyclic_lower`, `target`, `cyclic_superlinear_lower`). Each milestone's **Done** note
below says what landed and where; the
[correspondence](PAPER_CORRESPONDENCE.md#block-transfer-the-working-notes) maps the endpoints to
the working notes `block-transfer.tex` and `cyclic-patterns.tex`. The text before the Done notes
is the plan as written.

This is the companion to [the girth and interpolation plan](SUBGRAPH_FORMALIZATION_PLAN.md),
for the same working notes. Keep S0–S8, the accepted S-D1–S-D7 choices and the four named
targets. The work here adds the block reductions and the missing proof that supplies a
lower bound for every two-connected block. The separate certificate construction G1–G3
has no role in these proofs.

**Start with B0 and B1** in new modules while S0 proceeds. The one early coordination point
is in S1–S2. Pass the planting exponent as a parameter to the overlap estimates. Keep the
public `InterpHyp` and `expo` statements unchanged. This lets the same code handle a second
density even when a block fails strict 2-balance.

## 1. What should be proved

Use ordinary subgraph containment `H ⊑ G`. Write $Q(H;N)$ for bounded-error quantum
detection in the Boolean adjacency XOR model with error at most $1/3$.
A block in the statements below is a maximal two-connected subgraph with at least
three vertices. Bridges do not qualify. Let $h=|V(H)|$ and $b=|V(B)|$.

| Result | Public Lean target | Dependency |
| --- | --- | --- |
| Connected $H$, block $B$ with the most edges, arbitrary ties | `maximum_block_detector` with the same $t$ and pointwise success lower bound whenever $nh\le N$ | B0–B1 |
| Every block, including blocks of a disconnected pattern | `any_block_cost` with $Q(B;n)\le L_b Q(H;N)$ for $1\le n$ and $nh\le N$ | B2–B4 |
| Transfer of any nonnegative exponent | `lower_of_block`, taking a proved lower bound for $B$ to the same exponent for $H$ | B5 |
| Every fixed graph containing a cycle | `cyclic_lower`, with $b$ the **minimum order** of a two-connected block | B2, B5, A1–A2 |
| Each eligible block with girth at least $d+2$ | `interpolation_of_block` at `expo B d`, computed entirely in $B$ | B5, S8 |
| A concrete consequence of the merged four-cycle theorem | `square_block_lower` for maximum-edge squares, then `square_any_block_lower` | B1, then B5 |

The main quantitative targets are

$$
Q(H;N)=\Omega_H\!\left(N^{1+1/(6(b-1))}\right)
\quad\text{and}\quad
Q(H;N)=\Omega_H\!\left(N^{1+(1-(v_B-2)/(m_B-1))d/(2(d+2))}\right).
$$

The second bound holds for **any** block satisfying `InterpHyp B d`. For the sharp girth specialization,
set $d=g(B)-2$ on a strictly 2-balanced block. To maximize over eligible blocks, apply the theorem
to a maximizer. The first bound must also cover patterns with no strictly
2-balanced block.

All target graphs $H$ here have **unrestricted** inputs. A single $B$-copy may give
many $H$-copies. Use S5/S8's unrestricted corollaries for transfer. Preserve their
public bipartite and at-most-one-copy endpoints for the original patterns. A block must
be maximal in $H$. An arbitrary copy of $C_4$ inside $K_4$ is insufficient.

## 2. What already works

The standalone Lean prototypes are in `../output/lean/` relative to the checkout root.
The portable package `../output/block-plan-checks.zip` contains those sources, the checked
statement file `PlanCheck.lean` and a snapshot of the S0 definitions. The note
`../output/pdf/block-transfer.tex` supplies the graph proof. The paths beginning
`../output/` refer to the shared workspace, outside Git.

| Standalone file | Already checked | Remaining work |
| --- | --- | --- |
| `BlockTransfer.lean` | `no_escape`, `disjoint_branches`, `layout_of_block`, `exposed_layout`, `maximum_block_transfer` | Library integration, existence and characterization of blocks |
| `BlockLabels.lean` | `arbitrary_block_transfer` for connected $H$. Every label is safe on negatives and at least $b^{-b}$ of labels extend a positive input | Compile labels into a single bounded-error query algorithm |
| `DisjointSum.lean` | `disjoint_cancel` for a finite common summand, without connectivity | Supply the component decomposition, placement and query simulation |
| `BlockQueries.lean` | Exact deterministic XOR simulation with isolated padding for connected $H$ | Share the mask simulation with the labelled and disconnected cases |
| `SquareBlocks.lean` | $t\ge\lfloor N/h\rfloor^{13/12}/10^{12}$ when $N\ge10^{20}h$, connected $H$ and a maximum-edge square | Export in the S0 model and extend to any square block |
| `PlanCheck.lean` | The Boolean adapter, single-trial amplification cost, conversion back to XOR, two probability inequalities and overlap arithmetic | The definitions `FiniteTransfer`, `Target` and `GirthTransfer` describe goals. They have no proof in this file. |

The general two-connected estimate in [Senge's manuscript](https://raw.githubusercontent.com/ssenge/LAIF/main/laif/two-connected-subgraph-quantum-lower-bounds/paper/main.tex)
is a mathematical input to the short paper proof. A1–A2 below supply a Lean route
using the shared analysis. No Lean axiom for the external theorem is needed.

## 3. Suggested theorem interfaces

Work under `four-cycle/QuantumQueryProblems/FourCycle/Subgraph/Blocks/` and namespace
`QuantumQueryProblems.FourCycle.Subgraph.Blocks`. Below, `V I : Type` are finite,
`H : SimpleGraph V`, `B : SimpleGraph I`. Open `QuantumQueryComplexity`,
`QuantumQueryProblems.FourCycle.Lower` and the prototype namespace during migration.
The following definitions were elaborated against the S0 declarations in section 2.2 of
the girth plan. The checked file uses `BlockPlan` as a temporary namespace.

```lean
def Cost (H : SimpleGraph V) (N t : ℕ) : Prop :=
  t ∈ XorQueryCounts (adjRead (N := N)) (answer H) (1 / 3)

def LB (H : SimpleGraph V) (r : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N → Cost H N t →
    c * (N : ℝ) ^ r ≤ t

def BlockIn (B : SimpleGraph I) (H : SimpleGraph V) : Prop :=
  3 ≤ Nat.card I ∧ NoCut B ∧ ∃ e : B.Copy H, IsBlock e

def HasSize (H : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ B : SimpleGraph (Fin b), BlockIn B H

noncomputable def uniformExp (b : ℕ) : ℝ := 1 + 1 / (6 * ((b : ℝ) - 1))

def trials (b : ℕ) := 4 * b ^ b
def rounds (b : ℕ) := Nat.log2 (6 * trials b) + 1
def overhead (b : ℕ) := 688 * rounds b * trials b

def FiniteTransfer [Fintype V] [Fintype I] (B : SimpleGraph I) (H : SimpleGraph V) : Prop :=
  BlockIn B H → ∀ ⦃n N t : ℕ⦄, 1 ≤ n → n * Fintype.card V ≤ N →
    Cost H N t → Cost B n (overhead (Fintype.card I) * t)

def Target (H : SimpleGraph V) : Prop :=
  ¬ H.IsAcyclic → ∃ b, HasSize H b ∧ (∀ a, HasSize H a → b ≤ a) ∧
    LB H (uniformExp b)

def GirthTransfer [Fintype I] [DecidableEq I] (B : SimpleGraph I) [DecidableRel B.Adj]
    (H : SimpleGraph V) : Prop :=
  BlockIn B H → ∀ d, InterpHyp B d → LB H (expo B d)

```

Use `Cost` for intermediate steps. It ranges over actual attainable budgets, so no
nonemptiness argument about an infimum is needed. The public deterministic statement
also retains the prototype's general success parameter. For the final tests, expand
`LB` and `Cost` all the way to `XorComputesWithErrorOn` on `SimpleGraph (Fin N)`.

Prove `Target H` for every finite $H$. Also export the direct form
`BlockIn B H → LB H (uniformExp (Fintype.card I))` and a corollary with
`¬ H.IsAcyclic → ∃ ε : ℝ, 0 < ε ∧ LB H (1 + ε)`. This last statement makes
the qualitative result independent of the internal definition of a block.

## 4. Proof order

```text
B0              → B1  exact simulation + maximum-edge square endpoint
B0              → B2  blocks and components
B1 + label count → B3  labelled simulation + amplification
B1 + B2         → B4a deterministic component simulation
B3 + B4a        → B4b arbitrary block in a disconnected pattern → B5  exponents

S0 → S1 + S2 with a general overlap inequality → A1  uniform density
A1 + complete host + S3 + S5 finder → A2  affine bound for every two-connected B

B1 + B2 + B4a + A2                 → first qualitative cyclic theorem
B5 + A2                            → smallest-block exponent
B5 + S5                            → K₂,₃ and K₃,₃ block corollaries
B5 + S8                            → C₆, Heawood and general girth corollaries
```

The first qualitative theorem can use one maximum-edge block of a cyclic component.
It does not need the labelled compiler or the higher-order estimates. The smallest-block
exponent needs the full transfer. The square specialization needs neither A1 nor A2.

### B0. Import the graph proofs

Create `Structure.lean`, `Attachment.lean`, `Labels.lean` and `DisjointSum.lean`.
Initially keep the bulk of `BlockTransfer.lean` together if that helps preserve its
private lemmas. Move the definitions and proofs out of the standalone namespace. Keep
the graph modules free of quantum imports. Retain the original order of quantifiers
in `maximum_block_transfer` and `arbitrary_block_transfer`. The layout and root are
chosen before the input graph.

Check three invariants in review.

1. `layout_of_block` follows from maximality for the given copy. The deterministic
   farthest-copy argument additionally needs maximality for **every** copy of its type.
2. The distinguished private branches are vertex-disjoint. This makes the inverse
   image $T$ of one branch closed under every copy meeting $T$, even at the root.
3. In `no_escape`, $f$ is injective on $T$ only. Prove invariance of
   $\{u\in T:d(u,f(u))\le d(r,f(r))\}$ before using finiteness on the union of
   the copies meeting this set. No assumption that $f(T)\subseteq T$ is valid.

**Done when** all three graph equivalences or implications from the prototype and
the label count pass the repository audit. Keep `NoCut` and `IsBlock` distinct.
`IsBlock` alone does not assert two-connectivity.

**Done** (loop BLOCKS-B0, 31 December 2026, branch `blocks-b0`). The modules are
`Subgraph/Blocks/Structure`, `Attachment`, `Labels` and `DisjointSum`, in the namespace
`QuantumQueryProblems.FourCycle.Subgraph.Blocks`; they import only Mathlib. The statement driver
is `Test/BlockEndpoints.lean`, which restates the B0 statements and receives the endpoints from
B1 on. `Structure` holds what concerns $H$ alone: `Attached`, `no_escape`, `NoCut`, `Layout`,
`exposed_layout`, `Arcs`, `MostEdges`, `IsBlock`, `full_copy` and `layout_of_block`, with the
private lemmas of the maximality argument (`keep_side`, `Fits`, `extend_side`, `fits_of_max`)
kept private in the same file. `Attachment` holds the gadget `Layout.attach`, `disjoint_branches`,
`Layout.transfer`, `block_transfer` and `maximum_block_transfer`; `Labels` holds
`Layout.selectBranch`, `label_forward`, `label_backward`, `label_count` and
`arbitrary_block_transfer`; `DisjointSum` holds `disjoint_cancel`. The definitions and proofs are
the prototype's, with the namespace changed; the quantifier order of `maximum_block_transfer`
and `arbitrary_block_transfer` is unchanged. Two small helpers are added, `NoCut.mono` (extra
edges preserve `NoCut`) and `noCut_top`. The driver also checks nonvacuity on the paw, a
triangle with a pendant vertex: the paw has a cut, the triangle is a block of maximum edge
count, and both transfers apply to it.

### B1. Exact queries and the first end-to-end endpoint

Create `Oracle.lean` and `Square.lean`. Import the prototype results, use S0's
`answer` once available, and share the existing `Lower.adjRead`. The checked
`success_eq` and `exact_cost` lemmas convert the triangle library's relational
success predicate to the Boolean specification on exactly the same graph input.
The placeholder S0 module in the package is for the test harness only.

Extract a single lemma for any fixed graph construction $F$ where each target address
reads a constant or a single source address. Prove the address and mask functions
independent of the input. Apply `maskAlg`, `QAlg.restrictIdx`,
`xorSuccessProbOn_maskAlg` and `xorSuccessProbOn_restrictIdx`. Check that diagonal
addresses read zero. Check the placement both inside and
outside the range of the embedding. Retain the proof for all $t$, including zero.

Use `contains_square_iff` to connect `square` with `HasFourCycle` and apply
`Quadratic.detection_lower`. Keep the checked floor and numerical threshold exactly.
This is the first independently releasable result. As a separate graph corollary for
finding, reduce $G$ to the base edges used by a returned $H$-copy and reapply the
equivalence. This does not by itself formalize a quantum finder.

**Done** (loop BLOCKS-B1, 31 December 2026, branch `blocks-b0`). The modules are
`Subgraph/Blocks/Oracle` and `Square`. The `FourCycle` library imports no other problem library,
so `Oracle` re-proves the Triangle library's `maskAlg`, `xorState_maskAlg` and
`xorSuccessProbOn_maskAlg` with the same statements, and states success through S0's `answer`
(the package's `success_eq`, here `xorSuccessProbOn_contains_eq`, links it to the relation
`o = true ↔ H ⊑ G` of `IsSubgraphDetectOut`). The single lemma for a fixed construction is
`LocalConstruction.exists_alg`: for `F` with an address map and a mask fixed before the input
(`LocalConstruction F`), `(maskAlg A m).restrictIdx φ` has on every `G` and after every number of
queries `t`, including `0`, the output distribution of `A` on `F G`; `mem_xorQueryCounts` is its
budget form. `Layout.localConstruction_attach` shows that the placed gadget is local, with the
placement facts `adjRead_map_apply` (inside the range), `adjRead_map_of_not_mem_range` (outside)
and `adjRead_diag`; `Layout.answer_attach_map` uses S0's `answer_map`. `maximum_block_detector`
keeps the prototype's quantifier order and general success parameter `σ`, stated for the Boolean
answer; `Cost` is section 3's and `exact_cost` the package's. The finding corollary is
`Layout.exists_copy_of_attach` (from a copy `a` of `H` in the gadget, a copy of `B` in `G` whose
edges are root-layer edges of `a`) and `maximum_block_finding`. `Square` holds `square`,
`square_no_cut`, `contains_square_iff`, `answer_square` and `square_block_lower` with the
prototype's floor `⌊N/h⌋` and threshold `10²⁰ h ≤ N`, stated for an algorithm computing `answer H`
with error at most `1/3`, and its `Cost` form `square_block_lower_cost`. The driver checks
nonvacuity on the square with a pendant vertex.

### B2. From a cycle to a block and a component

Create `Existence.lean` and `Components.lean`. These are new proof obligations.

1. For graphs on at least three vertices relate `NoCut` to connectedness and
   connectedness after deleting any one vertex. One direction uses a reachable set
   in the vertex-deleted graph. In the other direction, a path avoiding the unique
   possible boundary cannot cross a proper side. Deduce minimum degree two.
2. For a `NoCut` copy, relate `IsBlock` to inclusion maximality, including all edges
   of the induced graph on the image. `Arcs` counts ordered adjacent pairs.
   A proper enlargement adds an edge, since a nontrivial connected graph has no
   isolated vertex. Use `full_copy` for the equality case. Transport under isomorphisms.
3. From `¬ H.IsAcyclic` obtain `cycleGraph l ⊑ H` with $l\ge3$ via
   `SimpleGraph.isAcyclic_iff_free_cycleGraph`. Prove `NoCut` for the cycle by
   rotating a deleted vertex to zero and using the path through the remaining
   vertices. Extra edges preserve `NoCut`. Maximize the arc count of induced
   `NoCut` subgraphs over the **finite** set of vertex subsets. The cycle witness
   rules out orders 0, 1 and 2. This yields a maximum-edge block. Reindex with
   `Fintype.equivFin` to get a witness for `HasSize` and use `Nat.find` to minimize
   order separately.
4. For any chosen block, use its connectedness to locate the component $C$ containing
   its image. Use `ConnectedComponent.connected_toSimpleGraph` and
   `ConnectedComponent.mem_supp_congr_adj`. With $K$ induced on the complement,
   `Equiv.sumCompl` supplies the vertex equivalence for $H\simeq C\sqcup K$.
   Rule out cross edges, restrict the given copy to $C$ and transport maximality.
   Do not assume $C$ is the largest component.

**Done when** the existence proof works for a triangle with isolates and for a
cyclic component beside a larger tree, and the block predicate excludes a square
with a chord on its own four vertices.

**Done** (loop BLOCKS-B2, 31 December 2026, branch `blocks-b2`, with A1 folded in). The modules
are `Subgraph/Blocks/Existence` and `Components`, which import only Mathlib, and, for A1,
`Subgraph/Blocks/Room`, which imports S2's `Subgraph.Hypotheses`. The statement driver is a new
file, `Test/BlockExistence.lean`, kept apart from `Test/BlockEndpoints.lean` so that the parallel
B1 track does not edit the same driver. `Existence` holds item 1 as `noCut_iff_connected` (for
at least two vertices; `NoCut.connected`, `NoCut.connected_induce_compl`,
`noCut_of_connected`), with `NoCut.two_le_degree` and `NoCut.not_isAcyclic` for at least three;
item 2 as `isBlock_iff_maximal` (an induced copy whose image is a maximal `NoCut` vertex set),
with transport under isomorphisms of the block and of the pattern (`noCut_congr`,
`card_arcs_congr`, `mostEdges_congr`, `isBlock_comp_iso`, `isBlock_map_iso_iff`); item 3 as
`noCut_cycleGraph`, `exists_mostEdges_induce`, and two new definitions, `BlockIn B H`
(`3 ≤ |I|`, `NoCut B` and a block copy) and `HasSize H b` (a block on `Fin b`), with
`exists_blockIn_mostEdges` (a maximum-edge block), `exists_min_hasSize` and
`exists_min_blockIn` (a minimum-order block, by `Nat.find`), and `exists_hasSize_iff` (a block
exists exactly when `H` is not a forest). `Components` holds item 4: `componentIso`
(`H ≃g C ⊕g K`), the restricted copy `copyInduce`, `isBlock_induce_supp_iff`,
`IsBlock.exists_component` and `BlockIn.exists_component`; no assumption that the component is
the largest. The driver checks the three tests: the triangle with two isolated vertices (least
block order three), a triangle beside a star with five vertices (the component of every block
contains `0` and not `3`), and the diamond (no copy of `C₄` in it is a block, and none is
induced); forests and graphs on two vertices have none. The integrator should check `BlockIn`
and `HasSize` against any definitions of the same notions on other tracks.

### B3. Turn the label count into a quantum algorithm

Create `Seeded.lean`, independent of graph theory, and `LabelledOracle.lean`. Use
`XorQueryCounts` at the interfaces and the value-oracle model inside the compiler.
This keeps the two oracle simulations outside repetition as far as their cost is
concerned. No change to the pinned query library is required by the proposed design.

For a nonempty finite seed type $\Omega$, a predicate $f$ and predicates $f_\rho$ on
the **same** input type and read, prove the following lemma. Every seed has a
$t$-query XOR decider for its own predicate. If $f(x)=0$, every $f_\rho(x)=0$.
If $f(x)=1$, at least a $1/M$ fraction of seeds have $f_\rho(x)=1$. For $M\ge1$ put

$$
 k=4M,\qquad s=\lfloor\log_2(6k)\rfloor+1,\qquad L=688sk .
$$

Then $Lt$ is an attainable XOR budget for $f$ at error $1/3$.
The larger trial count than in the note avoids a real logarithm in the probability proof.

1. **Amplify each seed.** `two_mul_mem_queryCounts_of_xor`,
   `fortythree_mem_queryCounts_sixteenth` and `exists_alg_amplify` give $344st$
   value queries and error $\eta=2^{-s}\le1/(6k)$. This is `amplified_trial` and
   `rounds_bound` in the checked file. Choose all workspaces and algorithms before
   quantifying over inputs.
2. **Mix uniformly.** Use `mixAlg_prob` with weights $1/|\Omega|$. The algorithm may
   have a different finite workspace per seed. On negative inputs its acceptance
   probability is at most $\eta$. On positive inputs acceptance is at least
   $(1-\eta)/M\ge1/(2M)$. The successful seeds may depend on the input.
3. **Repeat independently.** Use `QAlg.postcomp` to send acceptance to `some ()`
   and rejection to `none`. Package this as an `OTrial`. Apply `OTrial.firstOf`
   to `List.replicate k` of that trial, then return `Option.isSome`. Prove the two
   Boolean readout identities by summing probabilities. `OTrial.firstOf_q` gives
   the exact budget and `OTrial.pr_firstOf_none` gives the product of the failure
   probabilities. Fresh factors are essential. Reusing a single sampled label for
   all trials does not improve the probability of selecting a suitable label.
4. **Close both errors.** On negatives the chance of any acceptance is at most
   $k\eta\le1/6$. On positives the miss probability is at most
   $(1-1/(2M))^k\le1/3$. The checked `miss_bound` uses Bernoulli's inequality.
   Finally `two_mul_mem_xorQueryCounts_of_std` gives $688skt$ XOR queries.
5. **Instantiate.** Use $\Omega=(\mathrm{Fin}\ n\to I)$ and $M=b^b$.
   For each seed the detector must compute `answer H` on the placed
   `Layout.selectBranch` graph. It need not correctly compute `answer B` for that
   particular seed. Extend B1's address proof using `root_on` for the two roots.
   All other addresses remain constants. Cast `label_count` from `Nat.card` to
   real fractions only after proving the seed space nonempty.

**Done when** the bound is a membership witness for a single `QAlg`, uniform on all
inputs. Test the abstract lemma for one seed, for positive inputs with different
good seeds, and for a constant-false predicate. Then prove the connected case of
`FiniteTransfer`. Keep the exact deterministic theorem separate from this overhead.

**Done** (loop BLOCKS-B3, 31 December 2026, branch `blocks-b0`). The modules are
`Subgraph/Blocks/Seeded`, which imports only the query library, and `LabelledOracle`. The
abstract lemma is `seeded_cost`: for a nonempty finite `Ω`, a finite input type `X`, `M ≥ 1`,
predicates `f` and `g ω` on `X` with one read, `t ∈ XorQueryCounts read (g ω) (1/3)` for every
seed, `f x = false → g ω x = false` and `f x = true → Nat.card Ω ≤ Nat.card {ω // g ω x = true} * M`
(conditions on the seed predicates; their deciders may err either way) give
`seedOverhead M * t ∈ XorQueryCounts read f (1/3)`, with `seedTrials M = 4M`,
`seedRounds M = Nat.log2 (6 · seedTrials M) + 1` and `seedOverhead M = 688 · seedRounds M ·
seedTrials M`. The steps are `amplified_trial` and `seedRounds_bound` (step 1), `uniformMix` with
`le_uniformMix_prob` and `div_le_uniformMix_prob` (step 2), `acceptTrial`, `repeatAlg` and the
two readout identities `repeatAlg_prob_false` and `repeatAlg_prob_true` (step 3), and
`miss_bound` (step 4); the amplified algorithms are chosen for all seeds before any input. Section
3's `trials`, `rounds` and `overhead` are defined in `LabelledOracle` as written there, and
`overhead b = seedOverhead (b^b)` holds by `rfl`. `Layout.localConstruction_selectBranch` is
B1's address proof for the labelled gadget (two root tags read the input through `root_on`; the
other addresses are constants). `labelled_cost` instantiates the lemma with `Ω = (Fin n → I)` and
`M = |I|^{|I|}` through `arbitrary_block_transfer`: for connected `H`, nontrivial `NoCut` `B`, a
block copy `e` and `n |V| ≤ N`, `Cost H N t → Cost B n (overhead |I| · t)`. The connected case of
`FiniteTransfer` is `connected_finite_transfer`, stated with `BlockIn` written out as
`3 ≤ Nat.card I ∧ NoCut B ∧ ∃ e, IsBlock e`, because `BlockIn` is defined on the B2 track; after
both merges it is `H.Connected → FiniteTransfer B H` by unfolding. `exact_cost` is unchanged. The
driver tests `seeded_cost` for one seed, for the OR of two bits (whose good seed depends on the
positive input) and for a constant-false predicate. For nonvacuity it uses the kite, a `K₄` with
a triangle glued at one vertex. The triangle is a block there but not of maximum edge count, and
`labelled_cost` applies to it.

### B4. Disconnected patterns and arbitrary input sizes

**B4a.** Create `ComponentOracle.lean`. First prove the following exact reduction for
$H\simeq C\sqcup K$ and $N=N'+|V(K)|$. Given an $H$-detector on $N$ vertices,
append the fixed $K$ to an arbitrary $N'$-vertex input $F$, relabel by a bijection
and invoke `disjoint_cancel`. Every address in $K$ is known, every cross address
is zero and the other addresses read $F$. This yields a $C$-detector at the same
query count. No special treatment of repeated or nested isomorphism types is needed.

**Done** (B4a; loop BLOCKS-B4A, 31 December 2026, branch `blocks-b2`). The module is
`Subgraph/Blocks/ComponentOracle`, built on B1's `LocalConstruction` and B2's `componentIso` and
`BlockIn.exists_component`; its statement driver is a new file, `Test/BlockComponents.lean`. The
input beside the fixed graph is `appendGraph K e G = (G ⊕g K).map e` for a bijection
`e : Fin N' ⊕ Y ≃ Fin N`, with the bijection `appendEquiv` for $N=N'+|Y|$ (input first, then
$K$). The addresses are `adjRead_appendGraph_inl` (an address between input vertices reads the
input), `adjRead_appendGraph_inr` (an address inside $K$ reads the adjacency of $K$, whatever the
input) and `adjRead_appendGraph_cross` (a cross address reads `0`); hence
`localConstruction_appendGraph`. `answer_appendGraph` combines S0's `answer_iso` for the
relabelling, the pattern isomorphism $H\simeq C\sqcup K$ and `disjoint_cancel`; no hypothesis on
isolated vertices is needed, since no vertex is added. The detector is `component_detector`
(B1's success parameter $\sigma$, every $t$ including $0$), the budgets
`component_mem_xorQueryCounts` (any error) and `component_cost` (`Cost H N t → Cost C N' t` for
$N=N'+|V(K)|$), with `cost_congr` for isomorphisms of the pattern. For a component $C$ of a
finite $H$, `component_cost_supp` gives `Cost (H.induce C.supp) (N - |Cᶜ|) t` for $|C^c|\le N$,
and `BlockIn.exists_component_cost` packages it with the component of a block, which is
connected, has the block as a block, and satisfies $|V|=|C|+|C^c|$. The driver tests $K$ empty
(a direct sum with the empty graph, and the only component of the triangle), $K$ made of isolated
vertices (the triangle with two isolated vertices, as a direct sum and on `Fin 5`, where the
component found by `BlockIn.exists_component_cost` is the triangle's and its complement has two
vertices), two disjoint triangles (repeated types) and a triangle beside $K_4$ (nested types, to
either summand), and, as a negative control, that one extra isolated vertex in the host would
change the answer for $K_1\sqcup K_3$.

**B4b.** Padding order matters. Set $N'=N-|V(K)|$. For $n\ge1$ and $nh\le N$,
$n|V(C)|\le N'$. Apply the connected reduction at size $N'$, padding the host of
$C$ with isolates before appending $K$. The B1 padding lemma requires that the
pattern have no isolated vertex, so it cannot be invoked on arbitrary $H$.
Transport both ways along an isomorphism with `Iso.isContained`,
`Iso.isContained'` and `IsContained.trans`. Compose with either B1 or B3.

**Done when** `any_block_cost` holds at every permitted $n,N$, including $N=nh$,
both for $K$ empty and for $K$ containing isolated vertices.

**Done** (B4b; loop BLOCKS-B4B5, 31 December 2026, branch `blocks-b0`). The module is
`Subgraph/Blocks/AnyBlock`; its statement driver is a new file, `Test/BlockTransfer.lean`, shared
with B5. `any_block_cost`: for finite `V` and `I`, `BlockIn B H`, $1\le n$ and $n|V|\le N$,
`Cost H N t → Cost B n (overhead |I| * t)`, with no connectivity of $H$ and no maximum edge
count. The proof takes B4a's `BlockIn.exists_component_cost` (a component $C$, connected, with
`BlockIn B (H.induce C.supp)` and $|V|=|C|+k$, $k=|C^c|$) at $N'=N-k$, where $k\le nk\le N$ and
$n|C|\le N'$ (the private `sizes`; both use $n\ge1$), and composes with B3's `labelled_cost` for
the connected $C$. The padding order is the plan's by construction: B3 places the gadget of $C$ in
`Fin N'` along an embedding, the other vertices isolated (S0's `answer_map`, applied to $C$, which
has no isolated vertex), and B4a then appends $K$, which contributes exactly its $k$ vertices
($N=N'+k$; the bijective relabelling of the disjoint sum onto `Fin N` contributes none). The plan's section 3
`FiniteTransfer` is defined here with `BlockIn`; `finiteTransfer` is `FiniteTransfer B H` for
every finite pattern and `finiteTransfer_of_connected` is B3's `connected_finite_transfer` read
through the definition (B3's statement is unchanged). With B1 in place of B3,
`maximum_any_block_cost` gives `Cost H N t → Cost B n t` when moreover `MostEdges B H`; the helper
`MostEdges.induce` passes that hypothesis to the component. The driver tests $K$ empty (the
triangle at exactly $N=3n$, by both routes), $K$ made of isolated vertices (the triangle with two
isolated vertices at exactly $N=5n$, at $n=1$, $N=5$, and at $N=5n+3$; both routes), and $K$ with
edges (the triangle beside a star with five vertices; both routes).

### B5. Transfer exponents and instantiate the paper

Create `Transfer.lean` and `Applications.lean`. Prove once that for any $r\ge0$,
`BlockIn B H → LB B r → LB H r`. Given source constants $c,n_0$, choose

$$
 n=\lfloor N/h\rfloor,\qquad N_0=2h\max(1,n_0),\qquad
 c_H=\frac{c}{L_b(2h)^r}.
$$

Check $h>0$, $1\le n$, $n_0\le n$, $N/(2h)\le n$ over the reals and $nh\le N$.
Apply the source lower bound to the compiled budget $L_b t$ and use monotonicity
of real powers. For the deterministic case substitute $L_b=1$. For explicit
corollaries keep the floor and original source denominator until the last step.

| Source theorem | Exponent transferred to any $H$ with this block | Ready after |
| --- | ---: | --- |
| Ta, `Quadratic.detection_lower` for $C_4$ | $13/12$ | B5 |
| `k23_detection_lower` | $11/10$ | B5 + S5 |
| `k33_detection_lower` | $9/8$ | B5 + S5 |
| `c6_detection_lower` | $16/15$ | B5 + S8 |
| `heawood_detection_lower` | $17/15$ | B5 + S8 |
| `interpolation_lower`, restricted to ordinary detectors | `expo B d` | B5 + S8 |

For the general girth form prove the bridge from `B.girth` to the edge-set condition
of `InterpHyp`. A cycle in a selected edge set of cardinality at most $d+1$ would
also be a cycle in $B$ of length at most $d+1$, using distinctness of its edges.
Use `Walk.IsCycle.girth_le_length` and `three_le_girth`. Test that setting $d=g-2$
simplifies to the claimed formula. If `BlockIn` is supplied explicitly, the transfer
does not require a separate lemma that strict 2-balance implies two-connectivity.

**Done** for the transfer and the first row (loop BLOCKS-B4B5, 31 December 2026, branch
`blocks-b0`). The modules are `Subgraph/Blocks/Transfer` and `Applications`, with the driver
`Test/BlockTransfer.lean`. `Transfer` defines section 3's `LB` and proves the transfer once, for
an abstract reduction: `transfer_lower` takes $h>0$, $L>0$, a reduction
`1 ≤ n → n * h ≤ N → Cost H N t → Cost B n (L * t)`, $r\ge0$ and a source bound
$c\,n^r\le t$ for $n\ge n_0$, and gives $c/(L(2h)^r)\cdot N^r\le t$ for
$N\ge 2h\max(1,n_0)$, with $n=\lfloor N/h\rfloor$ inside the proof and the checks $1\le n$,
$n_0\le n$, $nh\le N$ and $N\le 2hn$ over the reals (no sign condition on $c$);
`lower_of_transfer` is its `LB` form. For blocks, `block_lower` and `lower_of_block`
(`BlockIn B H → LB B r → LB H r` for $r\ge0$) use `any_block_cost` with $h=|V|$ and
$L_b=$ `overhead |I|`; `maximum_block_lower` and `lower_of_maximum_block` use
`maximum_any_block_cost` with $L_b=1$, for a block with `MostEdges B H`. `Applications` holds the
row that is ready: `square_cost_lower` (Ta's `Quadratic.detection_lower` as a `Cost` bound for
`square`) and `square_lower` (`LB square (13/12)`, $c=10^{-12}$, $N_0=10^{20}$);
`square_any_block_lower` (`LB H (13/12)` for every finite $H$ with `BlockIn square H`);
`square_any_block_lower_cost`, keeping the floor and the denominator,
$\lfloor N/h\rfloor^{13/12}/10^{12}\le$ `overhead 4` $\cdot t$ for $N\ge10^{20}h$, with
`overhead 4` $=688\cdot13\cdot1024$; and `square_maximum_block_lower`, B1's `square_block_lower`
without connectivity ($\lfloor N/h\rfloor^{13/12}/10^{12}\le t$ for a maximum-edge square). At
that point the other rows of the table waited for S5 and S8, and the girth bridge for S8. The
driver expands `LB` and `Cost` to `XorComputesWithErrorOn` on `SimpleGraph (Fin N)`, transfers
exponents from the triangle to both disconnected B4b fixtures (also at $r=0$), and tests the row
on the square with a pendant vertex, on the square with two isolated vertices, and on a square and
$K_4$ meeting at one vertex, where the square is a block but not of maximum edge count, so the
maximum-edge corollary does not apply and the driver exercises the labelled reduction. (An exact
reduction through an exposed layout that puts the whole $K_4$ in the branch of the shared vertex
can also be composed from B1's `Layout.localConstruction_attach` and `Layout.answer_attach_map`;
it is not stated.)

**Done** for the $K_{2,3}$ and $K_{3,3}$ rows (loop BLOCKS-B5K, 1 January 2027, branch
`blocks-b0`, after the S5 endpoints were merged), in `Applications`, with the same driver.
`noCut_completeBipartite`: a complete bipartite graph with at least two vertices on each side is
`NoCut`, so `K23` and `K33` can be blocks. The floor step of the explicit corollaries is now
written once: given `BlockIn B H`, `block_floor_lower` (a source bound $f(n)\le t$ for
$n\ge n_0\ge1$ gives $f(\lfloor N/|V|\rfloor)\le$ `overhead |I|` $\cdot t$ for $N\ge n_0|V|$);
given `BlockIn B H` and moreover `MostEdges B H`, `maximum_block_floor_lower` (no overhead;
`MostEdges B H` alone does not suffice, as a single vertex satisfies it); the square forms keep
their inline proofs. The rows, in the five forms of the square row, from S5's
`k23_detection_lower` ($n^{11/10}/10^{19}\le t$ for $n\ge10^{110}$) and `k33_detection_lower`
($n^{9/8}/10^{21}\le t$ for $n\ge10^{50}$): `k23_cost_lower` and `k23_lower`
(`LB K23 (11/10)`, $c=10^{-19}$, $N_0=10^{110}$); `k23_any_block_lower` (`LB H (11/10)` for every
finite $H$ with `BlockIn K23 H`); `k23_any_block_lower_cost`
($\lfloor N/h\rfloor^{11/10}/10^{19}\le$ `overhead 5` $\cdot t$ for $N\ge10^{110}h$, with
`overhead 5` $=688\cdot17\cdot12500$); `k23_maximum_block_lower` (no overhead, for $H$ with
`K23 ⊑ H` and `MostEdges K23 H`); and the same for `k33_…` at $9/8$, $c=10^{-21}$,
$N_0=10^{50}$, with `overhead 6` $=688\cdot21\cdot186624$. The driver restates each, expands the
`LB` forms to `XorComputesWithErrorOn`, and tests both rows on a pendant vertex ($K_{2,3}$ plus a
pendant, $K_{3,3}$ plus a pendant: maximum-edge blocks of patterns with more edges), on two
isolated vertices (disconnected; with and without overhead), and on $K_{2,3}$ or $K_{3,3}$ meeting
$K_5$ at one vertex (a block that does not have the most edges, so the maximum-edge corollary does
not apply and the driver exercises the labelled reduction; an exact reduction through an exposed
layout could also be composed, as for the square and $K_4$), and checks that
$K_{2,3}\sqsubseteq K_{3,3}$ although $K_{2,3}$ is not a block of $K_{3,3}$. The $C_6$, Heawood
and interpolation rows and the girth bridge waited for S8; they are done below.

**Done** for the $C_6$, Heawood and general rows and the girth bridge (loop BLOCKS-B5G, 1 January
2027, branch `blocks-b0`, after S8 was merged), in `Applications`, with a new driver
`Test/BlockGirth.lean` (it imports `Test/BlockCyclic.lean` for the Heawood graph and a square at a
vertex). `noCut_heawood`: the Heawood graph has no cut, as `heawoodHamiltonian` (the point $4j$ and
the line $4j$ at the positions $2j$, $2j+1$) is a bijective homomorphism from `cycleGraph 14`; `C6`
is B2's `noCut_cycleGraph 6`. The rows, in the five forms of the square row, from S8's
`c6_detection_lower` ($n^{16/15}/10^{54}\le t$ for $n\ge10^{227}$) and `heawood_detection_lower`
($n^{17/15}/10^{74}\le t$ for $n\ge10^{209}$): `c6_cost_lower`, `c6_lower` (`LB C6 (16/15)`,
$c=10^{-54}$, $N_0=10^{227}$), `c6_any_block_lower`, `c6_any_block_lower_cost`
($\lfloor N/h\rfloor^{16/15}/10^{54}\le$ `overhead 6` $\cdot t$ for $N\ge10^{227}h$) and
`c6_maximum_block_lower` (no overhead, for $H$ with `C6 ⊑ H` and `MostEdges C6 H`); the same for
`heawood_…` at $17/15$, $c=10^{-74}$, $N_0=10^{209}$, with `overhead 14` $=688\cdot58\cdot4\cdot14^{14}$.
The general row: `interpHyp_lower` (S8's unrestricted `interpolation_detection_lower` as
`LB B (expo B d)`), `interpolation_of_block` (`BlockIn B H → InterpHyp B d → LB H (expo B d)`,
by `lower_of_block` at $r=$ `expo B d` $\ge1$), and section 3's `GirthTransfer`, defined here, as
`girthTransfer`. The girth bridge, with Mathlib's `B.girth` ($0$ for a forest):
`acyclic_of_card_lt_girth` (a set $J$ of edges with $|J|<g(B)$ spans a forest: a cycle in it has
distinct edges, so length at most $|J|$, and is a cycle of $B$, so `Walk.IsCycle.girth_le_length`
applies), `acyclic_of_add_two_le_girth` (the field `acyclic` of `InterpHyp B d` from
$d+2\le g(B)$), the converse `add_two_le_girth_of_acyclic` (for $B$ with a cycle), hence
`interpHyp_iff_girth` (`InterpHyp B d` iff connected, minimum degree at least two, strictly 2-balanced,
$1\le d$ and $d+2\le g(B)$); `interpHyp_girth` (a strictly 2-balanced `NoCut` $B$ on at least three
vertices satisfies `InterpHyp B (g − 2)`, with $g\ge3$ by `three_le_girth`); `expo_girth_sub_two`
(at $d=g-2$ the exponent is section 1's $1+(1-\theta_B)(g-2)/(2g)$); `expo_le_expo_girth` ($d=g-2$
is the best degree); and `girth_block_lower` (`BlockIn B H` and strict 2-balance of $B$ give
`LB H` at that exponent). The driver restates each, expands the `LB` forms to
`XorComputesWithErrorOn`, computes $g(C_6)=g(\text{Heawood})=6$ and
$g(K_{2,3})=g(K_{3,3})=g(C_4)=4$ (lower bounds for $C_6$, the Heawood graph, $K_{2,3}$ and
$K_{3,3}$ from S0's `InterpHyp` through the converse, for $C_4$ from a cycle and the absence of
triangles, `four_le_girth`; upper bounds from a cycle), checks that the formula at $d=g-2$ gives $16/15$, $17/15$, $11/10$, $9/8$ and
$13/12$, that `interpHyp_girth` gives back `InterpHyp C6 4` and `InterpHyp heawood 4`, and that
$d=5$ fails. It tests both rows on a pendant vertex, on two isolated vertices (with and without
overhead) and on a block that does not have the most edges ($C_6$ and $K_5$, the Heawood graph and
$K_8$, each meeting at one vertex; the labelled reduction, also through the general row and the
girth form), and section 6's row: in the Heawood graph and a square meeting at one vertex the
pattern has girth four and no `InterpHyp` at $d\ge3$, yet the Heawood graph is a block of maximum
edge count and $17/15$ transfers from it (by the Heawood row, the maximum-edge route, the general
row and the girth form, explicitly with and without overhead); the minimum-order witness, checked
separately, is the square ($b=4$, so `cyclic_lower` gives only $19/18$). The BLOCKS-B5K MINORs are
folded in: the fixtures that are not of maximum edge count now say that the maximum-edge corollary
does not apply (F1), the docstring of `mostEdges_of_pendant` no longer calls `p` a cut vertex of a
possibly disconnected graph (F2), and the summaries of the floor forms start from `BlockIn B H`
(F3).

## 5. Supplying the bound for every block

S8 as currently stated assumes strict 2-balance. A two-connected graph need not
satisfy that hypothesis. Two squares sharing an edge already have a proper square
of equal 2-density. This section is required for `cyclic_lower` even after the full
girth plan is complete.

### A1. Share S1–S2 across two densities

Use `../output/pdf/cyclic-patterns.tex`, pages 1–5, for the uniform choice of density
and `../output/pdf/subgraph-interpolation.tex`, equations (1)–(5), for the sharp choice.
Factor the common planting and interaction estimates into a lemma with an explicit
$\theta\in(0,1)$. For a pattern with $v$ vertices and $m$ edges, and a nonempty proper
edge set $J$ with $\ell$ edges and $a$ endpoints, require

$$
  v-a\le\theta(m-\ell),\qquad
  \ell\ge2\ \Longrightarrow\ v-a<\theta(m-\ell).
$$

Call the corresponding predicate `OverlapHyp B θ`. The checked `Room` is its
numerical part for a single $J$. Keep this as a helper to S1–S2 and give the
existing S-track its original theorem by specialization. If S1–S2 are already
written, extract just the overlap-dependent bounds and keep their callers intact.

| Instance | Choice of $\theta$ | Reason |
| --- | --- | --- |
| Strictly 2-balanced | $(v-2)/(m-1)$ | S0's `strict2bal`, with equality for a single edge. See `room_strict`. |
| Connected, minimum degree two | $(v-2)/(v-1)$ | See the edge count below and `room_uniform`. This includes every two-connected block. |

Write $r=v-a$. When $r>0$ let $e$ count edges inside the missing vertices and
$f$ the edges to the old vertices. Then $2e+f\ge2r$ by minimum degree and $f\ge1$
by connectedness. Thus $m-\ell\ge e+f\ge r+1$. For $r=0$ properness gives the
same inequality. Since $a\ge2$ and $a\ge3$ when $\ell\ge2$, the uniform choice
has slack at least $(a-2)/(v-1)$. This is at least $1/(v-1)$ for every overlap
that needs a positive gap.

**Where the change is needed.** Set $p=c_Bn^{-\theta}$ and
$\Delta_J=\theta(m-\ell)-(v-a)$. For planting, bound each overlap type by
$c_B^{m-\ell}n^{-\Delta_J}$. For the S2 moment of $Y_i$, let $J$ consist of $i$
and the previously required slots of the new factor, excluding its free slot $j$.
The additional cost per type is bounded by

$$
  O_B\!\left(p^{-1} c_B^{m-\ell} q^v n^{-\Delta_J}\right).
$$

For $\ell=1$ drop $q^v$ because only the fixed endpoints of $i$ are shared in this
count. For $\ell\ge2$ the finite minimum of the positive slacks absorbs $q^v$.
The identity $v-2=\theta(m-1)$ can fail at the uniform density, so keep the
inequality in both calculations. Choose $c_B$ to obtain planting probability
at least $1/2$ and the S2 moment constant at most $1/10$. Keep the original
tail budget, degree event and `InteractionBound` with $p d_{\rm int}\le2/5$.

**Test** both choices on $C_4$ and $C_6$. Test the uniform choice on the graph
of two squares sharing an edge, where $v=6,m=7$ and $\theta=4/5$. The square
overlap has slack $(4/5)\cdot3-2=2/5$. The strict instance must fail on that graph.

**Done** with B2 (loop BLOCKS-B2, 31 December 2026, branch `blocks-b2`), in
`Subgraph/Blocks/Room`. `OverlapHyp` is S1's, unchanged, and `overlapHyp_iff_room` identifies it
with the checked `Room` on every nonempty proper $J$; `room_strict` and `room_uniform` are the
checked lemmas. The edge count is `card_add_le_of_connected` ($v+1+\ell\le m+a$, through the
degree sum of $H-J$), and `overlapHyp_uniform` and `overlapGap_uniform` give the uniform density
`uniformTheta v` $=(v-2)/(v-1)$ with the gap $1/(v-1)$ for every connected pattern of minimum
degree two (`NoCut.overlapHyp_uniform` for blocks); `slack_uniform` is the slack
$(a-2)/(v-1)$, and `strict2bal_of_card_edgeFinset_eq` gives strict 2-balance when $m=v$. The
constant is `cB` $=1/(10(m^2+1)2^{m+v+1}v^v)$, with planting (`plant_cB`), the moment constant
at most $1/10$ (`momentConst_cB_le`) and $p\,d_{\rm int}\le2/5$ (`p_mul_dInt_le`); S1's and
S2's theorems are specialized, not changed (`half_le_probOf_plantOK_cB`, `rC_le_four_cB`,
`interactionBound_cB`, and at the uniform density `uniform_half_le_probOf_plantOK`,
`uniform_rC_le_four`, `uniform_interactionBound`). To avoid a clash with B5 no `uniformExp` is
defined; `expo_uniform` states the exponent $1+1/(6(v-1))$ at $d=1$ explicitly. The tests are in
`Test/BlockExistence.lean`: $C_4$ and $C_6$ at both densities, and the two squares sharing an
edge, which have no cut, satisfy `OverlapHyp` at $4/5$ with gap $1/5$, have square slack $2/5$,
and fail `OverlapHyp` at $(v-2)/(m-1)=2/3$ and `InterpHyp` at every degree.

### A2. Close the affine estimate without waiting for S6–S8

Create `Affine.lean` and `Uniform.lean`. Reuse the complete-host instance from S8
as soon as it is available. If A2 proceeds first, factor that instance into a
shared module following S1. A bipartite host alone cannot prove a theorem for all
blocks. Use the S5 finder and verifier with its general $v$ dependence, including
the complete-host placement. No public change to S-D1 or S-D2 is needed.

1. Put $D=np$, $R=D^{2/3}$ and use one resolvent. Use the degree-one local map in
   S1. From S3's $k=1$ estimate and the existing single-slot bounds obtain, for the
   family $C_i$ formed by varying one free endpoint, the two sums
   $\sum_i\|D_i F_{C_i} f\|^2\lesssim R\|f\|^2$ and
   $\sum_{i\ne e}\|D_i[Q_e,F_{C_i}] f\|^2\lesssim(pD/R^2)\|f\|^2$,
   tracking the separate sup-norm errors as in S2–S4. The comparison on page 4
   of the cyclic-pattern note uses the pivotal estimate. With S-D6's existing
   commutator bound, sum its $D_i$ term over the star and justify absorption
   explicitly. This is the main analytic risk.
2. Before dividing by the host copy count $M_{\rm host}=\Theta_B(n^v)$, the local
   term costs $O(n^{v-3}R/p)$. The empty, free-slot and fixed-query contributions
   of the query through the average cost $O(n^{v-1}p/R^2)$,
   $O(n^{v-2}D/R^2)$ and $O(n^{v-2}/R^2)$ respectively. Include both endpoints
   of a query outside a copy if both are incident to its vertices.
3. Prove the ket identity, nonnegative coefficients and `CompBound` on every
   required workspace. Close
   $\sup_e\alpha_e+\sum_e\beta_e\le K_B n^{-2}D^{-1/3}$ with an explicit choice
   of the S2 tail power. For example, if each error is at most
   $K'n^u\delta/M_{\rm host}$, $\delta\le n^{-A}$ and $A\ge u+5-v$
   suffice after summing over at most $n^2$ addresses. Supply the complete
   hypotheses of `theorem_4_1_std` from the girth plan, section 4.
4. The finder inequality gives $t=\Omega_B(nD^{1/6})$ after absorbing the
   constant verification cost. At the uniform density this is
   $\Omega_B(n^{1+1/(6(v-1))})$. The identity is checked in `expo_uniform`.
   First export `two_connected_lower` with only `NoCut B` and $3\le v$ as graph
   hypotheses. Apply B5 and the minimum-order witness from B2 to prove
   `cyclic_lower`. If the proof works at minimum degree two, retain the stronger
   intermediate statement as well.

**Alternative if the general moments delay A2.** For a two-connected $B$, removing
the omitted edge $j$ leaves a connected graph. Fix a spanning tree of $B-j$
containing $i$. Given the endpoints of $i$, expose the remaining $v-2$ vertices
along occupied tree edges. On the maximum-degree event this yields
$Y_i\le K_B D^{v-2}$, summing over the finitely many roles and orientations.
Then $pD^{v-2}=c_B^{v-1}$. Choosing $c_B$ small supplies the required interaction
constant. This alternative still needs planting, the degree tail and the affine
operator proof. It only replaces the moment argument for this branch.

**Done** steps 1–3 and step 4 up to `two_connected_lower` (loop BLOCKS-A2, 31 December 2026,
branch `blocks-a2`), in `Subgraph/Complete`, `Subgraph/Blocks/Affine` and
`Subgraph/Blocks/Uniform`; `cyclic_lower` waited for B5 and is done below. No existing
declaration changed. The complete-host instance is factored into the shared module
`Subgraph/Complete` for S8:
`Host.complete n` on the pairs `Plain.OffDiag n`, `complete_top`, the copy count
`card_slotCopies_complete_bounds` ($n^v\le2^vv!\,M_{\rm host}\le2^vv!\,n^v$ for $n\ge2v$ and no
isolated vertex) and `xorComputes_complete`, which turns a graph decider read through
`Lower.adjRead` into a promised host decider at the same query count. `Affine` works on every
host: one resolvent per copy, $\Phi_C=P_CF_{V(C)}$ with the degree-one local map and
$F_U=(I+B_U/R)^{-1}$ for the stars of the vertex set $U$ (`affMap`, `affUpsilon`,
`affUpsilon_mulVec_ket`); the per-copy bounds for $e\in C$ and $e\notin C$, which vanish when no
endpoint of $e$ lies in $V(C)$ (`jNormSq_phaseComm_affMap_of_mem`, `_of_not_mem`,
`phaseComm_affMap_eq_zero`; both endpoints are counted through `vertWeight`); move and order
(`jNormSq_condDiff_vertRes_le`, Lemma 4.6 then $F_U^2\preceq F_U\preceq F_w$) and block from
S3's $k=1$ estimate at $U=\{w\}$ (`sum_star_jInner_le`). The family sums of step 1 are taken in
the charged form: the move term of a slot $i$ is put at the star of an `anchor`, a vertex of $i$
shared with $e$ when there is one, so the slots meeting $e$ go to the two stars of $e$ and every
slot to one star; the copies through a vertex set $X$ number at most $(2v)^vn^{v-|X|}$
(`card_copies_superset_mul_le`). The sum is `sum_jNormSq_phaseComm_affMap_le`, and `CompBound`
(`affine_compBound`) has $\alpha_e=M_{\rm host}^{-1}\kappa\Lambda\,(R/(pn^3)+1/(Rn^2)+p/(R^2n))$ and
$\beta_e=M_{\rm host}^{-1}\kappa\Lambda\,w_{\max}^3b$ with $\kappa=2^{19}(m+1)^2$ (`affConst`) and
$\Lambda=(2v)^vn^v$ (`copyBound`), on every workspace; `affine_promised_bound` feeds it to the S5
finder. The fixed-query cost of step 2, the query through the average for $e\in C$, is
$O(1/(R^2n^2))$ as planned: per copy it is the term $128(m+1)^2\|f\|^2/R^2$ of
`jNormSq_phaseComm_affMap_of_mem`. The coefficient $1/(Rn^2)$ of $\alpha_e$ is coarser and has
another source: the other slots $i\in C\setminus\{e\}$ of the local commutator of a copy through
$e$, whose move error $(p/R)\|f\|^2$ (`jNormSq_condDiff_vertRes_le`) is multiplied by the factor
$32m/p$ of that term, giving $32m^2\|f\|^2/R$ per copy. The grouped estimate bounds the two
together by $160(m+1)^2\|f\|^2/R$ per copy, using $R\ge1$; summed over the at most $\Lambda/n^2$
copies through $e$ and divided by $M_{\rm host}$ this is $O(1/(Rn^2))$, which is still at most
$n^{-2}D^{-1/3}$ up to the constant since $R=D^{2/3}\ge D^{1/3}$. `Uniform` fixes
$p=(c_B/2)N^{-\theta}$ at the uniform $\theta$ (`uniformP`; the factor $1/2$ keeps $p\le1/2$),
$D=Np=(c_B/2)N^{1/(v-1)}$, $R=(D^{1/3})^2$, $w_{\max}=vN$ and the S2 tail power $A=8$, so
$b=N^{-8}$ and $N^2w_{\max}^3b=v^3/N^3$; then
$\sup_e\alpha_e+\sum_e\beta_e\le\kappa(2v)^v2^vv!\,(3+v^3)N^{-2}D^{-1/3}$ (`uniform_bracket_le`).
`uniform_complete_lower` is the bound at one $N$ under explicit thresholds,
`eventually_uniform_thresholds` shows they hold for large $N$, and `min_degree_two_lower`
(connected, minimum degree two: the stronger intermediate statement), `two_connected_lower`
(`NoCut H` and $3\le v$ only) and `two_connected_lower_cost` (the `Cost` form of B1) give
$c\,N^{1+1/(6(v-1))}\le t$ for $N\ge N_0$, the exponent of `expo_uniform`. The moments of S2
sufficed; the spanning-tree alternative is not used. The tests are in `Test/BlockUniform.lean`:
$C_4$ gives $19/18$ (section 6) and $C_6$ gives $31/30$.

**Done** the end of step 4 and the targets of section 3 (loop BLOCKS-CYCLIC, 1 January 2027,
branch `blocks-a2`, after B5), in `Subgraph/Blocks/Cyclic`, with the driver
`Test/BlockCyclic.lean`. It defines section 3's `uniformExp` and `Target`. A2's bound in `LB` form
is `two_connected_uniform_lower` (`NoCut B`, $|I|\ge3$) and `min_degree_two_uniform_lower`; the
minimum-degree-two form does not go through B5's block hypothesis, since a block is `NoCut` and a
connected graph of minimum degree two with a cut vertex is not, so it is kept for the pattern
itself. It still transfers through B4a when such a graph is an entire component of the pattern
(`component_cost`): two squares sharing a vertex beside an isolated vertex get $37/36$ that way. The direct form
is `block_uniform_lower` (`BlockIn B H → LB H (uniformExp (Fintype.card I))`, by B5's
`lower_of_block`). `cyclic_lower` takes B2's `exists_min_blockIn`: for every finite `H` that is not
a forest, a block on `Fin b` such that no block of `H` on any vertex type has fewer vertices, and
`LB H (uniformExp b)`; `target` is `Target H` for every finite `H`; `cyclic_lower_card` gives
`LB H (uniformExp |V|)` (`BlockIn.card_le`, `uniformExp` decreasing); and
`cyclic_superlinear_lower` is the corollary `¬ H.IsAcyclic → ∃ ε > 0, LB H (1 + ε)`. None has a
hypothesis beyond the graph. For the tests: a two-connected pattern has the single block order
$|V|$ (`NoCut.hasSize_iff`), a block on three vertices is a triangle (`hasSize_three_iff`), every
size has a budget (`exists_cost`, so `LB.le_xorQQueryOn` bounds `xorQQueryOn` itself), and the
complete and empty graphs are yes and no instances (`answer_top`, `answer_bot`). The driver
determines $b$ exactly on the rows of section 6 that these statements cover: $C_4$ ($b=4$,
$19/18$), two squares sharing an edge ($b=6$, $31/30$, no square is a block), two squares sharing a
vertex (both squares are blocks, $b=4$), a square and $K_4$ at a vertex ($b=4$: the triangles of
the $K_4$ are not blocks), the kite of B1 ($b=3$ at the triangle, not the maximum-edge block),
$C\sqcup C\sqcup K_1$ with $C$ a triangle ($b=3$, $13/12$), and the Heawood graph with a square at
a vertex (girth four, $b=4$ at the square; the $17/15$ of the Heawood block waits for S8). Forests,
a single vertex and the empty graph have no `HasSize` witness, so `Target` holds there only because
its hypothesis fails. The BLOCKS-A2 MINORs are folded in: the multiplicity claim of
`sum_jNormSq_phaseComm_affMap_le` now says $i\ne e$; the note above separates the fixed-query cost
from the move error; $D$ is called the degree scale (`uniformD`); `Subgraph.Complete` qualifies the
identification of copies with labellings by the absence of isolated vertices; and the duplicate
`Blocks.verts_mono`, which no protected statement names, is removed in favour of `Host.verts_mono`.

## 6. Regression cases and acceptance

| Input or pattern | What to check |
| --- | --- |
| $C_4$ alone | Affine exponent $19/18$, existing quadratic exponent $13/12$, arbitrary-label construction allowed to lose a constant only |
| Two squares sharing one edge | One block on six vertices. Neither square is a block. Uniform A1 applies and strict 2-balance fails |
| Two squares sharing one vertex | Two blocks. Each may serve as the distinguished copy, including the case where the separating vertex is a root |
| Four hubs in a path with two squares on each hub | 28 vertices, 35 edges, eight tied blocks. B1 gives the $13/12$ bound with $h=28$ |
| A square and $K_4$ meeting at one vertex | The square is a block, but some other copies of its type are proper subgraphs of a larger block. Test B3 without `MostEdges` |
| $C\sqcup C\sqcup K_1$ | Cancel a repeated component and an isolate. Exercise nondivisible sizes and relabelling |
| Heawood and a square meeting at one vertex | Global girth four. B5 + S8 must transfer $17/15$ from the Heawood block. Check the minimum-order witness separately |
| Forests, singletons and the empty graph | No witness for `HasSize`. No vacuous positive threshold or minimum over the empty family |

**Repository checks.** Add public imports to `four-cycle/QuantumQueryProblems/FourCycle.lean`,
new modules to `FourCycle/Test/Axioms.lean` and full restatements to
`FourCycle/Test/BlockEndpoints.lean`. Register the driver in `QuantumQueryProblemsChecks.lean`,
add the new declarations to the existing audit and loop targets as they land, and update
[PAPER_CORRESPONDENCE.md](PAPER_CORRESPONDENCE.md). Preserve the original four-cycle
and S-track statements, constants, library options and pinned dependencies. From the
checkout root run the following after each integration milestone.

```sh
set -e
lake build FourCycle
for driver in four-cycle/QuantumQueryProblems/FourCycle/Test/*.lean
do
  lake env lean --trust=0 -DwarningAsError=true "$driver"
done
lake env lean --trust=0 papers/four-cycle/VerifyHeadlineTheorems.lean
git diff --check
```

Require the usual axiom whitelist of `propext`, `Classical.choice` and `Quot.sound`.
Reject warnings, unfinished proofs, `native_decide` and unlimited heartbeats.
Check that the final `cyclic_lower` has no hypotheses on a two-connected lower
bound, a successful seed, a host, a comparison map or a moment estimate. Test a yes
and a no graph for the headline detector at sufficiently large sizes. For example,
the complete and empty graphs suffice for any cyclic pattern on at most $N$ vertices.

**Reproducing the planning checks.** With the original standalone sources, run
`../output/lean/check.sh "$PWD"` from the checkout. For the extended checks, unpack
`block-plan-checks.zip` and run its `check.sh` with the checkout path. The package
compiles the graph and quantum prototypes, extracts the intended interfaces from
the companion plan for comparison, and checks the eight auxiliary proofs against
the S0 definition snapshot. The script uses a temporary build directory and requires
the same Lean and Lake dependencies. It does not certify any open milestone.

**First implementation handoff.** Begin B0 by porting the graph modules, including
the disjoint sum lemma and the label count. In B1 reproduce the maximum-square
endpoint through `Cost`. In the girth work, retain the chosen S0 statements and
make the two overlap estimates take the slack $\Delta_J$ explicitly when S1–S2 are
written. B2 and B3 can then be reviewed independently. No part of the first
integration requires the higher-order analysis or G1–G3.
