# Lean plan for the interpolation bound at the critical planting density

**1 January 2027 · FourCycle library · baseline `91303a4` (main, after PR #14)**

This plan extends the general interpolation theorem `Subgraph.interpolation_lower_theta`
(`Subgraph/GeneralTheta.lean`) to the critical planting density: the largest admissible θ,
at which the overlap condition holds only with equality for some edge sets. The source is the page
"At the critical planting density" of the working notes `cyclic-patterns.tex` (label
`critical`, in `output/pdf/` beside the checkout). Keep every merged statement unchanged: the
work here adds new statements, and generalizes the input laws so that the present ones become
the case of an empty extra family.

## 1. What should be proved

Let `H` be connected with minimum degree at least two, with `v` vertices and `m` edges. For a
nonempty proper edge set `J` write `v(J) = |support J|` and `w(J) = v(J) − θ|J|`. The **planting
parameter** is

$$
\theta_P(H)=\max_{\varnothing\ne J\subsetneq E(H)}\frac{v-v(J)}{m-|J|}.
$$

At `θ = θ_P` every nonempty proper `J` has `w(J) ≥ w(H)`, which is the weak half of
`OverlapHyp H θ`; an edge set is **critical** when equality holds (`H` itself included). The
strict half of `OverlapHyp` fails exactly at critical `J` with `|J| ≥ 2`.

| Result | Public Lean target | Milestone |
| --- | --- | --- |
| `0 < θ_P < 1`, the weak overlap condition at `θ_P`, `θ_P ≤ θ` under `OverlapHyp H θ`, `θ_P = (v−2)/(m−1)` for 2-balanced `H` | `thetaP_pos`, `thetaP_lt_one`, `weakOverlap_thetaP`, `thetaP_le_of_overlapHyp`, `thetaP_eq_of_balanced` | E0 |
| Theorem 7 at `θ = θ_P`, at most one copy | `interpolation_lower_endpoint` | E6 |
| The same on all graphs | `interpolation_detection_lower_endpoint` | E6 |
| The same with a known bipartition | `interpolation_bipartite_lower_endpoint` | E6 |
| Every block `B` of a pattern: exponent `1 + (1 − θ_P(B))(g(B) − 2)/(2g(B))` | `Blocks.endpoint_block_lower` | E6 |
| 2-balanced blocks (ties in 2-density allowed), exponent `1 + (1 − (b−2)/(m_B−1))(g−2)/(2g)` | `Blocks.balanced_block_lower` | E6 |
| Two squares sharing an edge: `13/12` | `Blocks.two_squares_lower` | E6 |

The hypothesis structure for E6 is

```lean
structure EndpointHyp (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) : Prop where
  connected : H.Connected
  two_le_degree : ∀ u, 2 ≤ H.degree u
  one_le : 1 ≤ d
  acyclic : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
    (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic
```

and the exponent is `expoTheta (thetaP H) d`, as in `GeneralTheta`. The maximum over blocks in the
notes is the block bound applied to a maximizing block; no separate statement is needed.

## 2. What already works, and the one obstacle

A read-only survey (1 January 2027, at `8742db2`) found:

- **Strictness enters once.** The strict half of `OverlapHyp` is read only by
  `exists_overlapGap` (`Subgraph/Tails.lean:372`), which gives the gap `γ > 0`. The gap is used
  only in the `Y_i` moment bound: `type_cost_le` (Tails:432, at 478), `prefixSum_le`,
  `prior_moment_le`, `negDist_probOf_yCount_gt`, then `interactionBound_vertWeight(_pow)`
  (`Hypotheses.lean`), whose only output is `InteractionBound.interact_le`
  (`Quadratic/SecondOrder.lean:225`). Planting uses the weak half only (`Laws.lean:740`, `798`,
  `841`).
- **The laws are conditioned Bernoulli laws.** `subCB` (`Laws.lean:138`) forbids
  `T.slotCopies H`; `posDist` (`Laws.lean:258`) conditions the prior on `UniqueCopy`. The
  legality event of the notes (no copy of `H`, and every edge in at most `L_* = 2^m` present
  critical copies) is decreasing, so it is `Avoids F` for the family `F` of minimal illegal
  supports, and the new laws are again `CondBern`s. TwoSlot, Powers, Mixed and the generic part
  of SmoothingD take any `μ : CondBern`; domination is `probOf_le_prior` (Tails:245, 924,
  Laws:636).
- **The obstacle: Lean's single-slot estimate counts the wrong interactions.** The notes bound
  the non-product indicator `Λ_ij`. Lean's form of the single-slot estimate follows the (4.29)
  route (`TwoSlot.lean:447`, library `lemma_4_6`, `MovingDifference.lean:401`, used at
  `Smoothing.lean:297`). It needs `∑_j w_j · Interact(i, j) ≤ d` with `p·d ≤ 2/5`, where
  `CondBern.Interact` (QuantumQueryComplexity `Records/CondBern.lean:641`) is weaker than
  `Λ_ij`. At `θ_P` the `Interact` count is heuristically `Θ(k/p)` with
  `k ≈ log n / log log n` (two squares sharing an edge: a vacant slot can carry `k` present
  squares, each completing to `Θ(1/p)` copies through one missing slot), so it cannot be
  `O(1/p)`. The library's `NonProd` (`Records/Interaction.lean:167`, private) is `Λ_ij`. The
  fix is to rebuild the interaction bound on `NonProd`; only the total bound `O(1/p)` is needed.

## 3. Decisions

- **E-D1. Local copies, no upstream change.** The `NonProd` interface is copied into this
  repository (precedent: the local copies at `Quadratic/SecondOrder.lean:53`). Do not open a pull
  request against QuantumQueryComplexity and do not bump the manifest; that is for the user.
- **E-D2. The laws take an extra forbidden family.** `Fc = ∅` gives back today's laws under
  today's names, and every protected statement stays as it is.
- **E-D3. Sub-patterns as graphs.** A critical edge set `P` is encoded as the graph on
  `support P`, so `slotCopies` (`Host.lean:128`) and the labelling counts (`labelings`,
  `overlapType`, `sum_overlap_le`) apply to it unchanged.
- **E-D4. Moment order.** The union bound over placements costs `|W|^{v}`; the completion tails
  use moment order `(A + v + 3)⌈log₂ n⌉` in place of `(A + 3)⌈log₂ n⌉`.
- **E-D5. Constants are existential** in the E6 targets, as in `GeneralTheta`.

## 4. Milestones

Dependencies: E0, E1a and E3 can start at once. E1b needs E0 and E1a. E2 and E4 need E1b and
run in parallel. E5 needs E3 and E4. E6 needs E2 and E5.

### E0. Critical sets and the planting parameter (about 400 lines, new modules)

In `Subgraph/Critical.lean`: `thetaP`, the weight `w`, `Critical`, the inequality
`w(J) ≥ w(H)` at `θ_P`, a positive **critical gap** (the least `w(J) − w(H)` over the finitely
many noncritical `J` is positive), `Lstar = 2 ^ m`, and the targets of the first row of
section 1. Use `Blocks.card_add_le_of_connected` (`Blocks/Room.lean:199`) for `θ_P < 1`. Check
the two-squares example (`θ_P = 2/3`, exactly the two squares and `H` critical among sets with at
least two edges) by kernel `decide`. Also the block facts E6 needs, reusing
`Blocks/Existence.lean` (`exists_hasSize_iff`), `NoCut.connected`, `NoCut.two_le_degree` and
`acyclic_of_add_two_le_girth` (`Blocks/Applications.lean:505`): every block satisfies
`EndpointHyp B (g(B) − 2)`.

### E1a. Laws with an extra forbidden family (about 900 lines, a refactor)

Generalize `subCB`, `negDist`, `posDist` and `PlantOK` in `Laws.lean` to an extra family
`Fc : Finset (Finset ι)`: the negative law forbids `slotCopies ∪ Fc`, and the positive law
conditions the prior on `UniqueCopy ∧ Avoids Fc`. Keep the present names as the case `Fc = ∅`,
proved equal to the new definitions, so that every existing statement, `Blocks/Affine` and the
drivers compile unchanged. Re-prove the lemmas tied to the forbidden family with the extra
conjunct (`avoids_subCB_iff`, `mass_pos_negDist_iff`, `mass_pos_negDist_setC`,
`negDist_mass_setC`, `posDist_mass_eq`, `probOf_plantOK_eq`, `one_sub_plantErr_le`, the fibre
calculation in `Local.lean:167–217` and `711–731`), and thread `Fc` through QueryError,
Smoothing, SmoothingD, Forests, Finder, Verifier, QueryBoundD, TwoSlot and Hypotheses. This is
the one milestone allowed to edit existing modules (see the tracks section of the brief); it
changes no protected statement.

### E1b. Critical copies in the host (about 300 lines, new module `Subgraph/Legal.lean`)

Critical copies in a host, the count `critCount`, the witness family `legalFamily` of minimal
illegal supports (a copy of `H`, or `L_* + 1` critical copies through one edge; at most
`(L_* + 1)m` slots each), and `Avoids legalFamily ↔` (no copy of `H` and the count restriction).

### E2. Planting at the critical density (about 600 lines)

Filling `C` from a legal exterior succeeds when no present critical copy uses an edge of `C` and
one outside it; the two-pattern overlap count `O(n^{v(P)−v(J)} p^{|P|−|J|}) = O(c)` for each
crossing type; `μ(G'_C) ≥ 1/2` and `r_C ≤ 4` for the new laws, as `half_le_probOf_plantOK` and
`rC_le_four` give them today.

### E3. The non-product interaction interface (about 700 lines, new modules, local copies)

A public `NonProd` with the library's Lemmas 4.3 and 4.6 stated for it, a structure
`PivotBound` (the single-slot hypothesis with the total `NonProd` count `≤ d`, `p·d ≤ 2/5`),
`InteractionBound.toPivot`, and the single-slot estimate (`Smoothing.lean:297`) and the
`StarHyp`/`ForestHyp` producers restated for `PivotBound`. Additive: the existing consumers in
`SecondOrder`, `Smoothing` and `Forests` stay as they are; E6 switches the endpoint pipeline to
the new forms.

### E4. Completion tails (about 900 lines, new module `Subgraph/EndpointTails.lean`)

Generalize `moment_le_of_prefixSum_le` (`Tails.lean:767`) to arbitrary families of required
sets. For each critical `P` and roles of `i, j`, choose an inclusion-maximal critical
`R_0 ⊂ P` containing the role of `i` and avoiding that of `j` (or `{i}` if none); prove the
prefix-sum bound with the critical gap of E0, the union bound over placements (E-D4), and
`|T_i(x)| = O(1/p)` simultaneously for all `i` except with probability `n^{−ω(1)}`.

### E5. The interaction multiplicities (about 500 lines)

The witness lemma (every illegal graph has a witness of at most `(L_* + 1)m` edges), the occupied
case (`O(1)` slots `j` with `Λ_ij = 1`), the vacant case (through `T_i` and `T_a`, with at most
`L_* m` choices of `a`), the `PivotBound` instance with `p·d ≤ 2/5`, and `DegreeBound` by
domination (as at `TwoSlot.lean:956`).

### E6. The closing step and the statements (about 700 lines)

In `Subgraph/Endpoint.lean`: endpoint versions of `queryBoundD_closing`, `DegParamsTheta` and
`exists_degParams`, and the three `interpolation_*_endpoint` targets. In
`Blocks/Endpoint.lean`: `endpoint_block_lower` through `lower_of_block`
(`Blocks/Transfer.lean:133`), `balanced_block_lower`, `two_squares_lower`, and the axioms check
in `Test/Axioms.lean`.

## 5. Done notes

Each milestone adds its **Done** note here when its loop is approved: what landed, where, the
loop and commit, and any departure from this plan.

**E0 Done** (loop EP-E0, 1 January 2027, branch `endpoint-e0`). One new module,
`Subgraph/Critical.lean` (namespace `QuantumQueryProblems.FourCycle.Subgraph`, the block facts in
`Subgraph.Blocks`), and the driver `Test/EndpointCritical.lean`. `thetaP` is the maximum of
`overlapRatio` over `properEdgeSets` (the nonempty proper edge sets), `0` by convention when
`m ≤ 1`. The first row of section 1: `thetaP_pos` and `thetaP_lt_one` (connected, minimum degree
two; `θ_P < 1` through `θ_P ≤ (v − 2)/(v − 1)`, `thetaP_le_uniformTheta`, from
`Blocks.overlapHyp_uniform`, which rests on `card_add_le_of_connected`), `weakOverlap_thetaP`
(no hypothesis, in the form of the weak half of `OverlapHyp`), `thetaP_le_of_overlapHyp` (for
`m ≥ 2`; with `m ≤ 1` every `θ` satisfies `OverlapHyp` vacuously) and `thetaP_eq_of_balanced`
(2-balance with ties, `m ≥ 2`; also `thetaP_eq_thetaS_iff`, `thetaS_le_thetaP` and
`InterpHyp.thetaP_eq`). `weight θ J = v(J) − θ|J|`; `Critical H P` asks `P ⊆ E(H)`, `P` nonempty
and `w(P) = w(E(H))` at `θ_P`, which is `v − θ_P m` when `H` has no isolated vertex
(`weight_edgeFinset_eq`). `weight_edgeFinset_le` is `w(J) ≥ w(H)` for every nonempty `J ⊆ E(H)`;
`overlapHyp_thetaP_iff` says the strict half of `OverlapHyp` fails at `θ_P` exactly at critical
sets with at least two edges. `criticalGap` is the least `w(J) − w(H)` over the nonempty proper
noncritical `J` (`1` if none), with `criticalGap_pos`, `weight_add_criticalGap_le` and the
`OverlapGap` form `add_criticalGap_le`. `Lstar H = 2 ^ m`. `EndpointHyp` is the structure of
section 1; `EndpointHyp.interpHypTheta_uniform` gives `InterpHypTheta` at the uniform density and
with it the shape facts; `endpointHyp_iff_girth`, `Blocks.NoCut.endpointHyp_girth` and
`Blocks.BlockIn.endpointHyp` give `EndpointHyp B (g(B) − 2)` for every block,
`Blocks.exists_blockIn_endpointHyp` (through `exists_hasSize_iff`) such a block for every finite
pattern that is not a forest, and `expoTheta_girth_sub_two` the exponent there. The two squares sharing an edge are
`squaresSharingEdge` (the driver checks it is `BlockExistenceTest.twoSquares`):
`thetaP_squaresSharingEdge` (`2/3`), `critical_squaresSharingEdge_iff`,
`critical_singleton_squaresSharingEdge`, `not_overlapHyp_thetaP_squaresSharingEdge`,
`girth_squaresSharingEdge`, `endpointHyp_squaresSharingEdge`, `Blocks.blockIn_squaresSharingEdge`
and `expoTheta_thetaP_squaresSharingEdge` (`13/12`). Departure from the plan: kernel `decide` over
edge sets of `Sym2 (Fin 6)` did not finish (over two minutes and a heartbeat timeout for the
`2⁷` subsets), so the checks run over numbered edges, `Finset (Fin 7)`, with the bridge
`exists_eq_image_listedEdge` and `support_image_listedEdge`; they take well under a second.

**E3 (loop `EP-E3`, branch `endpoint-e3`).** The check of section 2 came first and confirms the
obstacle, more sharply than the heuristic there. For two squares sharing an edge
(`θ_P = 2/3`, `p = c n^{−2/3}`) every copy is a minimal forbidden set of any family with the
same legal strings, so `Interact(i, j, x)` holds whenever a copy through `i` and `j` is present
elsewhere in `x`, whether or not `x + i` is legal. A vacant slot `i = ab` carries `Θ(c³)`
partial squares `a w y b` on average, and some slot carries `k ≈ log n / log log n` of them (the
cap `L_*` limits present critical copies, not these); each completes through its slot `wa` to
`Θ(c³/p)` near-copies missing only `i` and a slot `j = ar` at the endpoint `a`, so the count
over the star of `a` alone is about `k c³/p`, and a good event of failure `n^{−A}` cannot exclude
such slots. `NonProd` with `j` vacant requires `x + i` legal, which caps these partial copies;
the notes bound that count. The argument is recorded in the docstring of `Quadratic/Pivot.lean`.
What landed, all additive and in three new modules (the plan named two):
`Quadratic/NonProd.lean` (the fibre points `fibrePt`, `NonProd`, `nonProdOp`,
`interact_of_nonProd`, `nonProdOp_comm`, commutation with `Dᵢ`, `Dⱼ`, and Lemma 4.3 for `Nᵢⱼ`,
`lemma_4_3_nonProd`, with the library's sum-of-squares identities re-derived with `Nᵢⱼ`, whose
correction terms vanish); `Quadratic/Pivot.lean` (`lemma_4_6_nonProd`, `PivotBound` with
`b_nonneg`, `wmax_nonneg`, `mono`, `lemma_4_6`, `InteractionBound.toPivot`, and the gateways (13)
`sum_jNormSq_nonProdOp_le`, the first step of [Ta, (16)]
`jNormSq_varOp_comm_condDiff_le_sum_pivot` and CGZ (4.29)
`jNormSq_varOp_comm_condDiff_le_pivot`); `Subgraph/Pivot.lean` (`StarPivotHyp`,
`StarHyp.toPivot`, `starPivotHyp_of_pow`, `copyAvg_move_pivot`, `DegreeBound.of_pivotBound`,
`jNormSq_varOp_comm_condDiff_le_of_degreeBound_pivot`, `ForestPivotHyp`, `ForestHyp.toPivot`,
`forestPivotHyp_of_pow`); driver `Test/EndpointPivot.lean`, with a kernel-checked law on three
coordinates where `Interact` holds and `NonProd` does not. Departures: the gateways (13) and
(16) were not in the plan's list; they are there because **E6 is larger than section 4 says**.
`InteractionBound` feeds far more than the single-slot estimate: SecondOrder's (13), (14), (15),
Lemma 10 and (25), TwoSlot's (7) and (11), Powers, Mixed, SmoothingD, Forests, QueryError,
QueryBoundD and `Blocks/Affine` all take it. They read the count only through (13), the first
step of (16) and Lemma 4.6, with Lemma 4.3 for `Aᵢⱼ` beside them, and E3 restates all four for
`Nᵢⱼ`; E6 must still restate each consumer on the path to `queryBoundD_closing` with
`PivotBound`, or generalize them over the indicator.

**Done E1a** (loop EP-E1A, 1 January 2027, branch `endpoint-e1`). The family is the structure
`ExtraFamily T H` of the new module `Subgraph/ExtraFamily`, not a bare `Finset (Finset ι)`: its
sets (`sets`) must be nonempty (the library's `CondBern` asks this of every forbidden set) and
must not lie inside a copy (`not_subset`). The second condition makes every planted law defined
(the indicator of a copy avoids the family, `ExtraFamily.avoids_indicator`), and it is also
necessary for that, since the planted event is decreasing inside the completion of `C`. So `Fc`
cannot be E1b's whole `legalFamily` once the host has a copy: it holds the cap witnesses only
(`L_* + 1` critical copies through one slot), which E1b must show are nonempty and lie inside no
copy. The negative law forbids `slotCopies H ∪ Fc`, the whole legal family, and the planted law
keeps the cap (`Avoids Fc`). `∅ : ExtraFamily T H` is the empty family.

The general declarations are in the namespace `Subgraph.Extra`, with `Fc` after `hE` and before
`q` (`Extra.negDist T H hE Fc q`, `Extra.copyAvg T hE Fc q R C`, …). `Extra.subCB` forbids
`slotCopies H ∪ Fc.sets`. `Extra.PlantOK` and `Extra.posDist` use `UniqueCopy ∧ Avoids Fc.sets`.
Planting gains the term `Extra.famErr Fc C p = ∑_{S ∈ Fc, S ∩ C ≠ ∅} p^{|S ∖ C|}`:
`1 − plantErr − famErr ≤ μ(G_C)` (`Extra.one_sub_plantErr_le`). E2 bounds `famErr`.

The old names come from the command `empty_family` (in `Subgraph/ExtraFamily`). It declares `c`
as `Extra.c` at `Fc = ∅`. Its type is written back to the old names, so each statement is symbol
for symbol what it was. For a definition, the value is the general body at `∅`, so `unfold` and
`simp only [c]` behave as before, except for `subCB`, `PlantOK` and `posDist`, whose bodies keep
`∪ ∅.sets` or `∧ Avoids ∅.sets`. `subCB_forbidden`, `plantOK_iff_uniqueCopy` and
`posDist_eq_condOn` rewrite those three to the forms of S1. The kernel checks every generated
declaration. Ten lemmas have a different general form. Nine gain a conjunct with `Fc`:
`avoids_subCB_iff`, `mass_pos_negDist_iff`, `uniqueCopy_iff`, `mass_pos_posDist_iff`,
`probOf_uniqueCopy_eq`, `posDist_mass`, `mass_pos_negDist_setC`, `negDist_mass_setC` and
`posDist_mass_eq`. `one_sub_plantErr_le` gains the term `famErr`. Their old forms are written by
hand from the general ones, in `Laws.lean`, section `Empty`; `probOf_uniqueCopy_pos` keeps its
own proof. The structure `ForestHyp` becomes a definition at `∅`. Its projections come from
`empty_family`. Its constructor `ForestHyp.mk` (a `match_pattern` abbreviation, so still a
pattern) and its eliminators `rec`, `recOn` and `casesOn` (`elab_as_elim`) are written by hand.
`ExtraFamily` asks for no decision procedure for `H.Adj`, so `PlantOK` keeps its signature.

The gate found all 784 protected statements unchanged. Each of the 644 public names of the 14
edited modules is still declared. The original headers of their theorems and definitions elaborate
to the same types against the new build (the audit's comparison, 412 theorems and 109
definitions).

`Fc` is threaded through `Local`, `Tails` (the two tails under `μ`), `Hypotheses` (the failure of
the good event), `TwoSlot` (the degree events and the energy bounds), `Smoothing`, `QueryError`,
`Forests`, `SmoothingD`, `Verifier`, `Finder` and, in `QueryBound`, constant preservation
(`copyAvg_mulVec_ket`) only. It also reaches `QueryBoundD` up to `compBound_upsilonD`. Some
consumers stay with the law of copies because they need only the old law. These are the
interaction count of S2 (`card_interact_le_yCount`, `sum_weight_interact_le`,
`interactionBound_vertWeight(_pow)`), the good-event forms of S3, `starHyp_of_pow`,
`forestHyp_of_pow`, `Powers`, the quadratic map of `QueryBound`, and `queryBoundD_closing`,
whose endpoint form is E6's. `Blocks/Affine`, the parameters and the endpoints are unchanged.

The driver is `Test/EndpointLaws.lean`. It checks by `rfl` that each of the 28 definitions made by
`empty_family` is its general form at `Fc = ∅`. It also checks the interface before E1a
(`PlantOK` without `DecidableRel H.Adj`, and `ForestHyp` as a pattern and through its
eliminators), the general laws in full, and a nonempty family. The family is the diagonal of `square 3` for `C₄`: it meets
three rows, so it lies inside no rectangle. Its indicator has no four-cycle, has positive mass
under S1's law and mass `0` with the diagonal forbidden. Thirteen new protected statements are
pinned in `Test/Axioms.lean`, which audits `Subgraph/ExtraFamily` as its ninety-fifth module.

**Done E1b** (loop EP-E1B, 1 January 2027, branch `endpoint-e1`). One new module,
`Subgraph/Legal.lean` (namespace `Subgraph`), and the driver `Test/EndpointLegal.lean`. A critical
edge set `P` is the graph `edgeGraph P` on `support P` (E-D3); its edges are those of `P`, so each
copy has `|P|` slots. A **critical copy** is the slot set of a copy of `edgeGraph P` in the full
host graph for a critical `P` (`critCopies`, over `critSets H`, the critical edge sets). The copies
of all critical patterns form one finset of slot sets, so a slot set counts once, as in the notes
("counted together by their image edge sets"). A critical copy need not extend to a copy of `H`.
Every copy of `H` is critical (`slotCopies_subset_critCopies`, through
`Host.slotCopies_edgeGraph_edgeFinset`), and when single edges are critical so is every slot
(`Host.slotCopies_edgeGraph_singleton`). `critCount T H x a` counts the present critical copies
through `a`. `Legal T H x` says that no copy is present and `critCount ≤ L_*` at every slot;
`legal_iff` is the form with `copies H (T.graph x) = ∅`.

The **cap witnesses** (`capWitnesses`) are the unions of `L_* + 1` distinct critical copies through
one slot. They are nonempty, lie inside no copy (a copy has only `2^m = L_*` subsets), have at most
`(L_* + 1) m` slots, and avoiding them is the count restriction (`avoids_capWitnesses_iff`). They
form the `ExtraFamily` `capFamily T H`. The family keeps every cap witness, also those that contain
a copy or a smaller witness (the point of E1a's open MINOR F8). **`legalFamily`** is literally the
family of minimal illegal supports (`mem_legalFamily`). Legality is avoiding it
(`avoids_legalFamily_iff`). Each member is a copy or a cap witness (`legalFamily_subset`), every
copy is one (`slotCopies_subset_legalFamily`), so each has at most `(L_* + 1) m` slots
(`card_le_of_mem_legalFamily`). The witness lemma of E5 is already here
(`exists_witness_of_not_legal`). The combined identity is one of events, not of families:
`avoids_slotCopies_union_capFamily_iff` says that forbidding `slotCopies H ∪ (capFamily T H).sets`
is avoiding `legalFamily`. The two families differ (the driver exhibits a cap witness that
strictly contains a copy), and `legalFamily` is not an `ExtraFamily` once the host has a copy. At `Fc = capFamily T H` the laws of E1a read: the negative
law is the prior conditioned on legality (`mass_pos_negDist_capFamily_iff`, with
`avoids_subCB_capFamily_iff`), `G_C` is "`C` is the only copy after filling and every cap holds"
(`plantOK_capFamily_iff`), and `mass_pos_posDist_capFamily_iff` gives the support of `ν_C`. General
tools added on the way: `edgeGraphIso`, `copies_eq_of_iso`, `Host.slotCopies_eq_of_iso` and
`copyOf_edgeGraph`.

The driver restates every statement in full and checks two squares sharing an edge
(`L_* = 128`). By E0's classification its critical sets are the seven edges, the two squares and the
whole pattern (`critSets_squaresSharingEdge`). In every host its critical copies are the single
slots, the copies of `C₄` and the copies of the pattern; in `K_{n,n}` they are the slots, the
rectangles and the copies. In a small host, `K_{n,n}` with `n ≤ 12`, the cap never binds:
legality is "no copy" and `legalFamily` is exactly the copies. For `n ≥ 129` the cap binds. The
input `K_{2,n}` (rows `0` and `1`) has no copy, yet its slot `(0, 0)` lies in `n > 128` present
critical copies. It has positive mass under S1's law and mass `0` under the new law, and it
contains a minimal illegal support that is a cap witness and not a copy. Adding a copy through
`(0, 0)` to `L_*` of its critical copies gives a cap witness that is not a minimal illegal support
(`exists_capWitness_not_mem_legalFamily`). Departure: the host
checks are proved, not kernel-evaluated. The copies in a host are noncomputable, criticality is
decided through `θ_P : ℝ`, and the cap needs `129` columns; the only kernel evaluation is E0's
classification over numbered edges. The cap example is stated for a variable `n ≥ 129`, because
the literal `Host.square 129` exceeds Lean's default recursion depth in unification. Eleven new
protected statements are pinned in `Test/Axioms.lean`, which audits `Subgraph/Legal` as its
hundred-and-second module.

**Done E4** (loop EP-E4, 1 January 2027, branch `endpoint-e4`). One new module,
`Subgraph/EndpointTails.lean` (namespace `Subgraph`, the laws in `Subgraph.Extra`), and the driver
`Test/EndpointTails.lean`. No existing declaration changes. The moment recursion of
`moment_le_of_prefixSum_le` is generalized to any finite family `A` with required slot sets `rs`
(`reqCount`, `reqPrefixSum`, `moment_le_of_reqPrefixSum_le`, with `b` the vertex bound of one
required set); S2's `yCount` and `prefixSum` are this family for the pairs at a slot, by `rfl`,
and the driver recovers `moment_le_of_prefixSum_le` from it.

Placements and completions are **partial labellings** `F : V → Option W` (`IsLab T P F`: `none`
exactly off `support P`, injective on it, each edge of `P` sent to a slot), not maps on the
subtype `support P`: every labelling of every edge set then lives in one type, and the union
bound runs over the pairs (role, placement) of it. The bridge to E1b is
`mem_slotCopies_edgeGraph_iff` (the copies of `edgeGraph P` are the slot sets of the labellings
of `P`). A **role** is a critical `P` with two distinct edges `e, e'` (at most `2^m m²`,
`card_roles_le`). Its root set `rootSet H P e e'` is a critical `R ⊆ P` with `e ∈ R`, `e' ∉ R` of
largest size, or `{e}` if there is none; largest size gives inclusion-maximality
(`eq_rootSet_of_critical`), hence `w(R₀) ≥ w(H)` and the critical gap above `R₀`. A placement is
any labelling of `R₀` (at most `(2n)^v`, `card_placements_le`: all placements are taken before
the ones present are selected, as E-D4 says); the required slots of a completion are those of
`P ∖ (R₀ ∪ {e'})`. The prefix sums of the completions are at most `K_c/p`, `K_c = 2^{m+v} c`
(`prefixSum_completions_le`), by grouping the completions by their type `J = R₀ ∪ (edges sent into
U)`: at most `L^{v(J)−v(R₀)} (2n)^{v(P)−v(J)}` of each type, each costing
`p^{|P|−1−|J|}`, and the product is at most `2^v c/p`. Then the moment bound
(`prior_moment_compCount_le`), Markov at `2K_c/p`, domination, and the union bound
(`Extra.negDist_probOf_not_compGood_le`: failure at most `2^m m² (2n)^v / 2^k` for every extra
family). The deterministic step is `card_placementsAt_le` (the cap at `a` leaves at most `L_* v^v`
placements through `a` present) and `card_critPartners_le_of_compGood`.

**The form E5 uses.** `critPartners T H y a` is `T_a(y)` of the notes, and `PartnersGood T H κ x`
says `|T_a(y)| ≤ κ` for **every `y ≤ x`** and every slot `a` with `Function.update y a true`
legal. The vacant case of the notes reads it at `z = x ∖ {i}` (`T_i(z)` with `z + i` legal, and
`T_a(z)` for `a ∈ x`, where `z + a = z`); the driver checks both readings. The level is
`K_T/p` with `K_T = partnerConst H c = 2 · 2^m m² · L_* v^v · K_c`. The headline tail is
`Extra.negDist_probOf_not_partnersGood_le_pow`: under `Extra.negDist T H hE Fc q`, for
`1 ≤ n`, `0 ≤ c ≤ 1`, `q.p ≤ c n^{−θ_P}` and the moment threshold
`(v · momentOrder (A + v) n)^v ≤ n^γ` (`γ = criticalGap H`; `momentOrder (A + v) n` is the E-D4
order `(A + v + 3)⌈log₂ n⌉`), the partner event fails with probability at most
`2^{m+v} m² / n^{A+3}`. `negDist_capFamily_probOf_not_partnersGood_le_pow` is its reading at
`Fc = capFamily T H`. The threshold is a hypothesis, in the form of
`interactionBound_vertWeight_pow`; `moment_threshold_order` (`Subgraph/ParametersD`) at `A + v`
discharges it for all large `n`, as the driver checks.
`card_critPartners_le_of_compGood` takes only the cap at `a` (`critCount T H (y + a) a ≤ L_*`),
not full legality.

The driver restates every definition and headline statement in full. For two squares sharing an
edge it computes both kinds of root set: for the whole pattern with the shared edge `0 1` as `e`
and `1 2` as `e'` the root set is the square `0, 1, 4, 5` (its placements through a slot are
squares, which only the cap bounds), and with the roles exchanged it is the edge `1 2`; and it
evaluates `K_c = 2^{13} c` and `K_T = 2^{34} · 3^6 · 49 · c`. Eleven new protected statements are
pinned in `Test/Axioms.lean`, which audits `Subgraph/EndpointTails` as its hundred-and-third
module.

**Done E2** (loop EP-E2, 1 January 2027, branch `endpoint-e1`). One new module,
`Subgraph/EndpointPlant.lean` (namespace `Subgraph`), and the driver `Test/EndpointPlant.lean`.
The route is the notes' ("At the critical planting density", `cyclic-patterns.tex`). **Overlap
counts** for any pattern `G` against any slot set `Y`: `sum_slotCopies_meet_le` and
`sum_slotCopies_cross_le` bound `∑ p^{|S ∖ Y|}` over the copies meeting, or crossing, `Y` by the
costs `overlapTerm G |V(Y)| |W| p J = |V(Y)|^{v(J)} |W|^{v(G)−v(J)} p^{e(G)−|J|}` of the nonempty
(proper) types `J` (S1's private `sum_overlap_le`, generalized). **A crossing type costs
`O(c)`:**
`WeakDense G θ` is `v(G) − v(J) ≤ θ(e(G) − |J|)` for nonempty `J`. Under it `overlapTerm_le`
gives `M^{v} 2^{v} c^{e(G)−|J|}` at `|W| ≤ 2n`, `p ≤ c n^{−θ}`, and `overlapTerm_le_gap` gives the
extra `n^{−γ}` from a gap. A critical `P` is weakly dense at `θ_P` (`weakDense_edgeGraph`, from
`w(J) ≥ w(H)` of E0). A noncritical type of it gains `n^{−criticalGap H}`
(`overlapTerm_le_gap_critical`); the bound `O(c)` does not need the gap. **Filling is safe:**
`crossCopies T H C` are the critical copies meeting `C` and not inside it, and
`crossErr T H C p = ∑ p^{|S ∖ C|}` over them; at the critical density
`crossErr ≤ 2^{2m} v^v 2^v c` for a copy `C` (`crossErr_le`). `critCount_setC_le` keeps the caps
after filling when no crossing critical copy appears. `plantOK_capFamily_of_noCross` gives `G'_C`
from a legal input under the same condition: a further copy of `H` would be a crossing critical
copy, since every copy is critical. **Planting:** `one_sub_crossErr_le` is
`μ(G'_C) ≥ 1 − crossErr` at `Fc = capFamily T H`, by domination and a union bound;
`half_le_probOf_plantOK_capFamily` is `μ(G'_C) ≥ 1/2` for `n ≥ 1`, `p ≤ c n^{−θ_P}` and
`2^{2m+v+1} v^v c ≤ 1`. `rC_le_four_capFamily` adds `mp ≤ 1/2` and gives `r_C ≤ 4`. **E1a's
term:** `famErr_capFamily_le` is `famErr (capFamily T H) C p ≤ m K((L_*+2)m)^{L_*} crossErr`, with
`K(s) = capK H s = 2^{2m}(2s)^v 2^v`. A cap witness meeting `C` contains a crossing critical copy
plus `L_*` critical copies through one of its slots (`capWitnesses_meet_subset`), and the tuples
are summed one copy at a time (`sum_tupleUnion_le`, `sum_critCopiesAt_le`). `famErr_capFamily_le_of`
is the bound at the critical density. With `plantErr_le_thetaP` (`plantErr ≤ 2^m v^v 2^v c` at
`θ_P`, also where `OverlapHyp H θ_P` fails, which with no isolated vertex happens exactly when a
proper edge set of at least two edges is critical, `overlapHyp_thetaP_iff`) it makes E1a's
`Extra.one_sub_plantErr_le` usable
(`one_sub_le_probOf_plantOK_capFamily`). **Departures:** the planting bound E6 should read is
`1 − crossErr`, not E1a's `1 − plantErr − famErr`: with no isolated vertex a further copy of `H`
is itself a crossing critical copy, and the caps need no other term. Both forms are proved. The
hypotheses are an edge and no isolated vertex (`EndpointHyp.noIsolated`); E0's critical gap is
used only for the sharper bound on noncritical types. The constants are explicit and crude
(`2^{2m}` counts the critical sets and their types). The driver instantiates planting for two
squares sharing an edge (`θ_P = 2/3`, constant `2^{21} · 6^6 = 97844723712`) in every host, where
S1's theorem does not apply. It also shows that the crossing error is not zero: in `K_{n,n}`,
`n ≥ 4`, a rectangle crosses the parity copy. Thirteen new protected statements are pinned in
`Test/Axioms.lean`, which audits `Subgraph/EndpointPlant` as its hundred-and-third module.

**Done E5** (loop EP-E5, 1 January 2027, branch `endpoint-e3`). One new module,
`Subgraph/EndpointPivot.lean` (namespace `Subgraph`, the statements for any extra family in
`Subgraph.Extra`), and the driver `Test/EndpointMultiplicities.lean`. No existing declaration
changes. The law is `μ = Extra.subCB T H hE (capFamily T H) q`, whose allowed inputs are the legal
ones, so `Nᵢⱼ(x)` says that, with `x` read outside `{i, j}`, the settings `10` and `01` are legal
and `11` is not (`nonProd_capFamily_iff`).

The **occupied case** (`card_nonProd_occupied_le`) uses E1b's witness lemma
`exists_witness_of_not_legal` as the notes do: if an occupied `j` has `Nᵢⱼ(x)`, then `x + i` is
illegal; a present minimal illegal support `S` of `x + i` contains every such `j` (otherwise `S` is
present in the legal `x + i − j`), so there are at most `(L_* + 1) m` of them, for every `x`. The
**vacant case** (`nonProd_vacant_mem`) follows the notes at `z = Function.update x i false`: a
present copy of `H`, or a present critical copy through `i` and `j`, in `z + i + j` gives
`j ∈ T_i(z)` (a copy of `H` is a critical copy because `H` has no isolated vertex; this is the
hypothesis `hH : ∀ u, ∃ w, H.Adj u w`, from `EndpointHyp` by `EndpointHyp.noIsolated`); otherwise a
cap at some `a` fails in `z + i + j` and holds in `z + i` and `z + j`, so one counted copy contains
`i` and not `j` and is present in `z + i` (it puts `a` in `capSlots T H z i`, the slots of the
present critical copies through `i` in `z + i`, at most `L_* m` of them by the cap at `i`,
`card_capSlots_le`), and another contains `j` and not `i` (it puts `j ∈ T_a(z)`). E4's partner event
is read at `y = z ≤ x`, at `a = i` (with `z + i` legal, the setting `10`) and at `a ∈ capSlots`,
`a ≠ i` (then `a ∈ z` and `z + a = z` is legal), so the vacant `j` number at most `(1 + L_* m) κ`
(`card_nonProd_vacant_le`) and all `j` at most `pivotCount H κ = (L_* + 1) m + (1 + L_* m) κ`
(`card_nonProd_le`), at every legal `x` with `PartnersGood T H κ x`.

**The instance on the partner event** (`pivotBound_vertWeight_partnersGood`, the form the brief
asks for): for every `U` with `|U| ≤ v`,
`PivotBound μ (vertWeight U) (v n) (PartnersGood T H (K_T/p)) b d` with E4's failure bound
`b = 2^{m+v} m² / n^{A+3}` (`negDist_capFamily_probOf_not_partnersGood_le_pow`),
`K_T = partnerConst H c` and `d = min(2 · pivotCount H (K_T/p), v n)`. `v n` is an upper bound on
the total weight, not the total. `PivotBound` records about `d` the weighted count
`∑_{j ≠ i} wⱼ Nᵢⱼ(x) ≤ d` on the event, `0 ≤ d ≤ v n`, and `p d ≤ 2/5`: here
`p d ≤ pivotConst H c = 2((L_* + 1) m c + (1 + L_* m) K_T)`, using `p ≤ c` (from `θ_P ≥ 0`,
`thetaP_nonneg`). `pivotBound_vertWeight_partnersGood_pow` has `b = n^{−A}` once
`2^{m+v} m² ≤ n³`. **On the good event with degrees**, `PivotGood T H κ q x` (E4's partner event
and every degree at most `dThr n q = ⌈4np⌉`), which at `κ = K_T/p` fails with probability at most
`2^{m+v} m² / n^{A+3} + 2n e^{−c₀ np}` for every extra family
(`Extra.negDist_probOf_not_pivotGood_le`, E4's tail at `momentOrder (A + v) n` and the degree tail,
both by domination): `pivotBound_vertWeight_capFamily` and its `_pow` form (`b = n^{−A}` once
`2^{m+v+1} m² ≤ n³` and `(A + 1) log n + log 4 ≤ np`), and `Extra.degreeBound_vertWeight_pivotGood`,
`DegreeBound` on the same event (occupancy `|U| D`) for every extra family, the form of
`degreeBound_vertWeight_good`. The events differ: for `K₃,₃` in the square host a full row has positive
mass, lies in `PartnersGood` at every level and fails the degree cut (the driver checks it). The star and forest hypotheses of E3 were stated for the law of
copies only; `Extra.StarPivotHyp` and `Extra.ForestPivotHyp` state them for any extra family (E3's
at `Fc = ∅`, `Extra.starPivotHyp_empty_iff`, `Extra.forestPivotHyp_empty_iff`), with
`Extra.StarHyp.toPivot`, `Extra.ForestHyp.toPivot` and the single-slot estimate
`Extra.copyAvg_move_pivot`. Their producers at the cap witnesses are `starPivotHyp_partnersGood_pow`
and `forestPivotHyp_partnersGood_pow` on the partner event (the forest degree event is S3's,
`Extra.degreeBound_vertWeight`, separate from the count event, with `Λ = v ⌈4np⌉`, as in
`forestHyp_of_pow`, so no degree threshold is needed), and `starPivotHyp_capFamily_pow` and
`forestPivotHyp_capFamily_pow` on `PivotGood`.

**What E6 must still supply** to use the producers on the partner event: (1) `hE` (an edge) and
`hH` (no isolated vertex), both from `EndpointHyp` (`EndpointHyp.noIsolated`); (2) `n ≥ 1`,
`0 ≤ c ≤ 1` and `q.p ≤ c n^{−θ_P}`; (3) `pivotConst H c ≤ 2/5`, a smallness condition on `c`
(`pivotConst H c = c · pivotConst H 1`, `pivotConst_eq_mul`; a valid `c` exists,
`exists_pivotConst_le`; for two squares sharing an edge
`pivotConst = (1806 + 1794 · 2^{34} · 3^6 · 49) c`), to be combined with the smallness condition of
E2's planting bound (on track e1, not on this branch); (4) E4's moment threshold
`(v · momentOrder (A + v) n)^v ≤ n^{criticalGap H}` (by `moment_threshold_order` at `A + v`); (5)
`2^{m+v} m² ≤ n³`. (4) and (5) hold for all large `n` at fixed `A`. The producers on `PivotGood`
need instead of (5) `2^{m+v+1} m² ≤ n³` and also (6) the degree threshold
`(A + 1) log n + log 4 ≤ np`; (6) needs a lower bound on the density: it holds for all large `n` at
`p = c n^{−θ_P}` with fixed `c > 0` and `θ_P < 1` (by `degree_threshold_d`, as the driver
derives), not under `p ≤ c n^{−θ_P}` alone. Beyond the hypotheses, E6 must still restate for
`PivotBound` at `Fc = capFamily T H` every consumer of `StarHyp`/`ForestHyp`/`InteractionBound` on
the path to `queryBoundD_closing` (E3's Done note lists them); those consumers may use every bound
that `PivotBound` records (the weighted count, `0 ≤ d ≤ w_max`, `p d ≤ 2/5`), as they do for
`InteractionBound`.
