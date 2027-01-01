# Lean plan for the interpolation bound at the critical planting density

**1 January 2027 · FourCycle library · baseline `91303a4` (main, after PR #14)**

This plan extends the general interpolation theorem `Subgraph.interpolation_lower_theta`
(`Subgraph/GeneralTheta.lean`) to the critical planting density: the least planting exponent θ
with the weak overlap condition (at a fixed prefactor, the largest planting density), at which the
overlap condition holds only with equality for some edge sets. The source is the page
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
strict half of `OverlapHyp` fails exactly at the proper critical `J` with `|J| ≥ 2`.

Every row is done (the **Done** notes of section 5; the statements are restated in full in
`Test/EndpointCritical.lean` and `Test/Endpoint.lean`). The source of the E6 rows is the working
notes `cyclic-patterns.tex`: the laws of the page bookmarked `critical` and the exponent (7) of the
next page, `powers`, at `θ = θ_P`.

| Result | Public Lean target | Milestone | Status |
| --- | --- | --- | --- |
| `0 < θ_P < 1`, the weak overlap condition at `θ_P`, `θ_P ≤ θ` under `OverlapHyp H θ`, `θ_P = (v−2)/(m−1)` for 2-balanced `H` | `thetaP_pos`, `thetaP_lt_one`, `weakOverlap_thetaP`, `thetaP_le_of_overlapHyp`, `thetaP_eq_of_balanced` | E0 | Done |
| The exponent (7) of the notes at `θ = θ_P`, at most one copy | `interpolation_lower_endpoint` | E6 (E6d) | Done |
| The same on all graphs | `interpolation_detection_lower_endpoint` | E6 (E6d) | Done |
| The same with a known bipartition, for bipartite `H` (a proper 2-colouring), at most one copy | `interpolation_bipartite_lower_endpoint` | E6 (E6d) | Done |
| Every block `B` of a pattern: exponent `1 + (1 − θ_P(B))(g(B) − 2)/(2g(B))` | `Blocks.endpoint_block_lower` | E6 (E6d) | Done |
| 2-balanced blocks (ties in 2-density allowed), exponent `1 + (1 − (b−2)/(m_B−1))(g−2)/(2g)` | `Blocks.balanced_block_lower` | E6 (E6d) | Done |
| Two squares sharing an edge: `13/12` | `Blocks.two_squares_lower` | E6 (E6d) | Done |

The hypothesis structure for E6 is

```lean
structure EndpointHyp (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) : Prop where
  connected : H.Connected
  two_le_degree : ∀ u, 2 ≤ H.degree u
  one_le : 1 ≤ d
  acyclic : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
    (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic
```

and the exponent is `expoTheta (thetaP H) d`, as in `GeneralTheta`. The notes state the exponent
for a connected pattern of minimum degree two; the block rows pass to any pattern through a block
by the block transfer (`block-transfer.tex`, `Blocks.lower_of_block`). The best bound over the
blocks is the block bound applied to a maximizing block; no separate statement is needed.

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
  `O(1/p)` (E3's Done note replaces this heuristic by a proof for one fixed slot). The library's
  `NonProd` (`Records/Interaction.lean:167`, private) is `Λ_ij`. The fix is to rebuild the
  interaction bound on `NonProd`; only the total bound `O(1/p)` is needed.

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
run in parallel. E5 needs E3 and E4. E6 is four loops: E6a needs E5; E6b needs E6a and E2; E6c
needs E2 and E5 and can run beside E6a and E6b; E6d needs E6b and E6c.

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
`|T_a(y)| = O(1/p)` simultaneously for every `y ≤ x` and every slot `a` with `y + a` legal (the
notes' slots `a` with `x + a` legal, at every `y ≤ x`), except with probability `n^{−ω(1)}`.

### E5. The interaction multiplicities (about 500 lines)

The witness lemma (every illegal graph has a witness of at most `(L_* + 1)m` edges), the occupied
case (`O(1)` slots `j` with `Λ_ij = 1`), the vacant case (through `T_i` and `T_a`, with at most
`L_* m` choices of `a`), the `PivotBound` instance with `p·d ≤ 2/5`, and `DegreeBound` by
domination (as at `TwoSlot.lean:956`).

### E6. The closing step and the statements (four loops, E6a–E6d)

**Where the statements meet the count.** A walk over the environment at `f6ea79b` (repeated by the
driver of E6a, `Test/EndpointCalculus.lean`) from the statements at `θ`
(`interpolation_lower_theta`, `interpolation_detection_lower_theta`,
`interpolation_bipartite_lower_theta`) and from `Blocks.girth_block_lower_uniform`, through every
declaration whose statement does not reach `CondBern.Interact`, `CondBern.interactOp`,
`InteractionBound`, `Extra.StarHyp` or `Extra.ForestHyp`, finds one declaration that uses the count:
`queryBoundD_closing`, through `Subgraph.ForestHyp`, `forestHyp_of_pow` and
`Subgraph.compBound_upsilonD` (S7's forest hypotheses, their producer and S8's `CompBound`, all at
the empty family). The finder (`Extra.promised_finding_bound_of_forall`, for every extra family),
the map (`Extra.upsilonD_mulVec_ket`), the coefficients `alphaD`, `betaD` and the closing bounds
(`closing_conds`, `alphaD_le_closing`, `sum_betaD_le_closing`, `TailScale`) and the block transfer
(`Blocks.lower_of_block`) do not depend on the count, and hold at the cap family as they are. The
parameters (`DegParamsTheta`, `exists_degParams`) do not depend on the count either, but they are
not usable at `θ_P` as they are: `DegParamsTheta` implies the strict overlap condition, so at `θ_P`
it fails whenever a proper critical set with at least two edges exists (for two squares sharing an
edge, for every `κ`, `γ` and `n`; E6a's audit). E6c's `DegParamsEndpoint` replaces them. The
proof of `Extra.compBound_upsilonD` reaches the count through 33 theorems (listed in E6a's Done
note) in `Quadratic/SecondOrder` ([Ta, (15)]), `Quadratic/Resolvents` ([Ta, (22)]),
`Subgraph/TwoSlot` ((11)), `Subgraph/Mixed` ((13)), `Subgraph/Powers` ((9), (10) and its
partial-sum consequence, (11)),
`Subgraph/SmoothingD` ((14), (15)), `Subgraph/Forests` ((12)) and `Subgraph/QueryBoundD`; they read
it only through the fields of the hypotheses and six leaf lemmas whose proofs inspect `Aᵢⱼ`:
(13), the first step of (16), (14), (4.18) in norm form, S3's (7) and `interactOp_comm`. E3
proved the first five with `Nᵢⱼ`. Of the consumers E3's note lists, Lemma 10 and (25) of
`SecondOrder`, `QueryError`, `QueryBound` and `Blocks/Affine` are not on this path, and E6 leaves
them as they are.

**Generalize, not copy.** The 33 theorems are restated by translating their proofs
(E6a): a kernel-checked copy of each proof with the indicator and the hypotheses replaced, from a
dictionary whose every pair is checked. One proof serves both indicators, and the old statements
follow from the new ones by `InteractionBound.toPivot` and `Extra.ForestHyp.toPivot`. A
generalization over the indicator inside the existing modules would change existing
declarations, which the tracks may not do.

#### E6a. The calculus under `PivotBound` (about 1000 lines, new modules)

`Quadratic/PivotTranslate.lean`: the commands `pivot_map src => tgt` (enter a pair in the
dictionary after checking that the type of `tgt` is the translated type of `src`; for a
structure, also its constructor, fields and eliminators; for a theorem whose binders come in
another order, an adapter) and `pivot_translate c₁ … cₖ` (add `cᵢ_pivot`, whose type and proof are
those of `cᵢ` translated, checked by the kernel; refused if the proof uses a declaration outside the
dictionary whose type mentions a source). `Subgraph/EndpointCalculus.lean`: `not_nonProd_self`,
`nonProdOp_symm` (the form of `interactOp_comm`), the dictionary (the indicator, the hypotheses,
the leaves) and the 33 translations. Public targets: `Quadratic.nonProdOp_symm`, the
translations of [Ta, (15)] and [Ta, (22)], (11) at `k = 1`, the first bound of (13), `S_{k+1}`,
the partial-sum consequence of (10) (`jPow_partial_le`; the two directions of (10),
`jPow_succ_le` and `le_jPow_succ`, are translated too), (9), (11) under a degree bound, one
smoothing step, (12), (14), (15), (15) at the
coefficients, and `Extra.compBound_upsilonD_pivot` (`CompBound` for `Υ` at degree `d` for every
extra family under `Extra.ForestPivotHyp`). Driver `Test/EndpointCalculus.lean`.

#### E6b. The closing step at `θ_P` (about 600 lines, new module `Subgraph/EndpointClosing.lean`)

Needs E6a and E2. At `Fc = capFamily T H`, the coefficient
`betaParEndpoint T H q c d b = betaD T H q (radiusD n q d) d b (v n) (2n e^{−c₀ np}) (n^{tailExp d})⁻¹
(min (2 · pivotCount H (partnerConst H c / q.p)) (v n)) (v ⌈4np⌉) (nuD v n q d)` (S8's `betaPar`
with E5's `d`), and `queryBoundD_closing_endpoint`: `queryBoundD_closing` with
`Extra.compBound_upsilonD_pivot` in place of `compBound_upsilonD`,
`forestPivotHyp_partnersGood_pow` at `A = tailExp d` (E5) in place of `forestHyp_of_pow`, and
`rC_le_four_capFamily` (E2) in place of `rC_le_four_of`; `alphaD_le_closing`,
`sum_betaD_le_closing` and the `TailScale` of the old proof apply as they are (`dI ≤ v n`). The
hypothesis list, which E6c builds its parameters for:
`[Nonempty (T.Copy H)]`, `hE : H.edgeFinset.Nonempty`, `hH : ∀ u, ∃ w, H.Adj u w`, every set of at
most `d + 1` edges acyclic, `1 ≤ d < m`, `d + 2 ≤ v`, `d ≤ 2b`, `2 ≤ n`, `0 ≤ c ≤ 1`,
`2^{2m+v+1} v^v c ≤ 1` (E2), `q.p ≤ c n^{−θ_P}`, `m q.p ≤ 1/2`, `pivotConst H c ≤ 2/5` (E5),
`(v · momentOrder (tailExp d + v) n)^v ≤ n^{criticalGap H}` (E4 at `A = tailExp d`),
`2^{m+v} m² ≤ n³` (E4), `(tailExp d + 1) log n + log 4 ≤ np` (the degree tail of `TailScale`, and
`np ≥ 1`), `scaleMin d v ≤ scaleD n q d`, `c_M n^v ≤ #copies` with `c_M > 0`, and
`tailConstD H d b c_M ≤ n`. Conclusion: `CompBound` for the laws `Extra.negDist`, `Extra.posMix`
at the cap family with `Υ = Extra.upsilonD T hE (capFamily T H) q (radiusD n q d) d b`,
`αₑ = alphaPar T H q d b` and `βₑ = betaParEndpoint T H q c d b` on every finite workspace, and the
closing condition `sup α + ∑ β ≤ (closingConstD H d b c_M + 1) n^{−2} D^{−d/(d+2)}`. Public
targets: `betaParEndpoint` (definition) and `queryBoundD_closing_endpoint`. Driver
`Test/EndpointClosing.lean`.

#### E6c. The parameters at `θ_P` (about 600 lines, new module `Subgraph/EndpointParams.lean`)

Needs E0, E2, E4 and E5 only (not E6a or E6b), so it can run beside them in its own worktree: it
adds its own module and driver and touches the shared files only for wiring. The structure
`DegParamsEndpoint H d κ n` (density `p = κ^{d+2} n^{−θ_P}`, so `c = κ^{d+2}`), with the fields
`verts : d + 2 ≤ v`, `edges : d < m`, `pos : 0 < κ`, `plant : 2^{2m+v+1} v^v κ^{d+2} ≤ 1`,
`pivot : pivotConst H (κ^{d+2}) ≤ 2/5`, `size : 2v ≤ n`,
`moment : (v · momentOrder (tailExp d + v) n)^v ≤ n^{criticalGap H}`, `cube : 2^{m+v} m² ≤ n³`,
`degree : (tailExp d + 1) log n + log 4 ≤ (κ n^{(1−θ_P)/(d+2)})^{d+2}`,
`scale : scaleMin d v ≤ κ n^{(1−θ_P)/(d+2)}` and `tail : tailConstD H d (resPow d) (copyConst v) ≤ n`;
the consequences `κ^{d+2} ≤ 1/2` and `m κ^{d+2} ≤ 1/2` (the form of `plant_consequences`); and
`EndpointHyp.exists_degParams : ∃ κ, ∃ n₀, ∀ n ≥ n₀, DegParamsEndpoint H d κ n` (the form of
`InterpHypTheta.exists_degParams`: `κ` from `exists_pivotConst_le` and the planting constant,
`moment` by `moment_threshold_order` at `tailExp d + v`, `degree` by `degree_threshold_d` with
`θ_P < 1`, `scale` and `tail` as at `θ`). Public targets: `DegParamsEndpoint` and
`EndpointHyp.exists_degParams`. Driver `Test/EndpointParams.lean`, with the parameters for two
squares sharing an edge.

#### E6d. The statements (about 900 lines, new modules `Subgraph/Endpoint.lean` and `Subgraph/Blocks/Endpoint.lean`)

Needs E6b and E6c. `Subgraph/Endpoint.lean`: `deg_contract_endpoint` (the form of
`deg_contract_theta`, from `queryBoundD_closing_endpoint` at the parameters, with
`Extra.upsilonD_mulVec_ket`, `alphaD_nonneg`, `betaD_nonneg` and `sqrt_closing_eq_d` at `θ_P`),
`promised_bound_endpoint` and `promised_square_bound_endpoint` (through
`Extra.promised_finding_bound_of_forall` at the cap family), and the three targets of section 1,
`interpolation_lower_endpoint`, `interpolation_detection_lower_endpoint` and
`interpolation_bipartite_lower_endpoint`, under `EndpointHyp H d` with exponent
`expoTheta (thetaP H) d` and existential constants (E-D5), proved as their forms at `θ` are.
`Subgraph/Blocks/Endpoint.lean`: `Blocks.endpoint_block_lower` (every block `B`:
`EndpointHyp B (g(B) − 2)` from E0's `Blocks.BlockIn.endpointHyp`, then `lower_of_block`, as in
`girth_block_lower_uniform`), `Blocks.balanced_block_lower` (with `thetaP_eq_of_balanced`) and
`Blocks.two_squares_lower` (`13/12`, with `thetaP_squaresSharingEdge`). Public targets: the six
statements of section 1 marked E6. Driver `Test/Endpoint.lean`, and the axioms check of all E6
modules in `Test/Axioms.lean`.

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
`overlapHyp_thetaP_iff` says the strict half of `OverlapHyp` fails at `θ_P` exactly at proper
critical sets with at least two edges (for `H` without isolated vertices). `criticalGap` is the least `w(J) − w(H)` over the nonempty proper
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
elsewhere in `x`, whether or not `x + i` is legal. A vacant slot `i = ab` can carry several
partial squares `a w y b` (the cap `L_*` limits present critical copies, not these); each
completes through its slot `wa` to about `c³/p` near-copies missing only `i` and a slot `j = ar`
at the endpoint `a`. The first version of this note argued heuristically that some slot carries
`k ≈ log n / log log n` of them. The audit of EP-E3 replaced this by a proof for one fixed slot
(its note `Critical.md`, kept with the audit records outside the repository): with
`B_i(x) = #{r ≠ b : Interact(i, ar, x)}`, the count over the star of `a` alone, for every fixed
`D > 0` the probability `μ[p B_i > D]` is bounded below by a positive constant independent of `n`
(`liminf_n μ[p B_i > D] > 0`), by planting `k` disjoint paths `a w y b` and counting their
completions `a w s r`. So a good event of failure `n^{−A}` cannot give `p d ≤ 2/5`, even for one
vertex star at one slot. `NonProd` with `j` vacant requires `x + i` legal, which caps these
partial copies; the notes bound that count. The argument is recorded in the docstring of
`Quadratic/Pivot.lean`.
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
decided through `θ_P : ℝ`, and the copy-free input on which the cap binds, `K_{2,n}` on rows `0`
and `1`, needs `129` columns; the only kernel evaluation is E0's classification over numbered
edges. (The `129` columns are needed for this copy-free example only: cap witnesses exist in
smaller hosts, for instance in `K_{4,4}`, where the slot `(0, 0)` lies in `136 > L_*` critical
copies, `1 + 9 + 126`, so the all-ones input contains cap witnesses; each contains a copy, so none
is a minimal illegal support.) The cap example is stated for a variable `n ≥ 129`, because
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
(`prefixSum_completions_le`), by grouping the completions `F` by their type
`J = R₀ ∪ {g ∈ P ∖ (R₀ ∪ {e'}) : F(g) ∈ U}` (`compType`: only the required edges sent into `U`
count, never `e'`): at most `L^{v(J)−v(R₀)} (2n)^{v(P)−v(J)}` of each type, each costing
`p^{|P|−1−|J|}`, and the product is at most `2^v c/p`. Then the moment bound
(`prior_moment_compCount_le`), Markov at `2K_c/p`, domination, and the union bound
(`Extra.negDist_probOf_not_compGood_le`: failure at most `2^m m² (2n)^v / 2^k` for every extra
family). The deterministic step is `card_placementsAt_le` (the cap at `a` leaves at most `L_* v^v`
placements through `a` present) and `card_critPartners_le_of_compGood`.

**The form E5 uses.** `critPartners T H y a` is `T_a(y)` of the notes, and `PartnersGood T H κ x`
says `|T_a(y)| ≤ κ` for **every `y ≤ x`** and every slot `a` with `Function.update y a true`
legal. The vacant case of the notes reads it at `z = x ∖ {i}` (`T_i(z)` with `z + i` legal, and
`T_a(z)` for `a ∈ x` with `a ≠ i`, where `z + a = z`); the driver checks both readings. The level is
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

The driver restates every headline statement in full, and every definition except `rootSet` (a
choice, which it characterizes by its properties), the abbreviation `roleRoot` of the root set of
a role, and the auxiliary maps `optLab`, `restrictLab` and `compType` (it checks `restrictLab`
through its properties only, and the other two not at all). For two squares sharing an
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

**Done E6a** (loop EP-E6A, 2 January 2027, branch `endpoint-e1`). E6 is split into four loops
(section 4); this is the first. Two new modules and the driver `Test/EndpointCalculus.lean`; no
existing declaration changes. **The tool**, `Quadratic/PivotTranslate.lean` (metaprogramming,
importing only `Lean`): `pivot_map src => tgt` enters a pair in a persistent dictionary after
checking that the type of `tgt` is, symbol for symbol, the type of `src` with every source already
in the dictionary replaced by its counterpart (for two structures, also their constructors,
fields by position and eliminators; for a theorem whose implicit binders come in another order, an
adapter, a lambda around `tgt` whose type is checked to be the translated one);
`pivot_translate c₁ … cₖ` adds the theorem `cᵢ_pivot`, whose type and proof are those of `cᵢ` with
the same replacement (and the projections of source structures read as those of their
counterparts), checked by the kernel, and refuses a proof that uses a declaration outside the
dictionary whose type mentions a source (`#pivot_dict` lists the entries). **The calculus**,
`Subgraph/EndpointCalculus.lean`: `Quadratic.not_nonProd_self` and `Quadratic.nonProdOp_symm`
(`Nᵢⱼ = Nⱼᵢ` for all `i, j`, the form of `interactOp_comm`; E3's `nonProdOp_comm` needs `i ≠ j`);
16 `pivot_map` lines, 66 entries with the structures' parts: the indicator
(`CondBern.Interact ↦ NonProd`, its decidability instance, `interactOp ↦ nonProdOp`), the
hypotheses (`InteractionBound ↦ PivotBound`, whose check confirms that `nonProd_le` is the
translation of `interact_le` and the other six fields are unchanged; `Extra.StarHyp ↦
Extra.StarPivotHyp`; `Extra.ForestHyp ↦ Extra.ForestPivotHyp`; `b_nonneg`, `wmax_nonneg`, `mono`),
and the leaves ((13) `sum_jNormSq_nonProdOp_le`, the first step of (16) and (14) `…_pivot`, the
private (4.18) `jNormSq_diffComm_le_two ↦ jNormSq_diffComm_le_nonProd_condDiff`,
`interactOp_comm ↦ nonProdOp_symm`, and S3's (7) `…_of_degreeBound_pivot` through the one adapter);
then the 33 translations, in dependency order: `Quadratic.sum_jNormSq_varOp_comm_condDiff_le`
([Ta, (15)]), `Quadratic.sum_jNormSq_resolvent_condDiff_le` ([Ta, (22)]),
`sum_re_jInner_condDiff_resolvent_le` ((11) at `k = 1`); `mixTail_nonneg`,
`sqrt_jNormSq_varOp_comm_condDiff_le`, `sqrt_jNormSq_ordProd_varOp_comm_le`, `jNormSq_split_le`,
`jNormSq_varOp_comm_ordProd_le` ((13)); `sPow_one_le`, `sPow_two_le` (private), `sPow_succ_le`,
`sum_jNormSq_comm_le`, `sum_jNormSq_commErr_le`, `ten_even`, `ten_odd` (private), `jPow_succ_le`,
`le_jPow_succ` (the two directions of (10)), `jPow_partial_le` (its partial-sum consequence),
`re_jInner_resolvent_pow_le_partial` ((9)),
`sPow_succ_le_of_degreeBound` ((11)); `c1_le_one`, `jNormSq_ordProd_resolvent_mul_le`;
`Extra.sum_admLists_re_jInner_succ_le`, `Extra.sum_admLists_re_jInner_le`,
`Extra.ForestFamily.sum_jNormSq_copyAvg_pow_le` ((12)); `Extra.levSum_copyAvg_step_le`,
`Extra.famLev_copyAvg_step_le`, `Extra.ForestFamily.famLev_smooth_le`,
`Extra.ForestFamily.sum_jNormSq_ordProd_smooth_le` ((14)), `Extra.levSum_queryErrPow_step_le`,
`Extra.ForestFamily.famLev_queryErrPow_le` ((15)); `Extra.famLev_queryErrPow_le_coef` and
`Extra.compBound_upsilonD`, each with `_pivot` appended. The last is what E6b reads:
`Extra.compBound_upsilonD_pivot` is `CompBound` for `Extra.upsilonD T hE Fc q R d b`, `alphaD` and
`betaD` on every finite workspace, for every extra family `Fc`, under
`Extra.ForestPivotHyp T hE Fc q wmax G G' bm bd dI Λ` and the other hypotheses of
`Extra.compBound_upsilonD`, unchanged. **The checks** (driver): the headline statements in full;
for each of the 66 entries, that the counterpart's type (the adapter's for (7)) is the source's
with the six carriers and the two constructors replaced, by a substitution written in the driver;
that no translated statement reaches a carrier, through the values of definitions either; that
every declaration the translated proofs use that reaches a carrier is in the dictionary, and the
theorems translated are exactly the 33 on the path from `Extra.compBound_upsilonD`; the walk of
section 4 from the statements at `θ`, whose only meeting point with the count is
`queryBoundD_closing`; `Extra.compBound_upsilonD` and [Ta, (15)] again from their translations
by `toPivot`; a new theorem (a field, a case analysis on `InteractionBound`, [Ta, (15)])
translated; and the refusals (a mismatched pair, a repeated source, a definition, a proof through
(25); a source used at a universe its counterpart does not have was added by EP-DOCS). A theorem with an indicator-free statement is used as it is, whatever its proof reads: for
example `Quadratic.jNormSq_xOp_comm_varOp_comm_le` (`‖[Xⱼ, Aᵢ] g‖² ≤ 16p²‖g‖²` for every
`CondBern`), used in `sqrt_jNormSq_ordProd_varOp_comm_le`, is proved through `interactOp`. Fifteen new protected statements are pinned in
`Test/Axioms.lean`, which audits `Quadratic/PivotTranslate` and `Subgraph/EndpointCalculus` as its
hundred-and-sixth and hundred-and-seventh modules. **Departures:** E6 is four loops, not one; the
consumers are restated by translating their proofs, not by hand or by generalizing them over the
indicator (which would change existing declarations).

**Done E6b** (loop EP-E6B, 2 January 2027, branch `endpoint-e1`). One new module,
`Subgraph/EndpointClosing.lean` (namespace `Subgraph`), and the driver `Test/EndpointClosing.lean`;
no existing declaration changes. `betaParEndpoint T H q c d b` is S8's `betaPar` with one argument
changed: the count `min(4K/p, v n)`, `K = momentConst H c`, of `forestHyp_of_pow` becomes E5's
`min(2 · pivotCount H (partnerConst H c / q.p), v n)`; `wmax = v n`, the degree tail
`2n e^{−c₀ np}`, the moment tail `n^{−tailExp d}`, the occupancy `v ⌈4np⌉` and `ν = nuD` are those
of `betaPar`. All of them but `ν` are exactly the parameters of `forestPivotHyp_partnersGood_pow`
at `A = tailExp d` (the weight bound, the two tails, the count and the occupancy); the growth
factor `ν = nuD` is the one `Extra.compBound_upsilonD_pivot` asks for, which the closing proof
chooses itself and whose conditions it proves, as S8's does. `α` is S8's `alphaPar`, unchanged
(E5's producer has the same `wmax` and `Λ`, so
the occupancy sum is `aD v n q`). `queryBoundD_closing_endpoint` has **the hypothesis list of
section 4 as it stands**, in that order (`q` after `hH`), and its conclusion as stated there; the
proof is S8's with the three replacements of section 4 (`Extra.compBound_upsilonD_pivot`,
`forestPivotHyp_partnersGood_pow` at `A = tailExp d`, `rC_le_four_capFamily`), and
`closing_conds`, `alphaD_le_closing`, `sum_betaD_le_closing` and `TailScale` with
`X = (12v + 2) n` as they are (`0 ≤ d_I` from the `PivotBound` of the producer, `d_I ≤ v n` from
the `min`). `n ≥ 2` is kept as listed, though `n ≥ 1` would do. Added beyond the plan, for E6d:
`betaParEndpoint_nonneg` (`β ≥ 0` for `c ≥ 0`, no other hypothesis), `EndpointHyp.edgeFinset_nonempty`
and `EndpointHyp.closing_endpoint` (the closing step with the shape hypotheses read off
`EndpointHyp H d`: no isolated vertex, small edge sets acyclic, `1 ≤ d < m`, `d + 2 ≤ v`; `hE` is
an argument, as in `deg_contract_theta`). For E6c: the list asks `0 ≤ c ≤ 1` with
`c = κ^{d+2}`, `q.p ≤ c n^{−θ_P}` (so `q.p = κ^{d+2} n^{−θ_P}` gives it by `le_of_eq`),
`m q.p ≤ 1/2` and `c ≤ 1` (both from E6c's consequences `m κ^{d+2} ≤ 1/2`, `κ^{d+2} ≤ 1/2`, with
`n^{−θ_P} ≤ 1`), `b = resPow d` with `le_two_mul_resPow`, `c_M = copyConst v`, and the degree
tail and scale in the forms `n * q.p` and `scaleD n q d` (by `n_mul_p_eq_d` and `scaleD_eq_d`, as
in `deg_contract_theta`). The driver restates every statement in full; checks by `rfl` that
`betaPar` and `betaParEndpoint` are one function of the count at two values, that `alphaPar` is
the `α` of `Extra.compBound_upsilonD_pivot` at E5's `Λ` and `wmax`, and that E5's producer at
`A = tailExp d` has the parameters of `betaParEndpoint` other than `ν`; derives the conclusions of
`queryBoundD_closing` and `queryBoundD_closing_endpoint` as one template at the empty family and at
`capFamily T H`; checks that the proof calls the three replacements and none of the three
declarations they replace, nor `queryBoundD_closing`, `OverlapHyp` or `OverlapGap`; walks from
`queryBoundD_closing_endpoint` through every declaration of the two packages whose statement
reaches no count hypothesis (`InteractionBound`, `Extra.StarHyp`, `Extra.ForestHyp`) and finds no
declaration reaching one (over a thousand visited; from `queryBoundD_closing` the same walk stops
at exactly `Subgraph.ForestHyp`, `forestHyp_of_pow` and `compBound_upsilonD`); with the
indicator `CondBern.Interact` and `interactOp` counted too, finds exactly two proofs on the way
that read them, `Quadratic.jNormSq_diffComm_le` and E3's `qNormSq_wvec_diffComm_le_nonProd`,
whose statements do not mention them; derives the closing step from a copy of the fields section
4 lists for E6c's `DegParamsEndpoint` (with `EndpointHyp H d`, `M ≥ copyConst v · n^v` and
`q.p = κ^{d+2} n^{−θ_P}`), so E6c's structure, if it has those fields, supplies the whole list; and
instantiates the closing step for two squares sharing an edge (`θ_P = 2/3`, `d = 2`, `b = 1`, constants `2^{21} · 6^6` and `2^{13} · 49`), where S8's
needs `OverlapHyp H (2/3)`, which fails. Two new protected statements (`betaParEndpoint`,
`queryBoundD_closing_endpoint`) are pinned in `Test/Axioms.lean`, which audits
`Subgraph/EndpointClosing` as its hundred-and-eighth module. **Departures:** none in the
statements; the module is about 300 lines, not 600, since the old proof applies nearly verbatim.

**Done E6c** (loop EP-E6C, 2 January 2027, branch `endpoint-e3`). One new module,
`Subgraph/EndpointParams.lean` (namespace `Subgraph`), and the driver `Test/EndpointParams.lean`; no
existing declaration changes. `DegParamsEndpoint H d κ n` has exactly the eleven fields of the plan
(`verts`, `edges`, `pos`, `plant`, `pivot`, `size`, `moment`, `cube`, `degree`, `scale`, `tail`),
each in the syntactic form of the consumer it feeds: `plant` is E2's
`2^{2m+v+1} v^v κ^{d+2} ≤ 1`, `pivot` and `moment` are E5's and E4's at `c = κ^{d+2}` and
`A = tailExp d` (moment order `momentOrder (tailExp d + v) n`, exponent `criticalGap H`), `cube` is
E4's `(2 : ℝ)^{m+v} m² ≤ n³`, and `degree`, `scale`, `tail` are those of `DegParamsTheta` with
`θ_P` for `θ`. It has no gap field and no moment constant: `DegParamsTheta` implies the strict
overlap condition (E6a's F1), and the driver proves that two squares sharing an edge admit no
`DegParamsTheta` at `θ_P` for any `κ`, `γ`, `n`, while `DegParamsEndpoint` holds for all large `n`.
**Consequences:** `DegParamsEndpoint.plant_consequences` (`κ^{d+2} ≤ 1/2`, `m κ^{d+2} ≤ 1/2`,
through `plant_consequences_endpoint`, S8's `plant_consequences` with E2's larger constant);
`DegParamsEndpoint.exists_density` (`q.p = κ^{d+2} n^{−θ_P}`, using `thetaP_nonneg`);
`DegParamsEndpoint.closing_hyps`, the numerical hypotheses of E6b's `queryBoundD_closing_endpoint`
in the order of the list above, at `c = κ^{d+2}`, `b = resPow d`, `c_M = copyConst v`, for
`q.p = κ^{d+2} n^{−θ_P}` (with `mp_le`, `degree_le` via `n_mul_p_eq_d`, `scale_le` via
`scaleD_eq_d`, and `one_le_np`); `DegParamsEndpoint.copies_complete` and `copies_square` (the host
hypotheses `Nonempty (T.Copy H)` and `c_M n^v ≤ #copies` from `size`). **Departure (additions):**
to show the fields meet E5's and E2's inputs as they stand, `DegParamsEndpoint.forestPivotHyp` is
`forestPivotHyp_partnersGood_pow` at `A = tailExp d`, and `DegParamsEndpoint.half_le_probOf_plantOK`
and `DegParamsEndpoint.rC_le_four` are E2's bounds at the cap family, all at the parameters. **Existence:**
`exists_kappa_endpoint` gives `κ = min(c₀, (2^{2m+v+1} v^v)⁻¹) ∈ (0, 1]` with `plant` and `pivot`
(`c₀` from `exists_pivotConst_le`, `κ^{d+2} ≤ κ`, `pivotConst_eq_mul`);
`EndpointHyp.eventually_degParams` gives every other field for all large `n` at every such `κ`
(`moment` by `moment_threshold_order` at `tailExp d + v` with `criticalGap_pos`, `cube` for
`n ≥ 2^{m+v} m²`, `degree` by `degree_threshold_d` with `ρ = (1 − θ_P)/(d + 2) > 0`, `scale`, `tail`
as at `θ`); `EndpointHyp.exists_degParams` combines them, in the form of
`InterpHypTheta.exists_degParams`. **Two squares sharing an edge** (driver, `d = 2`): the critical
gap is `1/3` (`3(w(J) − w(H)) = 3v(J) − 2|J| − 4` is a positive integer off the critical sets, `1` at
a path of two edges); the structure reads `2^{21} 6^6 κ^4 ≤ 1`,
`(1806 + 1794 · 2^{34} · 3^6 · 49) κ^4 ≤ 2/5`, `n ≥ 12`, `(234⌈log₂ n⌉)^6 ≤ n^{1/3}`,
`2^{13} · 49 ≤ n³`, `31 log n + log 4 ≤ (κ n^{1/12})^4`, `3429 ≤ κ n^{1/12}` and
`tailConstD H 2 1 (1/46080) ≤ n` (`degParamsEndpoint_squaresSharingEdge_iff`); `κ = 2^{−16}` meets
the first two (`pivotConst ≈ 0.06`), so the structure holds at it for all large `n`. The protected
targets include `DegParamsEndpoint.mk`, whose type records every field. Seven new protected
statements; six pins in `Test/Axioms.lean`, which audits `Subgraph/EndpointParams` as its
hundred-and-eighth module.

**Done E6d** (loop EP-E6D, 2 January 2027, branch `endpoint-e1`). Two new modules,
`Subgraph/Endpoint.lean` (namespace `Subgraph`) and `Subgraph/Blocks/Endpoint.lean` (namespace
`Subgraph.Blocks`), and the driver `Test/Endpoint.lean`; no existing declaration changes. **The
bounds at the parameters**, in the forms of `GeneralTheta`'s: `deg_contract_endpoint` (under
`EndpointHyp H d` and `DegParamsEndpoint H d κ n`, in a host with a copy and
`M ≥ copyConst v · n^v`, at `q.p = κ^{d+2} n^{−θ_P}`, for the laws at `capFamily T H` and
`b = resPow d`: `Υ|μ⟩ = |ν⟩` by `Extra.upsilonD_mulVec_ket`, `α ≥ 0`, `β ≥ 0` by
`betaParEndpoint_nonneg`, `CompBound` on every finite workspace and
`√(sup α + ∑ β) ≤ √(degConst H d)/(√(κ^d) n^{expoTheta θ_P d})`, from `EndpointHyp.closing_endpoint`
with every numerical hypothesis from `DegParamsEndpoint.closing_hyps` and `sqrt_closing_eq_d` at
`θ_P`), `promised_bound_endpoint` (through `Extra.promised_finding_bound_of_forall` at the cap family,
the density from `DegParamsEndpoint.exists_density`) and `promised_square_bound_endpoint` (the
copies from `DegParamsEndpoint.copies_square`). The promise is unchanged (at most one copy of
`H`); the cap family enters only the laws. **The three targets** `interpolation_lower_endpoint`,
`interpolation_detection_lower_endpoint` and `interpolation_bipartite_lower_endpoint` have the
statements of their forms at `θ` with `EndpointHyp H d` for `InterpHypTheta H d θ` and
`expoTheta (thetaP H) d` for `expoTheta θ d`, existential `c > 0` and `N₀` (E-D5), and the same
proofs with `EndpointHyp.exists_degParams`, `DegParamsEndpoint.copies_complete`,
`EndpointHyp.one_le_expoTheta` and `EndpointHyp.thetaP_pos` in place of the parameters and bounds
at `θ`. **The block rows:** `Blocks.endpoint_block_lower` (`BlockIn B H →
LB H (1 + (1 − θ_P(B))(g − 2)/(2g))`, from `BlockIn.endpointHyp`, `expoTheta_girth_sub_two` and
`lower_of_block`), `Blocks.balanced_block_lower` (the hypothesis and exponent of
`girth_block_lower` with `<` weakened to `≤`, by `thetaP_eq_of_balanced`) and
`Blocks.two_squares_lower` (`LB squaresSharingEdge (13/12)`, from the theorem at `θ_P` at `d = 2`
and `thetaP_squaresSharingEdge`); added: `Blocks.endpointHyp_lower` (the theorem at `θ_P` as `LB`),
`Blocks.endpoint_of_block` (through any block) and `Blocks.two_squares_any_block_lower` (`13/12`
for every pattern with that block). **The driver** restates all of them in full (`LB`,
`BipLowerBound` and `Cost` written out); writes the theorems at `θ` and at `θ_P` as one template in
the hypothesis and the exponent; derives the conclusion at every admissible `θ` from the theorem at
`θ_P` (`InterpHypTheta.expoTheta_le_thetaP`) and `girth_block_lower`'s conclusion from
`balanced_block_lower`; compares the exponents of the block row at `θ_P` and of the uniform block
row (`thetaP_le_uniformTheta`; the exponents only, not the two `LB` conclusions); checks
which declarations the proofs call (the inputs at `θ_P`, none of those at `θ`); walks from the six
statements through every declaration of the two packages whose statement reaches no count
hypothesis and finds none that uses one (about 2900 visited; from the statements at `θ` and
`girth_block_lower_uniform` the same walk stops at exactly `queryBoundD_closing`), and with the
indicator counted, exactly E6b's two leaves; checks that no statement mentions `OverlapHyp`,
`OverlapGap` or `InterpHypTheta`; and, for two squares sharing an edge, the bound `c N^{13/12}` on
all graphs and with a known bipartition, that every admissible `θ` of `GeneralTheta` has exponent
below `13/12` (the uniform density gives `21/20`), that the pattern is 2-balanced with ties (so
`balanced_block_lower` gives `13/12` again) but not strictly (the square `0, 1, 2, 3` is a tie), and
the axioms of the six statements and the three bounds. Six new protected statements; twelve pins in
`Test/Axioms.lean`, which audits `Subgraph/Endpoint` and `Subgraph/Blocks/Endpoint` as its
hundred-and-tenth and hundred-and-eleventh modules. **Departures:** none in the statements; the
modules are about 400 lines, not 900, since the proofs at `θ` apply nearly verbatim.

**Done EP-DOCS** (loop EP-DOCS, 2 January 2027, branch `endpoint-e1`). The documentation pass:
no new module, no new target, no protected statement changed, and no proof changed except the
tool `pivot_translate` (items EP-E6A F2 and F3). **The to-do list**, item by item.
EP-E0 F1 / EP-E3 F3 were done in the E3 merge (`Test/Axioms.lean` lists both modules; it now
audits 111). EP-E0 F2: the summaries of `overlapHyp_thetaP_iff` (its docstring, the root
docstring, `Test/Axioms.lean`, the E0 Done note and section 1) say "proper critical sets with at
least two edges". EP-E0 F3: the `Critical.lean` module docstring states the boundary hypotheses
(`H.edgeFinset.Nonempty` for `critical_edgeFinset`, `m ≥ 2` for the proper critical set, no
isolated vertex for the gap in the form `w(H) = v − θ_P m`). EP-E3 F1 and F2: the docstring of
`Quadratic/Pivot.lean` and the E3 Done note credit the every-slot quantifier to
`InteractionBound` (Lemma 4.6 moves one fixed slot) and replace the heuristic by a summary of the
E3 auditor's fixed-slot argument (`liminf_n μ[p B_i > D] > 0`), cited as the audit's note, which is
kept with the audit records outside the repository. EP-E1B F1: the docstring of
`plantOK_capFamily_iff` says that for `C` not a copy, `UniqueCopy` means that no copy is present.
EP-E1B F2: the remark on 129 columns (`Test/EndpointLegal.lean`, the E1b Done note) is restricted
to the copy-free `twoRows` input; cap witnesses exist in `K₄,₄` (136 critical copies through one
slot against `L_* = 128`: 1 single edge, 9 squares and 126 copies of the pattern, counted by
script), and each contains a copy, so none is a minimal illegal support. EP-E4 F1: `compType` is
`R₀ ∪ {g ∈ P ∖ (R₀ ∪ {e'}) : F(g) ∈ U}` in the module overview and the E4 Done note. EP-E4 F2: the
two-squares remark of `Test/EndpointTails.lean` charges the gap `n^{−γ}` to types `J ⊋ R₀` only
(`J = R₀` has the weak inequality and costs `O(1/p)`). EP-E4 F3: the root docstring describes
`rootSet` with its fallback `{e}`. EP-E4 F4: the overview and the E4 Done note take `a ∈ x` with
`a ≠ i`. EP-E4 F5: the E4 Done note now says which definitions the driver does not restate: it
checks `restrictLab` through its properties only, and does not restate `rootSet` (a choice, which
it characterizes by its properties), `roleRoot`, `optLab` or `compType`. EP-E6A F1: the E6 survey
of section 4 says that `DegParamsTheta` implies the strict overlap condition and is replaced by
E6c's `DegParamsEndpoint`. **EP-E6A F2, fixed:**
`translate` computes the universe levels of the counterpart (`tgtLevels`) before it chooses
between the adapter and the constant, so a source used at a universe its counterpart lacks is
refused on both branches; `Test/EndpointCalculus.lean` checks the refusal and a translation at
universe `0`. **EP-E6A F3, fixed:** a translated declaration's docstring opens with its own
paragraph (the translated statement, its hypotheses those of its type, the proof checked by the
kernel), and the source's docstring follows under a heading that says it describes the source
with the source's hypotheses. Every translation of `Subgraph/EndpointCalculus.lean` elaborates
again; their statements are unchanged. EP-E6A F4: `jPow_partial_le_pivot` is the partial-sum
consequence of (10) in the module docstring, the driver, `Test/Axioms.lean` and the E6a notes.
EP-E6A F5: E3 proved five of the six leaves, the sixth (the symmetry) is `nonProdOp_symm` of E6a,
since `nonProdOp_comm` asks `i ≠ j`; the forest hypotheses are S7's. EP-E6B F1: the old count *can*
be too large at `θ_P` (for a strictly 2-balanced pattern `InteractionBound` is still available
there). EP-E6B F2: the driver's description of `qNormSq_wvec_diffComm_le_nonProd` has both
branches (`wvecAt_comm_eq_zero` when `Nᵢⱼ` fails). EP-E6B F3: the E6b Done note, the module and
the driver say that `ν = nuD` is chosen by the closing proof, not by E5's producer. EP-E6C F1: the
root docstring says that `DegParamsTheta` cannot be used at `θ_P` when a proper critical set has
at least two edges. EP-E6C F2: `pivotConst H c ≤ 2/5` is described as strictly stronger than
`p d_I ≤ 2/5`. EP-E6C F3: the example of `Test/EndpointParams.lean` checks the density-dependent
part of E6b's list, and says where the rest is checked. EP-E6D F1: `θ_P` is the least planting
exponent with the weak overlap condition (`thetaP_le_iff`), the largest density at a fixed
prefactor. EP-E6D F2: the docstrings cite the working notes' page `critical` and (7) on page
`powers`. EP-E6D F3: the E6d Done note and the driver say that the driver compares the exponents
only. EP-E4 F5 and EP-E6D F3 are fixed in the descriptions, not by new checks: this pass adds no
proof to the drivers except the two translator tests of EP-E6A F2. No item was wrong on
inspection. **Also fixed** (rule 5): the docstrings of `Subgraph/GeneralTheta.lean`,
`Subgraph/Blocks/GirthUniform.lean` and `Subgraph/Blocks/AnyBlock.lean` and section 1 of this
plan cited the numbering of a manuscript that no public document cites; they cite the working
notes instead: the exponent (7) of `cyclic-patterns.tex` at `θ` and, for the uniform block row, at
the uniform density and `d = g − 2` with the block transfer, and `block-transfer.tex`, p. 4, for
the reduction with `c_B = 1`.
**The public documentation:** `PAPER_CORRESPONDENCE.md` has a new section, "The critical planting
density: the working note", with the six statements against `cyclic-patterns.tex` (pages 6, 7 and
9), five changes of proof, and a table of pages 6–9; the rows of pages 1 and 6–9 in the table of
pages 1–5 point to it. The README's four-cycle row lists the six statements after the block
transfer, with `Test/Endpoint.lean` among the check commands. The root docstring's paragraph is one
summary, the six statements first and then the proof. Section 1's table has a status column, all
done. `docs/` lists no four-cycle result, so nothing changed there.
