import QuantumQueryProblems.FourCycle.Basic
import QuantumQueryProblems.FourCycle.Lower.Rectangles
import QuantumQueryProblems.FourCycle.Lower.Distributions
import QuantumQueryProblems.FourCycle.Lower.Interactions
import QuantumQueryProblems.FourCycle.Lower.StarAverages
import QuantumQueryProblems.FourCycle.Lower.LocalComparison
import QuantumQueryProblems.FourCycle.Lower.RectangleSums
import QuantumQueryProblems.FourCycle.Lower.QueryError
import QuantumQueryProblems.FourCycle.Lower.QueryBound
import QuantumQueryProblems.FourCycle.Lower.Parameters
import QuantumQueryProblems.FourCycle.Lower.Verifier
import QuantumQueryProblems.FourCycle.Lower.Finding
import QuantumQueryProblems.FourCycle.Lower.Masks
import QuantumQueryProblems.FourCycle.Lower.MaskedFinder
import QuantumQueryProblems.FourCycle.Lower.Main
import QuantumQueryProblems.FourCycle.Upper.Main
import QuantumQueryProblems.FourCycle.PlainEndpoints
import QuantumQueryProblems.FourCycle.Quadratic.SecondOrder
import QuantumQueryProblems.FourCycle.Quadratic.RectHypotheses
import QuantumQueryProblems.FourCycle.Quadratic.Resolvents
import QuantumQueryProblems.FourCycle.Quadratic.Interpolation
import QuantumQueryProblems.FourCycle.Quadratic.Families
import QuantumQueryProblems.FourCycle.Quadratic.Smoothing
import QuantumQueryProblems.FourCycle.Quadratic.QueryError
import QuantumQueryProblems.FourCycle.Quadratic.QueryBound
import QuantumQueryProblems.FourCycle.Quadratic.Parameters
import QuantumQueryProblems.FourCycle.Quadratic.Main
import QuantumQueryProblems.FourCycle.Subgraph.Basic
import QuantumQueryProblems.FourCycle.Subgraph.Balance
import QuantumQueryProblems.FourCycle.Subgraph.Patterns
import QuantumQueryProblems.FourCycle.Subgraph.Copies
import QuantumQueryProblems.FourCycle.Subgraph.Transport
import QuantumQueryProblems.FourCycle.Subgraph.Host
import QuantumQueryProblems.FourCycle.Subgraph.ExtraFamily
import QuantumQueryProblems.FourCycle.Subgraph.Laws
import QuantumQueryProblems.FourCycle.Subgraph.Local
import QuantumQueryProblems.FourCycle.Subgraph.Tails
import QuantumQueryProblems.FourCycle.Subgraph.Hypotheses
import QuantumQueryProblems.FourCycle.Subgraph.TwoSlot
import QuantumQueryProblems.FourCycle.Subgraph.Powers
import QuantumQueryProblems.FourCycle.Subgraph.Mixed
import QuantumQueryProblems.FourCycle.Subgraph.Forests
import QuantumQueryProblems.FourCycle.Subgraph.SmoothingD
import QuantumQueryProblems.FourCycle.Subgraph.Masks
import QuantumQueryProblems.FourCycle.Subgraph.Verifier
import QuantumQueryProblems.FourCycle.Subgraph.Finder
import QuantumQueryProblems.FourCycle.Subgraph.Families
import QuantumQueryProblems.FourCycle.Subgraph.Smoothing
import QuantumQueryProblems.FourCycle.Subgraph.QueryError
import QuantumQueryProblems.FourCycle.Subgraph.QueryBound
import QuantumQueryProblems.FourCycle.Subgraph.Parameters
import QuantumQueryProblems.FourCycle.Subgraph.Main
import QuantumQueryProblems.FourCycle.Subgraph.ForestCover
import QuantumQueryProblems.FourCycle.Subgraph.QueryBoundD
import QuantumQueryProblems.FourCycle.Subgraph.ParametersD
import QuantumQueryProblems.FourCycle.Subgraph.Cycles
import QuantumQueryProblems.FourCycle.Subgraph.Heawood
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Database
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Conditioning
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Search
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Pattern
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Konig
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Readout
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Uniqueness
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.RandomHost
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Bicliques
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Girth
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Deletion
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Densest
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.HighGirth
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Structure
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Attachment
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Labels
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.DisjointSum
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Oracle
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Square
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Existence
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Components
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Room
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Seeded
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.LabelledOracle
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.ComponentOracle
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.AnyBlock
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Transfer
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Applications
import QuantumQueryProblems.FourCycle.Subgraph.Complete
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Affine
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Uniform
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Cyclic
import QuantumQueryProblems.FourCycle.Subgraph.General
import QuantumQueryProblems.FourCycle.Subgraph.GeneralTheta
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.GirthUniform
import QuantumQueryProblems.FourCycle.Subgraph.Critical
import QuantumQueryProblems.FourCycle.Quadratic.NonProd
import QuantumQueryProblems.FourCycle.Quadratic.Pivot
import QuantumQueryProblems.FourCycle.Subgraph.Pivot
import QuantumQueryProblems.FourCycle.Subgraph.Legal
import QuantumQueryProblems.FourCycle.Subgraph.EndpointTails
import QuantumQueryProblems.FourCycle.Subgraph.EndpointPlant
import QuantumQueryProblems.FourCycle.Subgraph.EndpointPivot
import QuantumQueryProblems.FourCycle.Quadratic.PivotTranslate
import QuantumQueryProblems.FourCycle.Subgraph.EndpointCalculus
import QuantumQueryProblems.FourCycle.Subgraph.EndpointClosing
import QuantumQueryProblems.FourCycle.Subgraph.EndpointParams
import QuantumQueryProblems.FourCycle.Subgraph.Endpoint
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Endpoint

/-!
# Four-cycle detection

Quantum query bounds for detecting a four-cycle in an `N`-vertex graph, and lower bounds for
detecting a fixed pattern graph `H` (subgraph detection), with their transfer from a two-connected
block of `H` to `H` itself.

* **Lower bound `Ω(N^{19/18})`** (`QuantumQueryProblems.FourCycle.Lower`, endpoints in
  `QuantumQueryProblems.FourCycle.Lower.Main`): Theorem 1 of T. Lee, *A superlinear quantum query
  lower bound for four-cycle detection*, manuscript in progress, 2026. For
  `N ≥ 10⁴⁵`, two-sided
  bounded-error detection with `t` adjacency queries needs `N^{19/18}/10⁴⁸ ≤ t` in the XOR model
  (`QuantumQueryProblems.FourCycle.Lower.detection_lower`), also for graphs on two public parts
  of sizes `N/2` and `N - N/2` promised to have at most one four-cycle
  (`QuantumQueryProblems.FourCycle.Lower.unique_bipartite_detection_lower`); the value-oracle
  versions (`_std`) give `N^{19/18}/(2·10⁴⁸) ≤ t`. The plan is
  `four-cycle/FORMALIZATION_PLAN.md`, the correspondence with the paper
  `four-cycle/PAPER_CORRESPONDENCE.md`. The proof: the rectangle
  combinatorics (`Lower.Rectangles`); the rectangle-free and planted laws, the planting bound and
  the five-point local comparison map (`Lower.Distributions`, `Lower.LocalComparison`); the
  degree tail, the interaction counts and the star estimates (block) and (move)
  (`Lower.Interactions`, `Lower.StarAverages`); the rectangle sums and the query bound for the
  comparison map `Υ` (`Lower.RectangleSums`, `Lower.QueryError`, `Lower.QueryBound`); the
  parameters and the planted finding bound `√σ ≤ (t + 4)√K n^{-19/18}` for `n ≥ 10⁶`
  (`Lower.Parameters`, `Lower.Verifier`, `Lower.Finding`); a finder with `672t` value queries and
  success at least `49/4096` built from any promised `t`-query decider (`Lower.Masks`,
  `Lower.MaskedFinder`); and the transport to all graph sizes (`Lower.Main`).
* **Upper bound** (`QuantumQueryProblems.FourCycle.Upper`, endpoints in
  `QuantumQueryProblems.FourCycle.Upper.Main`): Theorem 2 of the same paper. With
  `K = 8192(1 + √55)`, bounded-error
  detection on all graphs on `Fin N` needs at most `K·2^{1/4}·N^{5/4}` value queries
  (`QuantumQueryProblems.FourCycle.Upper.detection_upper_std`) and `2K·2^{1/4}·N^{5/4}` XOR
  queries (`detection_upper`); on any promise whose four-cycle-free members satisfy
  `∑_v deg(v)² ≤ N D²` (`D ≥ 1`), at most `K·N·√D`, resp. `2K·N·√D`
  (`detection_upper_rms_std`, `detection_upper_rms`). The plan is
  `four-cycle/UPPER_BOUND_PLAN.md`. The proof: query histories (`Upper.Histories`), the extended
  learning graph of Carette, Laurière and Magniez (`Upper.LearningGraph`) and its dual adversary
  solution by the library's `ExtLearningGraph.hasDualOn` (`Upper.Dual`), the witness sizes
  (`Upper.WitnessCosts`), the degree moment of four-cycle-free graphs (`Upper.DegreeMoment`), and
  the extraction of the algorithm (`Upper.Main`).

* **The standard oracle** (`QuantumQueryProblems.FourCycle.Plain`). The endpoints above use the
  library's oracle model, whose XOR oracle has an idle query index and a blank answer; the
  bounds on all graphs read them through `Sym2 (Fin N)`, diagonal pairs included. The library's
  standard XOR model (`QuantumQueryComplexity.Quantum.PlainOracle`), with basis `ι × Bool × W`
  and oracle `|i, b, w⟩ ↦ |i, b ⊕ a i, w⟩`, has exactly the same query counts as its XOR model
  whenever the index type is nonempty (`QuantumQueryComplexity.Plain.plainQueryCounts_eq`).
  `PlainEndpoints` restates both bounds in the standard model, with the same constants: with the
  pairs of distinct vertices as indices, `Plain.detection_lower_plain` and
  `Plain.unique_bipartite_detection_lower_plain_offDiag` (`N^{19/18}/10⁴⁸ ≤ t` for
  `N ≥ 10⁴⁵`), `Plain.detection_upper_plain` (`2K·2^{1/4}·N^{5/4}` for `N ≥ 2`) and
  `Plain.detection_upper_rms_plain` (`2K·N·√D`); with the cross-edge bits as indices,
  `Plain.unique_bipartite_detection_lower_plain`. The `Ω(N^{13/12})` bound is restated in the
  standard model in `Quadratic.Main`.

* **Lower bound `Ω(N^{13/12})`** (`QuantumQueryProblems.FourCycle.Quadratic`, endpoints in
  `QuantumQueryProblems.FourCycle.Quadratic.Main`): Theorem 1 of The-Anh Ta,
  *Ω(N^{13/12}) Quantum Query Lower Bound for Four-Cycle Detection*, 2026. For `N ≥ 10²⁰`,
  two-sided bounded-error detection with `t` adjacency queries needs `N^{13/12}/10¹² ≤ t` in the
  XOR model (`QuantumQueryProblems.FourCycle.Quadratic.detection_lower`), also for graphs on two
  public parts of sizes `N/2` and `N - N/2` promised to have at most one four-cycle
  (`Quadratic.unique_bipartite_detection_lower`); the value-oracle versions (`_std`) give
  `N^{13/12}/(2·10¹²) ≤ t`, the standard-model versions (`Quadratic.detection_lower_plain`,
  `Quadratic.unique_bipartite_detection_lower_plain` and its `_offDiag` form) give the same
  bounds, and `Quadratic.theorem_1`, `Quadratic.theorem_1_bipartite` state the theorem in the
  paper's form (some `a > 0` and `N₀`). The plan is `four-cycle/LOWER_BOUND_13_12_PLAN.md`, the
  correspondence with the paper the [Ta] section of `four-cycle/PAPER_CORRESPONDENCE.md`. The
  proof keeps the laws, the density, the verifier, the masked finder and the transport of the
  `Ω(N^{19/18})` bound. The new parts: the second-order calculus of conditional differences of
  Ta's Section 5 and (25) for any conditioned Bernoulli law (`Quadratic.SecondOrder`: Lemma 7,
  (13)–(20), (25)) and its hypotheses for the four-star operators `H_C`
  (`Quadratic.RectHypotheses`); the resolvent comparisons of Route R, which replace Ta's heat
  semigroup by `(I + H/R)⁻¹` (`Quadratic.Resolvents`: (21), Lemma 12 (22), Lemma 13 for
  resolvents, moving two differences, the energy of a first difference); the eleven-point
  quadratic interpolation map `T_C` (`Quadratic.Interpolation`: (2), (3), Lemma 5,
  Proposition 6 with (8) and (9)); the admissible families of slot pairs (`Quadratic.Families`:
  Definition 14, Lemma 18 and Table 2, with the summation identities of Section 8); the
  smoothed state `F_C f` summed over an admissible family (`Quadratic.Smoothing`: Lemma 15, (26)
  and (27), and Proposition 16 at the final time, with the moving rule it is built from); the
  query error `[Qₑ, F_C] f` (`Quadratic.QueryError`: (39) for the resolvent, the source bounds
  (41), and Proposition 17 at the final time); the query bound for the comparison map
  `(Υf)_C = T_C F_C f` of Section 8 (`Quadratic.QueryBound`: the split (45), Lemma 18 on the
  three classes of rectangles, Proposition 19, and the comparison criterion `queryBound13`);
  the parameters with the planted finding bound (`Quadratic.Parameters`: (7) with
  `R = n^{1/4}`, the degree tail `n^{-20}`, `α₁₃ + n²β₁₃ ≤ quadConst·n^{-13/6}`, and
  `√σ ≤ (t + 4)√quadConst·n^{-13/12}` for `n ≥ 10¹⁹`); and the endpoints (`Quadratic.Main`).

* **Subgraph detection** (`QuantumQueryProblems.FourCycle.Subgraph`): milestones S0, S1, S2, S3,
  S4, S5, S6, S7 and S8 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` and G1, G2 and G3 of its
  certificate track (section 7), the statements of the subgraph track and their checks, the laws
  and the local map, the tails and the interaction hypotheses, the two-slot facts, the quadratic
  query bound, the comparison of powers, the forests and smoothing for degree `d`, the masked
  finder with its verifier, the lower bounds `N^{11/10}/10¹⁹ ≤ t` for `K₂,₃` and
  `N^{9/8}/10²¹ ≤ t` for `K₃,₃` under the promise of at most one copy
  (`Subgraph.k23_unique_bipartite_detection_lower`,
  `Subgraph.k33_unique_bipartite_detection_lower`), `N^{16/15}/10⁵⁴ ≤ t` for `C₆` and
  `N^{17/15}/10⁷⁴ ≤ t` for the Heawood graph, the general theorem `c N^{r(H,d)} ≤ t` for every `H`
  with `InterpHyp H d` (`Subgraph.interpolation_lower`), the certificate search theorem, the bound
  `c N^{γ − ξ}` for every high-girth pattern of G2, and a fixed bipartite pattern of girth at
  least `g` with the bound `c N^{2 − ε}` (`Subgraph.Certificates.highGirth_bipLowerBound`). A
  graph `G` is a yes input for a pattern `H` when it contains a copy of `H` (`Subgraph.answer`);
  the copies are the distinct image edge sets of the labellings of `H` in `G`
  (`Subgraph.copies`), and the promise allows at most one (`Subgraph.PromisedCopies`).
  `Subgraph.Basic` holds these frozen definitions, with the hypotheses `InterpHyp` and the exponent
  `expo` of the interpolation theorem, the labelling count and the invariance of copies under
  injective vertex maps, both for patterns without isolated vertices (`Subgraph.card_labelings_eq`,
  `Subgraph.copies_map`; an edgeless one-vertex pattern has no copy in the empty graph on no
  vertices and one copy after it is mapped into one vertex), and the invariance of the copy count
  and the answer under isomorphisms of the graph for every pattern (`Subgraph.card_copies_iso`,
  `Subgraph.answer_iso`);
  `Subgraph.Patterns` the patterns `K23`, `K33`, `C6` and `heawood`, their exponents `11/10`,
  `9/8`, `16/15` and `17/15`, and `InterpHyp` for each, with strict 2-balance checked by kernel
  evaluation over the vertex sets as bit masks (`Subgraph.Balance`); `Subgraph.Copies` the copies of
  `C₄ = cycleGraph 4` as the four-cycles of this library, the copies of `K₂,₃`, the copies in the
  complete and square bipartite hosts, and yes and no promised inputs; `Subgraph.Transport` the
  transport between the input models (`Subgraph.BipLowerBound` and its derived forms) and Ta's
  bound for `C₄` in this vocabulary (`Subgraph.c4_unique_bipartite_detection_lower`). Milestone
  S1: `Subgraph.Host` the abstract host (`Subgraph.Host`, with the square bipartite instance
  `Subgraph.Host.square`) and the link between its slot copies and `copies`; `Subgraph.Laws` the
  law of copies `Subgraph.subCB`, the laws `μ` and `ν_C` (`Subgraph.negDist`,
  `Subgraph.posDist`), the mass identities, and planting at a planting exponent `θ`
  (`Subgraph.OverlapHyp`, `Subgraph.half_le_probOf_plantOK`, `Subgraph.rC_le_four`);
  `Subgraph.Local` the local map `P_C = ∑_{|S| ≤ d} ∂_S` (`Subgraph.localMap`), constant
  preservation, the query commutator (16) of the notes (`Subgraph.phaseComm_localMap_mul_of_mem`)
  and the bound (5) (`Subgraph.jNormSq_mixDiff_le`). Milestone S2: `Subgraph.Tails` the degree
  tail on a general host (`Subgraph.negDist_probOf_degIn_gt`), the interaction count `Y_i`
  (`Subgraph.yCount`) against the interactions, the overlap gap (`Subgraph.OverlapGap`), the
  prefix sums and the moments (`Subgraph.prefixSum_le`, `Subgraph.prior_moment_le`) and the
  interaction tail (`Subgraph.negDist_probOf_yCount_gt`); `Subgraph.Hypotheses` the star weights
  (`Subgraph.Host.vertWeight`), the good event (`Subgraph.Good`) and `Quadratic.InteractionBound`
  for the stars of at most `v` vertices (`Subgraph.interactionBound_vertWeight`, and with failure
  probability `n^{−A}`, `Subgraph.interactionBound_vertWeight_pow`). Milestone S3:
  `Subgraph.TwoSlot` (6) of the notes on a degree event (`Subgraph.DegreeBound`,
  `Subgraph.energy_le_of_degreeBound`, `Subgraph.jNormSq_varOp_mul_le_of_degreeBound`), (7) in the
  form of CGZ (4.29), the `X/Z` expansion of ordered products of differences and its reverse
  (`Subgraph.wA_le_wAX`, `Subgraph.wAX_le_wA`), the second bound of (13)
  (`Subgraph.sqrt_jNormSq_ordProd_recordComm_le`) and (11) at `k = 1` from `InteractionBound`
  alone (`Subgraph.sum_re_jInner_condDiff_resolvent_le`), with their instances for the law of
  copies. Milestone S4: `Subgraph.Families` the two kinds of admissible families of the abstract
  host and their coverage of the copies through a queried slot and of those meeting an endpoint
  of it (`Subgraph.cover_classA`, `Subgraph.cover_classB`); `Subgraph.Smoothing` and
  `Subgraph.QueryError` Propositions 16′ and 17′ for the copy averages `F_C`
  (`Subgraph.famMixSq_smoothed_le`, `Subgraph.famMixSq_queryErr_le`); `Subgraph.QueryBound` the
  comparison bound `CompBound` for `Υ = (P_C F_C)_C` at `d = 2` (`Subgraph.compBound_upsilonS`)
  and the closing condition `sup α + ∑ β ≤ K_H n^{−2} D^{−1/2}` at `R = D^{3/4}` with the tail
  `n^{−8}` of S2 (`Subgraph.queryBound_closing`). The finder part of S5, for any pattern with an
  edge in any host: `Subgraph.Masks` the vertex masks, the masked answer and the Walsh
  coefficient `−2(−1)^{|S|}2^{−|S|}` at `1_S` for nonempty `S` (`Subgraph.walshCoeff_vertMask`);
  `Subgraph.Verifier` the `v²`-query verifier of vertex-set outputs (`Subgraph.Host.copyVerifier`);
  `Subgraph.Finder` the masked finder, which turns a promised `t`-query decider into a value-oracle
  algorithm with `96(v + 2)t` queries that outputs the vertex set of the only copy with probability
  at least `(9/4)·4^{−v}` (`Subgraph.Host.maskedFinder_prob`), the stacked comparison map with
  constant preservation (`Subgraph.stackMap_localMap_mulVec_ket`), and the promised bound
  `(3/2)·2^{−v} ≤ (192(v + 2)t + v²)√(sup α + ∑ β)` for every comparison map `Υ` that maps
  `|μ⟩` to `|ν⟩` and satisfies the library's `CompBound` with nonnegative coefficients `α`, `β` on
  the workspace of the verified finder (`Subgraph.promised_finding_bound`). The endpoints of S5:
  `Subgraph.Parameters` the parameters at `d = 2` (planting exponent `θ = (v − 2)/(m − 1)`,
  density `p = κ⁴n^{−θ}`, `R = D^{3/4}`, the moment and degree thresholds), the contract of the
  plan's section 4 on the square host at them (`Subgraph.quad_contract`), the planted finding
  bound (`Subgraph.finding_bound_quad`) and the promised square bound
  `(3/2)·2^{−v} ≤ (192(v + 2)t + v²)√K_H/(κ n^{r(H,2)})` (`Subgraph.promised_square_bound_quad`);
  `Subgraph.Main` the endpoints for `K₂,₃` (`N ≥ 10¹¹⁰`) and `K₃,₃` (`N ≥ 10⁵⁰`) as
  `Subgraph.BipLowerBound` and in the four forms of the plan's section 2.3 (the promised bipartite
  bound, all graphs on `Fin N` through `Lower.adjRead`, the value oracle with the constant doubled,
  and the standard model through `Plain.offRead`: `Subgraph.k23_detection_lower`, `_std`, `_plain`,
  and the same for `k33`), and the same three derived forms of the `C₄` bound
  (`Subgraph.c4_detection_lower`, `_std`, `_plain`). Milestone S6: `Subgraph.Powers` (9), (10) and
  (11) of the notes for every power `k` under the scale conditions `ν^{k−2} ≤ R²` for (9),
  `ν^{k−1} ≤ R²` for (10) and `(1 + a/R)^{k−1} ≤ R²` for (11), with constants depending on `k` and
  explicit tails, on a degree event with `InteractionBound`
  (`Subgraph.re_jInner_resolvent_pow_le_partial`, `Subgraph.jPow_succ_le`, `Subgraph.le_jPow_succ`,
  `Subgraph.sPow_succ_le`), without half powers or the spectral Jensen step, and (9) and (11) for
  the law of copies. Milestone S7, with explicit constants and tails: `Subgraph.Mixed` the first
  bound of (13) for `[B, D_L]`, with the full-list term `3s²8^s(1 + p)(pd)²‖D_L h‖²` that CGZ (4.29)
  brings in place of the notes' (7) (gap g of the plan) beside the notes' proper sublists, absorbed
  in (14) and (15) under `12r²8^r ≤ R²` (`Subgraph.jNormSq_varOp_comm_ordProd_le`),
  `Subgraph.Forests` the rooted-forest families and both estimates of (12)
  (`Subgraph.ForestFamily.sum_levSum_le`, `Subgraph.ForestFamily.sum_jNormSq_copyAvg_pow_le`), with
  S4's admissible families as the case `r = 2` (`Subgraph.AdmFamily.toForest`), and
  `Subgraph.SmoothingD` both bounds of (14) and (15) (`Subgraph.ForestFamily.famLev_smooth_le`,
  `Subgraph.ForestFamily.sum_jNormSq_ordProd_smooth_le`,
  `Subgraph.ForestFamily.famLev_queryErrPow_le`). Milestone S8: `Subgraph.ForestCover` the
  rooted-forest families of the copies through a slot, by the role of the slot among the
  levels (`Subgraph.sum_coverForest_le`); `Subgraph.QueryBoundD` the comparison bound
  `CompBound` for `Υ = (P_C F_C^b)_C` at degree `d` (`Subgraph.compBound_upsilonD`) and the
  closing condition `sup α + ∑ β ≤ K_H n^{−2} D^{−d/(d+2)}` at `R = D^{(d+1)/(d+2)}` with the
  tail `n^{−(11d+8)}` (`Subgraph.queryBoundD_closing`); `Subgraph.ParametersD` the parameters
  at degree `d` (`Subgraph.DegParams`) and the promised bound on any host with
  `M ≥ n^v/(2^v v!)` copies and on the square host (`Subgraph.promised_bound_deg`,
  `Subgraph.promised_square_bound_deg`); `Subgraph.Cycles` and `Subgraph.Heawood` the
  endpoints at `d = 4`, `N^{16/15}/10⁵⁴ ≤ t` for `C₆` (`N ≥ 10²²⁷`) and `N^{17/15}/10⁷⁴ ≤ t`
  for the Heawood graph (`N ≥ 10²⁰⁹`), in the four forms of section 2.3: the promised bipartite
  bound (`Subgraph.c6_unique_bipartite_detection_lower`), all graphs on `Fin N`
  (`Subgraph.c6_detection_lower`), the value oracle with the constant doubled,
  `N^{16/15}/(2·10⁵⁴) ≤ t` (`_std`), and the standard model (`_plain`), and the same for
  `heawood`, with `N^{17/15}/(2·10⁷⁴) ≤ t` for the value oracle; and `Subgraph.General` the
  general theorem, proved on the complete host, `c N^{r(H,d)} ≤ t` for every `H` with
  `InterpHyp H d` on the graphs on `Fin N` with at most one copy (`Subgraph.interpolation_lower`)
  and on all graphs (`Subgraph.interpolation_detection_lower`). G1 (section 7 of the plan):
  `Subgraph.Certificates.Database` the database basis of Bernoulli bits and the moments of the
  database size, `Subgraph.Certificates.Conditioning` the conditioning map and the averaging
  identity, and `Subgraph.Certificates.Search` the certificate search theorem of Gilani and Zhou
  (arXiv 2609.40263v2, Theorem 3.1 and Corollary 3.2: `Subgraph.Certificates.certificate_search`,
  `Subgraph.Certificates.certificate_search_queries`) and the plan's form of it in both oracle
  models (`Subgraph.Certificates.certificate_search_lower`, `_lower_std`). G2:
  `Subgraph.Certificates.Pattern` the hypotheses on a high-girth pattern (`GirthHyp`: bipartite,
  strictly balanced, `1 ≤ h`, degrees at most `Δ`, `(h − 1)Δ < m`, `0 < B ≤ v` and the extension
  condition (1)) and the exponent `γ = girthExpo` of (2), `Subgraph.Certificates.Konig` König's
  theorem for finite bipartite relations, `Subgraph.Certificates.Readout` the post-processed
  verifier read, `Subgraph.Certificates.Uniqueness` the thinning that keeps exactly one
  certificate with probability at least `1/4 − W` and the masked edge finder from a promised
  decider,
  `Subgraph.Certificates.RandomHost` the random host at density `n^{−α}` and a good host
  (`Subgraph.Certificates.eventually_exists_goodHost`), `Subgraph.Certificates.Bicliques` the
  bicliques `K_{r,s}`, and `Subgraph.Certificates.Girth` the bound `c N^{γ − ξ}` for every
  `ξ > 0` (`Subgraph.Certificates.girth_bipLowerBound`, on the square instance
  `girth_square_lower`) and its biclique cases (`biclique_bipLowerBound`,
  `biclique_self_bipLowerBound`, `biclique_K100_7_bipLowerBound`, exponent `65821/42800 − ξ`). G3:
  `Subgraph.Certificates.Deletion` a bipartite graph of girth at least `g` with at least `L` edges
  per vertex, by deleting the short cycles of a random bipartite graph
  (`Subgraph.Certificates.exists_bipGraph_girth`), `Subgraph.Certificates.Densest` a densest set
  `U` of a graph `B`, maximizing `λ = e(U)/(|U| − (2h − 1))`, as a pattern when `λ ≥ 16h²`
  (maximization alone is not enough): `GirthHyp` at `B = 2h − 1` for a bipartite `B` and `h ≥ 1`
  (`Subgraph.Certificates.girthHyp_onFin`), strictly 2-balanced for `h ≥ 2`
  (`Subgraph.Certificates.strictTwoBal_onFin`), connected, and the exponent bound
  `γ ≥ (2h − 1)/(h + 1) − 4h/λ` (`Subgraph.Certificates.girthExpo_onFin_ge`), and
  `Subgraph.Certificates.HighGirth` a fixed bipartite, connected, strictly 2-balanced pattern of
  girth at least `g` with the bound `c N^{2 − ε}`, a public bipartition and at most one copy
  (`Subgraph.Certificates.exists_highGirth_pattern`,
  `Subgraph.Certificates.highGirth_bipLowerBound`).

* **Block transfer** (`QuantumQueryProblems.FourCycle.Subgraph.Blocks`): milestones B0, B1, B2 (with
  A1 folded in), B3, B4a, B4b, B5 and A2 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, the reductions from
  a two-connected block `B` of a pattern `H` to `H` itself, the transfer of lower bounds, a lower
  bound for every two-connected pattern, and through it one for every pattern that is not a forest.
  The graph modules of B0 and B2 import only Mathlib.
  `Blocks.Structure` holds the separation form `Blocks.NoCut` of two-connectivity, layouts of a copy
  (`Blocks.Layout`), block copies (`Blocks.IsBlock`, `Blocks.MostEdges`), the metric argument
  `Blocks.no_escape`, `Blocks.layout_of_block` and the farthest copy `Blocks.exposed_layout`;
  `Blocks.Attachment` the gadget `Blocks.Layout.attach` and the deterministic transfer
  `Blocks.maximum_block_transfer` (`H ⊑ L.attach b G ↔ B ⊑ G` for every input `G`); `Blocks.Labels`
  the labelled gadget `Blocks.Layout.selectBranch` and `Blocks.arbitrary_block_transfer` (every
  labelling sound, at least a `1/|I|^{|I|}` fraction complete); `Blocks.DisjointSum` the
  cancellation `Blocks.disjoint_cancel` (`C ⊕g K ⊑ G ⊕g K ↔ C ⊑ G` for finite `K`). Milestone B1:
  `Blocks.Oracle` turns the deterministic transfer into a query reduction at the same query count
  (`Blocks.maximum_block_detector`, `Blocks.exact_cost`: for a connected `H` on `|V|` vertices, a
  nontrivial `NoCut` block `B ⊑ H` of maximum edge count (`Blocks.MostEdges B H`) and `n |V| ≤ N`,
  `Cost H N t → Cost B n t`, where `Blocks.Cost H N t` says that `t` XOR queries compute `answer H`
  on all graphs on `Fin N` with error at most `1/3`) through a known mask and local graph
  constructions, with the graph finding corollary `Blocks.maximum_block_finding`; `Blocks.Square`
  gives the first end-to-end endpoint, `Blocks.square_block_lower`: for a connected `H` on `h`
  vertices with a four-cycle in which no induced `NoCut` subgraph has more edges than a square, and
  `N ≥ 10²⁰ h`, every `t`-query XOR algorithm computing `answer H` on all graphs on `Fin N` with
  error at most `1/3` has `⌊N/h⌋^{13/12}/10¹² ≤ t`. Milestone B2, with A1 folded in:
  `Blocks.Existence` relates `NoCut` to connectivity after deleting any vertex
  (`Blocks.noCut_iff_connected`) and to minimum degree at least two, `IsBlock` to inclusion
  maximality (`Blocks.isBlock_iff_maximal`), and gives a maximum-edge block and, separately, a
  minimum-order block of every finite graph that is not a forest (`Blocks.exists_blockIn_mostEdges`,
  `Blocks.exists_min_blockIn`); `Blocks.Components` the component of a block, `H ≃ C ⊔ K` and the
  block restricted to it (`Blocks.BlockIn.exists_component`); `Blocks.Room`, which also uses S1 and
  S2, the uniform planting density `θ = (v − 2)/(v − 1)` for every connected pattern of minimum
  degree at least two (`Blocks.overlapHyp_uniform`, with the gap `1/(v − 1)`), the constant
  `Blocks.cB`, and planting and `InteractionBound` at `c_B` (`Blocks.uniform_interactionBound`).
  Milestone B3, for any block: `Blocks.Seeded` compiles bounded-error deciders for seed predicates
  `g ω` on a finite input type, where every seed predicate is false on each negative input of `f`
  and at least a `1/M` fraction of them is true on each positive input, into one decider for `f`
  with `688 s k t` XOR queries, `k = 4M`, `s = ⌊log₂(6k)⌋ + 1` (`Blocks.seeded_cost`), by
  amplification, a uniform mixture and `k` fresh trials; `Blocks.LabelledOracle` applies it to the
  labelled gadget (`Blocks.labelled_cost`, and the connected case of the plan's `FiniteTransfer`,
  `Blocks.connected_finite_transfer`: for a connected `H` and a block copy `e : B.Copy H` of a
  `NoCut` `B` on `|I| ≥ 3` vertices, `Cost H N t → Cost B n (overhead |I| · t)` for `n |V| ≤ N`,
  `overhead b = 688 · rounds b · 4 b^b`). Milestone B4a: `Blocks.ComponentOracle` reduces a pattern
  `H ≃ C ⊔ K` with `K` finite to `C` at the same query count, by appending the fixed `K` to an input
  on `N'` vertices, where `N = N' + |V(K)|` (`Blocks.component_detector`, `Blocks.component_cost`:
  `Cost H N t → Cost C N' t`), and hence a pattern to the component of any of its blocks
  (`Blocks.BlockIn.exists_component_cost`). Milestone B4b: `Blocks.AnyBlock` composes the two, with
  the host of the component padded by isolated vertices before the rest of the pattern is appended:
  for every finite `H` on `|V|` vertices, connected or not, every block `B` of `H`
  (`Blocks.BlockIn B H`), `1 ≤ n` and `n |V| ≤ N`, `Cost H N t → Cost B n (overhead |I| · t)`
  (`Blocks.any_block_cost`, the plan's `Blocks.FiniteTransfer` as `Blocks.finiteTransfer`), and
  `Cost H N t → Cost B n t` for a block of maximum edge count (`Blocks.maximum_any_block_cost`).
  Milestone B5: `Blocks.Transfer` defines `Blocks.LB H r` (some `c > 0` and `N₀` with `c N^r ≤ t`
  for every budget `t` on `N ≥ N₀` vertices) and transfers it from a block for every `r ≥ 0`
  (`Blocks.lower_of_block`: `BlockIn B H → LB B r → LB H r`, with
  `c_H = c/(overhead |I| · (2|V|)^r)` and `N₀ = 2|V| max(1, n₀)` in `Blocks.block_lower`;
  `Blocks.lower_of_maximum_block` without the overhead); `Blocks.Applications` the six rows of the
  plan's table, Ta's `13/12` through any square block
  (`Blocks.square_any_block_lower`: `LB H (13/12)` for every finite `H` with `BlockIn square H`;
  `Blocks.square_any_block_lower_cost`:
  `⌊N/|V|⌋^{13/12}/10¹² ≤ overhead 4 · t` for `N ≥ 10²⁰ |V|`; `Blocks.square_maximum_block_lower`:
  `⌊N/|V|⌋^{13/12}/10¹² ≤ t` for a maximum-edge square, without connectivity), and S5's `11/10` and
  `9/8` through any `K₂,₃` or `K₃,₃` block in the same forms (`Blocks.noCut_completeBipartite`;
  `Blocks.k23_any_block_lower`: `LB H (11/10)` for every finite `H` with `BlockIn K23 H`;
  `Blocks.k23_any_block_lower_cost`: `⌊N/|V|⌋^{11/10}/10¹⁹ ≤ overhead 5 · t` for
  `N ≥ 10¹¹⁰ |V|`; `Blocks.k23_maximum_block_lower` without the overhead; `Blocks.k33_…` with
  `⌊N/|V|⌋^{9/8}/10²¹`, `overhead 6` and `N ≥ 10⁵⁰ |V|`; the floor forms
  `Blocks.block_floor_lower`, `Blocks.maximum_block_floor_lower`), S8's `16/15` and `17/15` through
  any `C₆` or Heawood block in the same forms (`Blocks.noCut_heawood`; `Blocks.c6_any_block_lower`:
  `LB H (16/15)` for every finite `H` with `BlockIn C6 H`; `Blocks.c6_any_block_lower_cost`:
  `⌊N/|V|⌋^{16/15}/10⁵⁴ ≤ overhead 6 · t` for `N ≥ 10²²⁷ |V|`; `Blocks.c6_maximum_block_lower`
  without the overhead; `Blocks.heawood_…` with `⌊N/|V|⌋^{17/15}/10⁷⁴`, `overhead 14` and
  `N ≥ 10²⁰⁹ |V|`), and the general row from S8's general theorem
  (`Blocks.interpolation_of_block`: `BlockIn B H → InterpHyp B d → LB H (expo B d)`, the exponent
  computed in `B`; the plan's `Blocks.GirthTransfer` as `Blocks.girthTransfer`) with the girth
  bridge (`Blocks.interpHyp_iff_girth`: `InterpHyp B d` holds iff `B` is connected, of minimum
  degree at least two and strictly 2-balanced, `1 ≤ d` and `d + 2 ≤ B.girth`;
  `Blocks.interpHyp_girth` at `d = B.girth − 2`; `Blocks.girth_block_lower`: a strictly
  2-balanced block `B` gives `LB H (1 + (1 − θ_B)(g − 2)/(2g))` with `g = B.girth`).
  Milestone A2:
  `Subgraph.Complete` the complete host on `Fin n` (its copy count and the transport of a graph
  detector to a promised host detector, `Host.xorComputes_complete`); `Blocks.Affine` the affine
  comparison map `Φ_C = P_C F_C` (local map of degree one, resolvent of the stars of `V(C)`) on
  every host, its per-copy bounds, and `CompBound` with the closing condition
  (`Blocks.affine_compBound`, `Blocks.affine_promised_bound`); `Blocks.Uniform` the uniform
  parameters on the complete host and the lower bound `c N^{1 + 1/(6(v − 1))} ≤ t` for every
  connected pattern of minimum degree at least two (`Blocks.min_degree_two_lower`) and every
  two-connected pattern on `v ≥ 3` vertices (`Blocks.two_connected_lower`,
  `Blocks.two_connected_lower_cost`), the exponent of A1's `Blocks.expo_uniform`. The end of A2:
  `Blocks.Cyclic` puts it in `LB` form with `Blocks.uniformExp b = 1 + 1/(6(b − 1))`
  (`Blocks.two_connected_uniform_lower`, `Blocks.min_degree_two_uniform_lower`), transfers it
  through any block by B5 (`Blocks.block_uniform_lower`: `BlockIn B H → LB H (uniformExp |I|)`), and
  applies it at a block of minimum order: `Blocks.cyclic_lower` (every finite `H` that is not a
  forest has a block on `Fin b` with no block of `H` on fewer vertices, and `LB H (uniformExp b)`),
  the plan's `Blocks.Target H` for every finite `H` (`Blocks.target`), `Blocks.cyclic_lower_card`
  (`LB H (uniformExp |V|)`) and the corollary `Blocks.cyclic_superlinear_lower`
  (`¬ H.IsAcyclic → ∃ ε > 0, LB H (1 + ε)`), with no hypothesis beyond the graph.

* **The critical planting density** (`four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`), milestone E0:
  `Subgraph.Critical` the planting parameter `Subgraph.thetaP`, the largest
  `(v − v(J))/(m − |J|)` over the nonempty proper edge sets `J`, with `0 < θ_P < 1` for a
  connected pattern of minimum degree two (`Subgraph.thetaP_pos`, `Subgraph.thetaP_lt_one`), the
  weak half of `OverlapHyp` at `θ_P` (`Subgraph.weakOverlap_thetaP`), `θ_P ≤ θ` under
  `OverlapHyp H θ` (`Subgraph.thetaP_le_of_overlapHyp`) and `θ_P = (v − 2)/(m − 1)` for 2-balanced
  patterns (`Subgraph.thetaP_eq_of_balanced`); the weight `w(J) = v(J) − θ|J|`, the critical sets
  (`Subgraph.Critical`: `w(P) = w(H)` at `θ_P`), `w(J) ≥ w(H)` (`Subgraph.weight_edgeFinset_le`),
  the failure of the strict half of `OverlapHyp` exactly at the critical sets with at least two
  edges (`Subgraph.overlapHyp_thetaP_iff`), the positive critical gap
  (`Subgraph.criticalGap_pos`, `Subgraph.weight_add_criticalGap_le`) and the cap
  `Subgraph.Lstar = 2^m`; the hypotheses `Subgraph.EndpointHyp H d` of the interpolation theorem at
  the critical density, with `EndpointHyp B (g(B) − 2)` for every block
  (`Subgraph.Blocks.BlockIn.endpointHyp`); and two squares sharing an edge
  (`Subgraph.squaresSharingEdge`), with `θ_P = 2/3`, exactly the two squares and the whole pattern
  critical among the edge sets with at least two edges (checked by kernel evaluation), and the
  exponent `13/12` at `d = g − 2 = 2`.
  Milestone E3,
  the non-product interface: `Quadratic.NonProd` a public copy of the library's non-product
  indicator `Nᵢⱼ` (`Quadratic.NonProd`, `Quadratic.nonProdOp`; `Nᵢⱼ` implies
  `CondBern.Interact`, `Quadratic.interact_of_nonProd`) and CGZ Lemma 4.3 for it
  (`Quadratic.lemma_4_3_nonProd`); `Quadratic.Pivot` Lemma 4.6 with the count of `Nᵢⱼ`
  (`Quadratic.lemma_4_6_nonProd`), the hypothesis `Quadratic.PivotBound` (`InteractionBound` with
  that count, `Quadratic.InteractionBound.toPivot`) and the gateways (13), [Ta, (16)] and
  CGZ (4.29) under it; `Subgraph.Pivot` the star and forest hypotheses `Subgraph.StarPivotHyp`,
  `Subgraph.ForestPivotHyp` and their producers (`Subgraph.starPivotHyp_of_pow`,
  `Subgraph.forestPivotHyp_of_pow`), the single-slot estimate `Subgraph.copyAvg_move_pivot` and
  (7) in the form of CGZ (4.29) under `PivotBound`.
  Milestone E1a, the extra forbidden family: `Subgraph.ExtraFamily` holds the extra forbidden
  families `ExtraFamily T H` (nonempty slot sets, none inside a copy of `H`) and the command
  `empty_family`. The laws of `Subgraph.Laws` and the pipeline built on them (the local map, the
  tails under `μ`, the two-slot facts, the smoothing, the query error, the forests, the finder and
  the comparison map of degree `d`) are stated in the namespace `Subgraph.Extra` for such a family
  `Fc`: the negative law forbids the copies and the sets of `Fc`
  (`Subgraph.Extra.mass_pos_negDist_iff`), the planted law of `C` conditions the prior on "`C` is
  the only copy and no set of `Fc` is present" (`Subgraph.Extra.mass_pos_posDist_iff`), the mass
  identity holds on that event (`Subgraph.Extra.posDist_mass_eq`), planting costs the further
  `famErr = ∑_{S ∈ Fc, S ∩ C ≠ ∅} p^{|S ∖ C|}` (`Subgraph.Extra.one_sub_plantErr_le`), and the
  comparison bound and the finding bound carry over (`Subgraph.Extra.compBound_upsilonD`,
  `Subgraph.Extra.promised_finding_bound_of_forall`). The names of S1–S8 are the case `Fc = ∅`,
  with their statements unchanged.
  Milestone E1b, critical copies in the host: `Subgraph.Legal` the graph of an edge set on its
  support (`Subgraph.edgeGraph`), the critical copies (`Subgraph.critCopies`: the copies in the
  host of the critical edge sets of `H`, taken together as slot sets) and the critical count
  `Subgraph.critCount`, the legal event `Subgraph.Legal` of the notes (no copy of `H`, and every
  slot in at most `L_*` present critical copies; `Subgraph.legal_iff`), the cap witnesses
  (`L_* + 1` critical copies through one slot: nonempty, inside no copy, at most `(L_* + 1) m`
  slots) as the extra family `Subgraph.capFamily`, the legal family `Subgraph.legalFamily` of
  minimal illegal supports (legality is avoiding it, `Subgraph.avoids_legalFamily_iff`; each is a
  copy or a cap witness, of at most `(L_* + 1) m` slots), the combined identity
  `Subgraph.avoids_slotCopies_union_capFamily_iff`, and the negative law at the cap witnesses as
  the prior conditioned on legality (`Subgraph.mass_pos_negDist_capFamily_iff`).
  Milestone E4, the completion tails: `Subgraph.EndpointTails` the moment bound for an arbitrary
  family of required sets (`Subgraph.moment_le_of_reqPrefixSum_le`), the partial labellings of an
  edge set (the copies of `Subgraph.edgeGraph P` are their slot sets,
  `Subgraph.mem_slotCopies_edgeGraph_iff`), the roles `(P, e, e')` and their inclusion-maximal
  critical root sets (`Subgraph.rootSet`, `Subgraph.eq_rootSet_of_critical`), the prefix sums of
  the completions of a placement (`Subgraph.prefixSum_completions_le`) and their moments under the
  product law (`Subgraph.prior_moment_compCount_le`), the union bound over placements under the
  negative law with any extra family (`Subgraph.Extra.negDist_probOf_not_compGood_le`), the cap
  bound on the placements through a slot (`Subgraph.card_placementsAt_le`), the partner bound
  `|T_a(y)| ≤ K_T/p` on that event (`Subgraph.card_critPartners_le_of_compGood`), and the partner
  tail for every `y ≤ x` and every slot `a` with `y + a` legal, with failure probability
  `2^{m+v} m² / n^{A+3}` at the moment order `Subgraph.momentOrder (A + v) n`
  (`Subgraph.Extra.negDist_probOf_not_partnersGood_le_pow`, at the cap witnesses
  `Subgraph.negDist_capFamily_probOf_not_partnersGood_le_pow`).
  Milestone E2, planting at the critical density: `Subgraph.EndpointPlant` the overlap count of
  any pattern against any slot set (`Subgraph.sum_slotCopies_meet_le`,
  `Subgraph.sum_slotCopies_cross_le`) and the cost `O(c)` of one crossing type under weak density
  (`Subgraph.overlapTerm_le`, `Subgraph.weakDense_edgeGraph` for the critical patterns at `θ_P`,
  and `O(c n^{−γ})` for a noncritical type with E0's gap, `Subgraph.overlapTerm_le_gap`), the
  safety of filling a copy from a legal input when no critical copy crosses it
  (`Subgraph.critCount_setC_le`, `Subgraph.plantOK_capFamily_of_noCross`), the planting bound
  `μ(G'_C) ≥ 1 − crossErr` for the laws at the cap witnesses (`Subgraph.one_sub_crossErr_le`,
  `Subgraph.crossErr_le`), `μ(G'_C) ≥ 1/2` for `n ≥ 1`, `p ≤ c n^{−θ_P}` and
  `2^{2m+v+1} v^v c ≤ 1` (`Subgraph.half_le_probOf_plantOK_capFamily`), `r_C ≤ 4` when also
  `mp ≤ 1/2` (`Subgraph.rC_le_four_capFamily`), for `H` with an edge and no isolated vertex, and the
  bound `O(c)` on E1a's term `Extra.famErr` at the cap family (`Subgraph.famErr_capFamily_le`,
  `Subgraph.famErr_capFamily_le_of`).
  Milestone E5, the interaction multiplicities: `Subgraph.EndpointPivot` the three-setting event
  `Nᵢⱼ` at the cap witnesses in terms of legality (`Subgraph.nonProd_capFamily_iff`), the occupied
  case (at most `(L_* + 1) m` occupied non-product slots, all in one witness,
  `Subgraph.card_nonProd_occupied_le`), the vacant case through `T_i(z)` and `T_a(z)` at
  `z = x ∖ {i}` with at most `L_* m` choices of `a` (`Subgraph.nonProd_vacant_mem`,
  `Subgraph.card_capSlots_le`, `Subgraph.card_nonProd_vacant_le`), the count
  `#{j ≠ i : Nᵢⱼ(x)} ≤ (L_* + 1) m + (1 + L_* m) κ` on the partner event
  (`Subgraph.card_nonProd_le`), the `PivotBound` instance for the star weights of the law
  conditioned on legality with `p d ≤ 2/5` on E4's partner event
  (`Subgraph.pivotBound_vertWeight_partnersGood`, `Subgraph.pivotBound_vertWeight_partnersGood_pow`)
  and on the good event `Subgraph.PivotGood` (partners and degrees; its failure probability
  `Subgraph.Extra.negDist_probOf_not_pivotGood_le`; `Subgraph.pivotBound_vertWeight_capFamily`,
  `Subgraph.pivotBound_vertWeight_capFamily_pow`), `DegreeBound` on the latter
  (`Subgraph.Extra.degreeBound_vertWeight_pivotGood`), the star and forest pivot hypotheses with an
  extra family (`Subgraph.Extra.StarPivotHyp`, `Subgraph.Extra.ForestPivotHyp`, the single-slot
  estimate `Subgraph.Extra.copyAvg_move_pivot`) and their producers at the cap witnesses
  (`Subgraph.starPivotHyp_partnersGood_pow`, `Subgraph.forestPivotHyp_partnersGood_pow`,
  `Subgraph.starPivotHyp_capFamily_pow`, `Subgraph.forestPivotHyp_capFamily_pow`).
  Milestone E6a, the calculus under the non-product count: `Quadratic.PivotTranslate` the command
  `pivot_translate`, which copies a proof written under `InteractionBound` into the same proof
  under `PivotBound`, the kernel checking each copy, from a checked dictionary (`pivot_map`);
  `Subgraph.EndpointCalculus` the dictionary (the indicator `Aᵢⱼ ↦ Nᵢⱼ`, the hypotheses
  `InteractionBound`, `Extra.StarHyp`, `Extra.ForestHyp` `↦` `PivotBound`, `Extra.StarPivotHyp`,
  `Extra.ForestPivotHyp`, and E3's leaves) and the 33 theorems of S3–S8 on the path to the
  comparison bound of `Υ` translated, ending with `Subgraph.Extra.compBound_upsilonD_pivot` for
  every extra family.
  Milestone E6b, the closing step at the critical planting density: `Subgraph.EndpointClosing`
  the coefficient `Subgraph.betaParEndpoint` (S8's `β` with E5's non-product count) and
  `Subgraph.queryBoundD_closing_endpoint` (S8's closing step at `θ_P` for the laws at the cap
  witnesses: `CompBound` for `Υ` and the closing condition, through
  `Subgraph.Extra.compBound_upsilonD_pivot`, `Subgraph.forestPivotHyp_partnersGood_pow` and
  `Subgraph.rC_le_four_capFamily`), with its form under `Subgraph.EndpointHyp`
  (`Subgraph.EndpointHyp.closing_endpoint`).
  Sub-milestone E6c, the parameters at the critical density: `Subgraph.EndpointParams` the
  structure `Subgraph.DegParamsEndpoint H d κ n` (density `p = κ^{d+2} n^{−θ_P}`; E2's planting
  condition, E5's `pivotConst H (κ^{d+2}) ≤ 2/5`, E4's moment threshold against the critical gap at
  the tail `n^{−A}`, `A = tailExp d`, E4's `2^{m+v} m² ≤ n³`, and the size, degree, scale and tail
  conditions of `DegParamsTheta`, which cannot be used at `θ_P` since it implies the strict
  overlap condition), its consequences (`κ^{d+2} ≤ 1/2`, `m κ^{d+2} ≤ 1/2`, the numerical
  hypotheses of the closing step at `θ_P`, `Subgraph.DegParamsEndpoint.closing_hyps`, the copies of
  the complete and square hosts, E5's forest pivot hypotheses and E2's `r_C ≤ 4` at the
  parameters), and the parameters for all large `n` (`Subgraph.EndpointHyp.exists_degParams`).
  Sub-milestone E6d, the statements: `Subgraph.Endpoint` the interpolation theorem at the critical
  planting density under `Subgraph.EndpointHyp H d`, exponent `expoTheta (thetaP H) d`, at most
  one copy (`Subgraph.interpolation_lower_endpoint`), on all graphs
  (`Subgraph.interpolation_detection_lower_endpoint`) and with a known bipartition
  (`Subgraph.interpolation_bipartite_lower_endpoint`), through the closing step and the promised
  bounds at the parameters (`Subgraph.deg_contract_endpoint`, `Subgraph.promised_bound_endpoint`,
  `Subgraph.promised_square_bound_endpoint`), for the laws at the cap witnesses;
  `Subgraph.Blocks.Endpoint` its block rows: every block `B` gives the exponent
  `1 + (1 − θ_P(B))(g(B) − 2)/(2g(B))` (`Subgraph.Blocks.endpoint_block_lower`), a 2-balanced block
  with ties the exponent `1 + (1 − (b − 2)/(m_B − 1))(g − 2)/(2g)`
  (`Subgraph.Blocks.balanced_block_lower`), and two squares sharing an edge `13/12`
  (`Subgraph.Blocks.two_squares_lower`, and for every pattern with that block,
  `Subgraph.Blocks.two_squares_any_block_lower`).

The four-cycle bounds on all graphs on `Fin N`, or on a promise on them, read the graph through
`Lower.adjRead` on `Sym2 (Fin N)`, or, in the standard model, through `Plain.offRead` on the pairs
of distinct vertices `Plain.OffDiag N`. The bipartite lower bounds read the cross-edge bits
themselves (`x.1`), or, in the `_offDiag` forms, `Plain.offRead` of the graph that
`Lower.liftBip` places on `Fin N`. All decide `Lower.fourCycleAnswer` (`FourCycle/Basic.lean`)
of the graph they read. The subgraph and block bounds read graphs in the same ways (the promised
bipartite forms, `Subgraph.BipLowerBound`, the cross-edge bits of two public parts; the general
theorem and the block rows `Lower.adjRead` of a graph on `Fin N`) and decide `Subgraph.answer H`.
The tests are `FourCycle/Test/Endpoints.lean`,
`FourCycle/Test/QuadraticEndpoints.lean`, `FourCycle/Test/SubgraphStatements.lean`,
`FourCycle/Test/SubgraphLaws.lean`, `FourCycle/Test/SubgraphTails.lean`,
`FourCycle/Test/SubgraphTwoSlot.lean`, `FourCycle/Test/SubgraphQueryBound.lean`,
`FourCycle/Test/SubgraphFinder.lean`, `FourCycle/Test/SubgraphEndpoints.lean`,
`FourCycle/Test/SubgraphPowers.lean`, `FourCycle/Test/SubgraphForests.lean`,
`FourCycle/Test/SubgraphQueryBoundD.lean`,
`FourCycle/Test/EndpointLaws.lean`,
`FourCycle/Test/CertificateSearch.lean`, `FourCycle/Test/CertificateGirth.lean`,
`FourCycle/Test/CertificatePattern.lean`, `FourCycle/Test/BlockEndpoints.lean`,
`FourCycle/Test/BlockExistence.lean`, `FourCycle/Test/BlockComponents.lean`,
`FourCycle/Test/BlockTransfer.lean`, `FourCycle/Test/BlockUniform.lean`,
`FourCycle/Test/BlockCyclic.lean`, `FourCycle/Test/BlockGirth.lean`,
`FourCycle/Test/EndpointCritical.lean`, `FourCycle/Test/EndpointPivot.lean`,
`FourCycle/Test/EndpointLegal.lean`, `FourCycle/Test/EndpointTails.lean`,
`FourCycle/Test/EndpointPlant.lean`,
`FourCycle/Test/EndpointMultiplicities.lean`, `FourCycle/Test/EndpointCalculus.lean`,
`FourCycle/Test/EndpointClosing.lean`,
`FourCycle/Test/EndpointParams.lean`, `FourCycle/Test/Endpoint.lean` and
`FourCycle/Test/Axioms.lean`.
-/
