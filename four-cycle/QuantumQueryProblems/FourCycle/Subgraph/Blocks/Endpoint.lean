import QuantumQueryProblems.FourCycle.Subgraph.Endpoint

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The block bounds at the critical planting density

Sub-milestone E6d of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`, second part: the rows of
section 1 of the plan for blocks, from the interpolation theorem at the critical planting density
(`Subgraph.Endpoint`) and the block transfer (`lower_of_block`, `Blocks.Transfer`). Additive: no
existing declaration changes.

**Every block.** A block `B` of a pattern `H` (`BlockIn B H`) satisfies `EndpointHyp B (g(B) − 2)`
(milestone E0, `BlockIn.endpointHyp`), so the unrestricted theorem at `θ_P`
(`interpolation_detection_lower_endpoint`) gives `LB B r` with
`r = expoTheta (thetaP B) (g − 2) = 1 + (1 − θ_P(B))(g − 2)/(2g)` (`expoTheta_girth_sub_two`), and
the block transfer carries it to `H` (`endpoint_block_lower`), as `girth_block_lower_uniform`
does at the uniform density `θ = (b − 2)/(b − 1)`. Since `θ_P(B) ≤ (b − 2)/(b − 1)`
(`thetaP_le_uniformTheta`), the exponent at `θ_P` is at least the uniform one. The working notes
`cyclic-patterns.tex` state this exponent for a connected pattern of minimum degree two (p. 1 and
(7) on the page `powers`), which every block is; the passage from a block to the whole pattern is
the block transfer (`block-transfer.tex`, `lower_of_block`). The best bound over the blocks is
this bound at a maximizing block, so no separate statement is needed.

**2-balanced blocks** (`balanced_block_lower`). When `B` is 2-balanced with ties allowed
(`(b − 2)(|J| − 1) ≤ (m_B − 1)(v(J) − 2)` for every proper `J` with at least two edges),
`θ_P(B) = (b − 2)/(m_B − 1)` (`thetaP_eq_of_balanced`), and the exponent is
`1 + (1 − (b − 2)/(m_B − 1))(g − 2)/(2g)`: the exponent of `girth_block_lower` (which asks for
strict 2-balance) with its hypothesis weakened to ties.

**Two squares sharing an edge** (`two_squares_lower`). `squaresSharingEdge` satisfies
`EndpointHyp` at `d = g − 2 = 2` (`endpointHyp_squaresSharingEdge`) and has `θ_P = 2/3`
(`thetaP_squaresSharingEdge`), so the exponent is `1 + (1/3) · 2/8 = 13/12`
(`expoTheta_thetaP_squaresSharingEdge`). The overlap condition fails at `θ_P` for this pattern
(`not_overlapHyp_thetaP_squaresSharingEdge`: the two squares are critical), so the theorem at `θ`
(`Subgraph.GeneralTheta`) does not reach `13/12`; the uniform density `θ = 4/5` gives only
`1 + (1/5) · 2/8 = 21/20`. `two_squares_any_block_lower` is the same exponent for every pattern of
which the two squares are a block.

**The statements.**
* `endpointHyp_lower`: `EndpointHyp B d → LB B (expoTheta (thetaP B) d)` (the theorem at `θ_P` as
  `LB`), and `endpoint_of_block`, its transfer through a block;
* `endpoint_block_lower`: every block `B` of `H` gives `LB H (1 + (1 − θ_P(B))(g − 2)/(2g))`;
* `balanced_block_lower`: for a 2-balanced block (ties allowed),
  `LB H (1 + (1 − (b − 2)/(m_B − 1))(g − 2)/(2g))`;
* `two_squares_lower`: `LB squaresSharingEdge (13/12)`, and `two_squares_any_block_lower`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open QuantumQueryComplexity SimpleGraph

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I}
  [Fintype I] [DecidableEq I] [DecidableRel B.Adj]

/-- **The theorem at the critical planting density as `LB`**: for a finite `B` with
`EndpointHyp B d`, the unrestricted corollary `interpolation_detection_lower_endpoint` is
`LB B (expoTheta (thetaP B) d)`. -/
theorem endpointHyp_lower {d : ℕ} (hH : EndpointHyp B d) : LB B (expoTheta (thetaP B) d) := by
  obtain ⟨c, hc, N₀, h⟩ := interpolation_detection_lower_endpoint B hH
  refine ⟨c, hc, N₀, fun N t hN ht => ?_⟩
  obtain ⟨W, _, _, A, hA⟩ := ht
  exact h hN A t hA

/-- **The theorem at `θ_P` through any block**: for finite `V` and `I`,
`BlockIn B H → EndpointHyp B d → LB H (expoTheta (thetaP B) d)`, the exponent computed in `B`. -/
theorem endpoint_of_block [Fintype V] (hB : BlockIn B H) {d : ℕ} (hH : EndpointHyp B d) :
    LB H (expoTheta (thetaP B) d) :=
  lower_of_block hB (le_trans zero_le_one hH.one_le_expoTheta) (endpointHyp_lower hH)

/-- **Every block at the critical planting density**: for finite `V`, a block `B` of `H`
(`BlockIn B H`) with girth `g = g(B)` gives `LB H (1 + (1 − θ_P(B))(g − 2)/(2g))`. -/
theorem endpoint_block_lower [Fintype V] (hB : BlockIn B H) :
    LB H (1 + (1 - thetaP B) * ((B.girth : ℝ) - 2) / (2 * B.girth)) := by
  rw [← expoTheta_girth_sub_two (hB.2.1.not_isAcyclic hB.1)]
  exact endpoint_of_block hB hB.endpointHyp

/-- **2-balanced blocks, ties allowed**: for finite `V`, a block `B` of `H` on `b = |I|` vertices
with `m_B` edges and girth `g` that is 2-balanced (`(b − 2)(|J| − 1) ≤ (m_B − 1)(v(J) − 2)` for
every proper edge set `J` with at least two edges) gives
`LB H (1 + (1 − (b − 2)/(m_B − 1))(g − 2)/(2g))`. -/
theorem balanced_block_lower [Fintype V] (hB : BlockIn B H)
    (hb : ∀ J ⊂ B.edgeFinset, 2 ≤ J.card →
      ((Fintype.card I : ℝ) - 2) * ((J.card : ℝ) - 1)
        ≤ ((B.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) :
    LB H (1 + (1 - ((Fintype.card I : ℝ) - 2) / ((B.edgeFinset.card : ℝ) - 1)) *
      ((B.girth : ℝ) - 2) / (2 * B.girth)) := by
  rw [← thetaP_eq_of_balanced (by have := hB.endpointHyp.three_le_card_edgeFinset; omega) hb]
  exact endpoint_block_lower hB

/-- **Two squares sharing an edge: `13/12`**. -/
theorem two_squares_lower : LB squaresSharingEdge ((13 : ℝ) / 12) := by
  have h := endpointHyp_lower endpointHyp_squaresSharingEdge
  rwa [show expoTheta (thetaP squaresSharingEdge) 2 = 13 / 12 by
    rw [thetaP_squaresSharingEdge]; norm_num [expoTheta]] at h

/-- **The `13/12` exponent for every pattern of which the two squares are a block**: `LB H (13/12)`
for every finite `H` with `BlockIn squaresSharingEdge H`, with no hypothesis on its other
blocks. -/
theorem two_squares_any_block_lower [Fintype V] (hB : BlockIn squaresSharingEdge H) :
    LB H ((13 : ℝ) / 12) :=
  lower_of_block hB (by norm_num) two_squares_lower

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
