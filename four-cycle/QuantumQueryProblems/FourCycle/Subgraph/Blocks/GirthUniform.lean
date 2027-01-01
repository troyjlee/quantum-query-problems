import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Applications
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Room
import QuantumQueryProblems.FourCycle.Subgraph.GeneralTheta

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The uniform block bound for every girth

For a block `B` of `H` on `b` vertices with girth `g`, `Q(H; N) = Ω(N^{1 + (g − 2)/(2g(b − 1))})`
(`girth_block_lower_uniform`): the exponent (7) of the working notes `cyclic-patterns.tex` (page
`powers`) at the uniform density and `d = g − 2`, carried to `H` by the block transfer. The
uniform planting exponent `θ = (b − 2)/(b − 1)` satisfies the overlap condition for every
connected graph of minimum degree at least two (`overlapHyp_uniform`), so the general
interpolation theorem at planting
exponent `θ` (`Subgraph.GeneralTheta`) applies to `B` at `d = g − 2`, and the block transfer
(`lower_of_block`) carries the bound to `H`. At `g = 3` this is `block_uniform_lower`'s exponent.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open QuantumQueryComplexity SimpleGraph

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I}
  [Fintype I] [DecidableEq I] [DecidableRel B.Adj]

/-- **The hypotheses of the general theorem** for a `NoCut` graph on at least three vertices at
the uniform planting exponent and degree `g − 2`. -/
theorem interpHypTheta_uniform (hb : NoCut B) (h3 : 3 ≤ Fintype.card I) :
    InterpHypTheta B (B.girth - 2) (uniformTheta (Fintype.card I)) := by
  have h3' : 3 ≤ Nat.card I := by rwa [Nat.card_eq_fintype_card]
  have hg := three_le_girth (hb.not_isAcyclic h3')
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  exact {
    connected := hb.connected
    two_le_degree := hb.two_le_degree h3
    overlap := overlapHyp_uniform hb.connected (hb.two_le_degree h3)
    pos := uniformTheta_pos h3
    lt_one := uniformTheta_lt_one (by omega)
    one_le := by omega
    acyclic := acyclic_of_add_two_le_girth (by omega) }

/-- The exponent at `θ = (b − 2)/(b − 1)` and `d = g − 2` is `1 + (g − 2)/(2g(b − 1))`. -/
theorem expoTheta_uniform_girth {b g : ℕ} (hb : 3 ≤ b) (hg : 3 ≤ g) :
    expoTheta (uniformTheta b) (g - 2) = 1 + ((g : ℝ) - 2) / (2 * g * ((b : ℝ) - 1)) := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hg' : (3 : ℝ) ≤ g := by exact_mod_cast hg
  unfold expoTheta uniformTheta
  rw [Nat.cast_sub (by omega : 2 ≤ g), Nat.cast_ofNat, sub_add_cancel]
  have h1 : (b : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (g : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- **The uniform block bound**: for finite `V`, a block `B` of `H` (`BlockIn B H`) on `b`
vertices with girth `g` gives `LB H (1 + (g − 2)/(2g(b − 1)))`, the exponent (7) of the working
notes (`cyclic-patterns.tex`, page `powers`) at the uniform density `θ = (b − 2)/(b − 1)` and
`d = g − 2`, carried to `H` by the block transfer. -/
theorem girth_block_lower_uniform [Fintype V] (hB : BlockIn B H) :
    LB H (1 + ((B.girth : ℝ) - 2) / (2 * B.girth * ((Fintype.card I : ℝ) - 1))) := by
  have h3 : 3 ≤ Fintype.card I := by rw [← Nat.card_eq_fintype_card]; exact hB.1
  have hg := three_le_girth (hB.2.1.not_isAcyclic hB.1)
  have hT := interpHypTheta_uniform hB.2.1 h3
  rw [← expoTheta_uniform_girth h3 hg]
  refine lower_of_block hB (le_trans zero_le_one hT.one_le_expo) ?_
  obtain ⟨c, hc, N₀, h⟩ := interpolation_detection_lower_theta B hT
  refine ⟨c, hc, N₀, fun N t hN ht => ?_⟩
  obtain ⟨W, _, _, A, hA⟩ := ht
  exact h hN A t hA

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
