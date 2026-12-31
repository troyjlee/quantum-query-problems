import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Transfer
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Square

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Block transfer: applications

Milestone B5 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, second part: the rows of the plan's table that
are ready now. That is the first row, the `13/12` exponent of The-Anh Ta's four-cycle bound
(`Quadratic.detection_lower`) through a square block. The rows for `K₂,₃` and `K₃,₃` wait for the
S5 endpoints, and those for `C₆`, the Heawood graph and the general girth form wait for S8.

**The source** (`square_cost_lower`, `square_lower`). `answer square` is the four-cycle answer
(`answer_square`), so `Quadratic.detection_lower` reads: for `n ≥ 10²⁰`, every budget `t` for the
square on `n` vertices has `n^{13/12}/10¹² ≤ t`; hence `LB square (13/12)` with `c = 10⁻¹²` and
`N₀ = 10²⁰`.

**Any square block** (`square_any_block_lower`, `square_any_block_lower_cost`). For every finite
pattern `H` on `h` vertices with a square block (`BlockIn square H`: a copy of the four-cycle that
is a maximal `NoCut` subgraph, so induced), connected or not and whatever its other blocks:
`LB H (13/12)` (by `lower_of_block`), and explicitly, keeping the floor and the source denominator
to the last step as the plan asks, `⌊N/h⌋^{13/12}/10¹² ≤ overhead 4 · t` for every budget `t` for
`H` on `N ≥ 10²⁰ h` vertices, with `overhead 4 = 688 · 13 · 1024` (B3's overhead for a block on
four vertices).

**A maximum-edge square** (`square_maximum_block_lower`). If moreover no induced `NoCut` subgraph
of `H` has more edges than a square (`MostEdges square H`), the exact reduction gives
`⌊N/h⌋^{13/12}/10¹² ≤ t` with no overhead, for `N ≥ 10²⁰ h`. This is B1's `square_block_lower`
without the hypothesis that `H` is connected.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open QuantumQueryComplexity
open scoped SimpleGraph

variable {V : Type}

/-- **Ta's bound for the square, as a budget bound**: for `n ≥ 10²⁰`, every attainable XOR
budget `t` for `answer square` on the graphs on `Fin n` with error at most `1/3` has
`n^{13/12}/10¹² ≤ t`. -/
theorem square_cost_lower {n t : ℕ} (hn : 10 ^ 20 ≤ n) (ht : Cost square n t) :
    (n : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t := by
  obtain ⟨W, _, _, A, hA⟩ := ht
  refine Quadratic.detection_lower hn A t fun G => ?_
  have h := hA G
  rw [answer_square] at h
  exact h

/-- **`LB square (13/12)`**, with `c = 10⁻¹²` and `N₀ = 10²⁰`. -/
theorem square_lower : LB square ((13 : ℝ) / 12) :=
  ⟨1 / 10 ^ 12, by positivity, 10 ^ 20, fun _ _ hn ht => by
    rw [one_div_mul_eq_div]
    exact square_cost_lower hn ht⟩

/-- **The `13/12` exponent for every pattern with a square block**: `LB H (13/12)` for every
finite `H` with `BlockIn square H`, connected or not, with no hypothesis on its other blocks. -/
theorem square_any_block_lower [Fintype V] (H : SimpleGraph V) (hB : BlockIn square H) :
    LB H ((13 : ℝ) / 12) :=
  lower_of_block hB (by norm_num) square_lower

/-- **The `13/12` bound for every pattern with a square block, explicitly.** For a finite `H` on
`h` vertices with `BlockIn square H` and `N ≥ 10²⁰ h`, every attainable XOR budget `t` for
`answer H` on the graphs on `Fin N` with error at most `1/3` has
`⌊N/h⌋^{13/12}/10¹² ≤ overhead 4 · t`. -/
theorem square_any_block_lower_cost [Fintype V] (H : SimpleGraph V) (hB : BlockIn square H)
    {N t : ℕ} (hN : 10 ^ 20 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ overhead 4 * t := by
  have hn : 10 ^ 20 ≤ N / Fintype.card V := (Nat.le_div_iff_mul_le hB.card_pos).2 hN
  have h := square_cost_lower hn
    (any_block_cost hB (le_trans (by norm_num) hn) (Nat.div_mul_le_self _ _) ht)
  push_cast at h
  exact h

/-- **The `13/12` bound for a maximum-edge square, without connectivity.** For a finite `H` on
`h` vertices with a four-cycle, in which no induced `NoCut` subgraph has more edges than a square
(`MostEdges square H`), and `N ≥ 10²⁰ h`: every attainable XOR budget `t` for `answer H` on the
graphs on `Fin N` with error at most `1/3` has `⌊N/h⌋^{13/12}/10¹² ≤ t`. -/
theorem square_maximum_block_lower [Fintype V] (H : SimpleGraph V) (hex : HasFourCycle H)
    (hm : MostEdges square H) {N t : ℕ} (hN : 10 ^ 20 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t := by
  have hB : BlockIn square H :=
    blockIn_of_mostEdges (by simp) square_no_cut ((contains_square_iff H).2 hex) hm
  have hn : 10 ^ 20 ≤ N / Fintype.card V := (Nat.le_div_iff_mul_le hB.card_pos).2 hN
  exact square_cost_lower hn
    (maximum_any_block_cost hB hm (le_trans (by norm_num) hn) (Nat.div_mul_le_self _ _) ht)

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
