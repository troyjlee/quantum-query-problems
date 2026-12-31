import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Transfer
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Square
import QuantumQueryProblems.FourCycle.Subgraph.Main
import QuantumQueryProblems.FourCycle.Subgraph.Cycles
import QuantumQueryProblems.FourCycle.Subgraph.Heawood
import QuantumQueryProblems.FourCycle.Subgraph.General
import Mathlib.Combinatorics.SimpleGraph.Girth

set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Block transfer: applications

Milestone B5 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, second part: the six rows of the plan's table.
They are the `13/12` exponent of The-Anh Ta's four-cycle bound (`Quadratic.detection_lower`) through
a square block; S5's `11/10` for `K₂,₃` and `9/8` for `K₃,₃` (`Subgraph.k23_detection_lower`,
`Subgraph.k33_detection_lower`) through a `K₂,₃` or a `K₃,₃` block; S8's `16/15` for `C₆` and
`17/15` for the Heawood graph (`Subgraph.c6_detection_lower`, `Subgraph.heawood_detection_lower`)
through a `C₆` or a Heawood block; and the general row, S8's `interpolation_detection_lower` through
every block `B` with `InterpHyp B d`, at the exponent `expo B d` computed in `B`, with the girth
bridge that gives its sharp form at `d = g(B) − 2`.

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

**The floor forms** (`block_floor_lower`, `maximum_block_floor_lower`). The explicit corollaries
share one step, written once for the later rows. Given `BlockIn B H` for finite `V` and `I`, a
source bound `f n ≤ t` for every budget `t` for `B` on `n ≥ n₀` vertices, with `n₀ ≥ 1`, gives
`f ⌊N/|V|⌋ ≤ overhead |I| · t` for every budget `t` for `H` on `N ≥ n₀ |V|` vertices
(`any_block_cost` at `n = ⌊N/|V|⌋`, which satisfies `n₀ ≤ n` and `n |V| ≤ N`). Given `BlockIn B H`
and moreover `MostEdges B H` (a block of maximum edge count), it gives `f ⌊N/|V|⌋ ≤ t`
(`maximum_any_block_cost`). `MostEdges B H` alone is not enough: the single-vertex pattern
satisfies `MostEdges B H` for every `B` (no induced subgraph of it has an edge), and its answer
is `true` on every host with a vertex, so zero queries decide it. The square forms above were
proved before these and do the same step inline.

**`K₂,₃` and `K₃,₃` blocks** (`noCut_completeBipartite`, `k23_…`, `k33_…`). A complete bipartite
graph with at least two vertices on each side has no cut: if every edge leaving `U` starts in a set
`Z` of at most one vertex and `i ∈ U ∖ Z`, then every neighbour of `i`, so all of the other side,
is in `U`; that side has a vertex outside `Z`, whose neighbours, all of the side of `i`, are in
`U`. So `K₂,₃` (5 vertices, 6 edges) and `K₃,₃` (6 vertices, 9 edges) are `NoCut` and can be
blocks; `BlockIn K23 H` asks for a copy of `K₂,₃` that is a maximal `NoCut` subgraph (so induced).
S5's endpoints give the rows in the five forms of the square row, for every finite `H` on `h`
vertices, connected or not, with the floor and S5's denominator kept to the last step:

* `K₂,₃` (`k23_cost_lower`, `k23_lower`, `k23_any_block_lower`, `k23_any_block_lower_cost`,
  `k23_maximum_block_lower`): the source `n^{11/10}/10¹⁹ ≤ t` for `n ≥ 10¹¹⁰`; `LB K23 (11/10)`
  with `c = 10⁻¹⁹` and `N₀ = 10¹¹⁰`; `LB H (11/10)` for every `H` with `BlockIn K23 H`; for
  `N ≥ 10¹¹⁰ h`, `⌊N/h⌋^{11/10}/10¹⁹ ≤ overhead 5 · t` through any `K₂,₃` block and
  `⌊N/h⌋^{11/10}/10¹⁹ ≤ t` through a maximum-edge one.
* `K₃,₃` (`k33_…`, the same five names): the source `n^{9/8}/10²¹ ≤ t` for `n ≥ 10⁵⁰`;
  `LB K33 (9/8)` with `c = 10⁻²¹` and `N₀ = 10⁵⁰`; `LB H (9/8)` for every `H` with
  `BlockIn K33 H`; for `N ≥ 10⁵⁰ h`, `⌊N/h⌋^{9/8}/10²¹ ≤ overhead 6 · t` through any `K₃,₃` block
  and `⌊N/h⌋^{9/8}/10²¹ ≤ t` through a maximum-edge one.

B3's overheads are `overhead 5 = 688 · 17 · 12500` and `overhead 6 = 688 · 21 · 186624`. The
maximum-edge forms take `K23 ⊑ H` (resp. `K33 ⊑ H`) and `MostEdges K23 H` (no induced `NoCut`
subgraph of `H` has more edges), from which `BlockIn` follows (`blockIn_of_mostEdges`).

**`C₆` and Heawood blocks** (`noCut_heawood`, `c6_…`, `heawood_…`). `C₆ = cycleGraph 6` has no
cut (B2's `noCut_cycleGraph`), and neither has the Heawood graph: `heawoodHamiltonian` is a
Hamiltonian cycle of it, a bijective homomorphism from `cycleGraph 14`, and `NoCut` passes along
bijective homomorphisms (`NoCut.of_bijective`; the extra edges do not matter). So both can be
blocks; `BlockIn C6 H` asks for a copy of `C₆` that is a maximal `NoCut` subgraph (so induced:
no chord). As B5 notes, `BlockIn` is supplied explicitly, so the transfer needs no lemma that
strict 2-balance gives two-connectivity. S8's endpoints give the rows in the five forms of the
square row, for every finite `H` on `h` vertices, connected or not, with the floor and S8's
denominator kept to the last step:

* `C₆` (`c6_cost_lower`, `c6_lower`, `c6_any_block_lower`, `c6_any_block_lower_cost`,
  `c6_maximum_block_lower`): the source `n^{16/15}/10⁵⁴ ≤ t` for `n ≥ 10²²⁷`; `LB C6 (16/15)`
  with `c = 10⁻⁵⁴` and `N₀ = 10²²⁷`; `LB H (16/15)` for every `H` with `BlockIn C6 H`; for
  `N ≥ 10²²⁷ h`, `⌊N/h⌋^{16/15}/10⁵⁴ ≤ overhead 6 · t` through any `C₆` block and
  `⌊N/h⌋^{16/15}/10⁵⁴ ≤ t` through a maximum-edge one.
* the Heawood graph (`heawood_…`, the same five names): the source `n^{17/15}/10⁷⁴ ≤ t` for
  `n ≥ 10²⁰⁹`; `LB heawood (17/15)` with `c = 10⁻⁷⁴` and `N₀ = 10²⁰⁹`; `LB H (17/15)` for every
  `H` with `BlockIn heawood H`; for `N ≥ 10²⁰⁹ h`, `⌊N/h⌋^{17/15}/10⁷⁴ ≤ overhead 14 · t` through
  any Heawood block and `⌊N/h⌋^{17/15}/10⁷⁴ ≤ t` through a maximum-edge one.

`C₆` has six vertices, like `K₃,₃`, so its overhead is `overhead 6`; the Heawood graph has
fourteen, and `overhead 14 = 688 · 58 · 4 · 14¹⁴ ≈ 1.8 · 10²¹`. The maximum-edge forms take
`C6 ⊑ H` (resp. `heawood ⊑ H`) and `MostEdges`, from which `BlockIn` follows.

**The general row** (`interpHyp_lower`, `interpolation_of_block`, `GirthTransfer`,
`girthTransfer`). For a finite `B` with `InterpHyp B d`, S8's `interpolation_detection_lower` (the
general theorem restricted to deciders that are correct on all graphs on `Fin n`, so with no
promise) is `LB B (expo B d)` (`interpHyp_lower`), with existential constants. Since
`expo B d ≥ 1` (`InterpHyp.one_le_expo`), B5 transfers it: `BlockIn B H → InterpHyp B d →
LB H (expo B d)` for every finite `H` (`interpolation_of_block`). The exponent
`expo B d = 1 + (1 − θ_B) d/(2(d + 2))`, `θ_B = (|I| − 2)/(m_B − 1)`, is computed entirely in `B`,
and `InterpHyp B d` is a hypothesis on `B` alone: `H` may have shorter cycles, denser parts and
cut vertices. For every finite `B` and `H` this is section 3's `GirthTransfer B H`
(`girthTransfer`).

**The girth bridge** (`acyclic_of_card_lt_girth`, `acyclic_of_add_two_le_girth`,
`add_two_le_girth_of_acyclic`, `interpHyp_iff_girth`, `interpHyp_girth`, `expo_girth_sub_two`,
`girth_block_lower`). The field `acyclic` of `InterpHyp B d` (every set of at most `d + 1` edges
of `B` spans a forest) is the girth condition `d + 2 ≤ g(B)`, with Mathlib's `B.girth`, the length
of a shortest cycle (`0` for a forest). A cycle in the graph of a set `J` of edges of `B` has
distinct edges (`Walk.IsCycle.edges_nodup`), all in `J`, so its length is at most `|J|`; it is
also a cycle of `B` (`Walk.IsCycle.mapLe`), so `g(B)` is at most its length
(`Walk.IsCycle.girth_le_length`). Hence `|J| < g(B)` makes `J` a forest
(`acyclic_of_card_lt_girth`), and `d + 2 ≤ g(B)` gives the field (`acyclic_of_add_two_le_girth`).
Conversely, if `B` has a cycle, the edges of a shortest one are `g(B)` distinct edges that do not
span a forest, so the field forces `d + 2 ≤ g(B)` (`add_two_le_girth_of_acyclic`). So
`InterpHyp B d` holds exactly when `B` is connected, of minimum degree at least two and strictly
2-balanced, `1 ≤ d` and `d + 2 ≤ g(B)` (`interpHyp_iff_girth`): the largest degree is
`d = g(B) − 2`. For a `NoCut` `B` on at least three vertices, which has a cycle (B2's
`NoCut.not_isAcyclic`), so `g(B) ≥ 3` (`three_le_girth`) and `d = g(B) − 2 ≥ 1`, strict
2-balance is the only further hypothesis: it gives `InterpHyp B (g(B) − 2)` (`interpHyp_girth`).
At `d = g − 2`, `d/(2(d + 2)) = (g − 2)/(2g)`, so the exponent is section 1's
`1 + (1 − θ_B)(g − 2)/(2g)` (`expo_girth_sub_two`, for every `B` with a cycle), and through any
block (`girth_block_lower`): `BlockIn B H` and strict 2-balance of `B` give
`LB H (1 + (1 − θ_B)(g(B) − 2)/(2 g(B)))`. No larger degree is allowed, and no smaller one gives
more, as `expo B d` increases with `d` when `θ_B < 1` (`expo_le_expo_girth`).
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

/-! ## The floor forms of the transfer -/

variable {I : Type} {H : SimpleGraph V} {B : SimpleGraph I}

/-- **The floor form of the transfer through any block.** For finite `V` and `I`, a block `B` of
`H`, `n₀ ≥ 1` and a source bound `f n ≤ t` for every budget `t` for `B` on `n ≥ n₀` vertices:
every budget `t` for `H` on `N ≥ n₀ |V|` vertices satisfies `f ⌊N/|V|⌋ ≤ overhead |I| · t`. -/
theorem block_floor_lower [Fintype V] [Fintype I] (hB : BlockIn B H) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {f : ℕ → ℝ} (hsrc : ∀ ⦃n t : ℕ⦄, n₀ ≤ n → Cost B n t → f n ≤ t)
    {N t : ℕ} (hN : n₀ * Fintype.card V ≤ N) (ht : Cost H N t) :
    f (N / Fintype.card V) ≤ overhead (Fintype.card I) * t := by
  have hn : n₀ ≤ N / Fintype.card V := (Nat.le_div_iff_mul_le hB.card_pos).2 hN
  have h := hsrc hn (any_block_cost hB (le_trans hn₀ hn) (Nat.div_mul_le_self _ _) ht)
  push_cast at h
  exact h

/-- **The floor form of the transfer through a maximum-edge block** (no overhead). For finite
`V`, a block `B` of `H` with `MostEdges B H`, `n₀ ≥ 1` and a source bound `f n ≤ t` for every
budget `t` for `B` on `n ≥ n₀` vertices: every budget `t` for `H` on `N ≥ n₀ |V|` vertices
satisfies `f ⌊N/|V|⌋ ≤ t`. -/
theorem maximum_block_floor_lower [Fintype V] (hB : BlockIn B H) (hm : MostEdges B H) {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) {f : ℕ → ℝ} (hsrc : ∀ ⦃n t : ℕ⦄, n₀ ≤ n → Cost B n t → f n ≤ t)
    {N t : ℕ} (hN : n₀ * Fintype.card V ≤ N) (ht : Cost H N t) :
    f (N / Fintype.card V) ≤ t := by
  have hn : n₀ ≤ N / Fintype.card V := (Nat.le_div_iff_mul_le hB.card_pos).2 hN
  exact hsrc hn (maximum_any_block_cost hB hm (le_trans hn₀ hn) (Nat.div_mul_le_self _ _) ht)

/-! ## Complete bipartite blocks -/

/-- **A complete bipartite graph with at least two vertices on each side has no cut.** If every
edge leaving `U` starts in a set `Z` of at most one vertex and `i ∈ U ∖ Z`, the other side of `i`
lies in `U`; it has a vertex outside `Z`, which brings in the side of `i`. -/
theorem noCut_completeBipartite {α β : Type} [Nontrivial α] [Nontrivial β] :
    NoCut (completeBipartiteGraph α β) := by
  intro U Z hZ hU i hi hiz
  have spread : ∀ x y, (completeBipartiteGraph α β).Adj x y → x ∈ U → x ∉ Z → y ∈ U :=
    fun x y hxy hx hxz => by_contra fun hy => hxz (hU hxy hx hy)
  have hα : ∃ a : α, (Sum.inl a : α ⊕ β) ∉ Z := by
    obtain ⟨c, d, hcd⟩ := exists_pair_ne α
    by_cases hc : (Sum.inl c : α ⊕ β) ∈ Z
    · exact ⟨d, fun hd => hcd (Sum.inl_injective (hZ hc hd))⟩
    · exact ⟨c, hc⟩
  have hβ : ∃ b : β, (Sum.inr b : α ⊕ β) ∉ Z := by
    obtain ⟨c, d, hcd⟩ := exists_pair_ne β
    by_cases hc : (Sum.inr c : α ⊕ β) ∈ Z
    · exact ⟨d, fun hd => hcd (Sum.inr_injective (hZ hc hd))⟩
    · exact ⟨c, hc⟩
  intro j
  rcases i with a | b <;> rcases j with a' | b'
  · obtain ⟨b, hb⟩ := hβ
    exact spread _ _ (by simp) (spread _ _ (by simp) hi hiz) hb
  · exact spread _ _ (by simp) hi hiz
  · exact spread _ _ (by simp) hi hiz
  · obtain ⟨a, ha⟩ := hα
    exact spread _ _ (by simp) (spread _ _ (by simp) hi hiz) ha

/-! ## The `11/10` row: `K₂,₃` -/

/-- **S5's bound for `K₂,₃`, as a budget bound**: for `n ≥ 10¹¹⁰`, every attainable XOR budget `t`
for `answer K23` on the graphs on `Fin n` with error at most `1/3` has `n^{11/10}/10¹⁹ ≤ t`. -/
theorem k23_cost_lower {n t : ℕ} (hn : 10 ^ 110 ≤ n) (ht : Cost K23 n t) :
    (n : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t := by
  obtain ⟨W, _, _, A, hA⟩ := ht
  exact k23_detection_lower hn A t hA

/-- **`LB K23 (11/10)`**, with `c = 10⁻¹⁹` and `N₀ = 10¹¹⁰`. -/
theorem k23_lower : LB K23 ((11 : ℝ) / 10) :=
  ⟨1 / 10 ^ 19, by positivity, 10 ^ 110, fun _ _ hn ht => by
    rw [one_div_mul_eq_div]
    exact k23_cost_lower hn ht⟩

/-- **The `11/10` exponent for every pattern with a `K₂,₃` block**: `LB H (11/10)` for every
finite `H` with `BlockIn K23 H`, connected or not, with no hypothesis on its other blocks. -/
theorem k23_any_block_lower [Fintype V] (H : SimpleGraph V) (hB : BlockIn K23 H) :
    LB H ((11 : ℝ) / 10) :=
  lower_of_block hB (by norm_num) k23_lower

/-- **The `11/10` bound for every pattern with a `K₂,₃` block, explicitly.** For a finite `H` on
`h` vertices with `BlockIn K23 H` and `N ≥ 10¹¹⁰ h`, every attainable XOR budget `t` for
`answer H` on the graphs on `Fin N` with error at most `1/3` has
`⌊N/h⌋^{11/10}/10¹⁹ ≤ overhead 5 · t`. -/
theorem k23_any_block_lower_cost [Fintype V] (H : SimpleGraph V) (hB : BlockIn K23 H)
    {N t : ℕ} (hN : 10 ^ 110 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ overhead 5 * t := by
  have h := block_floor_lower (f := fun n : ℕ => (n : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19) hB
    (by norm_num) (fun _ _ hn ht => k23_cost_lower hn ht) hN ht
  rwa [card_K23] at h

/-- **The `11/10` bound for a maximum-edge `K₂,₃`, without connectivity.** For a finite `H` on
`h` vertices containing `K₂,₃`, in which no induced `NoCut` subgraph has more edges than `K₂,₃`
(`MostEdges K23 H`), and `N ≥ 10¹¹⁰ h`: every attainable XOR budget `t` for `answer H` on the
graphs on `Fin N` with error at most `1/3` has `⌊N/h⌋^{11/10}/10¹⁹ ≤ t`. -/
theorem k23_maximum_block_lower [Fintype V] (H : SimpleGraph V) (hex : K23 ⊑ H)
    (hm : MostEdges K23 H) {N t : ℕ} (hN : 10 ^ 110 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  maximum_block_floor_lower (f := fun n : ℕ => (n : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19)
    (blockIn_of_mostEdges (by simp) noCut_completeBipartite hex hm) hm (by norm_num)
    (fun _ _ hn ht => k23_cost_lower hn ht) hN ht

/-! ## The `9/8` row: `K₃,₃` -/

/-- **S5's bound for `K₃,₃`, as a budget bound**: for `n ≥ 10⁵⁰`, every attainable XOR budget `t`
for `answer K33` on the graphs on `Fin n` with error at most `1/3` has `n^{9/8}/10²¹ ≤ t`. -/
theorem k33_cost_lower {n t : ℕ} (hn : 10 ^ 50 ≤ n) (ht : Cost K33 n t) :
    (n : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t := by
  obtain ⟨W, _, _, A, hA⟩ := ht
  exact k33_detection_lower hn A t hA

/-- **`LB K33 (9/8)`**, with `c = 10⁻²¹` and `N₀ = 10⁵⁰`. -/
theorem k33_lower : LB K33 ((9 : ℝ) / 8) :=
  ⟨1 / 10 ^ 21, by positivity, 10 ^ 50, fun _ _ hn ht => by
    rw [one_div_mul_eq_div]
    exact k33_cost_lower hn ht⟩

/-- **The `9/8` exponent for every pattern with a `K₃,₃` block**: `LB H (9/8)` for every finite
`H` with `BlockIn K33 H`, connected or not, with no hypothesis on its other blocks. -/
theorem k33_any_block_lower [Fintype V] (H : SimpleGraph V) (hB : BlockIn K33 H) :
    LB H ((9 : ℝ) / 8) :=
  lower_of_block hB (by norm_num) k33_lower

/-- **The `9/8` bound for every pattern with a `K₃,₃` block, explicitly.** For a finite `H` on
`h` vertices with `BlockIn K33 H` and `N ≥ 10⁵⁰ h`, every attainable XOR budget `t` for
`answer H` on the graphs on `Fin N` with error at most `1/3` has
`⌊N/h⌋^{9/8}/10²¹ ≤ overhead 6 · t`. -/
theorem k33_any_block_lower_cost [Fintype V] (H : SimpleGraph V) (hB : BlockIn K33 H)
    {N t : ℕ} (hN : 10 ^ 50 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ overhead 6 * t := by
  have h := block_floor_lower (f := fun n : ℕ => (n : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21) hB
    (by norm_num) (fun _ _ hn ht => k33_cost_lower hn ht) hN ht
  rwa [card_K33] at h

/-- **The `9/8` bound for a maximum-edge `K₃,₃`, without connectivity.** For a finite `H` on `h`
vertices containing `K₃,₃`, in which no induced `NoCut` subgraph has more edges than `K₃,₃`
(`MostEdges K33 H`), and `N ≥ 10⁵⁰ h`: every attainable XOR budget `t` for `answer H` on the
graphs on `Fin N` with error at most `1/3` has `⌊N/h⌋^{9/8}/10²¹ ≤ t`. -/
theorem k33_maximum_block_lower [Fintype V] (H : SimpleGraph V) (hex : K33 ⊑ H)
    (hm : MostEdges K33 H) {N t : ℕ} (hN : 10 ^ 50 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  maximum_block_floor_lower (f := fun n : ℕ => (n : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21)
    (blockIn_of_mostEdges (by simp) noCut_completeBipartite hex hm) hm (by norm_num)
    (fun _ _ hn ht => k33_cost_lower hn ht) hN ht

/-! ## The `16/15` row: `C₆` -/

/-- **S8's bound for `C₆`, as a budget bound**: for `n ≥ 10²²⁷`, every attainable XOR budget `t`
for `answer C6` on the graphs on `Fin n` with error at most `1/3` has `n^{16/15}/10⁵⁴ ≤ t`. -/
theorem c6_cost_lower {n t : ℕ} (hn : 10 ^ 227 ≤ n) (ht : Cost C6 n t) :
    (n : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t := by
  obtain ⟨W, _, _, A, hA⟩ := ht
  exact c6_detection_lower hn A t hA

/-- **`LB C6 (16/15)`**, with `c = 10⁻⁵⁴` and `N₀ = 10²²⁷`. -/
theorem c6_lower : LB C6 ((16 : ℝ) / 15) :=
  ⟨1 / 10 ^ 54, by positivity, 10 ^ 227, fun _ _ hn ht => by
    rw [one_div_mul_eq_div]
    exact c6_cost_lower hn ht⟩

/-- **The `16/15` exponent for every pattern with a `C₆` block**: `LB H (16/15)` for every finite
`H` with `BlockIn C6 H`, connected or not, with no hypothesis on its other blocks. -/
theorem c6_any_block_lower [Fintype V] (H : SimpleGraph V) (hB : BlockIn C6 H) :
    LB H ((16 : ℝ) / 15) :=
  lower_of_block hB (by norm_num) c6_lower

/-- **The `16/15` bound for every pattern with a `C₆` block, explicitly.** For a finite `H` on `h`
vertices with `BlockIn C6 H` and `N ≥ 10²²⁷ h`, every attainable XOR budget `t` for `answer H` on
the graphs on `Fin N` with error at most `1/3` has `⌊N/h⌋^{16/15}/10⁵⁴ ≤ overhead 6 · t`. -/
theorem c6_any_block_lower_cost [Fintype V] (H : SimpleGraph V) (hB : BlockIn C6 H)
    {N t : ℕ} (hN : 10 ^ 227 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ overhead 6 * t := by
  have h := block_floor_lower (f := fun n : ℕ => (n : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54) hB
    (by norm_num) (fun _ _ hn ht => c6_cost_lower hn ht) hN ht
  rwa [card_C6] at h

/-- **The `16/15` bound for a maximum-edge `C₆`, without connectivity.** For a finite `H` on `h`
vertices containing `C₆`, in which no induced `NoCut` subgraph has more edges than `C₆`
(`MostEdges C6 H`), and `N ≥ 10²²⁷ h`: every attainable XOR budget `t` for `answer H` on the
graphs on `Fin N` with error at most `1/3` has `⌊N/h⌋^{16/15}/10⁵⁴ ≤ t`. -/
theorem c6_maximum_block_lower [Fintype V] (H : SimpleGraph V) (hex : C6 ⊑ H)
    (hm : MostEdges C6 H) {N t : ℕ} (hN : 10 ^ 227 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  maximum_block_floor_lower (f := fun n : ℕ => (n : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54)
    (blockIn_of_mostEdges (by simp) (noCut_cycleGraph 6) hex hm) hm (by norm_num)
    (fun _ _ hn ht => c6_cost_lower hn ht) hN ht

/-! ## The `17/15` row: the Heawood graph -/

/-- **A Hamiltonian cycle of the Heawood graph**: the point `4j` and the line `4j` of the Fano
plane at the positions `2j` and `2j + 1` (`j < 7`). Consecutive positions are adjacent: the line
`4j` contains the points `4j` and `4j + 4` (`4j − 4j = 0` and `4j − (4j + 4) = 3` in `ZMod 7`),
and the last position, the line `3`, contains the first, the point `0`. -/
def heawoodHamiltonian (k : Fin 14) : ZMod 7 ⊕ ZMod 7 :=
  if k.val % 2 = 0 then Sum.inl (4 * (k.val / 2 : ℕ)) else Sum.inr (4 * (k.val / 2 : ℕ))

/-- The Hamiltonian cycle as a homomorphism from `cycleGraph 14`. -/
def heawoodHamiltonianHom : SimpleGraph.cycleGraph 14 →g heawood :=
  ⟨heawoodHamiltonian, fun {a b} h => by revert a b; decide⟩

/-- The Hamiltonian cycle visits every vertex once. -/
theorem heawoodHamiltonian_bijective : Function.Bijective heawoodHamiltonian := by
  decide

/-- **The Heawood graph has no cut**: a bijective homomorphism from the `NoCut` graph
`cycleGraph 14` (B2's `noCut_cycleGraph`), its Hamiltonian cycle. -/
theorem noCut_heawood : NoCut heawood :=
  (noCut_cycleGraph 14).of_bijective heawoodHamiltonianHom heawoodHamiltonian_bijective

/-- **S8's bound for the Heawood graph, as a budget bound**: for `n ≥ 10²⁰⁹`, every attainable XOR
budget `t` for `answer heawood` on the graphs on `Fin n` with error at most `1/3` has
`n^{17/15}/10⁷⁴ ≤ t`. -/
theorem heawood_cost_lower {n t : ℕ} (hn : 10 ^ 209 ≤ n) (ht : Cost heawood n t) :
    (n : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t := by
  obtain ⟨W, _, _, A, hA⟩ := ht
  exact heawood_detection_lower hn A t hA

/-- **`LB heawood (17/15)`**, with `c = 10⁻⁷⁴` and `N₀ = 10²⁰⁹`. -/
theorem heawood_lower : LB heawood ((17 : ℝ) / 15) :=
  ⟨1 / 10 ^ 74, by positivity, 10 ^ 209, fun _ _ hn ht => by
    rw [one_div_mul_eq_div]
    exact heawood_cost_lower hn ht⟩

/-- **The `17/15` exponent for every pattern with a Heawood block**: `LB H (17/15)` for every
finite `H` with `BlockIn heawood H`, connected or not, with no hypothesis on its other blocks. -/
theorem heawood_any_block_lower [Fintype V] (H : SimpleGraph V) (hB : BlockIn heawood H) :
    LB H ((17 : ℝ) / 15) :=
  lower_of_block hB (by norm_num) heawood_lower

/-- **The `17/15` bound for every pattern with a Heawood block, explicitly.** For a finite `H` on
`h` vertices with `BlockIn heawood H` and `N ≥ 10²⁰⁹ h`, every attainable XOR budget `t` for
`answer H` on the graphs on `Fin N` with error at most `1/3` has
`⌊N/h⌋^{17/15}/10⁷⁴ ≤ overhead 14 · t`. -/
theorem heawood_any_block_lower_cost [Fintype V] (H : SimpleGraph V) (hB : BlockIn heawood H)
    {N t : ℕ} (hN : 10 ^ 209 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ overhead 14 * t := by
  have h := block_floor_lower (f := fun n : ℕ => (n : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74) hB
    (by norm_num) (fun _ _ hn ht => heawood_cost_lower hn ht) hN ht
  rwa [card_heawood_verts] at h

/-- **The `17/15` bound for a maximum-edge Heawood graph, without connectivity.** For a finite `H`
on `h` vertices containing the Heawood graph, in which no induced `NoCut` subgraph has more edges
than the Heawood graph (`MostEdges heawood H`), and `N ≥ 10²⁰⁹ h`: every attainable XOR budget `t`
for `answer H` on the graphs on `Fin N` with error at most `1/3` has
`⌊N/h⌋^{17/15}/10⁷⁴ ≤ t`. -/
theorem heawood_maximum_block_lower [Fintype V] (H : SimpleGraph V) (hex : heawood ⊑ H)
    (hm : MostEdges heawood H) {N t : ℕ} (hN : 10 ^ 209 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t :=
  maximum_block_floor_lower (f := fun n : ℕ => (n : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74)
    (blockIn_of_mostEdges (by rw [Nat.card_eq_fintype_card, card_heawood_verts]; norm_num)
      noCut_heawood hex hm) hm (by norm_num)
    (fun _ _ hn ht => heawood_cost_lower hn ht) hN ht

/-! ## The general row: `expo B d` through any block -/

section General

variable [Fintype I] [DecidableEq I] [DecidableRel B.Adj]

/-- **S8's general theorem as `LB`**: for a finite `B` with `InterpHyp B d`, the unrestricted
corollary `interpolation_detection_lower` (deciders correct on all graphs on `Fin n`) is
`LB B (expo B d)`. -/
theorem interpHyp_lower {d : ℕ} (hH : InterpHyp B d) : LB B (expo B d) := by
  obtain ⟨c, hc, N₀, h⟩ := interpolation_detection_lower B hH
  refine ⟨c, hc, N₀, fun N t hN ht => ?_⟩
  obtain ⟨W, _, _, A, hA⟩ := ht
  exact h hN A t hA

/-- **The general row**: for finite `V` and `I`, `BlockIn B H → InterpHyp B d → LB H (expo B d)`,
the exponent computed entirely in `B`. -/
theorem interpolation_of_block [Fintype V] (hB : BlockIn B H) {d : ℕ} (hH : InterpHyp B d) :
    LB H (expo B d) :=
  lower_of_block hB (le_trans zero_le_one hH.one_le_expo) (interpHyp_lower hH)

/-- **The plan's `GirthTransfer`** (section 3): every block `B` of `H` with `InterpHyp B d`
transfers the exponent `expo B d` to `H`. -/
def GirthTransfer (B : SimpleGraph I) [DecidableRel B.Adj] (H : SimpleGraph V) : Prop :=
  BlockIn B H → ∀ d, InterpHyp B d → LB H (expo B d)

/-- **`GirthTransfer B H`** holds for all finite `B` and `H`. -/
theorem girthTransfer [Fintype V] : GirthTransfer B H :=
  fun hB _ hH => interpolation_of_block hB hH

end General

/-! ## The girth bridge -/

section Girth

open SimpleGraph

variable [Fintype I] [DecidableEq I] [DecidableRel B.Adj]

/-- **Fewer edges than the girth span a forest.** A cycle in the graph of a set `J` of edges of `B`
has distinct edges, all in `J`, so its length is at most `|J|`; it is a cycle of `B`, so the girth
is at most its length. Hence `|J| < g(B)` leaves no cycle. No hypothesis on `B` is needed: for a
forest the girth is `0`. -/
theorem acyclic_of_card_lt_girth {J : Finset (Sym2 I)} (hJ : J ⊆ B.edgeFinset)
    (h : J.card < B.girth) : (SimpleGraph.fromEdgeSet (J : Set (Sym2 I))).IsAcyclic := by
  intro u c hc
  have hle : SimpleGraph.fromEdgeSet (J : Set (Sym2 I)) ≤ B := by
    intro a b hab
    rw [fromEdgeSet_adj] at hab
    exact B.mem_edgeFinset.1 (hJ hab.1)
  have hlen : c.length ≤ J.card := by
    rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hc.edges_nodup]
    apply Finset.card_le_card
    intro e he
    have := c.edges_subset_edgeSet (List.mem_toFinset.1 he)
    rw [edgeSet_fromEdgeSet] at this
    exact this.1
  have := (hc.mapLe hle).girth_le_length
  rw [Walk.length_mapLe] at this
  omega

/-- **The girth bridge**: `d + 2 ≤ g(B)` gives the field `acyclic` of `InterpHyp B d`, every set of
at most `d + 1` edges of `B` spans a forest. -/
theorem acyclic_of_add_two_le_girth {d : ℕ} (h : d + 2 ≤ B.girth) :
    ∀ J ⊆ B.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 I))).IsAcyclic :=
  fun _ hJ hc => acyclic_of_card_lt_girth hJ (by omega)

/-- **The converse**: if `B` has a cycle and every set of at most `d + 1` edges of `B` spans a
forest, then `d + 2 ≤ g(B)`: the `g(B)` edges of a shortest cycle are distinct and span the
cycle. -/
theorem add_two_le_girth_of_acyclic {d : ℕ} (hB : ¬ B.IsAcyclic)
    (h : ∀ J ⊆ B.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 I))).IsAcyclic) : d + 2 ≤ B.girth := by
  obtain ⟨u, c, hc, hg⟩ := exists_girth_eq_length.2 hB
  set J : Finset (Sym2 I) := c.edges.toFinset with hJdef
  have hJsub : J ⊆ B.edgeFinset := fun e he =>
    B.mem_edgeFinset.2 (c.edges_subset_edgeSet (List.mem_toFinset.1 he))
  have hJcard : J.card = c.length := by
    rw [hJdef, List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  by_contra hlt
  have hac := h J hJsub (by omega)
  have hmem : ∀ e ∈ c.edges, e ∈ (SimpleGraph.fromEdgeSet (J : Set (Sym2 I))).edgeSet := by
    intro e he
    rw [edgeSet_fromEdgeSet]
    exact ⟨Finset.mem_coe.2 (List.mem_toFinset.2 he),
      B.not_isDiag_of_mem_edgeSet (c.edges_subset_edgeSet he)⟩
  exact hac _ (hc.transfer hmem)

/-- **`InterpHyp` through the girth**: `InterpHyp B d` holds exactly when `B` is connected, of
minimum degree at least two and strictly 2-balanced, `1 ≤ d`, and `d + 2 ≤ g(B)`. -/
theorem interpHyp_iff_girth {d : ℕ} :
    InterpHyp B d ↔ B.Connected ∧ (∀ u, 2 ≤ B.degree u) ∧
      (∀ J ⊂ B.edgeFinset, 2 ≤ J.card →
        ((Fintype.card I : ℝ) - 2) * ((J.card : ℝ) - 1)
          < ((B.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) ∧
      1 ≤ d ∧ d + 2 ≤ B.girth := by
  constructor
  · intro hH
    exact ⟨hH.connected, hH.two_le_degree, hH.strict2bal, hH.one_le,
      add_two_le_girth_of_acyclic hH.not_isAcyclic hH.acyclic⟩
  · rintro ⟨hc, hdeg, hs, hd, hg⟩
    exact ⟨hc, hdeg, hs, hd, acyclic_of_add_two_le_girth hg⟩

/-- **The sharp girth specialization**: a `NoCut` `B` on at least three vertices that is strictly
2-balanced satisfies `InterpHyp B (g(B) − 2)`. It has a cycle, so `g(B) ≥ 3` and `g(B) − 2 ≥ 1`;
it is connected and of minimum degree at least two. -/
theorem interpHyp_girth (hb : NoCut B) (h3 : 3 ≤ Fintype.card I)
    (hs : ∀ J ⊂ B.edgeFinset, 2 ≤ J.card →
      ((Fintype.card I : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((B.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) :
    InterpHyp B (B.girth - 2) := by
  have h3' : 3 ≤ Nat.card I := by rwa [Nat.card_eq_fintype_card]
  have hg := three_le_girth (hb.not_isAcyclic h3')
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  exact interpHyp_iff_girth.2 ⟨hb.connected, hb.two_le_degree h3, hs, by omega, by omega⟩

omit [DecidableEq I] in
/-- **The exponent at `d = g − 2`** is section 1's formula `1 + (1 − θ_B)(g − 2)/(2g)`, with
`θ_B = (|I| − 2)/(m_B − 1)` and `g = g(B)`, for every `B` with a cycle. -/
theorem expo_girth_sub_two (hB : ¬ B.IsAcyclic) :
    expo B (B.girth - 2) = 1 + (1 - ((Fintype.card I : ℝ) - 2) / ((B.edgeFinset.card : ℝ) - 1)) *
      ((B.girth : ℝ) - 2) / (2 * B.girth) := by
  have hg := three_le_girth hB
  unfold expo
  rw [Nat.cast_sub (by omega : 2 ≤ B.girth), Nat.cast_ofNat, sub_add_cancel]

/-- **`d = g − 2` is the best degree**: under `InterpHyp B d`, `d ≤ g(B) − 2` and
`expo B d ≤ expo B (g(B) − 2)`, as `θ_B < 1`. -/
theorem expo_le_expo_girth {d : ℕ} (hH : InterpHyp B d) : expo B d ≤ expo B (B.girth - 2) := by
  have hd : d ≤ B.girth - 2 := by
    have := (interpHyp_iff_girth.1 hH).2.2.2.2
    omega
  have h1 : 0 < 1 - thetaS B := by linarith [hH.thetaS_lt_one]
  have hde : (d : ℝ) ≤ ((B.girth - 2 : ℕ) : ℝ) := by exact_mod_cast hd
  have key : (d : ℝ) / (2 * (d + 2)) ≤ ((B.girth - 2 : ℕ) : ℝ) / (2 * ((B.girth - 2 : ℕ) + 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [expo_eq_thetaS, expo_eq_thetaS, mul_div_assoc, mul_div_assoc]
  have := mul_le_mul_of_nonneg_left key h1.le
  linarith

/-- **The girth form through any block**: for finite `V` and `I`, a block `B` of `H` that is
strictly 2-balanced gives `LB H (1 + (1 − θ_B)(g − 2)/(2g))`, with `θ_B = (|I| − 2)/(m_B − 1)`
and `g = g(B)`. -/
theorem girth_block_lower [Fintype V] (hB : BlockIn B H)
    (hs : ∀ J ⊂ B.edgeFinset, 2 ≤ J.card →
      ((Fintype.card I : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((B.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)) :
    LB H (1 + (1 - ((Fintype.card I : ℝ) - 2) / ((B.edgeFinset.card : ℝ) - 1)) *
      ((B.girth : ℝ) - 2) / (2 * B.girth)) := by
  have h3 : 3 ≤ Fintype.card I := by rw [← Nat.card_eq_fintype_card]; exact hB.1
  rw [← expo_girth_sub_two (hB.2.1.not_isAcyclic hB.1)]
  exact interpolation_of_block hB (interpHyp_girth hB.2.1 h3 hs)

end Girth

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
