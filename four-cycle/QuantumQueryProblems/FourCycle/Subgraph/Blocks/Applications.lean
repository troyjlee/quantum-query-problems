import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Transfer
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Square
import QuantumQueryProblems.FourCycle.Subgraph.Main

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Block transfer: applications

Milestone B5 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, second part: the rows of the plan's table that
are ready now. These are the first three rows: the `13/12` exponent of The-Anh Ta's four-cycle bound
(`Quadratic.detection_lower`) through a square block, and S5's `11/10` for `K₂,₃` and `9/8` for
`K₃,₃` (`Subgraph.k23_detection_lower`, `Subgraph.k33_detection_lower`) through a `K₂,₃` or a
`K₃,₃` block. The rows for `C₆`, the Heawood graph and the general girth form wait for S8.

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
share one step, written once for the later rows: a source bound `f n ≤ t` for every budget `t` for
`B` on `n ≥ n₀` vertices, with `n₀ ≥ 1`, gives `f ⌊N/|V|⌋ ≤ overhead |I| · t` for every budget `t`
for `H` on `N ≥ n₀ |V|` vertices (`any_block_cost` at `n = ⌊N/|V|⌋`, which satisfies `n₀ ≤ n` and
`n |V| ≤ N`), and `f ⌊N/|V|⌋ ≤ t` for a block of maximum edge count (`maximum_any_block_cost`).
The square forms above were proved before these and do the same step inline.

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

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
