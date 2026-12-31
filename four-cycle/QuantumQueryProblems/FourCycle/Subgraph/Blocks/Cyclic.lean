import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Transfer
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Uniform

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Block transfer: every cyclic pattern (the end of A2)

The end of step 4 of milestone A2 of `four-cycle/BLOCK_TRANSFER_PLAN.md` (section 5) and the
targets of its section 3. A2's uniform bound for two-connected patterns
(`two_connected_lower_cost`) is transferred to every finite pattern through any of its blocks by
B5 (`lower_of_block`), and applied at a block of minimum order, which B2 supplies
(`exists_min_blockIn`).

**The exponent** (`uniformExp b = 1 + 1/(6(b − 1))`, the plan's `uniformExp`, A1's
`expo_uniform` at `d = 1`, `uniformExp_eq`). It exceeds `1` for `b ≥ 2` (`one_lt_uniformExp`)
and decreases in `b` (`uniformExp_le_uniformExp`), so the smallest block gives the largest
exponent. `LB.mono` lowers the exponent of an `LB` bound.

**The statements.**
* `two_connected_uniform_lower`: `LB B (uniformExp |I|)` for every `NoCut` pattern `B` on
  `|I| ≥ 3` vertices (A2's `two_connected_lower_cost` in `LB` form), and
  `min_degree_two_uniform_lower`, the same for every connected pattern of minimum degree two
  (A2's `min_degree_two_lower`). The minimum-degree-two form does not go through B5's block
  hypothesis: a block is `NoCut`, and a connected pattern of minimum degree two with a cut vertex
  is not. It is kept for the pattern itself, and is also the case of `cyclic_lower_card` for such
  patterns, which are not forests (checked in `Test/BlockCyclic.lean`). When such a pattern is an
  entire component of a larger one, B4a's component simulation (`component_cost`) still carries
  its bound over (two squares sharing a vertex beside an isolated vertex: `37/36`).
* `block_uniform_lower` (the plan's direct form): `BlockIn B H → LB H (uniformExp |I|)` for
  finite `V` and `I`, with `c_H = c/(overhead |I| · (2|V|)^r)` and `N₀ = 2|V| max(1, n₀)` from the
  constants `c, n₀` of A2 (B5's `block_lower`).
* `cyclic_lower`: for every finite `H` that is not a forest, a block `B` of `H` on `Fin b` such
  that no block of `H`, on any vertex type, has fewer than `b` vertices, and `LB H (uniformExp b)`.
  So `b` is the **minimum order** of a block of `H`, as in the table of section 1.
* `target`: the plan's `Target H` for every finite `H`.
* `cyclic_lower_card`: `LB H (uniformExp |V|)` for every finite `H` that is not a forest (a block
  has at most `|V|` vertices, `BlockIn.card_le`); `cyclic_superlinear_lower`: the plan's
  corollary `¬ H.IsAcyclic → ∃ ε > 0, LB H (1 + ε)`, which does not mention blocks.

None of them has a hypothesis on a two-connected lower bound, a seed, a host, a comparison map
or a moment estimate: their only hypotheses are on the graphs.

**Interpreting `b` and checking the bounds** (used by the regression rows of section 6 in
`Test/BlockCyclic.lean`).
* A two-connected pattern on at least three vertices is its own block (`NoCut.blockIn_self`), and
  every block of it has all its vertices (`NoCut.card_eq_of_blockIn`), so `HasSize H b ↔ b = |V|`
  (`NoCut.hasSize_iff`): there `cyclic_lower` has `b = |V|`, the exponent of A2.
* A block on three vertices is a triangle (`noCut_fin_three`), so `HasSize H 3` holds exactly when
  some triangle of `H` is a block (`hasSize_three_iff`).
* Every pattern has an attainable budget on every size (`exists_cost`, from the library's
  `xorQueryCounts_nonempty`: the read `adjRead` determines the graph), so an `LB` bound applies to
  the query complexity `xorQQueryOn` itself (`LB.le_xorQQueryOn`), and is not vacuous; and the
  complete graph on `Fin N` is a yes instance once `|V| ≤ N` (`answer_top`), the empty graph a no
  instance for a pattern with an edge (`answer_bot`).
* A forest has no block (B2's `exists_hasSize_iff`), so for it `Target H` holds because its
  hypothesis fails: no minimum over the empty family is taken.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open QuantumQueryComplexity SimpleGraph
open scoped SimpleGraph

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I}

/-! ## The uniform exponent -/

/-- **The uniform exponent** of a block on `b` vertices, `1 + 1/(6(b − 1))` (the plan's
`uniformExp`). -/
noncomputable def uniformExp (b : ℕ) : ℝ := 1 + 1 / (6 * ((b : ℝ) - 1))

/-- **The plan's `Target`** (section 3): a pattern that is not a forest has a block of minimum
order `b`, and detecting it needs `Ω(N^{1 + 1/(6(b − 1))})` queries. -/
def Target (H : SimpleGraph V) : Prop :=
  ¬ H.IsAcyclic → ∃ b, HasSize H b ∧ (∀ a, HasSize H a → b ≤ a) ∧ LB H (uniformExp b)

/-- The exponent is A1's `expo_uniform` at `d = 1`. -/
theorem uniformExp_eq {b : ℕ} (hb : 2 ≤ b) :
    uniformExp b = 1 + (1 - uniformTheta b) * 1 / (2 * (1 + 2)) :=
  (expo_uniform hb).symm

theorem one_lt_uniformExp {b : ℕ} (hb : 2 ≤ b) : 1 < uniformExp b := by
  unfold uniformExp
  have h1 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have : (0 : ℝ) < 1 / (6 * ((b : ℝ) - 1)) := one_div_pos.2 (by linarith)
  linarith

theorem uniformExp_nonneg {b : ℕ} (hb : 2 ≤ b) : 0 ≤ uniformExp b :=
  zero_le_one.trans (one_lt_uniformExp hb).le

/-- **A smaller block, a larger exponent.** -/
theorem uniformExp_le_uniformExp {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    uniformExp b ≤ uniformExp a := by
  unfold uniformExp
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have : 1 / (6 * ((b : ℝ) - 1)) ≤ 1 / (6 * ((a : ℝ) - 1)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

/-! ## Lower bounds -/

/-- **A smaller exponent**: `LB H r → r' ≤ r → LB H r'` (with `N₀` raised to at least `1`, so that
`N^{r'} ≤ N^r`). -/
theorem LB.mono {r r' : ℝ} (h : LB H r) (hr : r' ≤ r) : LB H r' := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  refine ⟨c, hc, max N₀ 1, fun N t hN' ht => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right N₀ 1).trans hN'
  have hpow : (N : ℝ) ^ r' ≤ (N : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le hN1 hr
  exact (mul_le_mul_of_nonneg_left hpow hc.le).trans (hN ((le_max_left N₀ 1).trans hN') ht)

/-- **Every pattern has a budget on every size**: some `t` XOR queries decide `answer H` on all
graphs on `Fin N` with error at most `1/3` (the library's `xorQueryCounts_nonempty`, since
`adjRead` determines the graph). -/
theorem exists_cost (H : SimpleGraph V) (N : ℕ) : ∃ t, Cost H N t := by
  refine xorQueryCounts_nonempty (fun G G' h => ?_) (by norm_num)
  have hGG : G = G' := by
    ext u v
    have := congrFun h s(u, v)
    simpa [Lower.adjRead] using this
  rw [hGG]

/-- **An `LB` bound is a bound on the query complexity**: since a budget exists on every size
(`exists_cost`), the least one, `xorQQueryOn`, satisfies the bound. -/
theorem LB.le_xorQQueryOn {r : ℝ} (h : LB H r) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ r ≤ xorQQueryOn (Lower.adjRead (N := N)) (answer H) (1 / 3) := by
  obtain ⟨c, hc, N₀, hN⟩ := h
  exact ⟨c, hc, N₀, fun N hN' => hN hN' (Nat.sInf_mem (exists_cost H N))⟩

/-- **A yes instance**: the complete graph on `Fin N` contains `H` once `|V| ≤ N`. -/
theorem answer_top [Fintype V] {N : ℕ} (hN : Fintype.card V ≤ N) :
    answer H (⊤ : SimpleGraph (Fin N)) = true := by
  rw [answer_eq_true_iff]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hN : Fintype.card V ≤
    Fintype.card (Fin N))
  exact (IsContained.of_le le_top).trans (isContained_top_iff.2 ⟨f⟩)

/-- **A no instance**: the empty graph contains no pattern with an edge. -/
theorem answer_bot {u v : V} (huv : H.Adj u v) (N : ℕ) :
    answer H (⊥ : SimpleGraph (Fin N)) = false := by
  cases h : answer H (⊥ : SimpleGraph (Fin N))
  · rfl
  · obtain ⟨c⟩ := (answer_eq_true_iff H _).1 h
    exact (c.toHom.map_adj huv).elim

/-! ## The order of a block -/

/-- **A block has at most `|V|` vertices**: its copy is injective. -/
theorem BlockIn.card_le [Finite V] (h : BlockIn B H) : Nat.card I ≤ Nat.card V := by
  obtain ⟨-, -, c, -⟩ := h
  exact Nat.card_le_card_of_injective c c.injective

theorem HasSize.le_card [Finite V] {b : ℕ} (h : HasSize H b) : b ≤ Nat.card V := by
  obtain ⟨B, hB⟩ := h
  simpa using hB.card_le

/-- **A two-connected pattern is its own block.** -/
theorem NoCut.blockIn_self [Finite V] (hH : NoCut H) (h3 : 3 ≤ Nat.card V) : BlockIn H H :=
  ⟨h3, hH, Copy.id H, fun S _ _ => card_arcs_induce_le H S⟩

/-- **Every block of a two-connected pattern has all its vertices**: the block condition at the
whole vertex set gives as many arcs as `H`, so the copy is onto (`full_copy`). -/
theorem NoCut.card_eq_of_blockIn [Finite V] (hH : NoCut H) (hB : BlockIn B H) :
    Nat.card I = Nat.card V := by
  obtain ⟨h3, -, c, hc⟩ := hB
  have := nontrivial_of_three_le_card h3
  have := finite_of_three_le_card h3
  have hu : NoCut (H.induce Set.univ) := (noCut_congr (induceUnivIso H)).2 hH
  have he := hc Set.univ (fun _ => Set.mem_univ _) hu
  rw [card_arcs_congr (induceUnivIso H)] at he
  exact le_antisymm (Nat.card_le_card_of_injective c c.injective)
    (Nat.card_le_card_of_surjective c (full_copy hH c he).1)

/-- **The block orders of a two-connected pattern**: only `|V|`. -/
theorem NoCut.hasSize_iff [Finite V] (hH : NoCut H) (h3 : 3 ≤ Nat.card V) {b : ℕ} :
    HasSize H b ↔ b = Nat.card V := by
  constructor
  · rintro ⟨B, hB⟩
    simpa using hH.card_eq_of_blockIn hB
  · rintro rfl
    exact hasSize_of_blockIn (hH.blockIn_self h3)

/-- **A `NoCut` graph on three vertices is a triangle**: each vertex has two distinct neighbours
(`NoCut.exists_two_neighbors`), so it is adjacent to both others. -/
theorem noCut_fin_three {B : SimpleGraph (Fin 3)} (hb : NoCut B) : B = ⊤ := by
  ext i j
  simp only [top_adj]
  refine ⟨fun h => h.ne, fun hij => ?_⟩
  obtain ⟨k, l, hkl, hk, hl⟩ := hb.exists_two_neighbors (by simp) i
  have key : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b = c ∨ b = d := by decide
  rcases key i j k l hij hkl hk.ne hl.ne with rfl | rfl
  · exact hk
  · exact hl

/-- **The blocks on three vertices are the triangle blocks.** -/
theorem hasSize_three_iff : HasSize H 3 ↔ ∃ c : (⊤ : SimpleGraph (Fin 3)).Copy H, IsBlock c := by
  constructor
  · rintro ⟨B, -, hb, c, hc⟩
    obtain rfl := noCut_fin_three hb
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨⊤, by simp, noCut_top, c, hc⟩

/-! ## The uniform bound for every pattern with a cycle -/

/-- **The uniform bound for a two-connected pattern, in `LB` form**: `LB B (uniformExp |I|)` for
every `NoCut` pattern `B` on `|I| ≥ 3` vertices (A2's `two_connected_lower_cost`). -/
theorem two_connected_uniform_lower [Fintype I] (hb : NoCut B) (h3 : 3 ≤ Fintype.card I) :
    LB B (uniformExp (Fintype.card I)) := by
  classical
  obtain ⟨c, hc, N₀, h⟩ := two_connected_lower_cost B hb h3
  exact ⟨c, hc, N₀, fun N t hN ht => h N t hN ht⟩

/-- **The uniform bound for a connected pattern of minimum degree two, in `LB` form** (A2's
`min_degree_two_lower`). It does not go through B5's block hypothesis (a block is `NoCut`); it
does go through B4a's component simulation when the pattern is a whole component. -/
theorem min_degree_two_uniform_lower [Fintype V] [DecidableEq V] [DecidableRel H.Adj]
    (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) : LB H (uniformExp (Fintype.card V)) := by
  obtain ⟨c, hc', N₀, h⟩ := min_degree_two_lower H hc hd
  refine ⟨c, hc', N₀, fun N t hN ht => ?_⟩
  obtain ⟨X, _, _, A, hA⟩ := ht
  exact h N hN A t hA

/-- **The direct form** (section 3 of the plan): for finite `V` and `I`, every block `B` of `H`
gives `LB H (uniformExp |I|)`, through B5's `lower_of_block`. -/
theorem block_uniform_lower [Fintype V] [Fintype I] (hB : BlockIn B H) :
    LB H (uniformExp (Fintype.card I)) := by
  have h3 : 3 ≤ Fintype.card I := by rw [← Nat.card_eq_fintype_card]; exact hB.1
  exact lower_of_block hB (uniformExp_nonneg (by omega)) (two_connected_uniform_lower hB.2.1 h3)

/-- **`cyclic_lower`**: every finite pattern `H` that is not a forest has a block `B` on `Fin b`
of **minimum order** (no block of `H`, on any vertex type, has fewer vertices), and detecting `H`
needs `Ω(N^{1 + 1/(6(b − 1))})` XOR queries: `LB H (uniformExp b)`. -/
theorem cyclic_lower [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ (b : ℕ) (B : SimpleGraph (Fin b)), BlockIn B H ∧
      (∀ {I' : Type} (B' : SimpleGraph I'), BlockIn B' H → b ≤ Nat.card I') ∧
      LB H (uniformExp b) := by
  have := Fintype.ofFinite V
  obtain ⟨b, B, hB, hmin⟩ := exists_min_blockIn h
  refine ⟨b, B, hB, hmin, ?_⟩
  simpa only [Fintype.card_fin] using block_uniform_lower hB

/-- **`Target H` for every finite pattern `H`** (section 3 of the plan). -/
theorem target [Finite V] (H : SimpleGraph V) : Target H := fun h => by
  obtain ⟨b, B, hB, hmin, hlb⟩ := cyclic_lower h
  exact ⟨b, ⟨B, hB⟩, fun a ⟨B', hB'⟩ => by simpa using hmin B' hB', hlb⟩

/-- **The bound at the order of the pattern**: every finite pattern on `|V|` vertices that is not
a forest needs `Ω(N^{1 + 1/(6(|V| − 1))})` XOR queries (a block has at most `|V|` vertices). -/
theorem cyclic_lower_card [Fintype V] (h : ¬ H.IsAcyclic) : LB H (uniformExp (Fintype.card V)) := by
  obtain ⟨b, B, hB, -, hlb⟩ := cyclic_lower h
  have hb3 : 3 ≤ b := by simpa using hB.1
  have hbV : b ≤ Fintype.card V := by simpa [Nat.card_eq_fintype_card] using hB.card_le
  exact hlb.mono (uniformExp_le_uniformExp (by omega) hbV)

/-- **The qualitative corollary** (section 3 of the plan): detecting a finite pattern that is not a
forest needs `Ω(N^{1 + ε})` XOR queries for some `ε > 0`. -/
theorem cyclic_superlinear_lower [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ ε : ℝ, 0 < ε ∧ LB H (1 + ε) := by
  obtain ⟨b, B, hB, -, hlb⟩ := cyclic_lower h
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast (show 3 ≤ b by simpa using hB.1)
  exact ⟨1 / (6 * ((b : ℝ) - 1)), one_div_pos.2 (by linarith), hlb⟩

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
