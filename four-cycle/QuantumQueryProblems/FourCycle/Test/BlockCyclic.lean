import QuantumQueryProblems.FourCycle
import QuantumQueryProblems.FourCycle.Test.BlockTransfer

/-!
# Statement checks: every cyclic pattern

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/BlockCyclic.lean

The driver of the end of milestone A2 of `four-cycle/BLOCK_TRANSFER_PLAN.md`
(`Subgraph.Blocks.Cyclic`). It is kept apart from the drivers of the other block milestones so
that the parallel tracks do not edit the same driver; it imports `Test/BlockTransfer.lean` (and
through it `Test/BlockEndpoints.lean` and `Test/BlockExistence.lean`) for their fixtures, so that
the drivers test the same graphs. Each `example` restates a statement in full and proves it by
the library theorem, so that a change of statement fails this file:

* the definitions, pinned by `rfl`: `uniformExp` and the plan's `Target` (also with `HasSize`,
  `BlockIn`, `LB` and `Cost` written out);
* the exponent, `LB.mono`, the budgets on every size and the bound on `xorQQueryOn`, the yes and
  no instances;
* the order of a block (`BlockIn.card_le`, the two-connected case, the blocks on three vertices);
* the bounds: `two_connected_uniform_lower`, `min_degree_two_uniform_lower`,
  `block_uniform_lower`, `cyclic_lower`, `target`, `cyclic_lower_card` and
  `cyclic_superlinear_lower`; `cyclic_lower`, `cyclic_lower_card` and `cyclic_superlinear_lower`
  also expanded to `XorComputesWithErrorOn` on `SimpleGraph (Fin N)` (`Target` is expanded only to
  `XorQueryCounts` membership; `cyclic_lower` is the stronger statement), and the corollary also
  for `xorQQueryOn`.

The tests are the rows of the plan's section 6 that these statements cover, with the minimum
order `b` of `cyclic_lower` determined exactly in each case:
* `C₄` alone: `b = 4`, the exponent `19/18` of A2;
* two squares sharing an edge: `b = 6`, no square is a block, the exponent `31/30`;
* two squares sharing a vertex: both squares are blocks, `b = 4`;
* a square and `K₄` meeting at a vertex: the triangles of the `K₄` are not blocks, so `b = 4`
  although `H` has triangles (Ta's `13/12` through the square block is better here);
* a triangle hanging off a `K₄` (the kite of `Test/BlockEndpoints.lean`): `b = 3`, at the
  triangle, which is not the maximum-edge block, the exponent `13/12`;
* `C ⊔ C ⊔ K₁` with `C` a triangle: a disconnected pattern with a repeated component and an
  isolated vertex, `b = 3`;
* the Heawood graph and a square meeting at a vertex: girth four, so `b = 4` at the square, the
  minimum-order witness checked separately from the Heawood block (whose `17/15`, after S8, is
  checked in `Test/BlockGirth.lean`);
* forests, a single vertex and the empty graph: no `HasSize` witness, so `Target H` holds only
  because its hypothesis fails, and no minimum over the empty family is taken; for the cyclic
  patterns the hypothesis holds, every size has a budget, and the complete and empty graphs are
  yes and no instances, so no bound is vacuous.
-/

open SimpleGraph Function
open scoped SimpleGraph
open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open QuantumQueryProblems.FourCycle.Subgraph (answer)
open QuantumQueryProblems.FourCycle.Subgraph.Blocks

/-! ## The definitions -/

example (b : ℕ) : uniformExp b = 1 + 1 / (6 * ((b : ℝ) - 1)) := rfl

example {V : Type} (H : SimpleGraph V) :
    Target H = (¬ H.IsAcyclic → ∃ b, HasSize H b ∧ (∀ a, HasSize H a → b ≤ a) ∧
      LB H (uniformExp b)) := rfl

/-- `Target` with `HasSize`, `BlockIn`, `LB` and `Cost` written out. -/
example {V : Type} (H : SimpleGraph V) :
    Target H ↔ (¬ H.IsAcyclic → ∃ b,
      (∃ B : SimpleGraph (Fin b), 3 ≤ Nat.card (Fin b) ∧ NoCut B ∧ ∃ e : B.Copy H, IsBlock e) ∧
      (∀ a, (∃ B : SimpleGraph (Fin a), 3 ≤ Nat.card (Fin a) ∧ NoCut B ∧
        ∃ e : B.Copy H, IsBlock e) → b ≤ a) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N →
        t ∈ XorQueryCounts (adjRead (N := N)) (answer H) (1 / 3) →
        c * (N : ℝ) ^ (1 + 1 / (6 * ((b : ℝ) - 1))) ≤ t) := Iff.rfl

/-! ## The exponent and the lower bounds -/

section Statements

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I}

example {b : ℕ} (hb : 2 ≤ b) : uniformExp b = 1 + (1 - uniformTheta b) * 1 / (2 * (1 + 2)) :=
  uniformExp_eq hb

example {b : ℕ} (hb : 2 ≤ b) : 1 < uniformExp b := one_lt_uniformExp hb

example {b : ℕ} (hb : 2 ≤ b) : 0 ≤ uniformExp b := uniformExp_nonneg hb

example {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : uniformExp b ≤ uniformExp a :=
  uniformExp_le_uniformExp ha hab

example {r r' : ℝ} (h : LB H r) (hr : r' ≤ r) : LB H r' := h.mono hr

example (N : ℕ) : ∃ t, Cost H N t := exists_cost H N

example {r : ℝ} (h : LB H r) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ r ≤ xorQQueryOn (adjRead (N := N)) (answer H) (1 / 3) :=
  h.le_xorQQueryOn

example [Fintype V] {N : ℕ} (hN : Fintype.card V ≤ N) :
    answer H (⊤ : SimpleGraph (Fin N)) = true :=
  answer_top hN

example {u v : V} (huv : H.Adj u v) (N : ℕ) : answer H (⊥ : SimpleGraph (Fin N)) = false :=
  answer_bot huv N

/-! ### The order of a block -/

example [Finite V] (h : BlockIn B H) : Nat.card I ≤ Nat.card V := h.card_le

example [Finite V] {b : ℕ} (h : HasSize H b) : b ≤ Nat.card V := h.le_card

example [Finite V] (hH : NoCut H) (h3 : 3 ≤ Nat.card V) : BlockIn H H := hH.blockIn_self h3

example [Finite V] (hH : NoCut H) (hB : BlockIn B H) : Nat.card I = Nat.card V :=
  hH.card_eq_of_blockIn hB

example [Finite V] (hH : NoCut H) (h3 : 3 ≤ Nat.card V) {b : ℕ} :
    HasSize H b ↔ b = Nat.card V :=
  hH.hasSize_iff h3

example {B : SimpleGraph (Fin 3)} (hb : NoCut B) : B = ⊤ := noCut_fin_three hb

example : HasSize H 3 ↔ ∃ c : (⊤ : SimpleGraph (Fin 3)).Copy H, IsBlock c := hasSize_three_iff

/-! ### The bounds -/

example [Fintype I] (hb : NoCut B) (h3 : 3 ≤ Fintype.card I) :
    LB B (uniformExp (Fintype.card I)) :=
  two_connected_uniform_lower hb h3

example [Fintype V] [DecidableEq V] [DecidableRel H.Adj] (hc : H.Connected)
    (hd : ∀ u, 2 ≤ H.degree u) : LB H (uniformExp (Fintype.card V)) :=
  min_degree_two_uniform_lower hc hd

example [Fintype V] [Fintype I] (hB : BlockIn B H) : LB H (uniformExp (Fintype.card I)) :=
  block_uniform_lower hB

example [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ (b : ℕ) (B : SimpleGraph (Fin b)), BlockIn B H ∧
      (∀ {I' : Type} (B' : SimpleGraph I'), BlockIn B' H → b ≤ Nat.card I') ∧
      LB H (uniformExp b) :=
  cyclic_lower h

example [Finite V] (H : SimpleGraph V) : Target H := target H

example [Fintype V] (h : ¬ H.IsAcyclic) : LB H (uniformExp (Fintype.card V)) :=
  cyclic_lower_card h

example [Finite V] (h : ¬ H.IsAcyclic) : ∃ ε : ℝ, 0 < ε ∧ LB H (1 + ε) :=
  cyclic_superlinear_lower h

/-! ### Expanded to one algorithm -/

/-- **`cyclic_lower`, expanded**: for every finite pattern that is not a forest, a block of
minimum order `b`, and `c > 0`, `N₀` such that every `t`-query XOR algorithm deciding with error
at most `1/3` on every graph on `Fin N`, `N ≥ N₀`, whether it contains `H` has
`c N^{1 + 1/(6(b − 1))} ≤ t`. -/
example [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ (b : ℕ) (B : SimpleGraph (Fin b)), BlockIn B H ∧
      (∀ {I' : Type} (B' : SimpleGraph I'), BlockIn B' H → b ≤ Nat.card I') ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ {X : Type} [Fintype X] [DecidableEq X] (A : QAlg (Sym2 (Fin N)) Bool Bool X) (t : ℕ),
          XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
            (fun G => answer H G) (1 / 3) →
          c * (N : ℝ) ^ (1 + 1 / (6 * ((b : ℝ) - 1))) ≤ t := by
  obtain ⟨b, B, hB, hmin, c, hc, N₀, hN⟩ := cyclic_lower h
  exact ⟨b, B, hB, hmin, c, hc, N₀, fun N hN' X _ _ A t hA => hN hN' (mem_xorQueryCounts hA)⟩

/-- **The bound at the order of the pattern, expanded.** -/
example [Fintype V] (h : ¬ H.IsAcyclic) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (A : QAlg (Sym2 (Fin N)) Bool Bool X) (t : ℕ),
        XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
          (fun G => answer H G) (1 / 3) →
        c * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1))) ≤ t := by
  obtain ⟨c, hc, N₀, hN⟩ := cyclic_lower_card h
  exact ⟨c, hc, N₀, fun N hN' X _ _ A t hA => hN hN' (mem_xorQueryCounts hA)⟩

/-- **The qualitative corollary, expanded**: no blocks, no `LB`, no `Cost`. -/
example [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (A : QAlg (Sym2 (Fin N)) Bool Bool X) (t : ℕ),
        XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
          (fun G => answer H G) (1 / 3) →
        c * (N : ℝ) ^ (1 + ε) ≤ t := by
  obtain ⟨ε, hε, c, hc, N₀, hN⟩ := cyclic_superlinear_lower h
  exact ⟨ε, hε, c, hc, N₀, fun N hN' X _ _ A t hA => hN hN' (mem_xorQueryCounts hA)⟩

/-- **The qualitative corollary for the query complexity** `xorQQueryOn` itself. -/
example [Finite V] (h : ¬ H.IsAcyclic) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ (1 + ε) ≤ xorQQueryOn (adjRead (N := N)) (answer H) (1 / 3) := by
  obtain ⟨ε, hε, hlb⟩ := cyclic_superlinear_lower h
  exact ⟨ε, hε, hlb.le_xorQQueryOn⟩

/-- **The minimum-degree-two form is a case of `cyclic_lower_card`**: a connected pattern of
minimum degree two is not a forest (a finite tree on two or more vertices has a leaf). -/
example [Fintype V] [DecidableEq V] [DecidableRel H.Adj] (hc : H.Connected)
    (hd : ∀ u, 2 ≤ H.degree u) : LB H (uniformExp (Fintype.card V)) := by
  refine cyclic_lower_card fun hac => ?_
  have hv3 := three_le_card_of_two_le_degree hc hd
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨v, hv⟩ := (IsTree.mk hc hac).exists_vert_degree_one_of_nontrivial
  have := hd v
  omega

/-- On a two-connected pattern, `cyclic_lower` has `b = |V|`: the exponent of A2's
`two_connected_lower`. -/
example [Fintype V] (hH : NoCut H) (h3 : 3 ≤ Fintype.card V) {b : ℕ} (hb : HasSize H b) :
    b = Fintype.card V := by
  have h3' : 3 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  simpa [Nat.card_eq_fintype_card] using (hH.hasSize_iff h3').1 hb

end Statements

/-! ## Tests -/

namespace BlockCyclicTest

open BlockEndpointsTest (kite kiteTriangle isBlock_kiteTriangle not_mostEdges_kite card_arcs_top
  card_arcs_top4 card_arcs_square)
open BlockExistenceTest (twoSquares noCut_twoSquares triIso blockIn_triIso)
open BlockTransferTest (squareK4 blockIn_squareK4 not_mostEdges_squareK4)

variable {V : Type} {H : SimpleGraph V}

/-! ### Tools -/

/-- **The minimum order, determined**: if `H` has a block on `a` vertices and none on fewer, the
`b` of `Target` is `a`. -/
theorem min_order_eq {a b : ℕ} (ha : HasSize H a) (hlow : ∀ b, b < a → ¬ HasSize H b)
    (hb : HasSize H b) (hmin : ∀ a, HasSize H a → b ≤ a) : b = a :=
  le_antisymm (hmin a ha) (not_lt.1 fun h => hlow b h hb)

/-- `LB H (uniformExp a)` at the minimum order `a`, from `target`. -/
theorem lower_of_min_order [Finite V] {a : ℕ} (ha : HasSize H a)
    (hlow : ∀ b, b < a → ¬ HasSize H b) : LB H (uniformExp a) := by
  obtain ⟨b, hb, hmin, hlb⟩ := target H fun hac => exists_hasSize_iff.1 ⟨a, ha⟩ hac
  rwa [min_order_eq ha hlow hb hmin] at hlb

/-- No block has fewer than three vertices. -/
theorem lt_three_not_hasSize : ∀ b, b < 3 → ¬ HasSize H b := fun _ hb hs => by
  have := hs.three_le
  omega

/-- Without a block on three vertices, none has fewer than four. -/
theorem lt_four_not_hasSize (h3 : ¬ HasSize H 3) : ∀ b, b < 4 → ¬ HasSize H b := fun b hb hs => by
  have := hs.three_le
  obtain rfl : b = 3 := by omega
  exact h3 hs

/-- A pattern without triangles has no block on three vertices. -/
theorem not_hasSize_three (h : ∀ a b c : V, H.Adj a b → H.Adj b c → ¬ H.Adj a c) :
    ¬ HasSize H 3 := by
  rw [hasSize_three_iff]
  rintro ⟨c, -⟩
  exact h (c 0) (c 1) (c 2) (c.toHom.map_adj ((top_adj _ _).2 (by decide)))
    (c.toHom.map_adj ((top_adj _ _).2 (by decide))) (c.toHom.map_adj ((top_adj _ _).2 (by decide)))

/-- **A copy behind a cut vertex is a block**: if every edge leaving the vertex set `X` starts at
`z`, the copy lies in `X` and has a vertex other than `z`, and the arcs inside `X` are at most
those of `B`, then every induced `NoCut` subgraph containing the copy lies in `X` (else `z` would
cut it), so the copy is a block. -/
theorem isBlock_of_cut [Fintype V] [DecidableEq V] [DecidableRel H.Adj] {I : Type}
    {B : SimpleGraph I} (c : B.Copy H) (X : Finset V) (z : V)
    (hcut : ∀ a b, H.Adj a b → a ∈ X → b ∉ X → a = z) (hX : ∀ i, c i ∈ X) (y : I)
    (hy : c y ≠ z)
    (harcs : (Finset.univ.filter fun a : V × V => H.Adj a.1 a.2 ∧ a.1 ∈ X ∧ a.2 ∈ X).card
      ≤ Nat.card (Arcs B)) :
    IsBlock c := by
  intro S hS hn
  have hSX : ∀ k ∈ S, k ∈ X := fun k hk =>
    hn {p | p.1 ∈ X} {p | p.1 = z} (fun p hp q hq => Subtype.ext (hp.trans hq.symm))
      (fun a b hab ha hb => hcut a.1 b.1 hab ha hb) ⟨c y, hS y⟩ (hX y) hy ⟨k, hk⟩
  let F : Arcs (H.induce S) → {a : V × V // H.Adj a.1 a.2 ∧ a.1 ∈ X ∧ a.2 ∈ X} :=
    fun a => ⟨(a.1.1.1, a.1.2.1), a.2, hSX _ a.1.1.2, hSX _ a.1.2.2⟩
  have hF : Injective F := by
    intro a b h
    apply Subtype.ext
    have h1 := congrArg (fun w => w.1.1) h
    have h2 := congrArg (fun w => w.1.2) h
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  refine (Nat.card_le_card_of_injective F hF).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact harcs

/-- The image of a copy induces at least as many arcs as the copied graph. -/
theorem card_arcs_le_induce_range [Finite V] {I : Type} {B : SimpleGraph I} (c : B.Copy H) :
    Nat.card (Arcs B) ≤ Nat.card (Arcs (H.induce (Set.range c))) := by
  refine Nat.card_le_card_of_injective
    (fun a => ⟨(rangeHom c a.1.1, rangeHom c a.1.2), (rangeHom c).map_adj a.2⟩) ?_
  intro a b h
  have h1 := congrArg (fun w : Arcs (H.induce (Set.range c)) => w.1.1) h
  have h2 := congrArg (fun w : Arcs (H.induce (Set.range c)) => w.1.2) h
  exact Subtype.ext (Prod.ext ((rangeHom_bijective c).1 h1) ((rangeHom_bijective c).1 h2))

/-- **A copy inside a larger `NoCut` copy is not a block.** -/
theorem not_isBlock_of_copy [Finite V] {I I' : Type} {B : SimpleGraph I} {B' : SimpleGraph I'}
    (hb' : NoCut B') (c : B.Copy H) (c' : B'.Copy H) (hsub : ∀ i, c i ∈ Set.range c')
    (hlt : Nat.card (Arcs B) < Nat.card (Arcs B')) : ¬ IsBlock c := fun hc => by
  have h1 := hc _ hsub (hb'.induce_range c')
  have h2 := card_arcs_le_induce_range c'
  omega

/-! ### `C₄` alone -/

theorem not_isAcyclic_C4 : ¬ (cycleGraph 4).IsAcyclic :=
  (noCut_cycleGraph 4).not_isAcyclic (by simp)

/-- The only block order of `C₄` is `4`. -/
theorem hasSize_C4 {b : ℕ} : HasSize (cycleGraph 4) b ↔ b = 4 := by
  simpa using (noCut_cycleGraph 4).hasSize_iff (by simp)

/-- **Regression (`C₄` alone)**: the minimum order is `4` and the exponent `19/18`, the exponent of
`Lower.detection_lower`. -/
example {b : ℕ} (hb : HasSize (cycleGraph 4) b) (hmin : ∀ a, HasSize (cycleGraph 4) a → b ≤ a) :
    b = 4 :=
  min_order_eq (hasSize_C4.2 rfl) (fun a ha hs => by have := hasSize_C4.1 hs; omega) hb hmin

example : LB (cycleGraph 4) ((19 : ℝ) / 18) := by
  have h := lower_of_min_order (hasSize_C4.2 rfl) (fun a ha hs => by
    have := hasSize_C4.1 hs; omega)
  have e : uniformExp 4 = (19 : ℝ) / 18 := by norm_num [uniformExp]
  rwa [e] at h

/-! ### Two squares sharing an edge -/

theorem hasSize_twoSquares {b : ℕ} : HasSize twoSquares b ↔ b = 6 := by
  simpa using noCut_twoSquares.hasSize_iff (by simp)

/-- **Neither square is a block**: the only block has six vertices. -/
example : ¬ HasSize twoSquares 4 := fun h => by have := hasSize_twoSquares.1 h; omega

example {b : ℕ} (hb : HasSize twoSquares b) (hmin : ∀ a, HasSize twoSquares a → b ≤ a) :
    b = 6 :=
  min_order_eq (hasSize_twoSquares.2 rfl) (fun a ha hs => by have := hasSize_twoSquares.1 hs; omega)
    hb hmin

/-- **The exponent `31/30`** for the two squares sharing an edge. -/
example : LB twoSquares ((31 : ℝ) / 30) := by
  have h := lower_of_min_order (hasSize_twoSquares.2 rfl) (fun a ha hs => by
    have := hasSize_twoSquares.1 hs; omega)
  have e : uniformExp 6 = (31 : ℝ) / 30 := by norm_num [uniformExp]
  rwa [e] at h

/-! ### Two squares sharing a vertex -/

/-- **Two squares sharing the vertex `3`**: the squares `0, 1, 2, 3` and `3, 4, 5, 6`. -/
def squaresAtVertex : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun i j =>
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 3)

instance : DecidableRel squaresAtVertex.Adj := fun i j => by
  unfold squaresAtVertex; infer_instance

/-- The square `0, 1, 2, 3` (the parts `{(false, ·)}` and `{(true, ·)}` go to `{0, 2}` and
`{1, 3}`). -/
def squareLowMap : Bool × Bool → Fin 7
  | (false, false) => 0
  | (true, false) => 1
  | (false, true) => 2
  | (true, true) => 3

/-- The square `3, 4, 5, 6`. -/
def squareHighMap : Bool × Bool → Fin 7
  | (false, false) => 3
  | (true, false) => 4
  | (false, true) => 5
  | (true, true) => 6

def squareLow : square.Copy squaresAtVertex :=
  ⟨⟨squareLowMap, fun {p q} h => by revert p q; decide⟩, fun p q h => by revert p q; decide⟩

def squareHigh : square.Copy squaresAtVertex :=
  ⟨⟨squareHighMap, fun {p q} h => by revert p q; decide⟩, fun p q h => by revert p q; decide⟩

theorem isBlock_squareLow : IsBlock squareLow :=
  isBlock_of_cut squareLow {0, 1, 2, 3} 3 (by decide) (by decide) (false, false) (by decide)
    (by rw [card_arcs_square]; decide)

theorem isBlock_squareHigh : IsBlock squareHigh :=
  isBlock_of_cut squareHigh {3, 4, 5, 6} 3 (by decide) (by decide) (true, false) (by decide)
    (by rw [card_arcs_square]; decide)

/-- **Each square may serve as the distinguished block.** -/
example : BlockIn square squaresAtVertex := ⟨by simp, square_no_cut, squareLow, isBlock_squareLow⟩

theorem blockIn_squaresAtVertex : BlockIn square squaresAtVertex :=
  ⟨by simp, square_no_cut, squareHigh, isBlock_squareHigh⟩

theorem hasSize_four_squaresAtVertex : HasSize squaresAtVertex 4 := by
  simpa using hasSize_of_blockIn blockIn_squaresAtVertex

theorem not_hasSize_three_squaresAtVertex : ¬ HasSize squaresAtVertex 3 :=
  not_hasSize_three (by decide)

example {b : ℕ} (hb : HasSize squaresAtVertex b) (hmin : ∀ a, HasSize squaresAtVertex a → b ≤ a) :
    b = 4 :=
  min_order_eq hasSize_four_squaresAtVertex (lt_four_not_hasSize not_hasSize_three_squaresAtVertex)
    hb hmin

example : LB squaresAtVertex ((19 : ℝ) / 18) := by
  have h := lower_of_min_order hasSize_four_squaresAtVertex
    (lt_four_not_hasSize not_hasSize_three_squaresAtVertex)
  have e : uniformExp 4 = (19 : ℝ) / 18 := by norm_num [uniformExp]
  rwa [e] at h

/-- The direct form at either square block. -/
example : LB squaresAtVertex (uniformExp 4) := by
  simpa using block_uniform_lower blockIn_squaresAtVertex

/-! ### A square and `K₄` meeting at a vertex -/

/-- The `K₄` on `0, 1, 2, 3` of `squareK4`. -/
def squareK4K4 : (⊤ : SimpleGraph (Fin 4)).Copy squareK4 :=
  ⟨⟨fun i => ⟨i.1, by omega⟩, fun {i j} h => by revert i j; decide⟩,
    fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Every triangle of `squareK4` lies in the `K₄`. -/
theorem squareK4_triangle :
    ∀ a b d : Fin 7, squareK4.Adj a b → squareK4.Adj b d → squareK4.Adj a d → a.val < 4 := by
  decide

/-- **The triangles of the `K₄` are not blocks**: each lies in the `K₄`, with twelve arcs. -/
theorem not_hasSize_three_squareK4 : ¬ HasSize squareK4 3 := by
  rw [hasSize_three_iff]
  rintro ⟨c, hc⟩
  refine not_isBlock_of_copy noCut_top c squareK4K4 (fun i => ?_)
    (by rw [card_arcs_top, card_arcs_top4]; norm_num) hc
  have key : ∀ i : Fin 3, i ≠ i + 1 ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 2 := by decide
  obtain ⟨h1, h2, h3⟩ := key i
  have h := squareK4_triangle (c i) (c (i + 1)) (c (i + 2)) (c.toHom.map_adj ((top_adj _ _).2 h1))
    (c.toHom.map_adj ((top_adj _ _).2 h2)) (c.toHom.map_adj ((top_adj _ _).2 h3))
  exact ⟨⟨(c i).val, h⟩, rfl⟩

theorem hasSize_four_squareK4 : HasSize squareK4 4 := by
  simpa using hasSize_of_blockIn blockIn_squareK4

/-- **The minimum order is `4`** although `squareK4` has triangles. -/
example {b : ℕ} (hb : HasSize squareK4 b) (hmin : ∀ a, HasSize squareK4 a → b ≤ a) : b = 4 :=
  min_order_eq hasSize_four_squareK4 (lt_four_not_hasSize not_hasSize_three_squareK4) hb hmin

example : LB squareK4 ((19 : ℝ) / 18) := by
  have h := lower_of_min_order hasSize_four_squareK4
    (lt_four_not_hasSize not_hasSize_three_squareK4)
  have e : uniformExp 4 = (19 : ℝ) / 18 := by norm_num [uniformExp]
  rwa [e] at h

/-! ### A triangle hanging off a `K₄` -/

theorem hasSize_three_kite : HasSize kite 3 :=
  hasSize_three_iff.2 ⟨kiteTriangle, isBlock_kiteTriangle⟩

/-- **The minimum order is `3`**, at the triangle, which is not the maximum-edge block
(`not_mostEdges_kite`). -/
example {b : ℕ} (hb : HasSize kite b) (hmin : ∀ a, HasSize kite a → b ≤ a) : b = 3 :=
  min_order_eq hasSize_three_kite lt_three_not_hasSize hb hmin

example : LB kite ((13 : ℝ) / 12) := by
  have h := lower_of_min_order hasSize_three_kite lt_three_not_hasSize
  have e : uniformExp 3 = (13 : ℝ) / 12 := by norm_num [uniformExp]
  rwa [e] at h

example : ¬ MostEdges (⊤ : SimpleGraph (Fin 3)) kite := not_mostEdges_kite

/-! ### `C ⊔ C ⊔ K₁` with `C` a triangle -/

/-- **Two triangles and an isolated vertex**: the triangles `0, 1, 2` and `3, 4, 5`, and `6`. -/
def twoTrianglesK1 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun i j => (i < 3 ∧ j < 3) ∨ (3 ≤ i ∧ i < 6 ∧ 3 ≤ j ∧ j < 6)

instance : DecidableRel twoTrianglesK1.Adj := fun i j => by
  unfold twoTrianglesK1; infer_instance

/-- The triangle `0, 1, 2`. -/
def lowTriangle : (⊤ : SimpleGraph (Fin 3)).Copy twoTrianglesK1 :=
  ⟨⟨fun i => ⟨i.1, by omega⟩, fun {i j} h => by revert i j; decide⟩,
    fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- The triangle is a block: no edge leaves `{0, 1, 2}`. -/
theorem isBlock_lowTriangle : IsBlock lowTriangle :=
  isBlock_of_cut lowTriangle {0, 1, 2} 0 (by decide) (by decide) 1 (by decide)
    (by rw [card_arcs_top]; decide)

theorem hasSize_three_twoTrianglesK1 : HasSize twoTrianglesK1 3 :=
  hasSize_three_iff.2 ⟨lowTriangle, isBlock_lowTriangle⟩

theorem not_connected_twoTrianglesK1 : ¬ twoTrianglesK1.Connected := fun h => by
  obtain ⟨p⟩ := h.preconnected 0 6
  have key : ∀ x y : Fin 7, twoTrianglesK1.Adj x y → (x.val < 3 ↔ y.val < 3) := by decide
  have : ∀ {u v : Fin 7} (_ : twoTrianglesK1.Walk u v), (u.val < 3 ↔ v.val < 3) := by
    intro u v q
    induction q with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (key _ _ hadj).trans ih
  exact absurd ((this p).1 (by decide)) (by decide)

example {b : ℕ} (hb : HasSize twoTrianglesK1 b) (hmin : ∀ a, HasSize twoTrianglesK1 a → b ≤ a) :
    b = 3 :=
  min_order_eq hasSize_three_twoTrianglesK1 lt_three_not_hasSize hb hmin

example : LB twoTrianglesK1 ((13 : ℝ) / 12) := by
  have h := lower_of_min_order hasSize_three_twoTrianglesK1 lt_three_not_hasSize
  have e : uniformExp 3 = (13 : ℝ) / 12 := by norm_num [uniformExp]
  rwa [e] at h

/-- The triangle with two isolated vertices of `Test/BlockExistence.lean`, by the direct form. -/
example : LB triIso ((13 : ℝ) / 12) := by
  have h := block_uniform_lower blockIn_triIso
  have e : uniformExp (Fintype.card (Fin 3)) = (13 : ℝ) / 12 := by norm_num [uniformExp]
  rwa [e] at h

/-! ### The Heawood graph and a square meeting at a vertex -/

/-- The edges: the Heawood graph on `0, …, 13` (`i ~ i + 1 mod 14`, and `i ~ i + 5 mod 14` for
even `i`), and the square `0, 14, 15, 16`. -/
def heawoodRel (i j : ℕ) : Bool :=
  (i < 14 && j < 14 && (j == (i + 1) % 14 || (i % 2 == 0 && j == (i + 5) % 14))) ||
    (i == 0 && j == 14) || (i == 14 && j == 15) || (i == 15 && j == 16) || (i == 16 && j == 0)

/-- **The Heawood graph and a square sharing the vertex `0`.** -/
def heawoodSquare : SimpleGraph (Fin 17) :=
  SimpleGraph.fromRel fun i j => heawoodRel i.val j.val = true

instance : DecidableRel heawoodSquare.Adj := fun i j => by
  unfold heawoodSquare; infer_instance

/-- The Heawood part is cubic, and `0` has the two square neighbours as well. -/
example : ∀ i : Fin 17, heawoodSquare.degree i = if i.val = 0 then 5 else
    if i.val < 14 then 3 else 2 := by
  decide +kernel

/-- The square `0, 14, 15, 16`. -/
def heawoodSquareMap : Bool × Bool → Fin 17
  | (false, false) => 0
  | (true, false) => 14
  | (false, true) => 15
  | (true, true) => 16

def heawoodSquareCopy : square.Copy heawoodSquare :=
  ⟨⟨heawoodSquareMap, fun {p q} h => by revert p q; decide⟩, fun p q h => by revert p q; decide⟩

/-- The square is a block: every edge leaving `{0, 14, 15, 16}` starts at `0`. -/
theorem isBlock_heawoodSquareCopy : IsBlock heawoodSquareCopy :=
  isBlock_of_cut heawoodSquareCopy {0, 14, 15, 16} 0 (by decide +kernel) (by decide)
    (true, false) (by decide) (by rw [card_arcs_square]; decide +kernel)

theorem hasSize_four_heawoodSquare : HasSize heawoodSquare 4 := by
  simpa using hasSize_of_blockIn ⟨by simp, square_no_cut, heawoodSquareCopy,
    isBlock_heawoodSquareCopy⟩

/-- **Girth four**: no triangle. -/
theorem heawoodSquare_triangle_free :
    ∀ a b c : Fin 17, heawoodSquare.Adj a b → heawoodSquare.Adj b c → ¬ heawoodSquare.Adj a c := by
  decide +kernel

/-- **The minimum-order witness is the square**: `b = 4`. -/
example {b : ℕ} (hb : HasSize heawoodSquare b) (hmin : ∀ a, HasSize heawoodSquare a → b ≤ a) :
    b = 4 :=
  min_order_eq hasSize_four_heawoodSquare
    (lt_four_not_hasSize (not_hasSize_three heawoodSquare_triangle_free)) hb hmin

example : LB heawoodSquare ((19 : ℝ) / 18) := by
  have h := lower_of_min_order hasSize_four_heawoodSquare
    (lt_four_not_hasSize (not_hasSize_three heawoodSquare_triangle_free))
  have e : uniformExp 4 = (19 : ℝ) / 18 := by norm_num [uniformExp]
  rwa [e] at h

/-! ### Forests, a single vertex and the empty graph -/

/-- **A star with four leaves** on `Fin 5`: a tree. -/
def star5 : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun i j => i = 0 ∧ j ≠ 0

instance : DecidableRel star5.Adj := fun i j => by
  unfold star5; infer_instance

theorem star5_isAcyclic : star5.IsAcyclic := by
  refine (isTree_iff_connected_and_card.2
    ⟨QuantumQueryProblems.FourCycle.Subgraph.connected_of_root 0 (by decide), ?_⟩).isAcyclic
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  decide +kernel

/-- **No block, so no minimum is taken**: `Target` holds because its hypothesis fails. -/
example : ¬ ∃ b, HasSize star5 b := fun hb => exists_hasSize_iff.1 hb star5_isAcyclic

example : Target star5 ↔ True := ⟨fun _ => trivial, fun _ h => absurd star5_isAcyclic h⟩

/-- A single vertex. -/
example (H : SimpleGraph (Fin 1)) : ¬ ∃ b, HasSize H b :=
  fun hb => exists_hasSize_iff.1 hb IsAcyclic.of_subsingleton

example (H : SimpleGraph (Fin 1)) : Target H ↔ True :=
  ⟨fun _ => trivial, fun _ h => absurd IsAcyclic.of_subsingleton h⟩

/-- The empty graph, on no vertex and on four vertices. -/
example (H : SimpleGraph (Fin 0)) : ¬ ∃ b, HasSize H b :=
  fun hb => exists_hasSize_iff.1 hb IsAcyclic.of_subsingleton

example : ¬ ∃ b, HasSize (⊥ : SimpleGraph (Fin 4)) b :=
  fun hb => exists_hasSize_iff.1 hb isAcyclic_bot

example (H : SimpleGraph (Fin 0)) : Target H ↔ True :=
  ⟨fun _ => trivial, fun _ h => absurd IsAcyclic.of_subsingleton h⟩

/-! ### No bound is vacuous -/

/-- For the cyclic fixtures, the hypothesis of `Target` holds. -/
example : ¬ (cycleGraph 4).IsAcyclic ∧ ¬ twoSquares.IsAcyclic ∧ ¬ squaresAtVertex.IsAcyclic ∧
    ¬ squareK4.IsAcyclic ∧ ¬ kite.IsAcyclic ∧ ¬ twoTrianglesK1.IsAcyclic ∧
    ¬ heawoodSquare.IsAcyclic :=
  ⟨not_isAcyclic_C4, fun h => exists_hasSize_iff.1 ⟨6, hasSize_twoSquares.2 rfl⟩ h,
    fun h => exists_hasSize_iff.1 ⟨4, hasSize_four_squaresAtVertex⟩ h,
    fun h => exists_hasSize_iff.1 ⟨4, hasSize_four_squareK4⟩ h,
    fun h => exists_hasSize_iff.1 ⟨3, hasSize_three_kite⟩ h,
    fun h => exists_hasSize_iff.1 ⟨3, hasSize_three_twoTrianglesK1⟩ h,
    fun h => exists_hasSize_iff.1 ⟨4, hasSize_four_heawoodSquare⟩ h⟩

/-- **A budget on every size**, and **a yes and a no instance** once `N ≥ |V|`: the complete and
the empty graph on `Fin N`. -/
example (N : ℕ) : ∃ t, Cost heawoodSquare N t := exists_cost heawoodSquare N

example {N : ℕ} (hN : 17 ≤ N) : answer heawoodSquare (⊤ : SimpleGraph (Fin N)) = true ∧
    answer heawoodSquare (⊥ : SimpleGraph (Fin N)) = false :=
  ⟨answer_top (by simpa using hN), answer_bot (show heawoodSquare.Adj 0 1 by decide) N⟩

example {N : ℕ} (hN : 7 ≤ N) : answer twoTrianglesK1 (⊤ : SimpleGraph (Fin N)) = true ∧
    answer twoTrianglesK1 (⊥ : SimpleGraph (Fin N)) = false :=
  ⟨answer_top (by simpa using hN), answer_bot (show twoTrianglesK1.Adj 0 1 by decide) N⟩

/-- **The bound on `C₄` is positive and bounds the query complexity itself**, the least budget,
which exists on every size. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    0 < c * (N : ℝ) ^ uniformExp 4 ∧
      c * (N : ℝ) ^ uniformExp 4
        ≤ xorQQueryOn (adjRead (N := N)) (answer (cycleGraph 4)) (1 / 3) := by
  obtain ⟨c, hc, N₀, h⟩ := (lower_of_min_order (hasSize_C4.2 rfl) (fun a ha hs => by
    have := hasSize_C4.1 hs; omega)).le_xorQQueryOn
  refine ⟨c, hc, max N₀ 1, fun N hN => ⟨?_, h N ((le_max_left _ _).trans hN)⟩⟩
  have : (0 : ℝ) < N := by exact_mod_cast (le_max_right N₀ 1).trans hN
  positivity

end BlockCyclicTest
