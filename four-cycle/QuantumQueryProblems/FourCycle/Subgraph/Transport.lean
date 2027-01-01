import QuantumQueryProblems.FourCycle.Subgraph.Copies

/-!
# Subgraph detection: the transport between input models

Milestone S0 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`: the generalization of the transport
of `Lower.Main` and `Quadratic.Main` to any pattern `H`, so that each of the four named targets of
S5 and S8 (all bipartite) needs only a bound for the promised public-bipartition form. For a
pattern that is not bipartite that form is trivial (no bipartite graph contains a triangle, for
example), so the general `interpolation_lower` of S8 needs the complete host instead (sections 2.4
and 9, S-D2, of the plan). Only the padding needs `H` without isolated vertices, since it adds
vertices.

* **Padding** (the generalization of `Lower.promised_of_bip`): the graph of the padded input
  `padRead padIdx y` on `Fin n ⊕ Fin m` is the image of `bipGraph y` on `Fin n ⊕ Fin n` under
  `padEmb` (`bipGraph_padRead`), so for `H` without isolated vertices padding keeps the copies and
  the answer, and restricting a decider for `PromisedCopies H n m` along `Lower.padIdx` decides
  `PromisedCopies H n n` (`promisedCopies_of_bip`).
* **Relabelling** to `N`-vertex graphs: `Lower.liftBip` maps along a bijection
  `Fin n ⊕ Fin m ≃ Fin N`, so it is an isomorphism (`liftBipIso`) and keeps the copies and the
  answer for every pattern (`answer_liftBip`, `card_copies_liftBip`); with
  `Lower.adjRead_liftBip` and `Lower.crossIdx`, a decider for all graphs on `Fin N` restricts to a
  decider for the public bipartition. For a nonempty, properly 2-coloured `H` without isolated
  vertices on `v` vertices, yes and no inputs exist in every form for `N ≥ 2v` (`exists_yes_no`).
* **The derived forms**: `BipLowerBound H N L` says that every XOR decider for the promised
  public-bipartition form on `N` vertices (parts `Fin (N / 2)` and `Fin (N - N / 2)`, at most one
  copy, error `1/3`) makes at least `L` queries. From it: the value-oracle form (`L / 2`, through
  `QAlg.simToXor`), the standard-model forms on the parts and on `Plain.OffDiag N`, and the three
  forms on all `N`-vertex graphs (XOR oracle with `Lower.adjRead`, value oracle, standard model with
  `Plain.offRead`), for every pattern. `BipLowerBound.of_square` derives it from a bound on the
  square instance, for `H` without isolated vertices.
* **The `C₄` restatement** `c4_unique_bipartite_detection_lower`: Ta's bound in the vocabulary of
  this track, from `Quadratic.unique_bipartite_detection_lower` through
  `PromisedCopies (cycleGraph 4) = PromisedBip` and `answer (cycleGraph 4) = fourCycleAnswer`.
-/

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open scoped SimpleGraph

namespace QuantumQueryProblems.FourCycle.Subgraph

open Lower Plain

/-! ## Bipartite graphs under maps of the parts -/

/-- **The bipartite graph of a relabelled input**: if the bits `x'` on `α' × β'` are the bits `x`
on `α × β` carried by `e₁` and `e₂` (and zero elsewhere), then `bipGraph x'` is the image of
`bipGraph x` under `e₁ ⊕ e₂`. -/
theorem bipGraph_eq_map {α β α' β' : Type} (e₁ : α ↪ α') (e₂ : β ↪ β') (x : α × β → Bool)
    (x' : α' × β' → Bool)
    (h : ∀ i' j', x' (i', j') = true ↔ ∃ i j, e₁ i = i' ∧ e₂ j = j' ∧ x (i, j) = true) :
    bipGraph x' = (bipGraph x).map (Function.Embedding.sumMap e₁ e₂) := by
  ext u w
  rw [SimpleGraph.map_adj]
  constructor
  · intro huw
    rcases u with i' | j' <;> rcases w with i'' | j''
    · exact absurd huw (bipGraph_not_adj_inl_inl _ _ _)
    · obtain ⟨i, j, rfl, rfl, hx⟩ := (h i' j'').1 huw
      exact ⟨.inl i, .inr j, hx, rfl, rfl⟩
    · obtain ⟨i, j, rfl, rfl, hx⟩ := (h i'' j').1 huw
      exact ⟨.inr j, .inl i, hx, rfl, rfl⟩
    · exact absurd huw (bipGraph_not_adj_inr_inr _ _ _)
  · rintro ⟨u', w', hadj, rfl, rfl⟩
    rcases u' with i | j <;> rcases w' with i' | j'
    · exact absurd hadj (bipGraph_not_adj_inl_inl _ _ _)
    · exact (h (e₁ i) (e₂ j')).2 ⟨i, j', rfl, rfl, hadj⟩
    · exact (h (e₁ i') (e₂ j)).2 ⟨i', j, rfl, rfl, hadj⟩
    · exact absurd hadj (bipGraph_not_adj_inr_inr _ _ _)

/-! ## Padding a square input to the public parts -/

section Padding

variable {V : Type} [Fintype V] {H : SimpleGraph V} {n m : ℕ}

/-- The square parts `Fin n ⊕ Fin n` inside the public parts `Fin n ⊕ Fin m` (`n ≤ m`). -/
def padEmb (h : n ≤ m) : Fin n ⊕ Fin n ↪ Fin n ⊕ Fin m :=
  Function.Embedding.sumMap (Function.Embedding.refl _) (Fin.castLEEmb h)

omit [Fintype V] in
/-- **Padding is a relabelling**: the graph of the padded input is the image of the graph of the
square input. -/
theorem bipGraph_padRead (h : n ≤ m) (y : Fin n × Fin n → Bool) :
    bipGraph (padRead (padIdx (m := m)) y) = (bipGraph y).map (padEmb h) := by
  refine bipGraph_eq_map _ _ y _ fun i' j' => ?_
  by_cases hj : (j' : ℕ) < n
  · simp only [padRead, padIdx, hj, dite_true, Function.Embedding.refl_apply, Fin.castLEEmb_apply]
    constructor
    · intro hy
      exact ⟨i', ⟨j', hj⟩, rfl, Fin.ext rfl, hy⟩
    · rintro ⟨i, j, rfl, rfl, hx⟩
      exact hx
  · simp only [padRead, padIdx, hj, dite_false, Bool.false_eq_true, false_iff, not_exists,
      not_and]
    rintro i j - rfl
    exact absurd j.2 hj

theorem card_copies_padRead (hH : ∀ u, ∃ w, H.Adj u w) (h : n ≤ m) (y : Fin n × Fin n → Bool) :
    (copies H (bipGraph (padRead (padIdx (m := m)) y))).card = (copies H (bipGraph y)).card := by
  rw [bipGraph_padRead h, card_copies_map hH]

omit [Fintype V] in
theorem answer_padRead (hH : ∀ u, ∃ w, H.Adj u w) (h : n ≤ m) (y : Fin n × Fin n → Bool) :
    answer H (bipGraph (padRead (padIdx (m := m)) y)) = answer H (bipGraph y) := by
  rw [bipGraph_padRead h, answer_map hH]

/-- **From the public parts to the square instance** (the generalization of
`Lower.promised_of_bip`): restricting a decider for `PromisedCopies H n m` along `padIdx` gives a
decider for `PromisedCopies H n n` with the same query count and error. -/
theorem promisedCopies_of_bip (hH : ∀ u, ∃ w, H.Adj u w) (h : n ≤ m) {W : Type} [Fintype W]
    [DecidableEq W] {A : QAlg (Fin n × Fin m) Bool Bool W} {t : ℕ} {ε : ℝ}
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies H n m => x.1)
      (fun x => answer H (bipGraph x.1)) ε) :
    XorComputesWithErrorOn (A.restrictIdx padIdx) t (fun x : PromisedCopies H n n => x.1)
      (fun x => answer H (bipGraph x.1)) ε :=
  xorComputes_restrictIdx A padIdx t hA fun y =>
    ⟨⟨padRead padIdx y.1, (card_copies_padRead hH h y.1).trans_le y.2⟩, rfl,
      answer_padRead hH h y.1⟩

end Padding

/-! ## Relabelling to `N`-vertex graphs -/

section Lift

variable {V : Type} [Fintype V] {H : SimpleGraph V} {n m N : ℕ}

/-- `Lower.liftBip` maps along a bijection `Fin n ⊕ Fin m ≃ Fin N`, so it is an isomorphism. -/
def liftBipIso (h : n + m = N) (x : Fin n × Fin m → Bool) : bipGraph x ≃g liftBip h x :=
  SimpleGraph.Iso.map (finSumFinEquiv.trans (finCongr h)) (bipGraph x)

omit [Fintype V] in
/-- Lifting keeps the answer (no hypothesis on `H`: the lift is an isomorphism). -/
theorem answer_liftBip (h : n + m = N) (x : Fin n × Fin m → Bool) :
    answer H (liftBip h x) = answer H (bipGraph x) :=
  answer_iso (liftBipIso h x)

/-- Lifting keeps the copies (no hypothesis on `H`: the lift is an isomorphism). -/
theorem card_copies_liftBip (h : n + m = N) (x : Fin n × Fin m → Bool) :
    (copies H (liftBip h x)).card = (copies H (bipGraph x)).card :=
  card_copies_iso (liftBipIso h x)

/-- **Yes and no inputs** for every form of the endpoints: for a properly 2-coloured `H` without
isolated vertices on `v ≥ 1` vertices and `N ≥ 2v`, the public parts `Fin (N / 2)` and
`Fin (N - N / 2)` carry a promised input with exactly one copy of `H` and one with none, and so
does `Fin N` (their images under `liftBip`). -/
theorem exists_yes_no [Nonempty V] (c : H.Coloring Bool) (hH : ∀ u, ∃ w, H.Adj u w)
    (hN : 2 * Fintype.card V ≤ N) :
    (∃ x : PromisedCopies H (N / 2) (N - N / 2), answer H (bipGraph x.1) = true ∧
      (copies H (bipGraph x.1)).card = 1) ∧
    (∃ x : PromisedCopies H (N / 2) (N - N / 2), answer H (bipGraph x.1) = false ∧
      (copies H (bipGraph x.1)).card = 0) ∧
    (∃ G : SimpleGraph (Fin N), answer H G = true ∧ (copies H G).card = 1) ∧
    (∃ G : SimpleGraph (Fin N), answer H G = false ∧ (copies H G).card = 0) := by
  have h : N / 2 + (N - N / 2) = N := Nat.add_sub_of_le (Nat.div_le_self N 2)
  obtain ⟨w, huw⟩ := hH (Classical.arbitrary V)
  obtain ⟨x, hx1, hx2⟩ := exists_promised_yes c hH (a := N / 2) (b := N - N / 2) (by omega)
    (by omega)
  obtain ⟨y, hy⟩ := exists_promised_no huw (N / 2) (N - N / 2)
  have hy0 : (copies H (bipGraph y.1)).card = 0 := Finset.card_eq_zero.2 (answer_eq_false_iff.1 hy)
  exact ⟨⟨x, hx1, hx2⟩, ⟨y, hy, hy0⟩,
    ⟨liftBip h x.1, (answer_liftBip h x.1).trans hx1, (card_copies_liftBip h x.1).trans hx2⟩,
    ⟨liftBip h y.1, (answer_liftBip h y.1).trans hy, (card_copies_liftBip h y.1).trans hy0⟩⟩

end Lift

/-! ## The derived forms -/

/-- **Value oracle to XOR oracle** for deciders: `2t` XOR queries simulate `t` value queries (as
in `Lower.Main` and `Quadratic.Main`). -/
private lemma xorComputes_simToXor {ι O X W : Type} [Fintype ι] [DecidableEq ι] [Fintype W]
    [DecidableEq W] [DecidableEq O] [Finite X] {A : QAlg ι Bool O W} {t : ℕ}
    {read : X → ι → Bool} {f : X → O} {ε : ℝ} (hA : ComputesWithErrorOn A t read f ε) :
    XorComputesWithErrorOn (A.simToXor t) (2 * t) read f ε := by
  have := Fintype.ofFinite X
  intro x
  have h := xorSuccessProbOn_simToXor A t read (fun x o => o = f x) x
  rw [xorSuccessProbOn, successProbOn, goodProb_eq, goodProb_eq] at h
  rw [h]
  exact hA x

/-- **A lower bound `L` for the promised public-bipartition form** of `H`-detection on `N`
vertices: every algorithm, on any finite workspace, that decides with `t` XOR queries to the
cross-edge bits of a graph on the public parts `Fin (N / 2)` and `Fin (N - N / 2)` whether it
contains a copy of `H`, with error at most `1/3` on every such graph with at most one copy, has
`L ≤ t`. The workspace binder is strict-implicit, so that a term `hB : BipLowerBound H N L`
keeps its type under application and dot notation (`hB.detection`). -/
def BipLowerBound {V : Type} [Fintype V] (H : SimpleGraph V) (N : ℕ) (L : ℝ) : Prop :=
  ∀ ⦃W : Type⦄ [Fintype W] [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W)
    (t : ℕ), XorComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N - N / 2) => x.1)
      (fun x => answer H (bipGraph x.1)) (1 / 3) → L ≤ t

namespace BipLowerBound

variable {V : Type} [Fintype V] {H : SimpleGraph V} {N : ℕ} {L : ℝ}

/-- **From the square instance**: a bound for the promised square instance on `Fin (N / 2)` and
`Fin (N / 2)` is a bound for the public parts, by padding. -/
theorem of_square (hH : ∀ u, ∃ w, H.Adj u w)
    (hsq : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Fin (N / 2) × Fin (N / 2)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N / 2) => x.1)
        (fun x => answer H (bipGraph x.1)) (1 / 3) → L ≤ t) :
    BipLowerBound H N L :=
  fun _ _ _ A t hA => hsq (A.restrictIdx padIdx) t (promisedCopies_of_bip hH (by omega) hA)

/-- The promised public-bipartition form in the value-oracle model: `L / 2 ≤ t`. -/
theorem std (hB : BipLowerBound H N L) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N - N / 2) => x.1)
      (fun x => answer H (bipGraph x.1)) (1 / 3)) :
    L / 2 ≤ t := by
  have h := hB (A.simToXor t) (2 * t) (xorComputes_simToXor hA)
  push_cast at h
  linarith

/-- The promised public-bipartition form in the standard model: `L ≤ t`. -/
theorem plain (hB : BipLowerBound H N L) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (Fin (N / 2) × Fin (N - N / 2)) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N - N / 2) => x.1)
      (fun x => answer H (bipGraph x.1)) (1 / 3)) :
    L ≤ t :=
  hB A.toXor t (xorComputes_toXor hA)

/-- The promised public-bipartition form in the standard model with the full adjacency oracle on
the pairs of distinct vertices of `Fin N`: the promised graphs placed on `Fin N` by `liftBip`. -/
theorem plain_offDiag (hB : BipLowerBound H N L) {W : Type}
    [Fintype W] [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t
      (fun x : PromisedCopies H (N / 2) (N - N / 2) =>
        offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
      (fun x => answer H (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1)) (1 / 3)) :
    L ≤ t := by
  have h : N / 2 + (N - N / 2) = N := Nat.add_sub_of_le (Nat.div_le_self N 2)
  refine hB _ t (xorComputes_restrictIdx A.toXor (fun e : OffDiag N => crossIdx h e.1) t
    (xorComputes_toXor hA) fun y => ⟨y, ?_, answer_liftBip h y.1⟩)
  funext e
  change adjRead (liftBip h y.1) e.1 = _
  rw [adjRead_liftBip]
  rfl

/-- **All `N`-vertex graphs, XOR oracle** on `Sym2 (Fin N)` with the adjacency read: `L ≤ t`. -/
theorem detection (hB : BipLowerBound H N L) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G)
      (1 / 3)) :
    L ≤ t :=
  have h : N / 2 + (N - N / 2) = N := Nat.add_sub_of_le (Nat.div_le_self N 2)
  hB _ t (xorComputes_restrictIdx A (crossIdx h) t hA fun y =>
    ⟨liftBip h y.1, adjRead_liftBip h y.1, answer_liftBip h y.1⟩)

/-- **All `N`-vertex graphs, value oracle**: `L / 2 ≤ t`. -/
theorem detection_std (hB : BipLowerBound H N L) {W : Type}
    [Fintype W] [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G) (1 / 3)) :
    L / 2 ≤ t := by
  have h := hB.detection (A.simToXor t) (2 * t) (xorComputes_simToXor hA)
  push_cast at h
  linarith

/-- **All `N`-vertex graphs, standard model** on the pairs of distinct vertices: `L ≤ t`. -/
theorem detection_plain (hB : BipLowerBound H N L) {W : Type}
    [Fintype W] [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => answer H G)
      (1 / 3)) :
    L ≤ t :=
  hB.detection _ t (xorComputes_restrictIdx A.toXor (fun e : OffDiag N => some e.1) t
    (xorComputes_toXor hA) fun G => ⟨G, funext fun _ => rfl, rfl⟩)

end BipLowerBound

/-! ## The `C₄` restatement -/

/-- Restriction along `some` reads the same bits. -/
theorem padRead_some {ι : Type} (x : ι → Bool) : x = padRead some x :=
  funext fun _ => rfl

/-- **Ta's bound in the vocabulary of the subgraph track** ([Ta, Theorem 1], public bipartition
and at most one copy of `C₄ = cycleGraph 4`). For `N ≥ 10²⁰`, an algorithm making `t` XOR queries
to the cross-edge bits of a graph on the public parts `Fin (N / 2)` and `Fin (N - N / 2)`, that
decides whether the graph contains a copy of `C₄` with error at most `1/3` on every such graph
with at most one copy, has `N^{13/12}/10¹² ≤ t`. Restriction along `some` turns the decider into
one for `PromisedBip`, the inputs of `Quadratic.unique_bipartite_detection_lower`. -/
theorem c4_unique_bipartite_detection_lower {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t
      (fun x : PromisedCopies (SimpleGraph.cycleGraph 4) (N / 2) (N - N / 2) => x.1)
      (fun x => answer (SimpleGraph.cycleGraph 4) (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t := by
  refine Quadratic.unique_bipartite_detection_lower hN (A.restrictIdx some) t
    (xorComputes_restrictIdx A some t hA fun y => ?_)
  have hy : (copies (SimpleGraph.cycleGraph 4) (bipGraph y.1)).card ≤ 1 := by
    rw [copies_cycleGraph_four]
    exact y.2
  refine ⟨⟨y.1, hy⟩, padRead_some y.1, ?_⟩
  change answer (SimpleGraph.cycleGraph 4) (bipGraph y.1) = fourCycleAnswer (bipGraph y.1)
  exact answer_cycleGraph_four _

/-- **The `C₄` bound as a `BipLowerBound`**, the hypothesis of the derived forms. -/
theorem c4_bipLowerBound {N : ℕ} (hN : 10 ^ 20 ≤ N) :
    BipLowerBound (SimpleGraph.cycleGraph 4) N ((N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12) :=
  fun _ _ _ A t hA => c4_unique_bipartite_detection_lower hN A t hA

end QuantumQueryProblems.FourCycle.Subgraph
