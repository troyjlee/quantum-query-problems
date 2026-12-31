import QuantumQueryProblems.FourCycle

/-!
# Statement checks: G3 of the subgraph plan (a fixed high-girth pattern)

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/CertificatePattern.lean

Each `example` restates a statement of G3 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`
(section 7; `high-girth-certificates.tex`, pp. 1 and 3) in full and proves it by the library
theorem, so that a change of statement fails this file; the first section pins the new
definitions by `rfl`:

* the definitions: present closed sequences, their slots, the injective sequences, the count of
  present short sequences, the deleted slots and the deleted input, the side colouring of
  `bipGraph`, the density `e(U)/(|U| − b)`, densest sets, the enumeration of a set and the pattern
  `B[U]`, and strict 2-balance (the form of `InterpHyp.strict2bal` of S0);
* the deletion method: the edges of `bipGraph`, the expected number of edges, the probability of
  a present sequence and the expected number of present short sequences, the edges lost by
  deletion, no short cycle after deletion, and a bipartite graph of girth at least `g` with at
  least `L` edges per vertex;
* the densest set: `e(U) ≤ |U|²`, connectivity from strict balance, two distinct edges span at
  least three vertices, `e(U)` under an embedding, the existence of a densest set, the girth, the
  colouring, the hypotheses of G2, the exponent bound and strict 2-balance of `B[U]`;
* the endpoints: a fixed high-girth pattern with exponent above `2 − ε`, and the bound
  `c N^{2 − ε}` with a public bipartition and at most one copy, written out with the algorithm,
  the read and the promise, and its derived forms.
-/

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open QuantumQueryProblems.FourCycle
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle.Subgraph.Certificates
open Finset

/-! ## The definitions -/

example {s ℓ : ℕ} (x : Fin s × Fin s → Bool) (c : Fin (ℓ + 3) → Fin s ⊕ Fin s) :
    SeqPresent x c ↔ ∀ k : Fin (ℓ + 3), (bipGraph x).Adj (c k) (c (k + 1)) :=
  Iff.rfl

example {s ℓ : ℕ} (c : Fin (ℓ + 3) → Fin s ⊕ Fin s) :
    seqSlots c = univ.filter fun i => ∃ k : Fin (ℓ + 3), crossEdge i = s(c k, c (k + 1)) :=
  rfl

example (s ℓ : ℕ) : cycSeqs s ℓ = univ.filter Function.Injective :=
  rfl

example {s : ℕ} (g : ℕ) (x : Fin s × Fin s → Bool) :
    shortCount g x = ∑ ℓ ∈ range g, ((cycSeqs s ℓ).filter (SeqPresent x)).card :=
  rfl

example {s : ℕ} (g : ℕ) (x : Fin s × Fin s → Bool) :
    delSlots g x = (range g).biUnion fun ℓ => ((cycSeqs s ℓ).filter (SeqPresent x)).biUnion
      fun c => univ.filter fun i => crossEdge i = s(c 0, c 1) :=
  rfl

example {s : ℕ} (g : ℕ) (x : Fin s × Fin s → Bool) (i : Fin s × Fin s) :
    delete g x i = (x i && decide (i ∉ delSlots g x)) :=
  rfl

example {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (x : α × β → Bool) (u : α ⊕ β) : bipColoring x u = u.isRight :=
  rfl

example {X : Type} [Fintype X] [DecidableEq X] (B : SimpleGraph X) [DecidableRel B.Adj] (b : ℝ)
    (U : Finset X) : relDens B b U = (eIn B U : ℝ) / ((U.card : ℝ) - b) :=
  rfl

example {X : Type} [Fintype X] [DecidableEq X] (B : SimpleGraph X) [DecidableRel B.Adj] (h : ℕ)
    (U : Finset X) :
    IsDensest B h U ↔ 2 * h ≤ U.card ∧ ∀ U' : Finset X, 2 * h ≤ U'.card →
      relDens B (2 * h - 1) U' ≤ relDens B (2 * h - 1) U :=
  ⟨fun hD => ⟨hD.card_le, hD.max⟩, fun hD => ⟨hD.1, hD.2⟩⟩

example {X : Type} [Fintype X] [DecidableEq X] (U : Finset X) (i : Fin U.card) :
    finEmb U i = (U.equivFin.symm i : X) :=
  rfl

example {X : Type} [Fintype X] [DecidableEq X] (B : SimpleGraph X) [DecidableRel B.Adj]
    (U : Finset X) (i j : Fin U.card) :
    (onFin B U).Adj i j ↔ B.Adj (finEmb U i) (finEmb U j) :=
  Iff.rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    StrictTwoBal H ↔ ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
      ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
        < ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2) :=
  Iff.rfl

/-- The field `strict2bal` of S0's `InterpHyp` is `StrictTwoBal`. -/
example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hH : InterpHyp H d) : StrictTwoBal H :=
  hH.strict2bal

/-! ## The deletion method -/

example {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (x : α × β → Bool) :
    (bipGraph x).edgeFinset.card = (univ.filter fun i => x i = true).card :=
  card_edgeFinset_bipGraph x

example {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ℝ) :
    ∑ x : ι → Bool, bernMass ρ x * ((univ.filter fun i => x i = true).card : ℝ)
      = Fintype.card ι * ρ :=
  sum_bernMass_card_filter ρ

example {s : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {ℓ : ℕ} {c : Fin (ℓ + 3) → Fin s ⊕ Fin s}
    (hc : Function.Injective c) :
    ∑ x : Fin s × Fin s → Bool, (if SeqPresent x c then bernMass ρ x else 0) ≤ ρ ^ (ℓ + 3) :=
  sum_bernMass_seqPresent_le hρ0 hρ1 hc

example {s : ℕ} {x : Fin s × Fin s → Bool} {ℓ : ℕ} {c : Fin (ℓ + 3) → Fin s ⊕ Fin s}
    (hc : Function.Injective c) (h : SeqPresent x c) : ℓ + 3 ≤ (seqSlots c).card :=
  card_seqSlots hc h

example {s : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (g : ℕ) :
    ∑ x : Fin s × Fin s → Bool, bernMass ρ x * (shortCount g x : ℝ)
      ≤ ∑ ℓ ∈ range g, (2 * (s : ℝ) * ρ) ^ (ℓ + 3) :=
  sum_bernMass_shortCount_le hρ0 hρ1 g

example {s : ℕ} (g : ℕ) (x : Fin s × Fin s → Bool) :
    (univ.filter fun i => x i = true).card
      ≤ (univ.filter fun i => delete g x i = true).card + shortCount g x :=
  card_filter_le_delete g x

example {s : ℕ} (g : ℕ) (x : Fin s × Fin s → Bool) {a : Fin s ⊕ Fin s}
    (w : (bipGraph (delete g x)).Walk a a) (hw : w.IsCycle) : g + 3 ≤ w.length :=
  le_length_of_isCycle g x w hw

example {s : ℕ} (g : ℕ) (x : Fin s × Fin s → Bool) :
    ((g + 3 : ℕ) : ℕ∞) ≤ (bipGraph (delete g x)).egirth :=
  le_egirth_delete g x

example (g L : ℕ) :
    ∃ (s : ℕ) (x : Fin s × Fin s → Bool), 0 < s ∧ (g : ℕ∞) ≤ (bipGraph x).egirth ∧
      L * (2 * s) ≤ (bipGraph x).edgeFinset.card :=
  exists_bipGraph_girth g L

/-! ## The densest set -/

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (U : Finset V) : eIn H U ≤ U.card ^ 2 :=
  eIn_le_sq U

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    [Nonempty V]
    (hbal : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      Fintype.card V * eIn H U < H.edgeFinset.card * U.card) : H.Connected :=
  connected_of_strictBal hbal

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) (h2 : 2 ≤ J.card) :
    3 ≤ (support J).card :=
  three_le_card_support hJ h2

example {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (B : SimpleGraph X) [DecidableRel B.Adj] (f : V ↪ X) [DecidableRel (B.comap f).Adj]
    (U : Finset V) : eIn (B.comap f) U = eIn B (U.map f) :=
  eIn_comap B f U

example {X : Type} [Fintype X] [DecidableEq X] (B : SimpleGraph X) [DecidableRel B.Adj] (h : ℕ)
    (hX : 2 * h ≤ Fintype.card X) : ∃ U, IsDensest B h U :=
  exists_isDensest B h hX

example {X : Type} [Fintype X] [DecidableEq X] {B : SimpleGraph X} [DecidableRel B.Adj]
    (U : Finset X) : B.egirth ≤ (onFin B U).egirth :=
  le_egirth_onFin U

example {X : Type} [Fintype X] [DecidableEq X] {B : SimpleGraph X} [DecidableRel B.Adj]
    (U : Finset X) (hB : Nonempty (B.Coloring Bool)) : Nonempty ((onFin B U).Coloring Bool) :=
  coloring_onFin U hB

example {X : Type} [Fintype X] [DecidableEq X] {B : SimpleGraph X} [DecidableRel B.Adj] {h : ℕ}
    (hh : 1 ≤ h) {U : Finset X} (hD : IsDensest B h U)
    (hL : 16 * (h : ℝ) ^ 2 ≤ relDens B (2 * h - 1) U) (hB : Nonempty (B.Coloring Bool)) :
    GirthHyp (onFin B U) h U.card (2 * h - 1) :=
  girthHyp_onFin hh hD hL hB

example {X : Type} [Fintype X] [DecidableEq X] {B : SimpleGraph X} [DecidableRel B.Adj] {h : ℕ}
    (hh : 1 ≤ h) {U : Finset X} (hD : IsDensest B h U)
    (hL : 16 * (h : ℝ) ^ 2 ≤ relDens B (2 * h - 1) U) :
    (2 * (h : ℝ) - 1) / (h + 1) - 4 * h / relDens B (2 * h - 1) U
      ≤ girthExpo (onFin B U) h U.card (2 * h - 1) :=
  girthExpo_onFin_ge hh hD hL

example {X : Type} [Fintype X] [DecidableEq X] {B : SimpleGraph X} [DecidableRel B.Adj] {h : ℕ}
    (hh : 2 ≤ h) {U : Finset X} (hD : IsDensest B h U)
    (hL : 16 * (h : ℝ) ^ 2 ≤ relDens B (2 * h - 1) U) : StrictTwoBal (onFin B U) :=
  strictTwoBal_onFin hh hD hL

/-! ## The endpoints -/

example (g : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℕ) (H : SimpleGraph (Fin v)) (_ : DecidableRel H.Adj) (h : ℕ),
      2 ≤ h ∧ GirthHyp H h v (2 * h - 1) ∧ (g : ℕ∞) ≤ H.egirth ∧ H.Connected ∧
      StrictTwoBal H ∧ 2 - ε < girthExpo H h v (2 * h - 1) :=
  exists_highGirth_pattern g hε

example (g : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℕ) (H : SimpleGraph (Fin v)) (_ : DecidableRel H.Adj),
      Nonempty (H.Coloring Bool) ∧ (g : ℕ∞) ≤ H.egirth ∧ H.Connected ∧ StrictTwoBal H ∧
      ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, BipLowerBound H N (c * (N : ℝ) ^ (2 - ε)) :=
  highGirth_bipLowerBound g hε

/-- **The endpoint written out**: the algorithm (an XOR-model algorithm with any finite
workspace), the read (the public-bipartition input `x` on `Fin (N/2) × Fin (N − N/2)`, read as
`bipGraph x`), the promise (at most one copy of `H`, counted as an edge set) and the error
`1/3`. -/
example (g : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℕ) (H : SimpleGraph (Fin v)) (_ : DecidableRel H.Adj),
      Nonempty (H.Coloring Bool) ∧ (g : ℕ∞) ≤ H.egirth ∧ H.Connected ∧ StrictTwoBal H ∧
      ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {W : Type} [Fintype W] [DecidableEq W]
        (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
        XorComputesWithErrorOn A t
          (fun x : {x : Fin (N / 2) × Fin (N - N / 2) → Bool //
            (copies H (bipGraph x)).card ≤ 1} => x.1)
          (fun x => answer H (bipGraph x.1)) (1 / 3) →
        c * (N : ℝ) ^ (2 - ε) ≤ t :=
  highGirth_bipLowerBound g hε

/-- The derived forms: the value-oracle model at half the bound, and the plain model. -/
example (g : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℕ) (H : SimpleGraph (Fin v)) (_ : DecidableRel H.Adj),
      Nonempty (H.Coloring Bool) ∧ (g : ℕ∞) ≤ H.egirth ∧ H.Connected ∧ StrictTwoBal H ∧
      ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (∀ {W : Type} [Fintype W] [DecidableEq W]
          (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
          ComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N - N / 2) => x.1)
            (fun x => answer H (bipGraph x.1)) (1 / 3) →
          c * (N : ℝ) ^ (2 - ε) / 2 ≤ t) ∧
        (∀ {W : Type} [Fintype W] [DecidableEq W]
          (A : PAlg (Fin (N / 2) × Fin (N - N / 2)) Bool W) (t : ℕ),
          PlainComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N - N / 2) => x.1)
            (fun x => answer H (bipGraph x.1)) (1 / 3) →
          c * (N : ℝ) ^ (2 - ε) ≤ t) := by
  obtain ⟨v, H, inst, hc, hg, hconn, h2, c, hc0, N₀, hb⟩ := highGirth_bipLowerBound g hε
  exact ⟨v, H, inst, hc, hg, hconn, h2, c, hc0, N₀, fun N hN =>
    ⟨fun A t hA => (hb N hN).std A t hA, fun A t hA => (hb N hN).plain A t hA⟩⟩
