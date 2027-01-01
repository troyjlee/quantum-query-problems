import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone S0 of the subgraph plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/SubgraphStatements.lean

Each `example` restates a statement of milestone S0 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`
in full, with nothing abbreviated, and proves it by the library theorem, so that a change of
statement fails this file:

* the checks of section 2.5 of the plan: the answer and the copies, invariance under isomorphism
  and under injective vertex maps (padding included), `C₄` against the four-cycle library, and
  the copies of `K₂,₃` (one in itself, six in `K₃,₃`, none without edges, `2·C(n,2)·C(n,3)` in
  `K_{n,n}`);
* the labelling count and the copies in the two hosts;
* the exponents of the four targets and the regression values `19/18`, `13/12` (`C₄`) and
  `21/20`, `53/50` (`C₆`);
* `InterpHyp` for the four patterns;
* the transport: `BipLowerBound` and its derived forms, the `C₄` restatement of Ta's bound and its
  form on all `N`-vertex graphs, which is the bound of `Quadratic.detection_lower`;
* yes and no inputs in every form above the proposed thresholds of section 2.3.
-/

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open scoped SimpleGraph
open QuantumQueryProblems.FourCycle QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle.Lower (PromisedBip adjRead fourCycleAnswer liftBip padIdx)
open QuantumQueryProblems.FourCycle.Plain (OffDiag offRead)

/-! ## The answer, the copies and the labellings -/

example {V U : Type} [Fintype V] [Fintype U] (H : SimpleGraph V) (G : SimpleGraph U) :
    answer H G = true ↔ (copies H G).Nonempty :=
  answer_eq_true_iff_nonempty

example {V U U' : Type} [Fintype V] [Fintype U] [Fintype U'] (H : SimpleGraph V)
    {G : SimpleGraph U} {G' : SimpleGraph U'} (e : G ≃g G') :
    (copies H G').card = (copies H G).card :=
  card_copies_iso e

example {V U U' : Type} (H : SimpleGraph V) {G : SimpleGraph U} {G' : SimpleGraph U'}
    (e : G ≃g G') :
    answer H G' = answer H G :=
  answer_iso e

example {V U U' : Type} [Fintype V] [Fintype U] [Fintype U'] [DecidableEq U']
    {H : SimpleGraph V} (G : SimpleGraph U) (hH : ∀ u, ∃ w, H.Adj u w) (f : U ↪ U') :
    copies H (G.map f) = (copies H G).image (Finset.map f.sym2Map) :=
  copies_map hH f

example {V U U' : Type} [Fintype V] [Fintype U] [Fintype U'] {H : SimpleGraph V}
    (G : SimpleGraph U) (hH : ∀ u, ∃ w, H.Adj u w) (f : U ↪ U') :
    (copies H (G.map f)).card = (copies H G).card :=
  card_copies_map hH f

example {V U U' : Type} {H : SimpleGraph V} (G : SimpleGraph U) (hH : ∀ u, ∃ w, H.Adj u w)
    (f : U ↪ U') :
    answer H (G.map f) = answer H G :=
  answer_map hH f

example {V U : Type} [Fintype V] [Fintype U] {H : SimpleGraph V} (G : SimpleGraph U)
    (hH : ∀ u, ∃ w, H.Adj u w) :
    (labelings H G).card = (copies H G).card * autCard H :=
  card_labelings_eq hH

example {V U : Type} [Fintype V] [Fintype U] {H : SimpleGraph V} (G : SimpleGraph U)
    {M : Type} [AddCommMonoid M] (hH : ∀ u, ∃ w, H.Adj u w) (w : Finset (Sym2 U) → M) :
    ∑ f ∈ labelings H G, w (copyOf H f) = autCard H • ∑ C ∈ copies H G, w C :=
  sum_labelings_eq hH w

example {V U : Type} [Fintype V] [Fintype U] (H : SimpleGraph V) (G : SimpleGraph U)
    (w : Finset (Sym2 U) → ℝ) (hw : ∀ C ∈ copies H G, 0 ≤ w C) :
    ∑ C ∈ copies H G, w C ≤ ∑ f ∈ labelings H G, w (copyOf H f) :=
  sum_copies_le w hw

/-! ## Four-cycles -/

example {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U) [DecidableRel G.Adj] :
    copies (SimpleGraph.cycleGraph 4) G = fourCycles G :=
  copies_cycleGraph_four

example {U : Type} (G : SimpleGraph U) :
    answer (SimpleGraph.cycleGraph 4) G = fourCycleAnswer G :=
  answer_cycleGraph_four G

example (a b : ℕ) : PromisedCopies (SimpleGraph.cycleGraph 4) a b = PromisedBip a b :=
  promisedCopies_cycleGraph_four a b

/-! ## Copies of `K₂,₃` -/

example {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Nonempty α] [Nonempty β] :
    (labelings (completeBipartiteGraph α β) (completeBipartiteGraph γ δ)).card =
      (Fintype.card γ).descFactorial (Fintype.card α) *
        (Fintype.card δ).descFactorial (Fintype.card β) +
      (Fintype.card δ).descFactorial (Fintype.card α) *
        (Fintype.card γ).descFactorial (Fintype.card β) :=
  card_labelings_completeBipartite

example : autCard K23 = 12 := autCard_K23

example : (copies K23 K23).card = 1 := card_copies_K23_K23

example : (copies K23 K33).card = 6 := card_copies_K23_K33

example {U : Type} [Fintype U] : copies K23 (⊥ : SimpleGraph U) = ∅ := copies_K23_bot

example (n : ℕ) :
    (copies K23 (completeBipartiteGraph (Fin n) (Fin n))).card = 2 * n.choose 2 * n.choose 3 :=
  card_copies_K23_square n

example (α β : Type) : bipGraph (fun _ : α × β => true) = completeBipartiteGraph α β :=
  bipGraph_true α β

example (α β : Type) : bipGraph (fun _ : α × β => false) = ⊥ :=
  bipGraph_false α β

/-! ## Copies in the hosts -/

example {V : Type} [Fintype V] {H : SimpleGraph V} (hH : ∀ u, ∃ w, H.Adj u w) {n : ℕ}
    (hn : 2 * Fintype.card V ≤ n) :
    n ^ Fintype.card V ≤ 2 ^ Fintype.card V * (Fintype.card V).factorial *
        (copies H (⊤ : SimpleGraph (Fin n))).card ∧
      (copies H (⊤ : SimpleGraph (Fin n))).card ≤ n ^ Fintype.card V :=
  copies_top_bounds hH hn

example {V : Type} [Fintype V] {H : SimpleGraph V} (c : H.Coloring Bool)
    (hH : ∀ u, ∃ w, H.Adj u w) {n : ℕ} (hn : 2 * Fintype.card V ≤ n) :
    n ^ Fintype.card V ≤ 2 ^ Fintype.card V * (Fintype.card V).factorial *
        (copies H (completeBipartiteGraph (Fin n) (Fin n))).card ∧
      (copies H (completeBipartiteGraph (Fin n) (Fin n))).card ≤
        2 ^ Fintype.card V * n ^ Fintype.card V :=
  copies_square_bounds c hH hn

/-! ## Exponents -/

example : expo K23 2 = 11 / 10 := expo_K23

example : expo K33 2 = 9 / 8 := expo_K33

example : expo C6 4 = 16 / 15 := expo_C6

example : expo heawood 4 = 17 / 15 := expo_heawood

example : expo (SimpleGraph.cycleGraph 4) 1 = 19 / 18 := expo_C4_one

example : expo (SimpleGraph.cycleGraph 4) 2 = 13 / 12 := expo_C4_two

example : expo C6 2 = 21 / 20 := expo_C6_two

example : expo C6 3 = 53 / 50 := expo_C6_three

/-! ## The hypotheses of the interpolation theorem -/

example : InterpHyp K23 2 := interpHyp_K23

example : InterpHyp K33 2 := interpHyp_K33

example : InterpHyp C6 4 := interpHyp_C6

example : InterpHyp heawood 4 := interpHyp_heawood

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hH : InterpHyp H d) : ∀ u, ∃ w, H.Adj u w :=
  hH.noIsolated

/-! ## The transport -/

example {n m : ℕ} (h : n ≤ m) (y : Fin n × Fin n → Bool) :
    bipGraph (padRead (padIdx (m := m)) y) = (bipGraph y).map (padEmb h) :=
  bipGraph_padRead h y

example {V : Type} [Fintype V] (H : SimpleGraph V) {n m N : ℕ} (h : n + m = N)
    (x : Fin n × Fin m → Bool) :
    (copies H (liftBip h x)).card = (copies H (bipGraph x)).card :=
  card_copies_liftBip h x

example {V : Type} (H : SimpleGraph V) {n m N : ℕ} (h : n + m = N) (x : Fin n × Fin m → Bool) :
    answer H (liftBip h x) = answer H (bipGraph x) :=
  answer_liftBip h x

example {V : Type} [Fintype V] {H : SimpleGraph V} {n m : ℕ} (hH : ∀ u, ∃ w, H.Adj u w)
    (h : n ≤ m) {W : Type} [Fintype W] [DecidableEq W] {A : QAlg (Fin n × Fin m) Bool Bool W}
    {t : ℕ} {ε : ℝ}
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies H n m => x.1)
      (fun x => answer H (bipGraph x.1)) ε) :
    XorComputesWithErrorOn (A.restrictIdx padIdx) t (fun x : PromisedCopies H n n => x.1)
      (fun x => answer H (bipGraph x.1)) ε :=
  promisedCopies_of_bip hH h hA

example {V : Type} [Fintype V] (H : SimpleGraph V) (N : ℕ) (L : ℝ) :
    BipLowerBound H N L ↔
      ∀ {W : Type} [Fintype W] [DecidableEq W]
        (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
        XorComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N - N / 2) => x.1)
          (fun x => answer H (bipGraph x.1)) (1 / 3) → L ≤ t :=
  Iff.rfl

example {V : Type} [Fintype V] {H : SimpleGraph V} {N : ℕ} {L : ℝ} (hH : ∀ u, ∃ w, H.Adj u w)
    (hsq : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Fin (N / 2) × Fin (N / 2)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N / 2) => x.1)
        (fun x => answer H (bipGraph x.1)) (1 / 3) → L ≤ t) :
    BipLowerBound H N L :=
  BipLowerBound.of_square hH hsq

example {V : Type} [Fintype V] {H : SimpleGraph V} {N : ℕ} {L : ℝ} (hB : BipLowerBound H N L)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N - N / 2) => x.1)
      (fun x => answer H (bipGraph x.1)) (1 / 3)) :
    L / 2 ≤ t :=
  hB.std A t hA

example {V : Type} [Fintype V] {H : SimpleGraph V} {N : ℕ} {L : ℝ} (hB : BipLowerBound H N L)
    {W : Type} [Fintype W] [DecidableEq W] (A : PAlg (Fin (N / 2) × Fin (N - N / 2)) Bool W)
    (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N - N / 2) => x.1)
      (fun x => answer H (bipGraph x.1)) (1 / 3)) :
    L ≤ t :=
  hB.plain A t hA

example {V : Type} [Fintype V] {H : SimpleGraph V} {N : ℕ} {L : ℝ} (hB : BipLowerBound H N L)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t
      (fun x : PromisedCopies H (N / 2) (N - N / 2) =>
        offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
      (fun x => answer H (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1)) (1 / 3)) :
    L ≤ t :=
  hB.plain_offDiag A t hA

example {V : Type} [Fintype V] {H : SimpleGraph V} {N : ℕ} {L : ℝ} (hB : BipLowerBound H N L)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G)
      (1 / 3)) :
    L ≤ t :=
  hB.detection A t hA

example {V : Type} [Fintype V] {H : SimpleGraph V} {N : ℕ} {L : ℝ} (hB : BipLowerBound H N L)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G) (1 / 3)) :
    L / 2 ≤ t :=
  hB.detection_std A t hA

example {V : Type} [Fintype V] {H : SimpleGraph V} {N : ℕ} {L : ℝ} (hB : BipLowerBound H N L)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => answer H G)
      (1 / 3)) :
    L ≤ t :=
  hB.detection_plain A t hA

/-! ## The `C₄` restatement of Ta's bound -/

example {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t
      (fun x : PromisedCopies (SimpleGraph.cycleGraph 4) (N / 2) (N - N / 2) => x.1)
      (fun x => answer (SimpleGraph.cycleGraph 4) (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  c4_unique_bipartite_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 20 ≤ N) :
    BipLowerBound (SimpleGraph.cycleGraph 4) N ((N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12) :=
  c4_bipLowerBound hN

/-- The derived form on all `N`-vertex graphs is the bound of `Quadratic.detection_lower`. -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer (SimpleGraph.cycleGraph 4) G) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  (c4_bipLowerBound hN).detection A t hA

/-! ## Yes and no inputs above the proposed thresholds -/

example {V : Type} [Fintype V] [Nonempty V] {H : SimpleGraph V} {N : ℕ}
    (c : H.Coloring Bool) (hH : ∀ u, ∃ w, H.Adj u w) (hN : 2 * Fintype.card V ≤ N) :
    (∃ x : PromisedCopies H (N / 2) (N - N / 2), answer H (bipGraph x.1) = true ∧
      (copies H (bipGraph x.1)).card = 1) ∧
    (∃ x : PromisedCopies H (N / 2) (N - N / 2), answer H (bipGraph x.1) = false ∧
      (copies H (bipGraph x.1)).card = 0) ∧
    (∃ G : SimpleGraph (Fin N), answer H G = true ∧ (copies H G).card = 1) ∧
    (∃ G : SimpleGraph (Fin N), answer H G = false ∧ (copies H G).card = 0) :=
  exists_yes_no c hH hN

example {N : ℕ} (hN : 10 ^ 300 ≤ N) :
    (∃ x : PromisedCopies K23 (N / 2) (N - N / 2), answer K23 (bipGraph x.1) = true ∧
      (copies K23 (bipGraph x.1)).card = 1) ∧
    (∃ x : PromisedCopies K23 (N / 2) (N - N / 2), answer K23 (bipGraph x.1) = false ∧
      (copies K23 (bipGraph x.1)).card = 0) ∧
    (∃ G : SimpleGraph (Fin N), answer K23 G = true ∧ (copies K23 G).card = 1) ∧
    (∃ G : SimpleGraph (Fin N), answer K23 G = false ∧ (copies K23 G).card = 0) :=
  exists_yes_no (sideColoring _ _) interpHyp_K23.noIsolated
    ((by norm_num : 2 * Fintype.card (Fin 2 ⊕ Fin 3) ≤ 10 ^ 2).trans
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN))

example {N : ℕ} (hN : 10 ^ 300 ≤ N) :
    (∃ x : PromisedCopies K33 (N / 2) (N - N / 2), answer K33 (bipGraph x.1) = true ∧
      (copies K33 (bipGraph x.1)).card = 1) ∧
    (∃ x : PromisedCopies K33 (N / 2) (N - N / 2), answer K33 (bipGraph x.1) = false ∧
      (copies K33 (bipGraph x.1)).card = 0) ∧
    (∃ G : SimpleGraph (Fin N), answer K33 G = true ∧ (copies K33 G).card = 1) ∧
    (∃ G : SimpleGraph (Fin N), answer K33 G = false ∧ (copies K33 G).card = 0) :=
  exists_yes_no (sideColoring _ _) interpHyp_K33.noIsolated
    ((by norm_num : 2 * Fintype.card (Fin 3 ⊕ Fin 3) ≤ 10 ^ 2).trans
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN))

example {N : ℕ} (hN : 10 ^ 400 ≤ N) :
    (∃ x : PromisedCopies C6 (N / 2) (N - N / 2), answer C6 (bipGraph x.1) = true ∧
      (copies C6 (bipGraph x.1)).card = 1) ∧
    (∃ x : PromisedCopies C6 (N / 2) (N - N / 2), answer C6 (bipGraph x.1) = false ∧
      (copies C6 (bipGraph x.1)).card = 0) ∧
    (∃ G : SimpleGraph (Fin N), answer C6 G = true ∧ (copies C6 G).card = 1) ∧
    (∃ G : SimpleGraph (Fin N), answer C6 G = false ∧ (copies C6 G).card = 0) :=
  exists_yes_no c6Coloring interpHyp_C6.noIsolated
    ((by norm_num : 2 * Fintype.card (Fin 6) ≤ 10 ^ 2).trans
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN))

example {N : ℕ} (hN : 10 ^ 400 ≤ N) :
    (∃ x : PromisedCopies heawood (N / 2) (N - N / 2), answer heawood (bipGraph x.1) = true ∧
      (copies heawood (bipGraph x.1)).card = 1) ∧
    (∃ x : PromisedCopies heawood (N / 2) (N - N / 2), answer heawood (bipGraph x.1) = false ∧
      (copies heawood (bipGraph x.1)).card = 0) ∧
    (∃ G : SimpleGraph (Fin N), answer heawood G = true ∧ (copies heawood G).card = 1) ∧
    (∃ G : SimpleGraph (Fin N), answer heawood G = false ∧ (copies heawood G).card = 0) :=
  exists_yes_no heawoodColoring interpHyp_heawood.noIsolated
    ((by norm_num [ZMod.card] : 2 * Fintype.card (ZMod 7 ⊕ ZMod 7) ≤ 10 ^ 2).trans
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN))
