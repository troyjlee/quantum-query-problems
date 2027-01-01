import QuantumQueryProblems.FourCycle

/-!
# Statement checks: G2 of the subgraph plan (random host and uniqueness)

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/CertificateGirth.lean

Each `example` restates a statement of G2 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`
(section 7; `high-girth-certificates.tex`, pp. 1–3) in full, with nothing abbreviated, and
proves it by the library theorem, so that a change of statement fails this file; the first
section pins the new definitions by `rfl`:

* the definitions: the edges inside a vertex set, the host exponent `α = (v − B)/m`, the
  exponent `γ` of (2), the hypotheses `GirthHyp`, matchings, the post-processed read, the
  overlap sum and the retained count, the read-off copy, the edge finder and its query count, the
  slot mask, the preimage of a vertex set, the present copies and their extensions, `e*`, the
  constants and densities of the random host, the extension constant, the low sets, and the
  biclique's `α` and `B`;
* the exponent identity `γ = B(m − (h − 1)Δ + (h − 1)/2)/(m(h + 1))`;
* König's theorem and its bound `|A| ≤ (h − 1)Δ` on sets without a matching of `h` edges;
* the post-processed read, the thinning that keeps exactly one certificate with probability at
  least `1/4 − W`, the edge finder's success `(9/4)·4^{−v}` and its masked average success;
* the counting lemma, the moment recursion, the three failure bounds of the random host and the
  good host;
* the low families and the crossing bound;
* the bound `c n^{γ − ξ}` on the promised square instance and `c N^{γ − ξ}` with a public
  bipartition;
* the bicliques: the hypotheses for `K_{r,s}`, the exponent of GZ Theorem 5.4, `65821/42800`, and
  the three bounds.

The bounds with a public bipartition are written out with the algorithm, the read and the promise
(`BipLowerBound` unfolded: an XOR-model algorithm with any finite workspace on the public parts
`Fin (N/2) × Fin (N − N/2)`, the input read as `bipGraph x`, the promise `PromisedCopies` of at most
one copy, error `1/3`); `Test/SubgraphStatements.lean` pins this unfolding by `Iff.rfl`.
-/

-- The workspace of the edge finder nests four layers of products; its `DecidableEq` instance
-- needs a larger instance size than the default.
set_option synthInstance.maxSize 1600

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle.Subgraph.Certificates
open Finset

/-! ## The definitions -/

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) :
    eIn H U = (H.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ U).card :=
  rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (B : ℝ) :
    hostExpo H B = ((Fintype.card V : ℝ) - B) / H.edgeFinset.card :=
  rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (h Δ : ℕ) (B : ℝ) :
    girthExpo H h Δ B
      = B / ((h : ℝ) + 1) * (1 - ((h : ℝ) - 1) * ((Δ : ℝ) - 1 / 2) / H.edgeFinset.card) :=
  rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (h Δ : ℕ) (B : ℝ) :
    GirthHyp H h Δ B ↔
      (Nonempty (H.Coloring Bool) ∧
        (∀ U : Finset V, U.Nonempty → U ≠ univ →
          Fintype.card V * eIn H U < H.edgeFinset.card * U.card) ∧
        1 ≤ h ∧ (∀ u, H.degree u ≤ Δ) ∧ (h - 1) * Δ < H.edgeFinset.card ∧ 0 < B ∧
        B ≤ Fintype.card V ∧
        ∀ U : Finset V, 2 * h ≤ U.card → B ≤ (U.card : ℝ) - hostExpo H B * eIn H U) :=
  ⟨fun hH => ⟨hH.1, hH.2, hH.3, hH.4, hH.5, hH.6, hH.7, hH.8⟩,
    fun hH => ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1,
      hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2⟩⟩

example {α β : Type} [DecidableEq α] [DecidableEq β] (M : Finset (α × β)) :
    IsMatching M ↔
      (Set.InjOn Prod.fst (M : Set (α × β)) ∧ Set.InjOn Prod.snd (M : Set (α × β))) :=
  Iff.rfl

example {ι O O' W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    [DecidableEq O] [DecidableEq O'] {v : ℕ} (A : QAlg ι Bool O W) (t : ℕ)
    (qry : O → Fin v → ι) (post : O → (Fin v → Bool) → O') :
    appendRead A t qry post =
      { A.appendVerifier t ⟨qry, fun _ _ => true⟩ with
        readout := fun p => post (A.readout (p.2.2.1.1.1, p.2.2.1.1.2, p.2.2.2)) p.2.2.1.2 } :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι)) (p : ℝ) :
    overlapSum F p = ∑ C ∈ F, ∑ C' ∈ F.filter (fun C' => C' ≠ C ∧ (C ∩ C').Nonempty),
      p ^ (C ∪ C').card :=
  rfl

example {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι)) (x y : ι → Bool) :
    bothCount F x y = (F.filter fun C => Present C x ∧ Present C y).card :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    [Nonempty ι] (S : Finset W) (bits : Fin (Fintype.card V ^ 2) → Bool) :
    readCands T H S bits = (T.slotCopies H).filter fun C => T.verts C ⊆ S ∧
      ∀ i ∈ C, ∃ k, T.verQry (Fintype.card V) S k = i ∧ bits k = true :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    [Nonempty ι] (S : Finset W) (bits : Fin (Fintype.card V ^ 2) → Bool) :
    readCopy T H S bits =
      if h : (readCands T H S bits).Nonempty then h.choose else ∅ :=
  rfl

example (v t : ℕ) : edgeQueries v t = 2 * (96 * (v + 2) * t) + v ^ 2 :=
  rfl

example {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] (T : Host ι W n)
    (H : SimpleGraph V) [DecidableRel H.Adj] [Nonempty ι] (A : QAlg ι Bool Bool X) (t : ℕ) :
    edgeFinder T H A t =
      appendRead (((T.maskedFinder A t (2 * Fintype.card V + 4)).simToXor
          (96 * (Fintype.card V + 2) * t)))
        (2 * (96 * (Fintype.card V + 2) * t)) (T.verQry (Fintype.card V)) (readCopy T H) :=
  rfl

example {ι : Type} (s : ι → Bool) (i : ι) :
    slotMask s i = if s i then some i else none :=
  rfl

example {V W : Type} [Fintype V] [DecidableEq W] (f : V ↪ W) (R : Finset W) :
    preIn f R = univ.filter fun u => f u ∈ R :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (g : ι → Bool) :
    presentCopies T H g = (T.slotCopies H).filter fun C => Present C g :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : Finset ι) (g : ι → Bool) :
    extCount T H M g = ((presentCopies T H g).filter fun C => M ⊆ C).card :=
  rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) :
    eStar H U = if U = univ then H.edgeFinset.card - 1 else eIn H U :=
  rfl

example (V : Type) [Fintype V] :
    copyConst V = 2 ^ (Fintype.card V + 1) * (Fintype.card V).factorial :=
  rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (B : ℝ) (n : ℕ) :
    hostDensity H B n = (n : ℝ) ^ (-hostExpo H B) :=
  rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (B : ℝ) (n : ℕ) :
    thinDensity H B n
      = copyConst V ^ ((H.edgeFinset.card : ℝ)⁻¹) * (n : ℝ) ^ (-(B / H.edgeFinset.card)) :=
  rfl

example (V : Type) [Fintype V] (r : ℕ) :
    extConst V r = ∑ U : Finset V, (r : ℝ) ^ U.card * 2 ^ (Fintype.card V - U.card) :=
  rfl

example {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (h : ℕ)
    (C : Finset (α × β)) :
    lowSets h C = C.powerset.filter fun A => ∀ M ∈ A.powerset, IsMatching M → M.card < h :=
  rfl

example (r s h : ℕ) :
    bicliqueAlpha r s h = ((r : ℝ) + s - 2 * h) / ((r : ℝ) * s - (h : ℝ) ^ 2) :=
  rfl

example (r s h : ℕ) :
    bicliqueB r s h = (r : ℝ) + s - bicliqueAlpha r s h * r * s :=
  rfl

/-! ## The exponent and König's theorem -/

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (h Δ : ℕ) (B : ℝ) (hm : H.edgeFinset.card ≠ 0) :
    girthExpo H h Δ B = B * ((H.edgeFinset.card : ℝ) - ((h : ℝ) - 1) * Δ + ((h : ℝ) - 1) / 2)
      / (H.edgeFinset.card * ((h : ℝ) + 1)) :=
  girthExpo_eq h Δ B hm

example {α β : Type} [DecidableEq α] [DecidableEq β] (A : Finset (α × β)) :
    ∃ M ⊆ A, IsMatching M ∧ ∃ (K₁ : Finset α) (K₂ : Finset β),
      (∀ e ∈ A, e.1 ∈ K₁ ∨ e.2 ∈ K₂) ∧ K₁.card + K₂.card ≤ M.card :=
  exists_matching_cover A

example {α β : Type} [DecidableEq α] [DecidableEq β] (A : Finset (α × β)) {h Δ : ℕ}
    (hM : ∀ M ⊆ A, IsMatching M → M.card < h)
    (h₁ : ∀ a, (A.filter fun e => e.1 = a).card ≤ Δ)
    (h₂ : ∀ b, (A.filter fun e => e.2 = b).card ≤ Δ) :
    A.card ≤ (h - 1) * Δ :=
  card_le_of_forall_matching_lt A hM h₁ h₂

/-! ## Uniqueness -/

example {ι O O' W X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    [DecidableEq O] [DecidableEq O'] [Fintype X] {v : ℕ} (A : QAlg ι Bool O W) (t : ℕ)
    (qry : O → Fin v → ι) (post : O → (Fin v → Bool) → O') (read : X → ι → Bool)
    (Good : X → O' → Prop) [∀ x, DecidablePred (Good x)] (x : X) :
    xorSuccessProbOn (appendRead A t qry post) (t + v) read Good x
      = xorSuccessProbOn A t read (fun x o => Good x (post o fun k => read x (qry o k))) x :=
  xorSuccessProbOn_appendRead A t qry post read Good x

example {ι : Type} [Fintype ι] [DecidableEq ι] {F : Finset (Finset ι)} {m : ℕ} (hm : m ≠ 0)
    (hF : ∀ C ∈ F, C.card = m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hFp : (F.card : ℝ) * p ^ m = 1) :
    ∃ y : ι → Bool, 1 / 4 - overlapSum F p
      ≤ ∑ x : ι → Bool, bernMass p x * (if bothCount F x y = 1 then (1 : ℝ) else 0) :=
  exists_mask_unique hm hF hp0 hp1 hFp

example {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] {T : Host ι W n}
    {H : SimpleGraph V} [DecidableRel H.Adj] [Nonempty ι] (hE : H.edgeFinset.Nonempty)
    (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3))
    {Y : Type} [Fintype Y] (read : Y → ι → Bool) (Good : Y → Finset ι → Prop)
    [∀ y, DecidablePred (Good y)] (y : Y) {C : Finset ι} (hC : C ∈ T.slotCopies H)
    (hu : UniqueCopy T H C (read y)) (hG : Good y C) :
    9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V
      ≤ xorSuccessProbOn (edgeFinder T H A t) (edgeQueries (Fintype.card V) t) read Good y :=
  edgeFinder_spec hE A t hA read Good y hC hu hG

example {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] {T : Host ι W n}
    {H : SimpleGraph V} [DecidableRel H.Adj] [Nonempty ι] (hE : H.edgeFinset.Nonempty)
    (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3))
    (s : ι → Bool) (F : Finset (Finset ι))
    (hF : ∀ C ∈ T.slotCopies H, Present C s → C ∈ F) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V * ∑ x : ι → Bool, bernMass p x *
        (if bothCount (T.slotCopies H) x s = 1 then (1 : ℝ) else 0)
      ≤ (FinDist.bern p hp0 hp1).avgXorSuccessProb ((edgeFinder T H A t).restrictIdx
          (slotMask s)) (edgeQueries (Fintype.card V) t) (fun x => x) (Found F) :=
  le_avgXorSuccessProb_edgeFinder hE A t hA s F hF hp0 hp1

/-! ## The random host -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    (S : Finset ι) (R : Finset W) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (P : Finset ι → Prop) [DecidablePred P] (Q : Finset V → Prop) [DecidablePred Q]
    (e : Finset V → ℕ)
    (hPQ : ∀ f ∈ labelings H T.top, P (slotsOf T H f) →
      Q (preIn f R) ∧ H.edgeFinset.card - e (preIn f R) ≤ (slotsOf T H f \ S).card) :
    ∑ C ∈ (T.slotCopies H).filter P, β ^ (C \ S).card
      ≤ ∑ U ∈ univ.filter Q, (R.card : ℝ) ^ U.card *
          (Fintype.card W : ℝ) ^ (Fintype.card V - U.card) * β ^ (H.edgeFinset.card - e U) :=
  sum_pow_sdiff_le S R hβ0 hβ1 P Q e hPQ

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    (M : Finset ι) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (κ : ℕ → ℝ) (hκ0 : ∀ r, 0 ≤ κ r)
    (hκ : ∀ S r, M ⊆ S → (T.verts S).card ≤ r →
      ∑ C ∈ (T.slotCopies H).filter (fun C => M ⊆ C), ρ ^ (C \ S).card ≤ κ r)
    (k : ℕ) (S : Finset ι) (r : ℕ) (hMS : M ⊆ S) (hSr : (T.verts S).card ≤ r) :
    ∑ g : ι → Bool, bernMass ρ g *
        ((if Present S g then (1 : ℝ) else 0) * (extCount T H M g : ℝ) ^ k)
      ≤ ρ ^ S.card * ∏ j ∈ range k, κ (r + Fintype.card V * j) :=
  moment_le M hρ0 κ hκ0 hκ k S r hMS hSr

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {h Δ : ℕ} {B : ℝ} (hH : GirthHyp H h Δ B) {n : ℕ} (hn : 2 * Fintype.card V ≤ n)
    (hn0 : 0 < n) :
    ∑ g : Fin n × Fin n → Bool, bernMass (hostDensity H B n) g *
        (if ((presentCopies (Host.square n) H g).card : ℝ) < (n : ℝ) ^ B / copyConst V
          then (1 : ℝ) else 0)
      ≤ ∑ U ∈ univ.filter (fun U : Finset V => 1 ≤ eIn H U),
          4 * (2 ^ Fintype.card V * (Fintype.card V).factorial) *
            ((Fintype.card V : ℝ) ^ U.card * 2 ^ (Fintype.card V - U.card)) *
            (n : ℝ) ^ (-((U.card : ℝ) - hostExpo H B * eIn H U)) :=
  prob_few_le hH hn hn0

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {h Δ : ℕ} {B : ℝ} (hH : GirthHyp H h Δ B) {n : ℕ} (hn0 : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : k ≠ 0) :
    ∑ g : Fin n × Fin n → Bool, bernMass (hostDensity H B n) g *
        (if ∃ M ∈ (univ : Finset (Fin n × Fin n)).powersetCard h,
          IsMatching M ∧ δ < (extCount (Host.square n) H M g : ℝ) then (1 : ℝ) else 0)
      ≤ ((n * n : ℕ) : ℝ) ^ h *
          (∏ j ∈ range k, extConst V (2 * h + Fintype.card V * j)) / δ ^ k :=
  prob_many_ext_le hH hn0 hδ hk

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {h Δ : ℕ} {B : ℝ} (hH : GirthHyp H h Δ B) {n : ℕ} (hn : 2 * Fintype.card V ≤ n)
    (hn0 : 0 < n) (hK : copyConst V ≤ n) :
    ∑ g : Fin n × Fin n → Bool, bernMass (hostDensity H B n) g *
        (if 1 / 8 < overlapSum (presentCopies (Host.square n) H g) (thinDensity H B n)
          then (1 : ℝ) else 0)
      ≤ ∑ U ∈ univ.filter (fun U : Finset V => 1 ≤ eIn H U),
          8 * (2 ^ Fintype.card V * copyConst V) *
            ((Fintype.card V : ℝ) ^ U.card * copyConst V * 2 ^ (Fintype.card V - U.card)) *
            (n : ℝ) ^ (-((U.card : ℝ) - (Fintype.card V : ℝ) *
              (if U = univ then (H.edgeFinset.card : ℝ) - 1 else eIn H U) /
                H.edgeFinset.card)) :=
  prob_overlap_le hH hn hn0 hK

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {h Δ : ℕ} {B : ℝ} (hH : GirthHyp H h Δ B) {ξ₁ : ℝ} (hξ : 0 < ξ₁) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ g : Fin n × Fin n → Bool,
      (n : ℝ) ^ B / copyConst V ≤ (presentCopies (Host.square n) H g).card ∧
      (∀ M : Finset (Fin n × Fin n), M.card = h → IsMatching M →
        (extCount (Host.square n) H M g : ℝ) ≤ (n : ℝ) ^ ξ₁) ∧
      overlapSum (presentCopies (Host.square n) H g) (thinDensity H B n) ≤ 1 / 8 :=
  eventually_exists_goodHost hH hξ

/-! ## Low sets and crossings -/

example {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : Finset (Finset (α × β))) {h Δ : ℕ} (hh : 1 ≤ h)
    (h₁ : ∀ C ∈ F, ∀ a, (C.filter fun e => e.1 = a).card ≤ Δ)
    (h₂ : ∀ C ∈ F, ∀ b, (C.filter fun e => e.2 = b).card ≤ Δ) :
    LowFamilies F (lowSets h) ((h - 1) * Δ) :=
  lowFamilies_lowSets F hh h₁ h₂

example {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : Finset (Finset (α × β))) {h : ℕ} (hh : 1 ≤ h) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ M : Finset (α × β), M.card = h → IsMatching M →
      ((F.filter fun C => M ⊆ C).card : ℝ) ≤ δ)
    (j : α × β) (S : Finset (α × β)) (hj : j ∉ S) :
    ((crossing F (lowSets h) j S).card : ℝ) ≤ δ * (S.card.choose (h - 1)) :=
  card_crossing_le F hh hδ hF j S hj

/-! ## The bound -/

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {h Δ : ℕ} {B : ℝ} (hH : GirthHyp H h Δ B) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {X : Type} [Fintype X] [DecidableEq X]
      (A : QAlg (Fin n × Fin n) Bool Bool X) (t : ℕ),
      XorComputesWithErrorOn A t (fun x : PromisedCopies H n n => x.1)
        (fun x => answer H (bipGraph x.1)) (1 / 3) →
      c * (n : ℝ) ^ (girthExpo H h Δ B - ξ) ≤ t :=
  girth_square_lower hH hξ

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {h Δ : ℕ} {B : ℝ} (hH : GirthHyp H h Δ B) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N - N / 2) => x.1)
        (fun x => answer H (bipGraph x.1)) (1 / 3) →
      c * (N : ℝ) ^ (girthExpo H h Δ B - ξ) ≤ t :=
  girth_bipLowerBound hH hξ

/-- The derived forms: the value-oracle model at half the bound. -/
example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {h Δ : ℕ} {B : ℝ} (hH : GirthHyp H h Δ B) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
      ComputesWithErrorOn A t (fun x : PromisedCopies H (N / 2) (N - N / 2) => x.1)
        (fun x => answer H (bipGraph x.1)) (1 / 3) →
      c * (N : ℝ) ^ (girthExpo H h Δ B - ξ) / 2 ≤ t := by
  obtain ⟨c, hc, N₀, hb⟩ := girth_bipLowerBound hH hξ
  exact ⟨c, hc, N₀, fun N hN _ _ _ A t hA => (hb N hN).std A t hA⟩

/-! ## Bicliques -/

example {r s h : ℕ} (hh : 1 ≤ h) (hhr : h < r) (hrs : r ≤ s) :
    GirthHyp (completeBipartiteGraph (Fin r) (Fin s)) h s (bicliqueB r s h) :=
  girthHyp_biclique hh hhr hrs

example {r h : ℕ} (hhr : h < r) :
    girthExpo (completeBipartiteGraph (Fin r) (Fin r)) h r (bicliqueB r r h)
      = 2 * h * r / (((h : ℝ) + 1) * ((r : ℝ) + h))
          * (1 - ((h : ℝ) - 1) / r + ((h : ℝ) - 1) / (2 * (r : ℝ) ^ 2)) :=
  girthExpo_biclique_self hhr

example :
    girthExpo (completeBipartiteGraph (Fin 100) (Fin 100)) 7 100 (bicliqueB 100 100 7)
      = 65821 / 42800 :=
  girthExpo_K100_7

example {r s h : ℕ} (hh : 1 ≤ h) (hhr : h < r) (hrs : r ≤ s) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun x : PromisedCopies (completeBipartiteGraph (Fin r) (Fin s)) (N / 2) (N - N / 2) =>
          x.1)
        (fun x => answer (completeBipartiteGraph (Fin r) (Fin s)) (bipGraph x.1)) (1 / 3) →
      c * (N : ℝ) ^ (bicliqueB r s h / ((h : ℝ) + 1)
        * (1 - ((h : ℝ) - 1) * ((s : ℝ) - 1 / 2) / ((r : ℝ) * s)) - ξ) ≤ t :=
  biclique_bipLowerBound hh hhr hrs hξ

example {r h : ℕ} (hh : 1 ≤ h) (hhr : h < r) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun x : PromisedCopies (completeBipartiteGraph (Fin r) (Fin r)) (N / 2) (N - N / 2) =>
          x.1)
        (fun x => answer (completeBipartiteGraph (Fin r) (Fin r)) (bipGraph x.1)) (1 / 3) →
      c * (N : ℝ) ^ (2 * h * r / (((h : ℝ) + 1) * ((r : ℝ) + h))
        * (1 - ((h : ℝ) - 1) / r + ((h : ℝ) - 1) / (2 * (r : ℝ) ^ 2)) - ξ) ≤ t :=
  biclique_self_bipLowerBound hh hhr hξ

example {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun x : PromisedCopies (completeBipartiteGraph (Fin 100) (Fin 100)) (N / 2)
          (N - N / 2) => x.1)
        (fun x => answer (completeBipartiteGraph (Fin 100) (Fin 100)) (bipGraph x.1)) (1 / 3) →
      c * (N : ℝ) ^ ((65821 / 42800 : ℝ) - ξ) ≤ t :=
  biclique_K100_7_bipLowerBound hξ
