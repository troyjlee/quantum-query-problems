import QuantumQueryProblems.FourCycle

/-!
# Statement checks: the finder part of milestone S5 of the subgraph plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/SubgraphFinder.lean

Each `example` restates a statement of the finder part of milestone S5 of
`four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 4) in full, with nothing abbreviated, and
proves it by the library theorem, so that a change of statement fails this file; the first
section pins the new definitions by `rfl`:

* the definitions: the promised inputs of a host, kept slots, the masked input and its index
  restriction, the indicator mask and the vertex set of a mask, the Walsh sign, normalization and
  transform, valid outputs, the slots inside a vertex set, the verifier's queries and decision,
  the finder's workspace and readout, and the stacked comparison map;
* masks (`Subgraph.Masks`): the copy of an input with one copy, the padded read, presence and
  copies under masking, the masked answer, the square host's promise, decoding, the orthogonality
  and unitarity of the Walsh transform and its coefficient `−2(−1)^{|S|}2^{−|S|}` at `1_S` for
  nonempty `S` (`−1/8` for four vertices);
* the verifier (`Subgraph.Verifier`): valid outputs on an input with one copy, a slot of a host
  with a copy, at most `|S|²` slots inside `S`, every one of them queried when `|S| ≤ v` (an
  output with `|S| > v` is rejected whatever the answers), acceptance, and the
  completeness and soundness hypotheses of `theorem_4_1`;
* the finder (`Subgraph.Finder`): the Walsh transform of the mask register, the query counts
  `48kt`, one mask sector within squared distance `4·2^{−k}`, success `(9/4)·4^{−v}` at
  `96(v + 2)t` value queries (pointwise and relationally), the stacked map with constant
  preservation (also for `P_C F_C^b`), the split of its query error and `CompBound` from
  per-copy bounds, the planted finding bound in both oracle models, and the promised bound
  `(3/2)·2^{−v} ≤ (192(v + 2)t + v²)·√(sup α + ∑ β)`.
-/

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density bsign bipGraph)
open scoped Matrix

/-! ## The definitions -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] (T : Host ι W n) (H : SimpleGraph V) :
    T.Promised H = {x : ι → Bool // (copies H (T.graph x)).card ≤ 1} :=
  rfl

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) (s : W → Bool) (i : ι) :
    T.Keeps s i = ∀ w ∈ T.ends i, s w = true :=
  rfl

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) (s : W → Bool) (x : ι → Bool) (i : ι) :
    T.maskIn s x i = (x i && decide (∀ w ∈ T.ends i, s w = true)) :=
  rfl

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) (s : W → Bool) (i : ι) :
    T.maskIdx s i = if ∀ w ∈ T.ends i, s w = true then some i else none :=
  rfl

example {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) (w : W) :
    vertMask S w = decide (w ∈ S) :=
  rfl

example {W : Type} [Fintype W] [DecidableEq W] (u : W → Bool) :
    maskSet u = Finset.univ.filter fun w => u w = true :=
  rfl

example {W : Type} [Fintype W] [DecidableEq W] (u s : W → Bool) :
    walshSign u s = ∏ w, if (u w && s w) = true then (-1 : ℝ) else 1 :=
  rfl

example {W : Type} [Fintype W] [DecidableEq W] :
    maskAmp W = (Real.sqrt (Fintype.card (W → Bool)))⁻¹ :=
  rfl

example {W : Type} [Fintype W] [DecidableEq W] (u s : W → Bool) :
    (walsh : Matrix (W → Bool) (W → Bool) ℂ) u s = ((walshSign u s * maskAmp W : ℝ) : ℂ) :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (y : ι → Bool) (S : Finset W) :
    T.VertsOut H y S = ∃ C ∈ T.slotCopies H, Present C y ∧ T.verts C = S :=
  rfl

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) (S : Finset W) :
    T.inner S = Finset.univ.filter fun i => ∀ w ∈ T.ends i, w ∈ S :=
  rfl

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) [Nonempty ι] (v : ℕ) (S : Finset W) (k : Fin (v ^ 2)) :
    T.verQry v S k = if h : k.1 < (T.inner S).card
      then ((T.inner S).equivFin.symm ⟨k.1, h⟩).1 else Classical.arbitrary ι :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    [Nonempty ι] :
    (T.copyVerifier H).qry = T.verQry (Fintype.card V) :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    [Nonempty ι] (S : Finset W) (bits : Fin (Fintype.card V ^ 2) → Bool) :
    (T.copyVerifier H).dec S bits = decide (S.card ≤ Fintype.card V ∧
      ∃ C ∈ T.slotCopies H, T.verts C ⊆ S ∧
        ∀ i ∈ C, ∃ k, T.verQry (Fintype.card V) S k = i ∧ bits k = true) :=
  rfl

example {ι W X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [Fintype X]
    [DecidableEq X] (k : ℕ) :
    FinderWS ι W X k = Σ _ : W → Bool, PowWork ι Bool (Option Bool × QBasis ι Bool X) (12 * k) :=
  rfl

example {ι W X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [Fintype X]
    [DecidableEq X] (k : ℕ) :
    (finderReadout k : QBasis ι Bool (FinderWS ι W X k) → Finset W)
      = sigReadout (W := fun _ : W → Bool => PowWork ι Bool (BankWS ι X) (12 * k))
          fun u _ => maskSet u :=
  rfl

example {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] (T : Host ι W n)
    (A : QAlg ι Bool Bool X) (t k : ℕ) :
    T.maskedFinder A t k
      = (T.finderRoutine A t k).toAlg (T.finderInit A k) (T.isQState_finderInit A k)
          (finderReadout k) :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) [Nonempty (T.Copy H)]
    (Φ : (C : T.Copy H) → Matrix (posDist T H hE q C).Supp (negDist T H hE q).Supp ℂ)
    (cy : (posMix T H hE q).Supp) (x : (negDist T H hE q).Supp) :
    stackMap T H hE q Φ cy x = ((Real.sqrt (Fintype.card (T.Copy H) : ℝ))⁻¹ : ℂ) *
      Φ cy.1.1 ⟨cy.1.2, posDist_mass_pos_of_posMix T H hE q cy⟩ x :=
  rfl

/-! ## Masks -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {x : ι → Bool} (hx : (copies H (T.graph x)).card = 1) :
    ∃ C ∈ T.slotCopies H, UniqueCopy T H C x :=
  Host.exists_uniqueCopy_of_card_eq_one hx

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) (s : W → Bool) (x : ι → Bool) :
    padRead (T.maskIdx s) x = T.maskIn s x :=
  T.padRead_maskIdx s x

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    {T : Host ι W n} {S : Finset ι} {s : W → Bool} {x : ι → Bool} :
    Present S (T.maskIn s x) ↔ Present S x ∧ ∀ w ∈ T.verts S, s w = true :=
  Host.present_maskIn_iff

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (s : W → Bool) (x : ι → Bool) :
    copies H (T.graph (T.maskIn s x)) ⊆ copies H (T.graph x) :=
  T.copies_maskIn_subset H s x

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (s : W → Bool) (x : ι → Bool) :
    (copies H (T.graph (T.maskIn s x))).card ≤ (copies H (T.graph x)).card :=
  T.card_copies_maskIn_le H s x

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {C : Finset ι} (hC : C ∈ T.slotCopies H) {x : ι → Bool} (hx : UniqueCopy T H C x)
    (s : W → Bool) :
    answer H (T.graph (T.maskIn s x)) = decide (∀ w ∈ T.verts C, s w = true) :=
  Host.answer_maskIn hC hx s

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {n : ℕ}
    {X : Type} [Fintype X] [DecidableEq X] {A : QAlg (Fin n × Fin n) Bool Bool X} {t : ℕ} {ε : ℝ}
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies H n n => x.1)
      (fun x => answer H (bipGraph x.1)) ε) :
    XorComputesWithErrorOn A t (fun x : (Host.square n).Promised H => x.1)
      (fun x => answer H ((Host.square n).graph x.1)) ε :=
  Host.xorComputes_square hA

example {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) : maskSet (vertMask S) = S :=
  maskSet_vertMask S

example {W : Type} [Fintype W] [DecidableEq W] (u u' : W → Bool) :
    ∑ s, walshSign u s * walshSign u' s
      = if u = u' then (Fintype.card (W → Bool) : ℝ) else 0 :=
  sum_walshSign_mul u u'

example {W : Type} [Fintype W] [DecidableEq W] :
    (walsh : Matrix (W → Bool) (W → Bool) ℂ) ∈ Matrix.unitaryGroup (W → Bool) ℂ :=
  walsh_mem_unitaryGroup

example {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) (hS : S.Nonempty) :
    ∑ s : W → Bool, walsh (vertMask S) s *
        (((maskAmp W * bsign (decide (∀ w ∈ S, s w = true)) : ℝ)) : ℂ)
      = (((-1) ^ (S.card + 1) * 2 / 2 ^ S.card : ℝ) : ℂ) :=
  walshCoeff_vertMask S hS

example {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) (hS : S.card = 4) :
    ∑ s : W → Bool, walsh (vertMask S) s *
        (((maskAmp W * bsign (decide (∀ w ∈ S, s w = true)) : ℝ)) : ℂ) = -1 / 8 :=
  walshCoeff_vertMask_of_card_eq_four S hS

/-! ## The verifier -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {C : Finset ι} (hC : C ∈ T.slotCopies H) {y : ι → Bool} (hy : UniqueCopy T H C y)
    (S : Finset W) :
    T.VertsOut H y S ↔ S = T.verts C :=
  Host.vertsOut_iff_of_uniqueCopy hC hy S

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) [Nonempty (T.Copy H)] : Nonempty ι :=
  Host.nonempty_slot (T := T) hE

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) (S : Finset W) : (T.inner S).card ≤ S.card ^ 2 :=
  T.card_inner_le S

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    {T : Host ι W n} [Nonempty ι] {v : ℕ} {S : Finset W} (hS : S.card ≤ v) {i : ι}
    (hi : i ∈ T.inner S) :
    ∃ k : Fin (v ^ 2), T.verQry v S k = i :=
  Host.exists_verQry_eq hS hi

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    [Nonempty ι] (y : ι → Bool) (S : Finset W) :
    (T.copyVerifier H).accepts y S = true ↔
      S.card ≤ Fintype.card V ∧ ∃ C ∈ T.slotCopies H, T.verts C ⊆ S ∧ Present C y :=
  T.copyVerifier_accepts_iff H y S

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    [Nonempty ι] {y : ι → Bool} {S : Finset W} (h : T.VertsOut H y S) :
    (T.copyVerifier H).accepts y S = true :=
  T.copyVerifier_accepts_of_vertsOut H h

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    [Nonempty ι] {y : ι → Bool} (hy : copies H (T.graph y) = ∅) (S : Finset W) :
    (T.copyVerifier H).accepts y S = false :=
  T.copyVerifier_rejects H hy S

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    [Nonempty ι] (hE : H.edgeFinset.Nonempty) (q : Density) [Nonempty (T.Copy H)] :
    ∀ y : (posMix T H hE q).Supp, ∀ o, T.VertsOut H (y : T.Copy H × (ι → Bool)).2 o →
      (T.copyVerifier H).accepts (y : T.Copy H × (ι → Bool)).2 o = true :=
  T.copyVerifier_complete H hE q

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    [Nonempty ι] (hE : H.edgeFinset.Nonempty) (q : Density) :
    ∀ x : (negDist T H hE q).Supp, ∀ o, (T.copyVerifier H).accepts (x : ι → Bool) o = false :=
  T.copyVerifier_sound H hE q

/-! ## The finder -/

example {ι W Y : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [Fintype Y]
    [DecidableEq Y] :
    (maskWalsh : Matrix (QBasis ι Bool (Σ _ : W → Bool, Y))
      (QBasis ι Bool (Σ _ : W → Bool, Y)) ℂ) ∈ Matrix.unitaryGroup _ ℂ :=
  maskWalsh_mem_unitaryGroup

example {ι W X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype X] [DecidableEq X] (T : Host ι W n) (A : QAlg ι Bool Bool X) (t k : ℕ)
    (s : W → Bool) :
    (T.signedRoutine A t k s).len = 48 * k * t :=
  T.signedRoutine_len A t k s

example {ι W X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype X] [DecidableEq X] (T : Host ι W n) (A : QAlg ι Bool Bool X) (t k : ℕ) :
    (T.finderRoutine A t k).len = 48 * k * t :=
  T.finderRoutine_len A t k

example {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] (T : Host ι W n)
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : QAlg ι Bool Bool X) (t k : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3))
    {x : ι → Bool} (hx : (copies H (T.graph x)).card ≤ 1) (s : W → Bool) :
    qNormSq ((T.signedRoutine A t k s).run x *ᵥ powInit (T.bankInit A) (12 * k)
        - ((bsign (answer H (T.graph (T.maskIn s x))) : ℝ) : ℂ) • powInit (T.bankInit A) (12 * k))
      ≤ 4 * (1 / 2) ^ k :=
  T.qNormSq_signedRun_sub_le H A t k hA hx s

example {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] (T : Host ι W n)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
    (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3))
    {x : ι → Bool} {C : Finset ι} (hC : C ∈ T.slotCopies H) (hx : UniqueCopy T H C x) :
    9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V
      ≤ (T.maskedFinder A t (2 * Fintype.card V + 4)).prob x (96 * (Fintype.card V + 2) * t)
          (T.verts C) :=
  T.maskedFinder_prob H hE A t hA hC hx

example {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] (T : Host ι W n)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
    (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3))
    {x : ι → Bool} (hx : (copies H (T.graph x)).card = 1) :
    9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V
      ≤ successProbOn (T.maskedFinder A t (2 * Fintype.card V + 4))
          (96 * (Fintype.card V + 2) * t) (fun y => y) (T.VertsOut H) x :=
  T.maskedFinder_successProbOn H hE A t hA hx

/-! ## The comparison map -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) [Nonempty (T.Copy H)]
    {Φ : (C : T.Copy H) → Matrix (posDist T H hE q C).Supp (negDist T H hE q).Supp ℂ}
    (hΦ : ∀ C, Φ C *ᵥ (negDist T H hE q).ket = (posDist T H hE q C).ket) :
    stackMap T H hE q Φ *ᵥ (negDist T H hE q).ket = (posMix T H hE q).ket :=
  stackMap_mulVec_ket T H hE q hΦ

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) [Nonempty (T.Copy H)] {d : ℕ}
    (hd : d < H.edgeFinset.card)
    (F : T.Copy H → Matrix (negDist T H hE q).Supp (negDist T H hE q).Supp ℂ)
    (hF : ∀ C, F C *ᵥ (negDist T H hE q).ket = (negDist T H hE q).ket) (b : ℕ) :
    stackMap T H hE q (fun C => localMap T H hE q C d * F C ^ b) *ᵥ (negDist T H hE q).ket
      = (posMix T H hE q).ket :=
  stackMap_localMap_mulVec_ket T H hE q hd F hF b

example {ι W V Y : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] (T : Host ι W n)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density)
    [Nonempty (T.Copy H)]
    (Φ : (C : T.Copy H) → Matrix (posDist T H hE q C).Supp (negDist T H hE q).Supp ℂ)
    (e : ι) (f : JVec (negDist T H hE q).Supp Y) :
    jNormSq (phaseComm (fun cy : (posMix T H hE q).Supp => cy.1.2)
        (fun x : (negDist T H hE q).Supp => x.1) (stackMap T H hE q Φ) e * f)
      = (Fintype.card (T.Copy H) : ℝ)⁻¹ * ∑ C : T.Copy H,
          jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
            (fun x : (negDist T H hE q).Supp => x.1) (Φ C) e * f) :=
  jNormSq_phaseComm_stackMap T H hE q Φ e f

example {ι W V Y : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] (T : Host ι W n)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density)
    [Nonempty (T.Copy H)]
    (Φ : (C : T.Copy H) → Matrix (posDist T H hE q C).Supp (negDist T H hE q).Supp ℂ)
    {α β : ι → ℝ}
    (h : ∀ (e : ι) (f : JVec (negDist T H hE q).Supp Y),
      (Fintype.card (T.Copy H) : ℝ)⁻¹ * ∑ C : T.Copy H,
          jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
            (fun x : (negDist T H hE q).Supp => x.1) (Φ C) e * f)
        ≤ α e * jNormSq f + β e * (negDist T H hE q).infNormSq f) :
    CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
      (stackMap T H hE q Φ) α β Y :=
  compBound_stackMap T H hE q Φ h

/-! ## The planted finding bound -/

example {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] (T : Host ι W n)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density)
    [Nonempty (T.Copy H)] (Υ : Matrix (posMix T H hE q).Supp (negDist T H hE q).Supp ℂ)
    (hΥ : Υ *ᵥ (negDist T H hE q).ket = (posMix T H hE q).ket) {α β : ι → ℝ}
    (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e) (A : QAlg ι Bool (Finset W) X) (t : ℕ)
    (h41 : CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2)
      (fun x => x) Υ α β (VerWS ι X (Fintype.card V ^ 2))) :
    Real.sqrt ((posMix T H hE q).avgXorSuccessProb A t (fun cy => cy.2)
        (fun cy o => T.VertsOut H cy.2 o))
      ≤ ((t : ℝ) + (Fintype.card V : ℝ) ^ 2) * Real.sqrt ((⨆ e, α e) + ∑ e, β e) :=
  finding_bound T H hE q Υ hΥ hα hβ A t h41

example {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] (T : Host ι W n)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density)
    [Nonempty (T.Copy H)] (Υ : Matrix (posMix T H hE q).Supp (negDist T H hE q).Supp ℂ)
    (hΥ : Υ *ᵥ (negDist T H hE q).ket = (posMix T H hE q).ket) {α β : ι → ℝ}
    (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e) (A : QAlg ι Bool (Finset W) X) (t : ℕ)
    (h41 : CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2)
      (fun x => x) Υ α β (VerWS ι (Option Bool × X) (Fintype.card V ^ 2))) :
    Real.sqrt ((posMix T H hE q).avgSuccessProb A t (fun cy => cy.2)
        (fun cy o => T.VertsOut H cy.2 o))
      ≤ (2 * (t : ℝ) + (Fintype.card V : ℝ) ^ 2) * Real.sqrt ((⨆ e, α e) + ∑ e, β e) :=
  finding_bound_std T H hE q Υ hΥ hα hβ A t h41

example {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] (T : Host ι W n)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density)
    [Nonempty (T.Copy H)] (Υ : Matrix (posMix T H hE q).Supp (negDist T H hE q).Supp ℂ)
    (hΥ : Υ *ᵥ (negDist T H hE q).ket = (posMix T H hE q).ket) {α β : ι → ℝ}
    (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e) (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3))
    (h41 : CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2)
      (fun x => x) Υ α β
      (VerWS ι (Option Bool × FinderWS ι W X (2 * Fintype.card V + 4)) (Fintype.card V ^ 2))) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * Real.sqrt ((⨆ e, α e) + ∑ e, β e) :=
  promised_finding_bound T H hE q Υ hΥ hα hβ A t hA h41

example {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] (T : Host ι W n)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density)
    [Nonempty (T.Copy H)] (Υ : Matrix (posMix T H hE q).Supp (negDist T H hE q).Supp ℂ)
    (hΥ : Υ *ᵥ (negDist T H hE q).ket = (posMix T H hE q).ket) {α β : ι → ℝ}
    (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e)
    (h41 : ∀ (Y : Type) [Fintype Y] [DecidableEq Y],
      CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x) Υ α β Y)
    (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * Real.sqrt ((⨆ e, α e) + ∑ e, β e) :=
  promised_finding_bound_of_forall T H hE q Υ hΥ hα hβ h41 A t hA
