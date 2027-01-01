import QuantumQueryProblems.FourCycle

/-!
# Statement checks: the complete host, the affine estimate and the uniform lower bound

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/BlockUniform.lean

The driver of milestone A2 of `four-cycle/BLOCK_TRANSFER_PLAN.md` (`Subgraph.Complete`,
`Subgraph.Blocks.Affine`, `Subgraph.Blocks.Uniform`). It is kept apart from the drivers of the
other block milestones (`Test/BlockEndpoints.lean`, `Test/BlockExistence.lean`) so that the
parallel tracks do not edit the same driver. Each `example` restates a statement in full and
proves it by the library theorem, so that a change of statement fails this file:

* the definitions, pinned by `rfl`: the complete host, the resolvent of a vertex set, the affine
  map and its stack, the star form, the anchor, the constants, and the uniform parameters;
* the complete host (S8 will reuse it): its full graph, its copy count and the transport of a
  graph detector to a promised host detector;
* the affine estimate on every host: the copies through a vertex set, constant preservation, the
  per-copy bounds for `e ∈ C` and `e ∉ C`, move and order, block, the summed estimate, `CompBound`
  and the promised bound;
* the uniform bound: the bound at each size, the thresholds, and the lower bounds for connected
  patterns of minimum degree two, for two-connected patterns, and in the `Cost` form.

The tests: the regression of the plan's section 6 (`C₄` alone: the affine exponent is `19/18`,
the exponent of `Lower.detection_lower`), the six-cycle (`31/30`), and the exponent against
A1's `expo_uniform`.
-/

open SimpleGraph
open scoped SimpleGraph Matrix
open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle.Subgraph.Host
open QuantumQueryProblems.FourCycle.Subgraph.Blocks

/-! ## The definitions -/

example (n : ℕ) (i : Plain.OffDiag n) : (complete n).ends i = i.1 := rfl

section Definitions

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]
  (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density) {A : Type} [Fintype A] [DecidableEq A]

example (R : ℝ) (U : Finset W) :
    vertRes T H hE q R U = resolvent R ((negDist T H hE q).varOp (T.vertWeight U)) := rfl

example (R : ℝ) (C : T.Copy H) :
    affMap T H hE q R C = localMap T H hE q C 1 * vertRes T H hE q R (T.verts C.1) := rfl

example [Nonempty (T.Copy H)] (R : ℝ) :
    affUpsilon T H hE q R = stackMap T H hE q (affMap T H hE q R) := rfl

example (R : ℝ) (f : JVec (negDist T H hE q).Supp A) (w : W) (j : ι) :
    starForm T H hE q R f w j = (jInner ((negDist T H hE q).condDiff j * f)
      (vertRes T H hE q R {w} * ((negDist T H hE q).condDiff j * f))).re := rfl

example (e i : ι) :
    anchor T e i = if h : ∃ w ∈ T.verts {e}, w ∈ T.verts {i} then h.choose
      else (T.ends i).out.1 := rfl

example : affConst H = 2 ^ 19 * ((H.edgeFinset.card : ℝ) + 1) ^ 2 := rfl

example : copyBound V n = (2 * Fintype.card V : ℝ) ^ Fintype.card V * (n : ℝ) ^ Fintype.card V :=
  rfl

example (N : ℕ) :
    uniformP H N = cB H / 2 * (max (N : ℝ) 1) ^ (-uniformTheta (Fintype.card V)) := rfl

example (N : ℕ) : (uniformDensity H N).p = uniformP H N := rfl

example (N : ℕ) : uniformD H N = N * uniformP H N := rfl

example (N : ℕ) : uniformR H N = (uniformD H N ^ ((1 : ℝ) / 3)) ^ 2 := rfl

example : copyRatio V
    = (2 * Fintype.card V : ℝ) ^ Fintype.card V * 2 ^ Fintype.card V
      * (Fintype.card V).factorial := rfl

example : uniformConst H
    = 3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V * (cB H / 2) ^ ((1 : ℝ) / 6)
      / Real.sqrt (affConst H * copyRatio V * (3 + (Fintype.card V : ℝ) ^ 3)) := rfl

end Definitions

/-! ## The complete host -/

example (n : ℕ) : (complete n).top = ⊤ := complete_top n

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : ∀ u, ∃ w, H.Adj u w) {n : ℕ} (hn : 2 * Fintype.card V ≤ n) :
    n ^ Fintype.card V ≤ 2 ^ Fintype.card V * (Fintype.card V).factorial *
        ((complete n).slotCopies H).card ∧
      ((complete n).slotCopies H).card ≤ n ^ Fintype.card V :=
  card_slotCopies_complete_bounds hH hn

example {n : ℕ} (x : Plain.OffDiag n → Bool) :
    Lower.adjRead ((complete n).graph x) = padRead Plain.offIdx x :=
  adjRead_complete_graph x

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {A : QAlg (Sym2 (Fin n)) Bool Bool X} {t : ℕ} {ε : ℝ}
    (hA : XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin n) => Lower.adjRead G)
      (fun G => answer H G) ε) :
    XorComputesWithErrorOn (A.restrictIdx Plain.offIdx) t
      (fun x : (complete n).Promised H => x.1)
      (fun x => answer H ((complete n).graph x.1)) ε :=
  xorComputes_complete hA

/-! ## The affine estimate -/

section Affine

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]
  {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {q : Density} {A : Type} [Fintype A] [DecidableEq A]

example (X : Finset W) :
    (Finset.univ.filter fun C : T.Copy H => X ⊆ T.verts C.1).card * n ^ X.card
      ≤ (2 * Fintype.card V) ^ Fintype.card V * n ^ Fintype.card V :=
  card_copies_superset_mul_le T H X

example [Nonempty (T.Copy H)] (hm : 2 ≤ H.edgeFinset.card) {R : ℝ} (hR : 0 < R) :
    affUpsilon T H hE q R *ᵥ (negDist T H hE q).ket = (posMix T H hE q).ket :=
  affUpsilon_mulVec_ket hm hR

example (hm : 2 ≤ H.edgeFinset.card) {R : ℝ} (hR : 0 < R) (C : T.Copy H)
    (hr : rC T H hE q C ≤ 4) {e : ι} (he : e ∈ C.1) (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
        (fun x : (negDist T H hE q).Supp => x.1) (affMap T H hE q R C) e * f)
      ≤ 32 * H.edgeFinset.card / q.p * ∑ i ∈ C.1.erase e,
          jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R (T.verts C.1) * f))
        + 128 * ((H.edgeFinset.card : ℝ) + 1) ^ 2 / R ^ 2 * jNormSq f :=
  jNormSq_phaseComm_affMap_of_mem hm hR C hr he f

example (hm : 2 ≤ H.edgeFinset.card) {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G]
    {b d : ℝ} (C : T.Copy H)
    (hI : Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight (T.verts C.1)) wmax G b d)
    (hr : rC T H hE q C ≤ 4) {R : ℝ} (hR : 1 ≤ R) {e : ι} (he : e ∉ C.1)
    (f : JVec (negDist T H hE q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
        (fun x : (negDist T H hE q).Supp => x.1) (affMap T H hE q R C) e * f)
      ≤ 640 * H.edgeFinset.card * ((H.edgeFinset.card : ℝ) + 1) * q.p / R ^ 2 * jNormSq f
        + 512 * ((H.edgeFinset.card : ℝ) + 1) / R ^ 2 * ∑ i ∈ C.1,
            jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R (T.verts C.1) * f))
        + 4096 * H.edgeFinset.card * ((H.edgeFinset.card : ℝ) + 1) * wmax ^ 2 * b
          * (negDist T H hE q).infNormSq f :=
  jNormSq_phaseComm_affMap_of_not_mem hm C hI hr hR he f

example {R : ℝ} (hR : 0 < R) (C : T.Copy H) {e : ι} (he : e ∉ C.1)
    (hw : T.vertWeight (T.verts C.1) e = 0) :
    phaseComm (fun y : (posDist T H hE q C).Supp => y.1) (fun x : (negDist T H hE q).Supp => x.1)
      (affMap T H hE q R C) e = 0 :=
  phaseComm_affMap_eq_zero hR C he hw

example {U : Finset W} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}
    (hI : Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) wmax G b d) {R : ℝ}
    (hR : 1 ≤ R) {w : W} (hw : w ∈ U) (i : ι) (f : JVec (negDist T H hE q).Supp A) :
    jNormSq ((negDist T H hE q).condDiff i * (vertRes T H hE q R U * f))
      ≤ 4 * (jInner ((negDist T H hE q).condDiff i * f)
          (vertRes T H hE q R {w} * ((negDist T H hE q).condDiff i * f))).re
        + q.p / R * jNormSq f
        + 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (negDist T H hE q).infNormSq f :=
  jNormSq_condDiff_vertRes_le hI hR hw i f

example {w : W} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}
    (hI : Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight {w}) wmax G b d) {R : ℝ}
    (hR : 1 ≤ R) (f : JVec (negDist T H hE q).Supp A) :
    ∑ j ∈ T.star w, (jInner ((negDist T H hE q).condDiff j * f)
        (vertRes T H hE q R {w} * ((negDist T H hE q).condDiff j * f))).re
      ≤ 3 * R * jNormSq f
        + 16 * q.p ^ 2 * wmax ^ 3 * b / R ^ 2 * (negDist T H hE q).infNormSq f :=
  sum_star_jInner_le hI hR f

example (hm : 2 ≤ H.edgeFinset.card) (hn : 1 ≤ n) {R : ℝ} (hR : 1 ≤ R) {wmax : ℝ}
    (hw : 1 ≤ wmax) {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}
    (hI : ∀ U : Finset W, U.card ≤ Fintype.card V →
      Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) wmax G b d)
    (hr : ∀ C, rC T H hE q C ≤ 4) (e : ι) (f : JVec (negDist T H hE q).Supp A) :
    ∑ C : T.Copy H, jNormSq (phaseComm (fun y : (posDist T H hE q C).Supp => y.1)
        (fun x : (negDist T H hE q).Supp => x.1) (affMap T H hE q R C) e * f)
      ≤ affConst H * copyBound V n
          * (R / (q.p * n ^ 3) + 1 / (R * n ^ 2) + q.p / (R ^ 2 * n)) * jNormSq f
        + affConst H * copyBound V n * wmax ^ 3 * b * (negDist T H hE q).infNormSq f :=
  sum_jNormSq_phaseComm_affMap_le hm hn hR hw hI hr e f

example [Nonempty (T.Copy H)] (hm : 2 ≤ H.edgeFinset.card) (hn : 1 ≤ n)
    {R : ℝ} (hR : 1 ≤ R) {wmax : ℝ} (hw : 1 ≤ wmax) {G : (ι → Bool) → Prop} [DecidablePred G]
    {b d : ℝ}
    (hI : ∀ U : Finset W, U.card ≤ Fintype.card V →
      Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) wmax G b d)
    (hr : ∀ C, rC T H hE q C ≤ 4) (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
      (affUpsilon T H hE q R)
      (fun _ => (Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n
        * (R / (q.p * n ^ 3) + 1 / (R * n ^ 2) + q.p / (R ^ 2 * n))))
      (fun _ => (Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n * wmax ^ 3 * b))
      Y :=
  affine_compBound hm hn hR hw hI hr Y

example [Nonempty (T.Copy H)] (hm : 2 ≤ H.edgeFinset.card) (hn : 1 ≤ n)
    {R : ℝ} (hR : 1 ≤ R) {wmax : ℝ} (hw : 1 ≤ wmax) {G : (ι → Bool) → Prop} [DecidablePred G]
    {b d : ℝ}
    (hI : ∀ U : Finset W, U.card ≤ Fintype.card V →
      Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U) wmax G b d)
    (hr : ∀ C, rC T H hE q C ≤ 4) {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * Real.sqrt ((Fintype.card (T.Copy H) : ℝ)⁻¹ * (affConst H * copyBound V n
          * (R / (q.p * n ^ 3) + 1 / (R * n ^ 2) + q.p / (R ^ 2 * n) + n ^ 2 * wmax ^ 3 * b))) :=
  affine_promised_bound hm hn hR hw hI hr A t hA

end Affine

/-! ## The uniform bound -/

section Uniform

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) {N : ℕ}
    (hN : 2 * Fintype.card V ≤ N)
    (hk : ((Fintype.card V * momentOrder 8 N : ℕ) : ℝ) ^ Fintype.card V
      ≤ (N : ℝ) ^ (1 / ((Fintype.card V : ℝ) - 1)))
    (hD : 9 * Real.log N + Real.log 4 ≤ uniformD H N) (hD1 : 1 ≤ uniformD H N)
    {X : Type} [Fintype X] [DecidableEq X] (A : QAlg (Plain.OffDiag N) Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : (complete N).Promised H => x.1)
      (fun x => answer H ((complete N).graph x.1)) (1 / 3)) :
    uniformConst H * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1)))
      ≤ 192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2 :=
  uniform_complete_lower H hc hd hN hk hD hD1 A t hA

example (hv : 3 ≤ Fintype.card V) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop, 2 * Fintype.card V ≤ N
      ∧ ((Fintype.card V * momentOrder 8 N : ℕ) : ℝ) ^ Fintype.card V
        ≤ (N : ℝ) ^ (1 / ((Fintype.card V : ℝ) - 1))
      ∧ 9 * Real.log N + Real.log 4 ≤ uniformD H N
      ∧ 1 ≤ uniformD H N
      ∧ (Fintype.card V : ℝ) ^ 2
        ≤ c / 2 * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1))) :=
  eventually_uniform_thresholds H hv hc

example : 0 < uniformConst H := uniformConst_pos H

example (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (A : QAlg (Sym2 (Fin N)) Bool Bool X) (t : ℕ),
        XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => Lower.adjRead G)
          (fun G => answer H G) (1 / 3) →
        c * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1))) ≤ t :=
  min_degree_two_lower H hc hd

example (hb : NoCut H) (h3 : 3 ≤ Fintype.card V) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ {X : Type} [Fintype X] [DecidableEq X] (A : QAlg (Sym2 (Fin N)) Bool Bool X) (t : ℕ),
        XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => Lower.adjRead G)
          (fun G => answer H G) (1 / 3) →
        c * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1))) ≤ t :=
  two_connected_lower H hb h3

example (hb : NoCut H) (h3 : 3 ≤ Fintype.card V) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N t : ℕ, N₀ ≤ N → Cost H N t →
      c * (N : ℝ) ^ (1 + 1 / (6 * ((Fintype.card V : ℝ) - 1))) ≤ t :=
  two_connected_lower_cost H hb h3

/-- The exponent is A1's `expo_uniform` at `d = 1`. -/
example (hv : 2 ≤ Fintype.card V) :
    1 + 1 / (6 * ((Fintype.card V : ℝ) - 1))
      = 1 + (1 - uniformTheta (Fintype.card V)) * 1 / (2 * (1 + 2)) :=
  (expo_uniform hv).symm

end Uniform

/-! ## Tests -/

/-- **Regression (`C₄` alone)**: the affine exponent at the uniform density is `19/18`, the exponent
of `Lower.detection_lower`. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ {X : Type} [Fintype X] [DecidableEq X] (A : QAlg (Sym2 (Fin N)) Bool Bool X) (t : ℕ),
      XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => Lower.adjRead G)
        (fun G => answer (cycleGraph 4) G) (1 / 3) →
      c * (N : ℝ) ^ ((19 : ℝ) / 18) ≤ t := by
  have h := two_connected_lower (cycleGraph 4) (noCut_cycleGraph 4) (by simp)
  have e : (1 + 1 / (6 * ((Fintype.card (Fin 4) : ℝ) - 1))) = (19 : ℝ) / 18 := by
    simp only [Fintype.card_fin]
    norm_num
  rw [e] at h
  exact h

/-- The six-cycle: exponent `31/30`. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N t : ℕ, N₀ ≤ N → Cost (cycleGraph 6) N t →
    c * (N : ℝ) ^ ((31 : ℝ) / 30) ≤ t := by
  have h := two_connected_lower_cost (cycleGraph 6) (noCut_cycleGraph 6) (by simp)
  have e : (1 + 1 / (6 * ((Fintype.card (Fin 6) : ℝ) - 1))) = (31 : ℝ) / 30 := by
    simp only [Fintype.card_fin]
    norm_num
  rw [e] at h
  exact h

/-- The cycles satisfy the hypotheses of the minimum-degree-two form. -/
example : (cycleGraph 5).Connected ∧ ∀ u, 2 ≤ (cycleGraph 5).degree u := by
  have h3 : 3 ≤ Fintype.card (Fin 5) := by simp
  exact ⟨(noCut_cycleGraph 5).connected, (noCut_cycleGraph 5).two_le_degree h3⟩

/-- On the complete host every slot spans two vertices, and two distinct slots at least three. -/
example (n : ℕ) (i : Plain.OffDiag n) : ((complete n).verts {i}).card = 2 :=
  card_verts_singleton (complete n) i

example (n : ℕ) {e i : Plain.OffDiag n} (h : i ≠ e) :
    3 ≤ ((complete n).verts {e} ∪ (complete n).verts {i}).card :=
  three_le_card_verts_union (complete n) h
