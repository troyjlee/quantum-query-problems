import QuantumQueryProblems.MinimumSTCut.Upper.BankUpdate
import QuantumQueryProblems.MinimumSTCut.Upper.AcquisitionBudget

set_option linter.style.header false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! Verified acquisition of one degree bucket using the physical adjacency oracle. -/

namespace QuantumQueryProblems.MinimumSTCut.Upper
open MinimumCut MinimumCut.Upper QuantumQueryComplexity Finset

variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

noncomputable local instance (d : Fin n → ℕ) (h : ℕ) : DecidableEq (BucketSlot d h) :=
  Classical.decEq _

noncomputable def acquisitionRecord (dec : C → ℚ) (d : Fin n → ℕ) (B : EdgeBank (Fin n))
    (old next : Partition (Fin n)) (j : ℕ) {h : ℕ}
    (r : BucketSlot d h × ArrayAnswer n C) : Option (Sym2 (Fin n) × ℚ) :=
  (slotMask dec d (acquireKeep d B old next j) r.1.1.val r.2).bind
    fun (v,u,c) => if v ≠ u ∧ 0 < dec c then some (s(v,u),dec c) else none

noncomputable def acquisitionMark (dec : C → ℚ) (d : Fin n → ℕ) (B : EdgeBank (Fin n))
    (old next : Partition (Fin n)) (j : ℕ) {h : ℕ}
    (a : BucketSlot d h) (x : ArrayAnswer n C) : Bool :=
  (acquisitionRecord dec d B old next j (a,x)).isSome

theorem acquisitionRecord_actual {G : WGraph (Fin n)} {nb : NbrTable n}
    (hnb : IsNbrTable G nb) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hd : ∀ v, G.deg v ≤ n) (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j : ℕ) {h : ℕ} (a : BucketSlot G.deg h) :
    acquisitionRecord dec G.deg B old next j (a, arrayRead code G nb (bucketQuery G.deg hd a)) =
      if Owns G.deg a.1.val (graphNeighbor hnb a) ∧
          acquireKeep G.deg B old next j a.1.val (graphNeighbor hnb a)
            (G.w a.1.val (graphNeighbor hnb a)) = true
      then some (slotEdge hnb a, G.wPair (slotEdge hnb a)) else none := by
  unfold acquisitionRecord
  change (slotMask dec G.deg _ a.1.val (arrayRead code G nb (.inr (graphSlot a).val))).bind _ = _
  rw [slotMask_arrayRead hnb code dec hdec]
  dsimp only
  split
  · have hp : 0 < G.w a.1.val (graphNeighbor hnb a) :=
      (mem_filter.mp (graphNeighbor_mem hnb a)).2
    have hn : a.1.val ≠ graphNeighbor hnb a := by
      intro he
      rw [← he, G.loopless] at hp
      exact (lt_irrefl _ hp)
    simp [hdec _ _ hp, hp, hn, slotEdge, WGraph.wPair_mk]
  · rfl

/-- Pick one decoded record per unordered edge, even on malformed inputs.
Soundness is separately obtained from exact physical rereads. -/
noncomputable def acquisitionDelta (dec : C → ℚ) (d : Fin n → ℕ) (B : EdgeBank (Fin n))
    (old next : Partition (Fin n)) (j : ℕ) {h : ℕ}
    (R : Finset (BucketSlot d h × ArrayAnswer n C)) : EdgeBank (Fin n) := by
  classical
  let hit (e : Sym2 (Fin n)) := ∃ (w : ℚ) (r : BucketSlot d h × ArrayAnswer n C), r ∈ R ∧
    acquisitionRecord dec d B old next j r = some (e,w)
  have props {r : BucketSlot d h × ArrayAnswer n C} {e : Sym2 (Fin n)} {w : ℚ}
      (hr : acquisitionRecord dec d B old next j r = some (e,w)) :
      0 < w ∧ ¬e.IsDiag := by
    unfold acquisitionRecord at hr
    cases he : slotMask dec d (acquireKeep d B old next j) r.1.1.val r.2 with
    | none => simp [he] at hr
    | some t =>
      obtain ⟨v,u,c⟩ := t
      simp only [he, Option.bind_some] at hr
      split at hr
      · rename_i hp
        obtain ⟨h1,h2⟩ := Prod.mk.inj (Option.some.inj hr)
        exact ⟨h2 ▸ hp.2, by rw [← h1]; simpa using hp.1⟩
      · contradiction
  refine { record := fun e => if he : hit e then some he.choose else none
           nonneg := ?_
           loopless := ?_ }
  · intro u v
    split
    · rename_i he
      obtain ⟨r,_,hr⟩ := he.choose_spec
      exact le_of_lt (props hr).1
    · simp
  · intro u
    split
    · rename_i he
      obtain ⟨r,_,hr⟩ := he.choose_spec
      exact ((props hr).2 (by simp)).elim
    · simp

theorem acquisitionDelta_hit (dec : C → ℚ) (d : Fin n → ℕ) (B : EdgeBank (Fin n))
    (old next : Partition (Fin n)) (j : ℕ) {h : ℕ}
    (R : Finset (BucketSlot d h × ArrayAnswer n C)) (e : Sym2 (Fin n)) :
    ((acquisitionDelta dec d B old next j R).record e).isSome ↔
    ∃ (w : ℚ) (r : BucketSlot d h × ArrayAnswer n C),
      r ∈ R ∧ acquisitionRecord dec d B old next j r = some (e,w) := by
  classical
  simp only [acquisitionDelta]
  split
  · rename_i hs
    exact ⟨fun _ => hs, fun _ => rfl⟩
  · rename_i hs
    exact ⟨(fun hh => by cases hh), fun h => (hs h).elim⟩

theorem acquisitionDelta_exact {G : WGraph (Fin n)} {nb : NbrTable n}
    (hnb : IsNbrTable G nb) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hd : ∀ v, G.deg v ≤ n) (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j : ℕ) {h : ℕ} (R : Finset (BucketSlot G.deg h × ArrayAnswer n C))
    (hsound : ∀ r ∈ R, arrayRead code G nb (bucketQuery G.deg hd r.1) = r.2) :
    (acquisitionDelta dec G.deg B old next j R).ExactFor G := by
  classical
  intro e w hw
  simp only [acquisitionDelta] at hw
  split at hw
  · rename_i he
    obtain ⟨r, hr, hh⟩ := he.choose_spec
    rcases r with ⟨a,x⟩
    change acquisitionRecord dec G.deg B old next j (a, x) = some (e, he.choose) at hh
    have ha : arrayRead code G nb (bucketQuery G.deg hd a) = x := hsound (a,x) hr
    rw [← ha, acquisitionRecord_actual hnb code dec hdec hd] at hh
    split at hh
    · have H := Prod.mk.inj (Option.some.inj hh)
      exact H.1 ▸ H.2.trans (Option.some.inj hw)
    · contradiction
  · contradiction


/-- The marked physical slots and sought undirected edges are in bijection. -/
noncomputable def acquisitionMarkEquiv {G : WGraph (Fin n)} {nb : NbrTable n}
    (hnb : IsNbrTable G nb) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hd : ∀ v, G.deg v ≤ n) (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j h : ℕ) :
    (markedSet (acquisitionMark dec G.deg B old next j)
      (arrayRead code G nb ∘ bucketQuery G.deg hd (h := h))) ≃ bandMarks G B old next j h := by
  classical
  let keep e := e ∈ residualEdges G B old ∧ edgeRatioIndex G e = j ∧ Crosses next e
  have hs (a : BucketSlot G.deg h) :
      a ∈ markedSet (acquisitionMark dec G.deg B old next j)
      (arrayRead code G nb ∘ bucketQuery G.deg hd (h := h)) ↔
      Owns G.deg a.1.val (graphNeighbor hnb a) ∧ keep (slotEdge hnb a) := by
    rw [markedSet, mem_filter]
    simp only [mem_univ, true_and, Function.comp_apply, acquisitionMark]
    rw [acquisitionRecord_actual hnb code dec hdec hd]
    have hp := (mem_filter.mp (graphNeighbor_mem hnb a)).2
    simp only [apply_ite Option.isSome, Option.isSome_some, Option.isSome_none,
      ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
    simp [acquireKeep_spec G B old next j _ _ hp, keep, slotEdge]
  have he (e : Sym2 (Fin n)) : e ∈ bandMarks G B old next j h ↔
      e ∈ G.edges ∧ h ≤ edgeMinDegree G.deg e ∧
        edgeMinDegree G.deg e < 2 * h ∧ keep e := by
    rw [bandMarks, mem_filter]
    constructor
    · rintro ⟨hr,hl,hh,hj,hn⟩
      exact ⟨(mem_filter.mp hr).1, hl, hh, hr, hj, hn⟩
    · rintro ⟨_,hl,hh,hr,hj,hn⟩
      exact ⟨hr,hl,hh,hj,hn⟩
  exact (Equiv.subtypeEquivRight hs).trans
    ((ownerSlotEquiv hnb h keep).trans (Equiv.subtypeEquivRight fun e => (he e).symm))

@[simp] theorem acquisitionMarkEquiv_val {G : WGraph (Fin n)} {nb : NbrTable n}
    (hnb : IsNbrTable G nb) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hd : ∀ v, G.deg v ≤ n) (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j h : ℕ) (a) :
    (acquisitionMarkEquiv hnb code dec hdec hd B old next j h a).val = slotEdge hnb a.val := rfl


theorem acquisition_true_result {G : WGraph (Fin n)} {nb : NbrTable n}
    (hnb : IsNbrTable G nb) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hd : ∀ v, G.deg v ≤ n) (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j h t : ℕ) (hc : (bandMarks G B old next j h).card ≤ t) :
    ∃ R, enumUpTo (acquisitionMark dec G.deg B old next j) t
      (arrayRead code G nb ∘ bucketQuery G.deg hd (h := h)) = some R ∧
      ∀ e ∈ bandMarks G B old next j h,
        ((acquisitionDelta dec G.deg B old next j R).record e).isSome := by
  classical
  let x := arrayRead code G nb ∘ bucketQuery G.deg hd (h := h)
  let S := markedSet (acquisitionMark dec G.deg B old next j) x
  let E := acquisitionMarkEquiv hnb code dec hdec hd B old next j h
  have eqc : S.card = (bandMarks G B old next j h).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr E
  let R := S.image fun i => (i,x i)
  refine ⟨R, by simp [enumUpTo, x, S, R, show S.card ≤ t from eqc ▸ hc], ?_⟩
  intro e he
  let a := E.symm ⟨e,he⟩
  have hae : slotEdge hnb a.val = e := by
    rw [← acquisitionMarkEquiv_val hnb code dec hdec hd B old next j h a]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨e,he⟩)
  have hmem : (a.val, x a.val) ∈ R := mem_image.mpr ⟨_,a.prop,rfl⟩
  have hm := (mem_filter.mp a.prop).2
  change (acquisitionRecord dec G.deg B old next j (a.val, x a.val)).isSome = true at hm
  apply (acquisitionDelta_hit _ _ _ _ _ _ _ _).mpr
  refine ⟨G.wPair e, _, hmem, ?_⟩
  change acquisitionRecord dec G.deg B old next j
    (a.val, arrayRead code G nb (bucketQuery G.deg hd a.val)) = some (e, G.wPair e)
  rw [acquisitionRecord_actual hnb code dec hdec hd, hae]
  change (acquisitionRecord dec G.deg B old next j
    (a.val, arrayRead code G nb (bucketQuery G.deg hd a.val))).isSome = true at hm
  rw [acquisitionRecord_actual hnb code dec hdec hd] at hm
  split at hm <;> simp_all

/-- Each acquired undirected edge comes from one of the capped physical records. -/
theorem acquisitionDelta_card_le (dec : C → ℚ) (d : Fin n → ℕ) (B : EdgeBank (Fin n))
    (old next : Partition (Fin n)) (j : ℕ) {h : ℕ}
    (R : Finset (BucketSlot d h × ArrayAnswer n C)) :
    (acquisitionDelta dec d B old next j R).graph.edges.card ≤ R.card := by
  classical
  let D := acquisitionDelta dec d B old next j R
  let f (r : BucketSlot d h × ArrayAnswer n C) :=
    (acquisitionRecord dec d B old next j r).map Prod.fst
  have hs : D.graph.edges.image some ⊆ R.image f := by
    intro o ho
    obtain ⟨e, he, rfl⟩ := mem_image.mp ho
    have hpos : 0 < D.graph.wPair e := by
      simpa [WGraph.edges, mem_filter] using he
    have hval : (D.record e).isSome := by
      induction e using Sym2.ind with
      | _ u v =>
        rw [WGraph.wPair_mk] at hpos
        cases hh : D.record s(u,v)
        · simp [EdgeBank.graph, hh] at hpos
        · simp
    obtain ⟨w,r,hr,hw⟩ := (acquisitionDelta_hit _ _ _ _ _ _ _ _).mp hval
    exact mem_image.mpr ⟨r,hr,by simp [f,hw]⟩
  rw [← card_image_of_injective _ (Option.some_injective _)]
  exact (card_le_card hs).trans card_image_le

/-- On any sound enumeration output, the graph of the delta is contained in
the current bucket's new-edge marks, even if enumeration missed some. -/
theorem acquisitionDelta_edges_subset {G : WGraph (Fin n)} {nb : NbrTable n}
    (hnb : IsNbrTable G nb) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hd : ∀ v, G.deg v ≤ n) (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j : ℕ) {h : ℕ} (R : Finset (BucketSlot G.deg h × ArrayAnswer n C))
    (hsound : ∀ r ∈ R, arrayRead code G nb (bucketQuery G.deg hd r.1) = r.2) :
    (acquisitionDelta dec G.deg B old next j R).graph.edges ⊆ bandMarks G B old next j h := by
  classical
  let D := acquisitionDelta dec G.deg B old next j R
  intro e he
  have hpos : 0 < D.graph.wPair e := by
    simpa [WGraph.edges, mem_filter] using he
  have hval : (D.record e).isSome := by
    induction e using Sym2.ind with
    | _ u v =>
      rw [WGraph.wPair_mk] at hpos
      cases hh : D.record s(u,v)
      · simp [EdgeBank.graph, hh] at hpos
      · simp
  obtain ⟨w,⟨a,x⟩,hr,hw⟩ := (acquisitionDelta_hit _ _ _ _ _ _ _ _).mp hval
  have ha : arrayRead code G nb (bucketQuery G.deg hd a) = x := hsound (a,x) hr
  rw [← ha] at hw
  have ham : a ∈ markedSet (acquisitionMark dec G.deg B old next j)
      (arrayRead code G nb ∘ bucketQuery G.deg hd (h := h)) := by
    rw [markedSet, mem_filter]
    exact ⟨mem_univ _, by simp [acquisitionMark, Function.comp_apply, hw]⟩
  rw [acquisitionRecord_actual hnb code dec hdec hd] at hw
  split at hw
  · have hh := (Prod.mk.inj (Option.some.inj hw)).1
    rw [← hh]
    let a' := (acquisitionMarkEquiv hnb code dec hdec hd B old next j h ⟨a,ham⟩)
    exact a'.prop
  · contradiction

open scoped Classical in
/-- The same physical program works for every graph and row order with the
public degree function. Every positive-probability accepted record is exact;
the full wanted edge set is present with high probability under the cap. -/
theorem exists_physicalAcquisition (dec : C → ℚ) (d : Fin n → ℕ)
    (hd : ∀ v, d v ≤ n) (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j h K s : ℕ) (hs : 1 ≤ s) :
    let N := Fintype.card (BucketSlot d h)
    let t := acquisitionCap n K N h
    ∃ p : Prog (ArrayQuery n) (ArrayAnswer n C)
      (Option (Finset (BucketSlot d h × ArrayAnswer n C))),
      p.budget ≤ 4 * s * enumBudget N t + t ∧
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), G.deg = d →
        IsNbrTable G nb →
        ∀ (code : ℚ → C), (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) →
        (∀ R, 0 < p.law (arrayRead code G nb) (some R) →
          R.card ≤ t ∧ (acquisitionDelta dec d B old next j R).ExactFor G ∧
          (acquisitionDelta dec d B old next j R).graph.edges ⊆ bandMarks G B old next j h ∧
          (acquisitionDelta dec d B old next j R).graph.edges.card ≤ t) ∧
        ((bandMarks G B old next j h).card ≤ t →
          ∃ R, 1 - (1 / 2 : ℝ) ^ s ≤ p.law (arrayRead code G nb) (some R) ∧
           ∀ e ∈ bandMarks G B old next j h,
             ((acquisitionDelta dec d B old next j R).record e).isSome) := by
  dsimp only
  let t := acquisitionCap n K (Fintype.card (BucketSlot d h)) h
  obtain ⟨p, hp, hgood, hsound⟩ :=
    exists_checked_enum_prog (bucketQuery d hd (h := h))
      (acquisitionMark dec d B old next j) t s hs
  refine ⟨p, hp, ?_⟩
  intro G nb hgd hnb code hdec
  subst d
  constructor
  · intro R hr
    have H := hsound (arrayRead code G nb) R (by
      convert hr using 2)
    exact ⟨H.1.1, acquisitionDelta_exact hnb code dec hdec hd B old next j R H.2,
      acquisitionDelta_edges_subset hnb code dec hdec hd B old next j R H.2,
      (acquisitionDelta_card_le dec G.deg B old next j R).trans H.1.1⟩
  · intro hcap
    obtain ⟨R, hR, hcov⟩ := acquisition_true_result hnb code dec hdec hd B old next j h _ hcap
    refine ⟨R, ?_, hcov⟩
    have hp := hgood (arrayRead code G nb)
    rw [hR] at hp
    convert hp using 2


end QuantumQueryProblems.MinimumSTCut.Upper
