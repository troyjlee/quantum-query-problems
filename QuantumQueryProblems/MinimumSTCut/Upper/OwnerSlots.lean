import QuantumQueryProblems.MinimumSTCut.Upper.SuccessfulRound
import QuantumQueryProblems.MinimumCut.Oracle

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

/-! Physical degree-layer slots and their owner filter. -/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {n : ℕ}

/-- Compare degree first, then the public vertex label. -/
def Owns (d : Fin n → ℕ) (v u : Fin n) : Prop :=
  d v < d u ∨ d v = d u ∧ v < u

instance (d : Fin n → ℕ) (v u : Fin n) : Decidable (Owns d v u) := by
  unfold Owns
  infer_instance

theorem owns_not_reverse {d : Fin n → ℕ} {v u : Fin n} (h : Owns d v u) :
    ¬ Owns d u v := by
  unfold Owns at *
  omega

theorem owns_or_reverse {d : Fin n → ℕ} {v u : Fin n} (h : v ≠ u) :
    Owns d v u ∨ Owns d u v := by
  have hh : v.val ≠ u.val := fun he => h (Fin.ext he)
  unfold Owns
  omega

theorem owns_degree {d : Fin n → ℕ} {v u : Fin n} (h : Owns d v u) : d v ≤ d u := by
  unfold Owns at h
  omega

abbrev BucketVertex (d : Fin n → ℕ) (h : ℕ) := {v : Fin n // h ≤ d v ∧ d v < 2 * h}
abbrev BucketSlot (d : Fin n → ℕ) (h : ℕ) := Σ v : BucketVertex d h, Fin (d v.val)

theorem bucketSlot_card_le (d : Fin n → ℕ) (h : ℕ) :
    Fintype.card (BucketSlot d h) ≤ 2 * n * h := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hh : ∑ v : BucketVertex d h, d v.val ≤ ∑ _ : BucketVertex d h, 2 * h :=
    sum_le_sum fun v _ => v.prop.2.le
  have hv : Fintype.card (BucketVertex d h) ≤ n := by
    simpa using Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : BucketVertex d h → Fin n))
  calc
    _ ≤ _ := hh
    _ = Fintype.card (BucketVertex d h) * (2 * h) := by simp
    _ ≤ n * (2 * h) := Nat.mul_le_mul_right _ hv
    _ = _ := by ring

/-- The public address into the ordinary adjacency array. -/
def bucketToArraySlot (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) {h : ℕ}
    (a : BucketSlot d h) : ArraySlot n d :=
  ⟨(a.1.val, ⟨a.2.val, a.2.isLt.trans_le (hd a.1.val)⟩), a.2.isLt⟩

def bucketQuery (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) {h : ℕ}
    (a : BucketSlot d h) : ArrayQuery n := .inr (bucketToArraySlot d hd a).val

theorem bucketToArraySlot_injective (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) (h : ℕ) :
    Function.Injective (bucketToArraySlot d hd (h := h)) := by
  intro a b he
  obtain ⟨a, i⟩ := a
  obtain ⟨b, j⟩ := b
  have h₁ : a.val = b.val := congrArg (fun p : ArraySlot n d => p.val.1) he
  have h₂ : a = b := Subtype.ext h₁
  subst b
  have h₃ : i.val = j.val := congrArg (fun p : ArraySlot n d => p.val.2.val) he
  have h₄ : i = j := Fin.ext h₃
  subst j
  rfl

private theorem degree_le_size (G : WGraph (Fin n)) (v : Fin n) : G.deg v ≤ n :=
  Nat.le_of_lt_succ (G.deg_lt_succ v)

theorem degree_lt_size (G : WGraph (Fin n)) (v : Fin n) : G.deg v < n := by
  have hv : v ∉ G.nbrs v := by simp [WGraph.nbrs, G.loopless]
  have hs : G.nbrs v ⊂ (univ : Finset (Fin n)) := by
    apply (ssubset_iff_of_subset (subset_univ _)).mpr
    exact ⟨v, mem_univ _, hv⟩
  simpa [WGraph.deg] using card_lt_card hs

abbrev GraphBucketSlot (G : WGraph (Fin n)) (h : ℕ) := BucketSlot G.deg h

def graphSlot {G : WGraph (Fin n)} {h : ℕ} (a : GraphBucketSlot G h) : ArraySlot n G.deg :=
  bucketToArraySlot G.deg (degree_le_size G) a

theorem graphSlot_some {G : WGraph (Fin n)} {nb : NbrTable n}
    (hnb : IsNbrTable G nb) {h : ℕ} (a : GraphBucketSlot G h) :
    ∃ u, nb (graphSlot a).val.1 (graphSlot a).val.2 = some u := by
  exact Option.isSome_iff_exists.mp
    ((hnb.isSome_iff (graphSlot a).val.1 (graphSlot a).val.2).mpr (graphSlot a).prop)

/-- Proof-level neighbor; the operational mask obtains it from the answer. -/
noncomputable def graphNeighbor {G : WGraph (Fin n)} {nb : NbrTable n}
    (hnb : IsNbrTable G nb) {h : ℕ} (a : GraphBucketSlot G h) : Fin n :=
  Classical.choose (graphSlot_some hnb a)

theorem graphNeighbor_spec {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    {h : ℕ} (a : GraphBucketSlot G h) :
    nb a.1.val (graphSlot a).val.2 = some (graphNeighbor hnb a) :=
  Classical.choose_spec (graphSlot_some hnb a)

theorem graphNeighbor_mem {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    {h : ℕ} (a : GraphBucketSlot G h) : graphNeighbor hnb a ∈ G.nbrs a.1.val :=
  hnb.mem_nbrs _ _ _ (graphNeighbor_spec hnb a)

noncomputable def slotEdge {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    {h : ℕ} (a : GraphBucketSlot G h) : Sym2 (Fin n) := s(a.1.val, graphNeighbor hnb a)

/-- Operational per-slot mask using just a single ordinary array response. -/
def slotMask {C : Type} (dec : C → ℚ) (d : Fin n → ℕ)
    (keep : Fin n → Fin n → ℚ → Bool) (v : Fin n) :
    ArrayAnswer n C → Option (Fin n × Fin n × C)
  | .inr (some (u, c)) =>
    if Owns d v u ∧ keep v u (dec c) = true then some (v, u, c) else none
  | _ => none

theorem slotMask_arrayRead {C : Type} {G : WGraph (Fin n)} {nb : NbrTable n}
    (hnb : IsNbrTable G nb) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (keep : Fin n → Fin n → ℚ → Bool) {h : ℕ} (a : GraphBucketSlot G h) :
    let v := a.1.val
    let u := graphNeighbor hnb a
    slotMask dec G.deg keep v (arrayRead code G nb (.inr (graphSlot a).val)) =
      if Owns G.deg v u ∧ keep v u (G.w v u) = true then some (v, u, code (G.w v u)) else none := by
  dsimp [arrayRead]
  have hs : nb (graphSlot a).val.1 (graphSlot a).val.2 = some (graphNeighbor hnb a) :=
    graphNeighbor_spec hnb a
  rw [hs]
  simp only [Option.map_some, slotMask]
  have hrow : (graphSlot a).val.1 = a.1.val := rfl
  rw [hrow]
  rw [hdec _ _ (mem_filter.mp (graphNeighbor_mem hnb a)).2]


/-- The smaller endpoint degree, independent of orientation. -/
def edgeMinDegree (d : Fin n → ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun v u => min (d v) (d u), fun v u => min_comm (d v) (d u)⟩

@[simp] theorem edgeMinDegree_mk (d : Fin n → ℕ) (v u : Fin n) :
    edgeMinDegree d s(v, u) = min (d v) (d u) := rfl

theorem minDegree_eq_owner {d : Fin n → ℕ} {v u : Fin n} (h : Owns d v u) :
    edgeMinDegree d s(v, u) = d v :=
  min_eq_left (owns_degree h)

variable {G : WGraph (Fin n)} {nb : NbrTable n}

abbrev LiveSlot (hnb : IsNbrTable G nb) (h : ℕ) (keep : Sym2 (Fin n) → Prop) :=
  {a : GraphBucketSlot G h // Owns G.deg a.1.val (graphNeighbor hnb a) ∧ keep (slotEdge hnb a)}

abbrev BucketEdge (G : WGraph (Fin n)) (h : ℕ) (keep : Sym2 (Fin n) → Prop) :=
  {e : Sym2 (Fin n) // e ∈ G.edges ∧
    h ≤ edgeMinDegree G.deg e ∧ edgeMinDegree G.deg e < 2 * h ∧ keep e}

noncomputable def ownedEdge (hnb : IsNbrTable G nb) {h : ℕ}
    {keep : Sym2 (Fin n) → Prop} (a : LiveSlot hnb h keep) : BucketEdge G h keep := by
  refine ⟨slotEdge hnb a.val, ?_, ?_, ?_, a.prop.2⟩
  · unfold slotEdge
    rw [mem_edges_mk]
    exact (mem_filter.mp (graphNeighbor_mem hnb a.val)).2
  · unfold slotEdge
    rw [minDegree_eq_owner a.prop.1]
    exact a.val.1.prop.1
  · unfold slotEdge
    rw [minDegree_eq_owner a.prop.1]
    exact a.val.1.prop.2

theorem ownedEdge_injective (hnb : IsNbrTable G nb) {h : ℕ}
    {keep : Sym2 (Fin n) → Prop} :
    Function.Injective (ownedEdge hnb (h := h) (keep := keep)) := by
  intro a b he
  have hab := congrArg Subtype.val he
  change s(a.val.1.val, graphNeighbor hnb a.val) = s(b.val.1.val, graphNeighbor hnb b.val) at hab
  rw [Sym2.eq_iff] at hab
  rcases hab with ⟨hx, hu⟩ | ⟨hx, hu⟩
  · apply Subtype.ext
    apply bucketToArraySlot_injective G.deg (degree_le_size G) h
    apply Subtype.ext
    apply Prod.ext hx
    apply hnb.injective a.val.1.val _ _ (graphNeighbor hnb a.val)
    · exact graphNeighbor_spec hnb a.val
    · rw [hx, hu]
      exact graphNeighbor_spec hnb b.val
  · exfalso
    have hb := b.prop.1
    rw [← hx, ← hu] at hb
    exact owns_not_reverse a.prop.1 hb

private theorem owner_slot_of_edge (hnb : IsNbrTable G nb) {h : ℕ}
    (keep : Sym2 (Fin n) → Prop) (v u : Fin n) (hv : Owns G.deg v u)
    (he : s(v, u) ∈ G.edges) (hl : h ≤ edgeMinDegree G.deg s(v, u))
    (hu : edgeMinDegree G.deg s(v, u) < 2 * h) (hk : keep s(v, u)) :
    ∃ a : LiveSlot hnb h keep, slotEdge hnb a.val = s(v, u) := by
  have hn : u ∈ G.nbrs v := by
    simpa [WGraph.nbrs] using (mem_edges_mk G v u).mp he
  obtain ⟨i, hi⟩ := hnb.surjective v u hn
  have hvalid : (i : ℕ) < G.deg v := by
    apply (hnb.isSome_iff v i).mp
    simp [hi]
  let a : GraphBucketSlot G h :=
    ⟨⟨v, by rw [minDegree_eq_owner hv] at hl hu; exact ⟨hl, hu⟩⟩, ⟨i.val, hvalid⟩⟩
  have hquery : (graphSlot a).val.2 = i := Fin.ext rfl
  have hNeighbor : graphNeighbor hnb a = u := by
    have h' := graphNeighbor_spec hnb a
    rw [hquery] at h'
    exact Option.some.inj (h'.symm.trans hi)
  have hx : slotEdge hnb a = s(v, u) := by
    unfold slotEdge
    rw [hNeighbor]
  exact ⟨⟨a, ⟨by simpa only [hNeighbor] using hv, hx.symm ▸ hk⟩⟩, hx⟩

theorem ownedEdge_surjective (hnb : IsNbrTable G nb) {h : ℕ}
    {keep : Sym2 (Fin n) → Prop} :
    Function.Surjective (ownedEdge hnb (h := h) (keep := keep)) := by
  intro ⟨e, he, hl, hu, hk⟩
  induction e using Sym2.ind with
  | h v u =>
    have hne : v ≠ u := by
      intro heq
      subst u
      simpa [G.loopless] using (mem_edges_mk G v v).mp he
    rcases owns_or_reverse (d := G.deg) hne with hv | hv
    · obtain ⟨a, ha⟩ := owner_slot_of_edge hnb keep v u hv he hl hu hk
      exact ⟨a, Subtype.ext ha⟩
    · have hswap : (s(u, v) : Sym2 (Fin n)) = s(v, u) := Sym2.eq_swap
      obtain ⟨a, ha⟩ := owner_slot_of_edge hnb keep u v hv
        (hswap.symm ▸ he) (hswap.symm ▸ hl) (hswap.symm ▸ hu) (hswap.symm ▸ hk)
      exact ⟨a, Subtype.ext (ha.trans hswap)⟩

/-- Every active physical slot corresponds to one undirected kept edge, with
its exact weight. The inverse is proof-level only. -/
noncomputable def ownerSlotEquiv (hnb : IsNbrTable G nb) (h : ℕ)
    (keep : Sym2 (Fin n) → Prop) : LiveSlot hnb h keep ≃ BucketEdge G h keep :=
  Equiv.ofBijective (ownedEdge hnb) ⟨ownedEdge_injective hnb, ownedEdge_surjective hnb⟩

@[simp] theorem ownerSlotEquiv_weight (hnb : IsNbrTable G nb) (h : ℕ)
    (keep : Sym2 (Fin n) → Prop) (a : LiveSlot hnb h keep) :
    G.wPair (ownerSlotEquiv hnb h keep a).val =
      G.w a.val.1.val (graphNeighbor hnb a.val) := rfl

theorem bucketEdge_card_le (hnb : IsNbrTable G nb) (h : ℕ) (keep : Sym2 (Fin n) → Prop) :
    letI : Fintype (BucketEdge G h keep) := Fintype.ofFinite _
    Fintype.card (BucketEdge G h keep) ≤ 2 * n * h := by
  classical
  letI : Fintype (BucketEdge G h keep) := Fintype.ofFinite _
  letI : Fintype (LiveSlot hnb h keep) := Fintype.ofFinite _
  rw [← Fintype.card_congr (ownerSlotEquiv hnb h keep)]
  exact (Fintype.card_le_of_injective Subtype.val
    (Subtype.val_injective : Function.Injective (Subtype.val : LiveSlot hnb h keep → _))).trans
      (bucketSlot_card_le G.deg h)

end QuantumQueryProblems.MinimumSTCut.Upper
