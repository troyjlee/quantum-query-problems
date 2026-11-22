import QuantumQueryProblems.MinimumSTCut.Upper.BankUpdate
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import QuantumQueryProblems.MinimumSTCut.Upper.PeelingCredit

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! Counting live oriented incidences for amortized physical row reads. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset
variable {V : Type} [DecidableEq V]

/-- The first endpoint is the row to which an incidence is charged. -/
def liveIncidences (bank : Finset (V × V)) (readRows : Finset V) : Finset (V × V) :=
  bank.filter (fun p => p.1 ∉ readRows)

/-- An undirected acquisition is represented once in an arbitrary orientation. -/
def bothOrientations (fresh : Finset (V × V)) : Finset (V × V) :=
  fresh ∪ fresh.image Prod.swap

theorem liveIncidences_acquire (bank fresh : Finset (V × V)) (readRows : Finset V) :
    (liveIncidences (bank ∪ bothOrientations fresh) readRows).card ≤
      (liveIncidences bank readRows).card + 2 * fresh.card := by
  unfold liveIncidences
  rw [filter_union]
  apply (card_union_le _ _).trans
  unfold bothOrientations
  have H := (card_filter_le (s := fresh ∪ fresh.image Prod.swap)
    (p := fun p => p.1 ∉ readRows)).trans (card_union_le _ _)
  have I := card_image_le (s := fresh) (f := Prod.swap)
  omega

/-- Buffer the whole row before committing the two orientations of each record. -/
def orientedRow (v : V) (neighbors : Finset V) : Finset (V × V) :=
  neighbors.image (fun u => (v, u))

/-- Marking a row read removes every old charge at that row. New charges can
only be at the other endpoints of previously unknown edges. -/
theorem liveIncidences_peel (bank : Finset (V × V)) (readRows : Finset V) (v : V)
    (neighbors known : Finset V) (hv : v ∉ readRows)
    (hsub : known ⊆ neighbors)
    (hknown : ∀ u, u ∈ known ↔ (v, u) ∈ bank)
    (hsymm : ∀ u, (v, u) ∈ bank → (u, v) ∈ bank) :
    let P := (liveIncidences bank readRows).card
    let P' := (liveIncidences (bank ∪ bothOrientations (orientedRow v neighbors))
      (insert v readRows)).card
    P' + 2 * known.card ≤ P + neighbors.card := by
  dsimp
  let old := liveIncidences bank readRows
  let kept := liveIncidences bank (insert v readRows)
  let charges := orientedRow v known
  let adds := (neighbors \ known).image (fun u => (u, v))
  have hsplit : kept ∪ charges = old := by
    ext p
    rcases p with ⟨a, b⟩
    by_cases ha : a = v
    · subst a
      simp [kept, charges, old, liveIncidences, orientedRow, hv, hknown]
    · have hn : v ≠ a := Ne.symm ha
      simp [kept, charges, old, liveIncidences, orientedRow, ha, hn]
  have hd : Disjoint kept charges := by
    refine disjoint_left.mpr ?_
    rintro ⟨a, b⟩ ha hb
    have hne : a ≠ v := fun he => (mem_filter.mp ha).2 (mem_insert.mpr (Or.inl he))
    rcases mem_image.mp hb with ⟨u, _, hu⟩
    exact hne (congrArg Prod.fst hu.symm)
  have hcharges : charges.card = known.card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have ho : kept.card + known.card = old.card := by
    rw [← hcharges, ← card_union_of_disjoint hd, hsplit]
  have hnew : liveIncidences (bank ∪ bothOrientations (orientedRow v neighbors))
      (insert v readRows) ⊆ kept ∪ adds := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hp, hr⟩ := mem_filter.mp hp
    have hne : a ≠ v := fun he => hr (mem_insert.mpr (Or.inl he))
    rcases mem_union.mp hp with hb | hn
    · exact mem_union_left _ (mem_filter.mpr ⟨hb, hr⟩)
    rcases mem_union.mp hn with hf | hrev
    · rcases mem_image.mp hf with ⟨u, _, hu⟩
      exact (hne (congrArg Prod.fst hu.symm)).elim
    · obtain ⟨p, hp, he⟩ := mem_image.mp hrev
      obtain ⟨u, hu, he'⟩ := mem_image.mp hp
      subst p
      change (u, v) = (a, b) at he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      subst u
      subst b
      by_cases hk : a ∈ known
      · exact mem_union_left _ (mem_filter.mpr ⟨hsymm a ((hknown a).mp hk), hr⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨a, mem_sdiff.mpr ⟨hu, hk⟩, rfl⟩)
  have hb := (card_le_card hnew).trans (card_union_le _ _)
  have ha : adds.card ≤ neighbors.card - known.card := by
    dsimp [adds]
    exact card_image_le.trans (le_of_eq (card_sdiff_of_subset hsub))
  have hc := card_le_card hsub
  change _ + 2 * known.card ≤ old.card + neighbors.card
  omega

theorem known_card_le_live (bank : Finset (V × V)) (readRows : Finset V) (v : V)
    (known : Finset V) (hv : v ∉ readRows)
    (hk : ∀ u ∈ known, (v, u) ∈ bank) :
    known.card ≤ (liveIncidences bank readRows).card := by
  have hs : orientedRow v known ⊆ liveIncidences bank readRows := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨hk u hu, hv⟩
  have hc := card_le_card hs
  rwa [orientedRow, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)] at hc

section Graph
open MinimumCut
variable [Fintype V]

/-- The positive edges of the rational bank, counted in both orientations. -/
def bankIncidences (B : EdgeBank V) : Finset (V × V) :=
  univ.filter fun p => 0 < B.graph.w p.1 p.2

@[simp] theorem mem_bankIncidences (B : EdgeBank V) (v u : V) :
    (v, u) ∈ bankIncidences B ↔ u ∈ B.graph.nbrs v := by
  simp [bankIncidences, WGraph.nbrs]

theorem liveIncidences_bank_peel (B : EdgeBank V) (G : WGraph V)
    (R : Finset V) (v : V) (hv : v ∉ R) (hB : B.ExactFor G) :
    (liveIncidences (bankIncidences B ∪ bothOrientations (orientedRow v (G.nbrs v)))
      (insert v R)).card + 2 * (B.graph.nbrs v).card ≤
      (liveIncidences (bankIncidences B) R).card + G.deg v := by
  have hsub : B.graph.nbrs v ⊆ G.nbrs v := by
    intro u hu
    simp only [WGraph.nbrs, mem_filter, mem_univ, true_and] at hu ⊢
    unfold EdgeBank.graph at hu
    cases hr : B.record s(v, u) with
    | none => simp [hr] at hu
    | some a =>
      have he := hB _ _ hr
      rw [WGraph.wPair_mk] at he
      simpa [hr, he] using hu
  refine liveIncidences_peel _ _ _ _ _ hv hsub (fun u => (mem_bankIncidences B v u).symm) ?_
  intro u hu
  simpa [bankIncidences, B.graph.symm u v] using hu

theorem known_bank_card_le_live (B : EdgeBank V) (R : Finset V) (v : V)
    (hv : v ∉ R) :
    (B.graph.nbrs v).card ≤ (liveIncidences (bankIncidences B) R).card :=
  known_card_le_live _ _ _ _ hv (fun u => (mem_bankIncidences B v u).mpr)

theorem bankIncidences_merge_exact (G : WGraph V) (B delta : EdgeBank V)
    (hB : B.ExactFor G) (hD : delta.ExactFor G) :
    bankIncidences (mergeBank B delta) = bankIncidences B ∪ bankIncidences delta := by
  ext p
  rcases p with ⟨v, u⟩
  simp only [bankIncidences, mem_filter, mem_univ, true_and, mem_union]
  change 0 < ((B.record s(v, u)).orElse (fun _ => delta.record s(v, u))).getD 0 ↔
    0 < (B.record s(v, u)).getD 0 ∨ 0 < (delta.record s(v, u)).getD 0
  cases h₁ : B.record s(v, u) with
  | none => simp
  | some a =>
    cases h₂ : delta.record s(v, u) with
    | none => simp
    | some b =>
      have hab : a = b := (hB _ _ h₁).symm.trans (hD _ _ h₂)
      simp [hab]

theorem bankPeelingCredit_merge_row (G : WGraph V) (B delta : EdgeBank V)
    (R : Finset V) (v : V) (hv : v ∉ R)
    (hB : B.ExactFor G) (hD : delta.ExactFor G)
    (hrow : bankIncidences delta = bothOrientations (orientedRow v (G.nbrs v)))
    {D M : ℕ} (h : PeelingCredit D (liveIncidences (bankIncidences B) R).card M)
    (heligible : 2 * G.deg v ≤ 3 * (B.graph.nbrs v).card) :
    PeelingCredit (D + G.deg v)
      (liveIncidences (bankIncidences (mergeBank B delta)) (insert v R)).card M := by
  rw [bankIncidences_merge_exact G B delta hB hD, hrow]
  exact peelingCredit_peel h heligible (liveIncidences_bank_peel B G R v hv hB)

/-- An exact rational bank counts every positive unordered edge twice. -/
theorem bankIncidences_card (B : EdgeBank V) :
    (bankIncidences B).card = 2 * B.graph.edges.card := by
  let L : SimpleGraph V :=
    { Adj := fun u v => 0 < B.graph.w u v
      symm := ⟨fun u v h => by simpa only [B.graph.symm u v] using h⟩
      loopless := ⟨fun v h => by simp [B.graph.loopless v] at h⟩ }
  let _ : DecidableRel L.Adj := fun u v => inferInstanceAs (Decidable (0 < B.graph.w u v))
  let E : (bankIncidences B) ≃ L.Dart :=
    { toFun := fun p => ⟨p.val, (mem_filter.mp p.prop).2⟩
      invFun := fun a => ⟨a.toProd, mem_filter.mpr ⟨mem_univ _, a.adj⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun a => SimpleGraph.Dart.ext _ _ rfl }
  have he : L.edgeFinset = B.graph.edges := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [L, WGraph.edges]
  rw [← he, ← SimpleGraph.dart_card_eq_twice_card_edges, ← Fintype.card_coe]
  exact Fintype.card_congr E

/-- Exact acquisition cannot introduce more than two live incidences per
validated undirected record, even on an incomplete enumeration outcome. -/
theorem liveIncidences_merge_bank_le (G : WGraph V) (B delta : EdgeBank V)
    (R : Finset V) (hB : B.ExactFor G) (hD : delta.ExactFor G) :
    (liveIncidences (bankIncidences (mergeBank B delta)) R).card ≤
      (liveIncidences (bankIncidences B) R).card + 2 * delta.graph.edges.card := by
  rw [bankIncidences_merge_exact G B delta hB hD, liveIncidences, filter_union]
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  rw [← bankIncidences_card]
  exact card_filter_le _ _

/-- Charge the public worst-case cap (which may exceed the acquired count). -/
theorem bankPeelingCredit_merge_acquisition (G : WGraph V) (B delta : EdgeBank V)
    (R : Finset V) (hB : B.ExactFor G) (hD : delta.ExactFor G)
    {D M cap : ℕ} (hc : delta.graph.edges.card ≤ cap)
    (h : PeelingCredit D (liveIncidences (bankIncidences B) R).card M) :
    PeelingCredit D (liveIncidences (bankIncidences (mergeBank B delta)) R).card (M + cap) :=
  peelingCredit_acquire h ((liveIncidences_merge_bank_le G B delta R hB hD).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _))

end Graph

/-- Reserve a full row before reading any slot, even if this row is buffered
and the charge set is unchanged until the final query. -/
theorem peelingCredit_partial_row {D P M d k j : ℕ} (h : PeelingCredit D P M)
    (hk : k ≤ P) (he : 2 * d ≤ 3 * k) (hj : j ≤ d) :
    D + j ≤ 6 * M := by
  unfold PeelingCredit at h
  omega

end QuantumQueryProblems.MinimumSTCut.Upper
