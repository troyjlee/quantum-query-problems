import QuantumQueryProblems.MinimumSTCut.Lower.Padding
import QuantumQueryProblems.MinimumCut.Oracle
import QuantumQueryProblems.MinimumCut.Lower.Transfer

set_option linter.style.header false

/-!
# Ordered arrays after appending source leaves

Appending higher-labelled leaves preserves the ranks of old neighbors. The suffix of
each old row depends only on the public old degree, and each new row is public.
-/

namespace QuantumQueryProblems.MinimumSTCut.Lower

open Finset MinimumCut
open MinimumCut.Lower (IsLocal)

/-- The `t`-th element of a sorted finset has exactly `t` smaller elements. -/
private lemma card_filter_lt_orderEmbOfFin {n : ℕ} (s : Finset (Fin n)) {k : ℕ}
    (h : s.card = k) (t : Fin k) :
    (s.filter (· < s.orderEmbOfFin h t)).card = t := by
  have : s.filter (· < s.orderEmbOfFin h t) = (Iio t).map (s.orderEmbOfFin h).toEmbedding := by
    ext y
    simp only [mem_filter, mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hy, hlt⟩
      have : y ∈ Set.range (s.orderEmbOfFin h) := by
        rw [range_orderEmbOfFin]; exact hy
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, (s.orderEmbOfFin h).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, (s.orderEmbOfFin h).lt_iff_lt.mpr hj⟩
  rw [this, card_map, Fin.card_Iio]

/-- Characterization of the `t`-th element of a sorted finset. -/
private lemma orderEmbOfFin_eq_iff {n : ℕ} (s : Finset (Fin n)) (t : ℕ) (ht : t < s.card)
    (c : Fin n) :
    s.orderEmbOfFin rfl ⟨t, ht⟩ = c ↔ c ∈ s ∧ (s.filter (· < c)).card = t := by
  constructor
  · rintro rfl
    exact ⟨orderEmbOfFin_mem _ _ _, card_filter_lt_orderEmbOfFin s rfl ⟨t, ht⟩⟩
  · rintro ⟨hc, hcard⟩
    set d := s.orderEmbOfFin rfl ⟨t, ht⟩ with hd
    have hdmem : d ∈ s := orderEmbOfFin_mem _ _ _
    have hdcard : (s.filter (· < d)).card = t := card_filter_lt_orderEmbOfFin s rfl ⟨t, ht⟩
    rcases lt_trichotomy d c with hlt | heq | hgt
    · exfalso
      have : (s.filter (· < d)).card < (s.filter (· < c)).card := by
        apply card_lt_card
        rw [ssubset_iff_of_subset]
        · exact ⟨d, mem_filter.mpr ⟨hdmem, hlt⟩, by simp⟩
        · intro x hx
          simp only [mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans hlt⟩
      omega
    · exact heq
    · exfalso
      have : (s.filter (· < c)).card < (s.filter (· < d)).card := by
        apply card_lt_card
        rw [ssubset_iff_of_subset]
        · exact ⟨c, mem_filter.mpr ⟨hc, hgt⟩, by simp⟩
        · intro x hx
          simp only [mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans hgt⟩
      omega

variable {m n : ℕ} (hm : m ≤ n)

/-- The ordered inclusion of old labels in the padded graph. -/
private def oldEmb : Fin m ↪ Fin n :=
  (Fin.castLEOrderEmb hm).toEmbedding

private def newLabels : Finset (Fin n) := univ.filter fun v => m ≤ v.val

private lemma castEmb_val (u : Fin m) : (oldEmb hm u).val = u.val := rfl

private lemma oldEmb_ne_new (u : Fin m) (v : Fin n) (hv : m ≤ v.val) :
    oldEmb hm u ≠ v := by
  intro h
  have hh := congrArg Fin.val h
  rw [castEmb_val] at hh
  exact (not_le_of_gt u.isLt) (hh ▸ hv)

private lemma castEmb_eq_of_lt (u : Fin n) (hu : u.val < m) :
    oldEmb hm ⟨u.val, hu⟩ = u := Fin.ext rfl

private lemma pad_nbrs_old (G : WGraph (Fin m)) (s u : Fin m) :
    (padGraph hm G s).nbrs (oldEmb hm u) =
      (G.nbrs u).map (oldEmb hm) ∪ (if u = s then newLabels (m := m) (n := n) else ∅) := by
  classical
  ext v
  by_cases hv : v.val < m
  · let v₀ : Fin m := ⟨v.val, hv⟩
    have h := castEmb_eq_of_lt hm v hv
    rw [← h]
    simp only [WGraph.nbrs, mem_filter, mem_univ, true_and, mem_union, mem_map,
      (oldEmb hm).injective.eq_iff, exists_eq_right]
    change 0 < (padGraph hm G s).w (Fin.castLE hm u) (Fin.castLE hm v₀) ↔
      0 < G.w u v₀ ∨ oldEmb hm v₀ ∈ (if u = s then newLabels else ∅)
    rw [padGraph_w_old]
    split_ifs <;> simp [newLabels, castEmb_val, not_le_of_gt v₀.isLt]
  · have hv' := Nat.le_of_not_gt hv
    have hmap : v ∉ (G.nbrs u).map (oldEmb hm) := by
      rintro h
      obtain ⟨u', _, hu'⟩ := mem_map.mp h
      exact oldEmb_ne_new hm u' v hv' hu'
    simp only [mem_union, hmap, false_or]
    simp only [WGraph.nbrs, mem_filter, mem_univ, true_and]
    change 0 < (padGraph hm G s).w (Fin.castLE hm u) v ↔
      v ∈ (if u = s then newLabels else ∅)
    rw [padGraph_w_old_new hm G s u v hv']
    by_cases hs : u = s <;> simp [hs, newLabels, hv']

private lemma pad_nbrs_new (G : WGraph (Fin m)) (s : Fin m) (u : Fin n) (hu : m ≤ u.val) :
    (padGraph hm G s).nbrs u = {oldEmb hm s} := by
  classical
  ext v
  by_cases hv : v.val < m
  · let v₀ : Fin m := ⟨v.val, hv⟩
    have h := castEmb_eq_of_lt hm v hv
    rw [← h]
    simp only [WGraph.nbrs, mem_filter, mem_univ, true_and, mem_singleton,
      (oldEmb hm).injective.eq_iff]
    change 0 < (padGraph hm G s).w u (Fin.castLE hm v₀) ↔ v₀ = s
    rw [padGraph_w_new_old hm G s v₀ u hu]
    by_cases hs : v₀ = s <;> simp [hs]
  · have hv' := Nat.le_of_not_gt hv
    simp only [WGraph.nbrs, mem_filter, mem_univ, true_and, mem_singleton]
    rw [padGraph_w_new_new _ _ _ _ _ hu hv']
    simp [Ne.symm (oldEmb_ne_new hm s v hv')]

private lemma pad_deg_old (G : WGraph (Fin m)) (s u : Fin m) :
    (padGraph hm G s).deg (oldEmb hm u) =
      G.deg u + (if u = s then (newLabels (m := m) (n := n)).card else 0) := by
  classical
  unfold WGraph.deg
  rw [pad_nbrs_old]
  split_ifs with hs
  · rw [card_union_of_disjoint, card_map]
    simp only [disjoint_left, mem_map, newLabels, mem_filter, mem_univ, true_and]
    rintro v ⟨u', _, rfl⟩
    exact not_le_of_gt u'.isLt
  · simp

private lemma pad_rank_old (G : WGraph (Fin m)) (s u v : Fin m) :
    (((padGraph hm G s).nbrs (oldEmb hm u)).filter (· < oldEmb hm v)).card =
      ((G.nbrs u).filter (· < v)).card := by
  classical
  rw [pad_nbrs_old]
  have hmap :
      (((G.nbrs u).map (oldEmb hm)).filter (· < oldEmb hm v)) =
        ((G.nbrs u).filter (· < v)).map (oldEmb hm) := by
    ext x
    simp only [mem_filter, mem_map]
    constructor
    · rintro ⟨⟨u', hu', rfl⟩, hx⟩
      exact ⟨u', ⟨hu', hx⟩, rfl⟩
    · rintro ⟨u', ⟨hu', hlt⟩, rfl⟩
      exact ⟨⟨u', hu', rfl⟩, hlt⟩
  have hnew : ((newLabels (m := m) (n := n)).filter (· < oldEmb hm v) : Finset (Fin n)) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro x hx hlt
    have hv := v.isLt
    simp only [newLabels, mem_filter, mem_univ, true_and] at hx
    have hlt' : x.val < v.val := hlt
    omega
  rw [filter_union, hmap]
  split_ifs <;> simp [hnew]

private lemma pad_rank_new (G : WGraph (Fin m)) (s u : Fin m) (v : Fin n) (hv : m ≤ v.val) :
    (((padGraph hm G s).nbrs (oldEmb hm u)).filter (· < v)).card =
      G.deg u + (if u = s then ((newLabels (m := m) (n := n)).filter (· < v)).card else 0) := by
  classical
  rw [pad_nbrs_old, filter_union]
  have hmap : (((G.nbrs u).map (oldEmb hm)).filter (· < v)) =
      (G.nbrs u).map (oldEmb hm) := by
    apply filter_eq_self.mpr
    intro x hx
    obtain ⟨u', _, rfl⟩ := mem_map.mp hx
    exact show u'.val < v.val from u'.isLt.trans_le hv
  rw [hmap]
  split_ifs with hs
  · rw [card_union_of_disjoint, card_map]
    · rfl
    · simp only [disjoint_left, mem_map, newLabels, mem_filter, mem_univ, true_and]
      rintro x ⟨u', _, rfl⟩ ⟨hh, _⟩
      exact (not_le_of_gt u'.isLt) hh
  · simp [WGraph.deg]

private lemma pad_deg_new (G : WGraph (Fin m)) (s : Fin m) (u : Fin n) (hu : m ≤ u.val) :
    (padGraph hm G s).deg u = 1 := by
  simp [WGraph.deg, pad_nbrs_new hm G s u hu]

/-- Public degrees remain public after attaching leaves to the source. -/
theorem deg_padGraph_congr {G G' : WGraph (Fin m)} (s : Fin m)
    (hdeg : ∀ v, G.deg v = G'.deg v) (u : Fin n) :
    (padGraph hm G s).deg u = (padGraph hm G' s).deg u := by
  by_cases hu : u.val < m
  · rw [← castEmb_eq_of_lt hm u hu, pad_deg_old, pad_deg_old, hdeg]
  · exact (pad_deg_new hm G s u (Nat.le_of_not_gt hu)).trans
      (pad_deg_new hm G' s u (Nat.le_of_not_gt hu)).symm

private lemma sorted_iff_rank {a : ℕ} (G : WGraph (Fin a)) (u i v : Fin a) :
    sortedTable G u i = some v ↔
      v ∈ G.nbrs u ∧ ((G.nbrs u).filter (· < v)).card = i.val := by
  by_cases hi : i.val < (G.nbrs u).card
  · rw [sortedTable, dite_eq_left hi, Option.some.injEq, orderEmbOfFin_eq_iff]
  · rw [sortedTable, dite_eq_right hi]
    simp only [reduceCtorEq, false_iff, not_and]
    intro hv hr
    have hlt : ((G.nbrs u).filter (· < v)).card < (G.nbrs u).card := by
      apply card_lt_card
      refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨v, hv, ?_⟩
      simp
    exact hi (hr ▸ hlt)

private lemma sorted_none {a : ℕ} (G : WGraph (Fin a)) (u i : Fin a) :
    sortedTable G u i = none ↔ G.deg u ≤ i.val := by
  unfold WGraph.deg sortedTable
  split_ifs with h
  · simp [Nat.not_le_of_lt h]
  · simp [Nat.le_of_not_gt h]

private lemma sorted_old_slot (G : WGraph (Fin m)) (s u i v : Fin m) (j : Fin n)
    (hj : j.val = i.val) (h : sortedTable G u i = some v) :
    sortedTable (padGraph hm G s) (oldEmb hm u) j = some (oldEmb hm v) := by
  obtain ⟨hmem, hrank⟩ := (sorted_iff_rank _ _ _ _).mp h
  refine (sorted_iff_rank _ _ _ _).mpr ⟨?_, ?_⟩
  · rw [pad_nbrs_old]
    exact mem_union_left _ (mem_map.mpr ⟨v, hmem, rfl⟩)
  · rw [pad_rank_old, hrank, hj]

private lemma sorted_tail_slot {G G' : WGraph (Fin m)} (s u : Fin m) (j : Fin n)
    (hdeg : G.deg u = G'.deg u) (hj : G.deg u ≤ j.val) :
    ∀ v, sortedTable (padGraph hm G s) (oldEmb hm u) j = some v →
      m ≤ v.val ∧ sortedTable (padGraph hm G' s) (oldEmb hm u) j = some v := by
  intro v h
  obtain ⟨hmem, hrank⟩ := (sorted_iff_rank _ _ _ _).mp h
  have hv : m ≤ v.val := by
    by_contra! hv
    let v₀ : Fin m := ⟨v.val, hv⟩
    have hv₀ : oldEmb hm v₀ = v := castEmb_eq_of_lt hm v hv
    rw [← hv₀, pad_rank_old] at hrank
    have hm₀ : v₀ ∈ G.nbrs u := by
      rw [← hv₀, pad_nbrs_old] at hmem
      rcases mem_union.mp hmem with hh | hh
      · obtain ⟨x, hx, heq⟩ := mem_map.mp hh
        simpa [(oldEmb hm).injective heq] using hx
      · by_cases hs : u = s
        · simp only [hs, ite_true, newLabels, mem_filter, mem_univ, true_and,
            castEmb_val] at hh
          exact False.elim ((Nat.not_le_of_lt hv) hh)
        · simp [hs] at hh
    have hlt : ((G.nbrs u).filter (· < v₀)).card < G.deg u := by
      apply card_lt_card
      exact (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨v₀, hm₀, by simp⟩
    omega
  refine ⟨hv, (sorted_iff_rank _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · rw [pad_nbrs_old] at hmem ⊢
    rcases mem_union.mp hmem with hh | hh
    · obtain ⟨x, _, heq⟩ := mem_map.mp hh
      exact False.elim (oldEmb_ne_new hm x v hv heq)
    · exact mem_union_right _ hh
  · rw [pad_rank_new hm G s u v hv] at hrank
    rwa [pad_rank_new hm G' s u v hv, ← hdeg]

private lemma sorted_new_row (G : WGraph (Fin m)) (s : Fin m) (u i : Fin n) (hu : m ≤ u.val) :
    sortedTable (padGraph hm G s) u i = if i.val = 0 then some (oldEmb hm s) else none := by
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi]
    apply (sorted_iff_rank _ _ _ _).mpr
    rw [pad_nbrs_new hm G s u hu]
    simp [hi]
  · rw [ite_eq_right hi, sorted_none, pad_deg_new hm G s u hu]
    omega

/-- Appending higher-labelled leaves at the source preserves one-bit locality of weighted
ordered-array answers whenever old degrees are public. -/
theorem isLocal_orderedRead_padGraph {U C : Type} (G : (U → Bool) → WGraph (Fin m))
    (s : Fin m) (code : ℚ → C)
    (hdeg : ∀ z z' v, (G z).deg v = (G z').deg v)
    (hloc : IsLocal fun z => orderedRead code (G z)) :
    IsLocal fun z => orderedRead code (padGraph hm (G z) s) := by
  classical
  let z₀ : U → Bool := fun _ => false
  have hwit := hloc (.inl s)
  obtain ⟨u₀, _⟩ := hwit
  have localize (j : ArrayQuery n) (k : U)
      (hk : ∀ z z', z k = z' k →
        orderedRead code (padGraph hm (G z) s) j =
          orderedRead code (padGraph hm (G z') s) j) :
      ∃ (u : U) (g : Bool → ArrayAnswer n C),
        ∀ z : U → Bool, orderedRead code (padGraph hm (G z) s) j = g (z u) :=
    ⟨k, fun b => orderedRead code (padGraph hm (G fun _ => b) s) j, fun z => hk _ _ rfl⟩
  intro j
  rcases j with v | ⟨v, j⟩
  · apply localize _ u₀
    intro z z' _
    simp only [orderedRead, arrayRead, Sum.inl.injEq, degAnswer, Fin.mk.injEq]
    exact deg_padGraph_congr hm s (hdeg z z') v
  · by_cases hv : v.val < m
    · let v₀ : Fin m := ⟨v.val, hv⟩
      have hcast : oldEmb hm v₀ = v := castEmb_eq_of_lt hm v hv
      rw [← hcast]
      by_cases hj : j.val < (G z₀).deg v₀
      · let j₀ : Fin m := ⟨j.val, (show j.val < m from
          hj.trans_le (Nat.le_of_lt_succ ((G z₀).deg_lt_succ v₀)))⟩
        obtain ⟨u, f, hf⟩ := hloc (.inr (v₀, j₀))
        apply localize _ u
        intro z z' hz
        have heq : orderedRead code (G z) (.inr (v₀, j₀)) =
            orderedRead code (G z') (.inr (v₀, j₀)) :=
          (hf z).trans ((congrArg f hz).trans (hf z').symm)
        have hsome (Z : U → Bool) :
            ∃ v', sortedTable (G Z) v₀ j₀ = some v' := by
          have hj' : j₀.val < (G Z).deg v₀ := by
            change j.val < (G Z).deg v₀
            rwa [hdeg Z z₀ v₀]
          have := (isSortedTable_sortedTable (G Z)).1.isSome_iff v₀ j₀ |>.mpr hj'
          exact Option.isSome_iff_exists.mp this
        obtain ⟨w, hw⟩ := hsome z
        obtain ⟨w', hw'⟩ := hsome z'
        simp only [orderedRead, arrayRead, hw, hw', Option.map_some, Sum.inr.injEq,
          Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, hcode⟩ := heq
        simp only [orderedRead, arrayRead, sorted_old_slot hm _ _ _ _ _ _ rfl hw,
          sorted_old_slot hm _ _ _ _ _ _ rfl hw', Option.map_some, Sum.inr.injEq,
          Option.some.injEq, Prod.mk.injEq]
        change True ∧
          code ((padGraph hm (G z) s).w (Fin.castLE hm v₀) (Fin.castLE hm w)) =
            code ((padGraph hm (G z') s).w (Fin.castLE hm v₀) (Fin.castLE hm w))
        rw [padGraph_w_old, padGraph_w_old]
        exact ⟨trivial, hcode⟩
      · apply localize _ u₀
        intro z z' _
        have hj' : (G z).deg v₀ ≤ j.val := by
          rw [hdeg z z₀ v₀]
          exact Nat.le_of_not_gt hj
        generalize hslot : sortedTable (padGraph hm (G z) s) (oldEmb hm v₀) j = a
        cases a with
        | none =>
          have hnone := (sorted_none _ _ _).mp hslot
          rw [deg_padGraph_congr hm s (hdeg z z')] at hnone
          simp [orderedRead, arrayRead, hslot, (sorted_none _ _ _).mpr hnone]
        | some w =>
          obtain ⟨hw, hslot'⟩ := sorted_tail_slot hm s v₀ j (hdeg z z' v₀) hj' w hslot
          simp only [orderedRead, arrayRead, hslot, hslot', Option.map_some]
          change Sum.inr (some (w, code ((padGraph hm (G z) s).w (Fin.castLE hm v₀) w))) =
            Sum.inr (some (w, code ((padGraph hm (G z') s).w (Fin.castLE hm v₀) w)))
          rw [padGraph_w_old_new _ _ _ _ _ hw, padGraph_w_old_new _ _ _ _ _ hw]
    · apply localize _ u₀
      intro z z' _
      have hv' := Nat.le_of_not_gt hv
      simp only [orderedRead, arrayRead, sorted_new_row hm _ s v j hv']
      split_ifs
      · change Sum.inr (some (oldEmb hm s, code ((padGraph hm (G z) s).w v
          (Fin.castLE hm s)))) = Sum.inr (some (oldEmb hm s, code ((padGraph hm (G z') s).w v
          (Fin.castLE hm s))))
        rw [padGraph_w_new_old _ _ _ _ _ hv', padGraph_w_new_old _ _ _ _ _ hv']
      · rfl

end QuantumQueryProblems.MinimumSTCut.Lower
