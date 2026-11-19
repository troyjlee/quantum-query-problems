import QuantumQueryProblems.MinimumSTCut.Lower.HardGraph
import QuantumQueryProblems.MinimumCut.Oracle
import QuantumQueryProblems.MinimumCut.Lower.Transfer

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Sorted adjacency-array access to the terminal-cut switch family

The interleaved labels partition into pairs with a fixed number of neighbors.
The pair containing a given sorted-array slot is therefore public. Within the pair,
only one switch bit can affect the neighbor and its weight.
-/

namespace QuantumQueryProblems.MinimumSTCut.Lower

open Finset MinimumCut
open MinimumCut.Lower (IsLocal)

variable {q W : ℕ} {C : Type} [Fintype C] [DecidableEq C]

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

/-- The number of elements of `N` with label below `k`. -/
private def pre {n : ℕ} (N : Finset (Fin n)) (k : ℕ) : ℕ :=
  (N.filter fun u : Fin n => (u : ℕ) < k).card

/-- Two finsets with the same prefix counts at `lo` and `hi`, agreeing on `[lo, hi)`, have the
same `s`-th element, when the reference `N₀` has its `s`-th element in `[lo, hi)`. -/
private lemma orderEmbOfFin_eq_of_window {n : ℕ} (N₀ N N' : Finset (Fin n)) (s lo hi : ℕ)
    (c₀ : Fin n) (hc₀ : c₀ ∈ N₀) (hc₀s : (N₀.filter (· < c₀)).card = s)
    (hlo : lo ≤ (c₀ : ℕ)) (hhi : (c₀ : ℕ) < hi)
    (hNlo : pre N lo = pre N₀ lo) (hNhi : pre N hi = pre N₀ hi) (hN'lo : pre N' lo = pre N₀ lo)
    (hmem : ∀ u : Fin n, lo ≤ (u : ℕ) → (u : ℕ) < hi → (u ∈ N ↔ u ∈ N'))
    (hs : s < N.card) (hs' : s < N'.card) :
    lo ≤ (N.orderEmbOfFin rfl ⟨s, hs⟩ : ℕ) ∧ (N.orderEmbOfFin rfl ⟨s, hs⟩ : ℕ) < hi ∧
      N'.orderEmbOfFin rfl ⟨s, hs'⟩ = N.orderEmbOfFin rfl ⟨s, hs⟩ := by
  -- bounds for the reference
  unfold pre at hNlo hNhi hN'lo
  have h₀lo : (N₀.filter fun u : Fin n => (u : ℕ) < lo).card ≤ s := by
    rw [← hc₀s]
    apply card_le_card
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, Fin.lt_def.mpr (by omega)⟩
  have h₀hi : s < (N₀.filter fun u : Fin n => (u : ℕ) < hi).card := by
    rw [← hc₀s]
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨c₀, mem_filter.mpr ⟨hc₀, hhi⟩, by simp⟩
    · intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans (Fin.lt_def.mp hx.2) hhi⟩
  set c := N.orderEmbOfFin rfl ⟨s, hs⟩ with hc
  have hcN : c ∈ N ∧ (N.filter (· < c)).card = s := (orderEmbOfFin_eq_iff N s hs c).mp rfl
  have hclo : lo ≤ (c : ℕ) := by
    by_contra! hcon
    have : (N.filter (· < c)).card < (N.filter fun u : Fin n => (u : ℕ) < lo).card := by
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · exact ⟨c, mem_filter.mpr ⟨hcN.1, hcon⟩, by simp⟩
      · intro x hx
        simp only [mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans (Fin.lt_def.mp hx.2) hcon⟩
    omega
  have hchi : (c : ℕ) < hi := by
    by_contra! hcon
    have : (N.filter fun u : Fin n => (u : ℕ) < hi).card ≤ (N.filter (· < c)).card := by
      apply card_le_card
      intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, Fin.lt_def.mpr (by omega)⟩
    omega
  refine ⟨hclo, hchi, ?_⟩
  rw [orderEmbOfFin_eq_iff]
  refine ⟨(hmem c hclo hchi).mp hcN.1, ?_⟩
  -- split the prefix below `c` at `lo`
  have split : ∀ S : Finset (Fin n), (S.filter (· < c)).card =
      (S.filter fun u : Fin n => (u : ℕ) < lo).card +
        (S.filter fun u : Fin n => lo ≤ (u : ℕ) ∧ u < c).card := by
    intro S
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_filter, mem_union, Fin.lt_def]
      constructor
      · rintro ⟨hx, hxc⟩
        by_cases hxl : (x : ℕ) < lo
        · exact Or.inl ⟨hx, hxl⟩
        · exact Or.inr ⟨hx, by omega, hxc⟩
      · rintro (⟨hx, hxl⟩ | ⟨hx, _, hxc⟩)
        · exact ⟨hx, by omega⟩
        · exact ⟨hx, hxc⟩
    · rw [disjoint_filter]
      intro x _ h1 h2
      omega
  have hwin : (N'.filter fun u : Fin n => lo ≤ (u : ℕ) ∧ u < c) =
      (N.filter fun u : Fin n => lo ≤ (u : ℕ) ∧ u < c) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hxl, hxc⟩
      exact ⟨(hmem x hxl (lt_trans (Fin.lt_def.mp hxc) hchi)).mpr hx, hxl, hxc⟩
    · rintro ⟨hx, hxl, hxc⟩
      exact ⟨(hmem x hxl (lt_trans (Fin.lt_def.mp hxc) hchi)).mp hx, hxl, hxc⟩
  rw [split N', hwin, hN'lo, ← hNlo, ← split N]
  exact hcN.2


/-- The prefix count as a sum over labels. -/
private lemma pre_eq_sum {n : ℕ} (N : Finset (Fin n)) (k : ℕ) :
    pre N k =
      ∑ j ∈ range k, (if h : j < n then (if (⟨j, h⟩ : Fin n) ∈ N then 1 else 0) else 0) := by
  induction k with
  | zero => simp [pre]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    unfold pre
    have hsplit : (N.filter fun u : Fin n => (u : ℕ) < k + 1) =
        (N.filter fun u : Fin n => (u : ℕ) < k) ∪ (N.filter fun u : Fin n => (u : ℕ) = k) := by
      ext x
      simp only [mem_filter, mem_union, ← and_or_left]
      exact and_congr_right fun _ => by omega
    rw [hsplit, card_union_of_disjoint]
    · congr 1
      split_ifs with h hmem
      · have : (N.filter fun u : Fin n => (u : ℕ) = k) = {⟨k, h⟩} := by
          ext x
          simp only [mem_filter, mem_singleton, Fin.ext_iff]
          constructor
          · exact fun hx => hx.2
          · intro hx
            refine ⟨?_, hx⟩
            have : x = ⟨k, h⟩ := Fin.ext hx
            rw [this]; exact hmem
        rw [this, card_singleton]
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro x hx hxk
        exact hmem (by rwa [show x = ⟨k, h⟩ from Fin.ext hxk] at hx)
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro x _ hxk
        exact h (hxk ▸ x.isLt)
    · rw [disjoint_filter]
      intro x _ h1 h2
      omega

private def indNbr (z : OffDiag q → Bool) (v u : Fin (4 * q + 1)) : ℕ :=
  if 0 < (hardGraph q W z).w v u then 1 else 0

/-- Each left-label pair contributes the same number of neighbors, for every query row. -/
private theorem leftPair_count (hW : 1 ≤ W) (z z' : OffDiag q → Bool)
    (v : Fin (4 * q + 1)) (j : Fin q) :
    indNbr (W := W) z v (vtx q .X j) + indNbr (W := W) z v (vtx q .B j) =
    indNbr (W := W) z' v (vtx q .X j) + indNbr (W := W) z' v (vtx q .B j) := by
  have hW' : (0 : ℚ) < W := by exact_mod_cast hW
  obtain ⟨v, rfl⟩ := (labelEquiv q).surjective v
  rcases v with _ | ⟨P,i⟩
  · simp [indNbr, attachW]
  · cases P <;> simp [indNbr, coreW, straightW, crossW, cliqueW] <;>
      split_ifs <;> simp_all

/-- Each right-label pair contributes the same number of neighbors, for every query row. -/
private theorem rightPair_count (hW : 1 ≤ W) (z z' : OffDiag q → Bool)
    (v : Fin (4 * q + 1)) (j : Fin q) :
    indNbr (W := W) z v (vtx q .Y j) + indNbr (W := W) z v (vtx q .A j) =
    indNbr (W := W) z' v (vtx q .Y j) + indNbr (W := W) z' v (vtx q .A j) := by
  have hW' : (0 : ℚ) < W := by exact_mod_cast hW
  obtain ⟨v, rfl⟩ := (labelEquiv q).surjective v
  rcases v with _ | ⟨P,i⟩
  · simp [indNbr, attachW]
  · cases P <;> simp [indNbr, coreW, straightW, crossW, cliqueW] <;>
      split_ifs <;> simp_all

private lemma ind_at (z : OffDiag q → Bool) (v u : Fin (4 * q + 1)) (k : ℕ) (hk : u.val = k) :
    (if h : k < 4 * q + 1 then
      (if (⟨k, h⟩ : Fin (4 * q + 1)) ∈ (hardGraph q W z).nbrs v then 1 else 0)
    else 0) = indNbr (W := W) z v u := by
  subst k
  rw [dite_eq_left u.isLt]
  simp [WGraph.nbrs, indNbr]

private lemma pre_even (hW : 1 ≤ W) (z z' : OffDiag q → Bool) (v : Fin (4 * q + 1))
    (j : ℕ) (hj : j ≤ 2 * q) :
    pre ((hardGraph q W z).nbrs v) (2 * j) = pre ((hardGraph q W z').nbrs v) (2 * j) := by
  rw [pre_eq_sum, pre_eq_sum]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
    simp only [sum_range_succ]
    rw [ih (by omega)]
    by_cases hleft : j < q
    · let a : Fin q := ⟨j,hleft⟩
      rw [ind_at (W := W) z v (vtx q .X a) (2 * j) rfl,
        ind_at (W := W) z' v (vtx q .X a) (2 * j) rfl,
        ind_at (W := W) z v (vtx q .B a) (2 * j + 1) rfl,
        ind_at (W := W) z' v (vtx q .B a) (2 * j + 1) rfl]
      have h := leftPair_count hW z z' v a
      omega
    · let a : Fin q := ⟨j-q,by omega⟩
      have h1 : (vtx q .Y a).val = 2 * j := by simp [vtx,a]; omega
      have h2 : (vtx q .A a).val = 2 * j + 1 := by simp [vtx,a]; omega
      rw [ind_at z v _ _ h1, ind_at z' v _ _ h1,
        ind_at z v _ _ h2, ind_at z' v _ _ h2]
      have h := rightPair_count hW z z' v a
      omega

private lemma pre_terminal_end (hW : 1 ≤ W) (z z' : OffDiag q → Bool) (v : Fin (4 * q + 1)) :
    pre ((hardGraph q W z).nbrs v) (4 * q + 1) =
      pre ((hardGraph q W z').nbrs v) (4 * q + 1) := by
  have hh := pre_even hW z z' v (2 * q) le_rfl
  rw [show 2 * (2 * q) = 4 * q by omega, pre_eq_sum, pre_eq_sum] at hh
  rw [pre_eq_sum, pre_eq_sum, sum_range_succ, sum_range_succ, hh,
    ind_at (W := W) z v (terminal q) (4 * q) rfl, ind_at (W := W) z' v (terminal q) (4 * q) rfl]
  obtain ⟨v, rfl⟩ := (labelEquiv q).surjective v
  rcases v with _ | ⟨P,i⟩
  · simp [indNbr, WGraph.loopless]
  · simp [indNbr]

private def lo (q c : ℕ) : ℕ := if c < 4 * q then 2 * (c/2) else c
private def hi (q c : ℕ) : ℕ := if c < 4 * q then 2 * (c/2) + 2 else c+1

private lemma pre_lo (hW : 1 ≤ W) (z z' : OffDiag q → Bool) (v c : Fin (4 * q + 1)) :
    pre ((hardGraph q W z).nbrs v) (lo q c) = pre ((hardGraph q W z').nbrs v) (lo q c) := by
  have hc := c.isLt
  unfold lo
  split_ifs with h
  · exact pre_even hW z z' v _ (by omega)
  · rw [show (c : ℕ) = 2 * (2 * q) by omega]
    exact pre_even hW z z' v _ le_rfl

private lemma pre_hi (hW : 1 ≤ W) (z z' : OffDiag q → Bool) (v c : Fin (4 * q + 1)) :
    pre ((hardGraph q W z).nbrs v) (hi q c) = pre ((hardGraph q W z').nbrs v) (hi q c) := by
  have hc := c.isLt
  unfold hi
  split_ifs with h
  · rw [show 2 * ((c : ℕ)/2) + 2 = 2 * ((c : ℕ)/2 + 1) by omega]
    exact pre_even hW z z' v _ (by omega)
  · rw [show (c : ℕ) = 4 * q by omega]
    exact pre_terminal_end hW z z' v

private lemma switchBit_local (b : OffDiag q) (i j : Fin q) :
    ∃ loc : OffDiag q, ∀ z z' : OffDiag q → Bool, z loc = z' loc →
      switchBit z i j = switchBit z' i j := by
  by_cases h : i = j
  · subst j
    exact ⟨b, fun z z' _ => by simp⟩
  · exact ⟨⟨(i,j),h⟩, fun z z' hz => by simpa [switchBit_off _ h] using hz⟩

private lemma left_window (j : Fin q) (u : Fin (4 * q + 1))
    (hlo : 2 * (j : ℕ) ≤ (u : ℕ)) (hhi : (u : ℕ) < 2 * (j : ℕ) + 2) :
    u = vtx q .X j ∨ u = vtx q .B j := by
  by_cases h : u.val = 2 * j
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show u.val = 2 * j + 1 by omega))

private lemma right_window (j : Fin q) (u : Fin (4 * q + 1))
    (hlo : 2 * q + 2 * (j : ℕ) ≤ (u : ℕ)) (hhi : (u : ℕ) < 2 * q + 2 * (j : ℕ) + 2) :
    u = vtx q .Y j ∨ u = vtx q .A j := by
  by_cases h : u.val = 2 * q + 2 * j
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show u.val = 2 * q + 2 * j + 1 by omega))

private lemma weight_local_left (b : OffDiag q) (v : Fin (4 * q + 1)) (j : Fin q) :
    ∃ loc : OffDiag q, ∀ z z' : OffDiag q → Bool, z loc = z' loc → ∀ P,
      P = Block.X ∨ P = Block.B →
        (hardGraph q W z).w v (vtx q P j) = (hardGraph q W z').w v (vtx q P j) := by
  obtain ⟨v, rfl⟩ := (labelEquiv q).surjective v
  rcases v with _ | ⟨P,i⟩
  · exact ⟨b, fun _ _ _ _ _ => by simp⟩
  obtain ⟨loc, hloc⟩ := switchBit_local b j i
  refine ⟨loc, ?_⟩
  intro z z' hz Q hQ
  rcases hQ with rfl | rfl <;>
    cases P <;> simp [coreW, straightW, crossW, hloc z z' hz]

private lemma weight_local_right (b : OffDiag q) (v : Fin (4 * q + 1)) (j : Fin q) :
    ∃ loc : OffDiag q, ∀ z z' : OffDiag q → Bool, z loc = z' loc → ∀ P,
      P = Block.Y ∨ P = Block.A →
        (hardGraph q W z).w v (vtx q P j) = (hardGraph q W z').w v (vtx q P j) := by
  obtain ⟨v, rfl⟩ := (labelEquiv q).surjective v
  rcases v with _ | ⟨P,i⟩
  · exact ⟨b, fun _ _ _ _ _ => by simp⟩
  obtain ⟨loc, hloc⟩ := switchBit_local b i j
  refine ⟨loc, ?_⟩
  intro z z' hz Q hQ
  rcases hQ with rfl | rfl <;>
    cases P <;> simp [coreW, straightW, crossW, hloc z z' hz]

private lemma weight_local_window (b : OffDiag q) (v c : Fin (4 * q + 1)) :
    ∃ loc : OffDiag q, ∀ z z' : OffDiag q → Bool, z loc = z' loc →
      ∀ u : Fin (4 * q + 1), lo q c ≤ (u : ℕ) → (u : ℕ) < hi q c →
        (hardGraph q W z).w v u = (hardGraph q W z').w v u := by
  have hc := c.isLt
  by_cases hlt : c.val < 4 * q
  · by_cases hl : c.val < 2 * q
    · let j : Fin q := ⟨c.val/2,by omega⟩
      obtain ⟨loc, hloc⟩ := weight_local_left (W := W) b v j
      refine ⟨loc, fun z z' hz u hlo hhi => ?_⟩
      simp only [lo, hi, ite_eq_left hlt] at hlo hhi
      rcases left_window j u hlo hhi with rfl | rfl
      · exact hloc z z' hz _ (Or.inl rfl)
      · exact hloc z z' hz _ (Or.inr rfl)
    · let j : Fin q := ⟨c.val/2-q,by omega⟩
      obtain ⟨loc, hloc⟩ := weight_local_right (W := W) b v j
      refine ⟨loc, fun z z' hz u hlo hhi => ?_⟩
      simp only [lo, hi, ite_eq_left hlt] at hlo hhi
      have hj : 2 * q + 2 * j.val = 2 * (c.val/2) := by dsimp [j]; omega
      rw [← hj] at hlo hhi
      rcases right_window j u hlo hhi with rfl | rfl
      · exact hloc z z' hz _ (Or.inl rfl)
      · exact hloc z z' hz _ (Or.inr rfl)
  · refine ⟨b, fun z z' _ u hlo _ => ?_⟩
    simp only [lo, ite_eq_right hlt] at hlo
    have hu := u.isLt
    have heq : u = terminal q := Fin.ext (show u.val = 4 * q by omega)
    subst u
    obtain ⟨v, rfl⟩ := (labelEquiv q).surjective v
    rcases v with _ | ⟨P,i⟩
    · simp [WGraph.loopless]
    · simp

private lemma isLocal_of_congr {U ι σ : Type} [Fintype U] [DecidableEq U] [Fintype ι]
    [DecidableEq ι] [Fintype σ] [DecidableEq σ] (enc : (U → Bool) → ι → σ)
    (h : ∀ i, ∃ u, ∀ z z', z u = z' u → enc z i = enc z' i) : IsLocal enc := by
  intro i
  obtain ⟨u, hu⟩ := h i
  exact ⟨u, fun c => enc (fun _ => c) i, fun z => hu _ _ rfl⟩

/-- Every sorted adjacency-array response, including the edge weight, depends on at most
one bit of the switch input. -/
theorem isLocal_orderedRead (hq : 2 ≤ q) (hW : 1 ≤ W) (code : ℚ → C) :
    IsLocal fun z : OffDiag q → Bool => orderedRead code (hardGraph q W z) := by
  let b : OffDiag q := ⟨(⟨0,by omega⟩,⟨1,by omega⟩), by
    intro h; have := congrArg Fin.val h; simp at this⟩
  have hcard (z z' : OffDiag q → Bool) (v : Fin (4 * q + 1)) :
      ((hardGraph q W z).nbrs v).card = ((hardGraph q W z').nbrs v).card := by
    have h := pre_terminal_end hW z z' v
    unfold pre at h
    have hfilter (T : Finset (Fin (4 * q + 1))) :
        T.filter (fun u : Fin (4 * q + 1) => (u : ℕ) < 4 * q + 1) = T :=
      Finset.filter_eq_self.mpr (fun a _ => a.isLt)
    simpa only [hfilter] using h
  apply isLocal_of_congr
  rintro (v | ⟨v, s⟩)
  · refine ⟨b, fun z z' _ => ?_⟩
    simp only [orderedRead, arrayRead]
    rw [show degAnswer (hardGraph q W z) v = degAnswer (hardGraph q W z') v from
          Fin.ext (hcard z z' v)]
  · let z₀ : OffDiag q → Bool := fun _ => false
    by_cases hs : (s : ℕ) < ((hardGraph q W z₀).nbrs v).card
    · set c₀ := ((hardGraph q W z₀).nbrs v).orderEmbOfFin rfl ⟨s,hs⟩
      have hc₀mem := (orderEmbOfFin_eq_iff _ s hs c₀).mp rfl
      obtain ⟨loc, hloc⟩ := weight_local_window (W := W) b v c₀
      refine ⟨loc, fun z z' hz => ?_⟩
      have hsM : (s : ℕ) < ((hardGraph q W z).nbrs v).card :=
        (hcard z z₀ v).symm ▸ hs
      have hsM' : (s : ℕ) < ((hardGraph q W z').nbrs v).card :=
        (hcard z' z₀ v).symm ▸ hs
      have hlo_c : lo q c₀ ≤ (c₀ : ℕ) := by unfold lo; split_ifs <;> omega
      have hhi_c : (c₀ : ℕ) < hi q c₀ := by unfold hi; split_ifs <;> omega
      have hmem : ∀ u : Fin (4 * q + 1), lo q c₀ ≤ (u : ℕ) → (u : ℕ) < hi q c₀ →
          (u ∈ (hardGraph q W z).nbrs v ↔ u ∈ (hardGraph q W z').nbrs v) := by
        intro u h1 h2
        simp only [WGraph.nbrs, mem_filter, mem_univ, true_and]
        rw [hloc z z' hz u h1 h2]
      obtain ⟨hlo, hhi, heq⟩ := orderEmbOfFin_eq_of_window _ _ _ s _ _ c₀ hc₀mem.1 hc₀mem.2
        hlo_c hhi_c (pre_lo hW z z₀ v c₀) (pre_hi hW z z₀ v c₀)
        (pre_lo hW z' z₀ v c₀) hmem hsM hsM'
      simp only [orderedRead, arrayRead, sortedTable]
      rw [dite_eq_left hsM, dite_eq_left hsM', heq, Option.map_some, Option.map_some]
      rw [hloc z z' hz _ hlo hhi]
    · refine ⟨b, fun z z' _ => ?_⟩
      have hsM : ¬ (s : ℕ) < ((hardGraph q W z).nbrs v).card := by rwa [hcard z z₀ v]
      have hsM' : ¬ (s : ℕ) < ((hardGraph q W z').nbrs v).card := by rwa [hcard z' z₀ v]
      simp only [orderedRead, arrayRead, sortedTable]
      rw [dite_eq_right hsM, dite_eq_right hsM', Option.map_none, Option.map_none]

end QuantumQueryProblems.MinimumSTCut.Lower
