import QuantumQueryProblems.MinimumCut.Lower.HardGraph
import QuantumQueryProblems.MinimumCut.Lower.Transfer

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Each query to the hard graph reads at most one bit of `M`

[AL, end of the proof of Theorem 29, Figures 5 and 6]. For `τ ≥ 1`, every query to the ordered
adjacency array of `G_M` is answered by a function of at most one entry of `M`
(`isLocal_orderedRead`):

* degree queries do not depend on `M` (`deg_hardGraph_eq`);
* the lists of `L`, `R` and `K` do not depend on `M`;
* in the list of `xᵢ`, the neighbours in the group `{x_ℓ, y_ℓ, a_ℓ, b_ℓ}` (labels `4ℓ, …, 4ℓ+3`)
  are `x_ℓ` (for `ℓ ≠ i`) and one of `y_ℓ`, `a_ℓ`, chosen by `M(i, ℓ)`; as `y_ℓ` and `a_ℓ` have
  consecutive labels, every slot holds a fixed vertex or one of `y_ℓ`, `a_ℓ`, with its weight
  `τ` or `1`, according to the single bit `M(i, ℓ)`. The lists of `bᵢ` (bits `M(i, ℓ)`) are
  alike;
* in the list of `yⱼ`, the group `ℓ` contributes `x_ℓ, y_ℓ` if `M(ℓ, j) = 0` and `y_ℓ, b_ℓ` if
  `M(ℓ, j) = 1`; both slots depend only on `M(ℓ, j)` (the two-position rearrangement of
  Figure 6). The lists of `aⱼ` are alike.

The adjacency matrix of `G_M` is local as well (`isLocal_matrixRead`): the weight of each pair is
a constant or depends on one entry of `M`. This gives the matrix lower bound directly, without the
paper's binary search in the ordered arrays [AL, Section 6.1] and its `log n` loss.
-/

namespace QuantumQueryProblems.MinimumCut.Lower

variable {b τ : ℕ} {C : Type} [Fintype C] [DecidableEq C]

open Finset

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

private lemma hardW_vtx (M : Fin b × Fin b → Bool) (P Q : Block) (i j : Fin b) :
    hardW b τ M (vtx b P i) (vtx b Q j) = if P = Q ∧ i = j then 0 else blockW b τ M P i Q j := by
  unfold hardW
  rw [blk_vtx, idx_vtx, blk_vtx, idx_vtx]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨by simpa [blk_vtx] using congrArg blk h, by simpa [idx_vtx] using congrArg idx h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The entry of `M` that the weight `w(v, u)` may depend on. -/
private def bitOf (v u : Fin (7 * b)) : Fin b × Fin b :=
  match blk v with
  | .X | .B => (idx v, idx u)
  | _ => (idx u, idx v)

/-- **The weight `w(v, u)` reads only the entry `bitOf v u`.** -/
private lemma hardW_congr (M M' : Fin b × Fin b → Bool) (v u : Fin (7 * b))
    (h : M (bitOf v u) = M' (bitOf v u)) : hardW b τ M v u = hardW b τ M' v u := by
  obtain ⟨P, i, rfl⟩ : ∃ P i, vtx b P i = v := ⟨_, _, vtx_blk_idx v⟩
  obtain ⟨Q, j, rfl⟩ : ∃ Q j, vtx b Q j = u := ⟨_, _, vtx_blk_idx u⟩
  rw [hardW_vtx, hardW_vtx]
  congr 1
  cases P <;> cases Q <;> simp only [blockW, bitOf, blk_vtx, idx_vtx] at h ⊢ <;> rw [h]

/-- **The weights to `L`, `R` and `K` do not depend on `M`.** -/
private lemma hardW_eq_of_ge (M M' : Fin b × Fin b → Bool) (v u : Fin (7 * b))
    (hu : 4 * b ≤ (u : ℕ)) : hardW b τ M v u = hardW b τ M' v u := by
  have hblk : blk u = .L ∨ blk u = .R ∨ blk u = .K := by
    unfold blk
    rw [ite_eq_right (by omega)]
    split_ifs <;> simp
  obtain ⟨P, i, rfl⟩ : ∃ P i, vtx b P i = v := ⟨_, _, vtx_blk_idx v⟩
  obtain ⟨Q, j, rfl⟩ : ∃ Q j, vtx b Q j = u := ⟨_, _, vtx_blk_idx u⟩
  rw [blk_vtx] at hblk
  rw [hardW_vtx, hardW_vtx]
  congr 1
  rcases hblk with rfl | rfl | rfl <;> cases P <;> rfl

private lemma idx_val_of_lt (u : Fin (7 * b)) (hu : (u : ℕ) < 4 * b) : (idx u : ℕ) = u / 4 := by
  unfold idx
  rw [dite_eq_left hu]

/-- **Each group of four labels has a fixed number of neighbours of `v`** (for `τ ≥ 1`). -/
private lemma group_count (hτ : 1 ≤ τ) (M M' : Fin b × Fin b → Bool) (v : Fin (7 * b))
    (ℓ : Fin b) :
    (if 0 < hardW b τ M v (vtx b .X ℓ) then 1 else 0) +
      (if 0 < hardW b τ M v (vtx b .Y ℓ) then 1 else 0) +
      (if 0 < hardW b τ M v (vtx b .A ℓ) then 1 else 0) +
      (if 0 < hardW b τ M v (vtx b .B ℓ) then 1 else 0) =
    (if 0 < hardW b τ M' v (vtx b .X ℓ) then 1 else 0) +
      (if 0 < hardW b τ M' v (vtx b .Y ℓ) then 1 else 0) +
      (if 0 < hardW b τ M' v (vtx b .A ℓ) then 1 else 0) +
      (if 0 < hardW b τ M' v (vtx b .B ℓ) then 1 else 0) := by
  have hτ' : (0 : ℚ) < τ := by exact_mod_cast hτ
  obtain ⟨P, i, rfl⟩ : ∃ P i, vtx b P i = v := ⟨_, _, vtx_blk_idx v⟩
  simp only [hardW_vtx]
  cases P <;> simp [blockW, hτ'] <;> split_ifs <;> simp_all


/-- The neighbour indicator of a label, as a function of `ℕ`. -/
private lemma ind_vtx (M : Fin b × Fin b → Bool) (v : Fin (7 * b)) (P : Block) (ℓ : Fin b) (k : ℕ)
    (hk : (vtx b P ℓ : ℕ) = k) :
    (if h : k < 7 * b then (if (⟨k, h⟩ : Fin (7 * b)) ∈ (hardGraph b τ M).nbrs v then 1 else 0)
      else 0) = if 0 < hardW b τ M v (vtx b P ℓ) then 1 else 0 := by
  subst hk
  rw [dite_eq_left (vtx b P ℓ).isLt]
  simp only [WGraph.nbrs, mem_filter, mem_univ, true_and]
  rfl

/-- **The prefix counts at group boundaries `4ℓ` do not depend on `M`.** -/
private lemma pre_four (hτ : 1 ≤ τ) (M M' : Fin b × Fin b → Bool) (v : Fin (7 * b)) (ℓ : ℕ)
    (hℓ : ℓ ≤ b) :
    pre ((hardGraph b τ M).nbrs v) (4 * ℓ) = pre ((hardGraph b τ M').nbrs v) (4 * ℓ) := by
  rw [pre_eq_sum, pre_eq_sum]
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hℓ' : ℓ < b := by omega
    rw [show 4 * (ℓ + 1) = 4 * ℓ + 1 + 1 + 1 + 1 by ring]
    simp only [sum_range_succ]
    rw [ih (by omega)]
    have hg := group_count hτ M M' v ⟨ℓ, hℓ'⟩
    rw [ind_vtx M v .X ⟨ℓ, hℓ'⟩ (4 * ℓ) rfl, ind_vtx M v .Y ⟨ℓ, hℓ'⟩ (4 * ℓ + 1) rfl,
      ind_vtx M v .A ⟨ℓ, hℓ'⟩ (4 * ℓ + 1 + 1) rfl, ind_vtx M v .B ⟨ℓ, hℓ'⟩ (4 * ℓ + 1 + 1 + 1) rfl,
      ind_vtx M' v .X ⟨ℓ, hℓ'⟩ (4 * ℓ) rfl, ind_vtx M' v .Y ⟨ℓ, hℓ'⟩ (4 * ℓ + 1) rfl,
      ind_vtx M' v .A ⟨ℓ, hℓ'⟩ (4 * ℓ + 1 + 1) rfl,
      ind_vtx M' v .B ⟨ℓ, hℓ'⟩ (4 * ℓ + 1 + 1 + 1) rfl]
    omega

/-- **The prefix counts beyond `4b` do not depend on `M`.** -/
private lemma pre_ge (hτ : 1 ≤ τ) (M M' : Fin b × Fin b → Bool) (v : Fin (7 * b)) (k : ℕ)
    (hk : 4 * b ≤ k) :
    pre ((hardGraph b τ M).nbrs v) k = pre ((hardGraph b τ M').nbrs v) k := by
  induction k, hk using Nat.le_induction with
  | base => exact pre_four hτ M M' v b le_rfl
  | succ k hk ih =>
    rw [pre_eq_sum, pre_eq_sum, sum_range_succ, sum_range_succ, ← pre_eq_sum, ← pre_eq_sum, ih]
    congr 1
    by_cases h : k < 7 * b
    · rw [dite_eq_left h, dite_eq_left h]
      simp only [WGraph.nbrs, mem_filter, mem_univ, true_and]
      change (if 0 < hardW b τ M v ⟨k, h⟩ then 1 else 0) =
        if 0 < hardW b τ M' v ⟨k, h⟩ then 1 else 0
      rw [hardW_eq_of_ge M M' v ⟨k, h⟩ hk]
    · rw [dite_eq_right h, dite_eq_right h]

/-- The start of the group of a label: `4 ⌊c / 4⌋` below `4b`, `c` itself above. -/
private def lo (b c : ℕ) : ℕ := if c < 4 * b then 4 * (c / 4) else c

/-- The end of the group of a label. -/
private def hi (b c : ℕ) : ℕ := if c < 4 * b then 4 * (c / 4) + 4 else c + 1

private lemma pre_lo (hτ : 1 ≤ τ) (M M' : Fin b × Fin b → Bool) (v c : Fin (7 * b)) :
    pre ((hardGraph b τ M).nbrs v) (lo b c) = pre ((hardGraph b τ M').nbrs v) (lo b c) := by
  unfold lo
  split_ifs with hc
  · exact pre_four hτ M M' v _ (by omega)
  · exact pre_ge hτ M M' v _ (by omega)

private lemma pre_hi (hτ : 1 ≤ τ) (M M' : Fin b × Fin b → Bool) (v c : Fin (7 * b)) :
    pre ((hardGraph b τ M).nbrs v) (hi b c) = pre ((hardGraph b τ M').nbrs v) (hi b c) := by
  unfold hi
  split_ifs with hc
  · rw [show 4 * ((c : ℕ) / 4) + 4 = 4 * ((c : ℕ) / 4 + 1) by ring]
    exact pre_four hτ M M' v _ (by omega)
  · exact pre_ge hτ M M' v _ (by omega)

/-- **Inside the group of `c`, the weights from `v` read only the entry `bitOf v c`.** -/
private lemma hardW_window (M M' : Fin b × Fin b → Bool) (v c u : Fin (7 * b))
    (h : M (bitOf v c) = M' (bitOf v c)) (hlo : lo b c ≤ u) (hhi : (u : ℕ) < hi b c) :
    hardW b τ M v u = hardW b τ M' v u := by
  by_cases hc : (c : ℕ) < 4 * b
  · simp only [lo, hi, hc, ite_true] at hlo hhi
    have hu : (u : ℕ) < 4 * b := by omega
    have hidx : idx u = idx c := Fin.ext (by rw [idx_val_of_lt u hu, idx_val_of_lt c hc]; omega)
    have hbit : bitOf v u = bitOf v c := by simp only [bitOf, hidx]
    exact hardW_congr M M' v u (hbit ▸ h)
  · simp only [lo, hc, ite_false] at hlo
    exact hardW_eq_of_ge M M' v u (by omega)

/-- **Locality from congruence**: an encoding is local if each query is determined by one bit. -/
private lemma isLocal_of_congr {U ι σ : Type} [Fintype U] [DecidableEq U] [Fintype ι]
    [DecidableEq ι] [Fintype σ] [DecidableEq σ] (enc : (U → Bool) → ι → σ)
    (h : ∀ i, ∃ u, ∀ z z', z u = z' u → enc z i = enc z' i) : IsLocal enc := by
  intro i
  obtain ⟨u, hu⟩ := h i
  exact ⟨u, fun c => enc (fun _ => c) i, fun z => hu _ _ rfl⟩

/-- **One query to `M` per ordered-array query** [AL, proof of Theorem 29]: for `τ ≥ 1`, every
query to the ordered adjacency array of `G_M` reads at most one entry of `M`. -/
theorem isLocal_orderedRead (hb : 0 < b) (hτ : 1 ≤ τ) (code : ℚ → C) :
    IsLocal fun M : Fin b × Fin b → Bool => orderedRead code (hardGraph b τ M) := by
  apply isLocal_of_congr
  rintro (v | ⟨v, s⟩)
  · refine ⟨(⟨0, hb⟩, ⟨0, hb⟩), fun M M' _ => ?_⟩
    simp only [orderedRead, arrayRead]
    rw [show degAnswer (hardGraph b τ M) v = degAnswer (hardGraph b τ M') v from
      Fin.ext (deg_hardGraph_eq hτ M M' v)]
  · have hcard : ∀ M M' : Fin b × Fin b → Bool,
        ((hardGraph b τ M).nbrs v).card = ((hardGraph b τ M').nbrs v).card :=
      fun M M' => deg_hardGraph_eq hτ M M' v
    let M₀ : Fin b × Fin b → Bool := fun _ => false
    by_cases hs : (s : ℕ) < ((hardGraph b τ M₀).nbrs v).card
    · set c₀ := ((hardGraph b τ M₀).nbrs v).orderEmbOfFin rfl ⟨s, hs⟩ with hc₀
      have hc₀mem := (orderEmbOfFin_eq_iff _ s hs c₀).mp rfl
      refine ⟨bitOf v c₀, fun M M' hMM' => ?_⟩
      have hsM : (s : ℕ) < ((hardGraph b τ M).nbrs v).card := (hcard M M₀).symm ▸ hs
      have hsM' : (s : ℕ) < ((hardGraph b τ M').nbrs v).card := (hcard M' M₀).symm ▸ hs
      have hlo_c : lo b c₀ ≤ (c₀ : ℕ) := by unfold lo; split_ifs <;> omega
      have hhi_c : (c₀ : ℕ) < hi b c₀ := by unfold hi; split_ifs <;> omega
      have hmem : ∀ u : Fin (7 * b), lo b c₀ ≤ (u : ℕ) → (u : ℕ) < hi b c₀ →
          (u ∈ (hardGraph b τ M).nbrs v ↔ u ∈ (hardGraph b τ M').nbrs v) := by
        intro u h1 h2
        simp only [WGraph.nbrs, mem_filter, mem_univ, true_and]
        change 0 < hardW b τ M v u ↔ 0 < hardW b τ M' v u
        rw [hardW_window M M' v c₀ u hMM' h1 h2]
      obtain ⟨hlo, hhi, heq⟩ := orderEmbOfFin_eq_of_window _ _ _ s _ _ c₀ hc₀mem.1 hc₀mem.2
        hlo_c hhi_c (pre_lo hτ M M₀ v c₀) (pre_hi hτ M M₀ v c₀) (pre_lo hτ M' M₀ v c₀) hmem
        hsM hsM'
      simp only [orderedRead, arrayRead, sortedTable]
      rw [dite_eq_left hsM, dite_eq_left hsM', heq, Option.map_some, Option.map_some]
      change Sum.inr (some (_, code (hardW b τ M v _))) =
        Sum.inr (some (_, code (hardW b τ M' v _)))
      rw [hardW_window M M' v c₀ _ hMM' hlo hhi]
    · refine ⟨(⟨0, hb⟩, ⟨0, hb⟩), fun M M' _ => ?_⟩
      have hsM : ¬ (s : ℕ) < ((hardGraph b τ M).nbrs v).card := by rwa [hcard M M₀]
      have hsM' : ¬ (s : ℕ) < ((hardGraph b τ M').nbrs v).card := by rwa [hcard M' M₀]
      simp only [orderedRead, arrayRead, sortedTable]
      rw [dite_eq_right hsM, dite_eq_right hsM', Option.map_none, Option.map_none]

/-- **One query to `M` per adjacency-matrix query**: every pair's weight in `G_M` is a constant
or a function of one entry of `M`. -/
theorem isLocal_matrixRead (hb : 0 < b) (code : ℚ → C) :
    IsLocal fun M : Fin b × Fin b → Bool => matrixRead code (hardGraph b τ M) := by
  have _ : 0 < b := hb
  apply isLocal_of_congr
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | h u w =>
    refine ⟨bitOf u w, fun M M' h => ?_⟩
    simp only [matrixRead, WGraph.wPair_mk]
    change code (hardW b τ M u w) = code (hardW b τ M' u w)
    rw [hardW_congr M M' u w h]

end QuantumQueryProblems.MinimumCut.Lower
