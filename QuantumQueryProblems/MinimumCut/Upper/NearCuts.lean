import QuantumQueryProblems.MinimumCut.Contraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.SplitIfs
import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Lemma 2: the contraction of the near-minimum non-star cuts is light

Simon Apers and Troy Lee, *Quantum complexity of minimum cut* [AL], Lemma 2, proved in Section 3
with Claims 15 and 16, after Rubinstein, Schramm and Weinberg [RSW18].

Let `G` be a weighted graph on `n` vertices with every weight at most `τ`, let `d` be its least
star weight, and let `0 ≤ η < 1`. Contracting the atoms of the near-minimum non-star shores
`nearCuts G η = {X : |X|, |X̄| ≥ 2, w(Δ(X)) ≤ λ(G) + ηd}` leaves total weight at most
`68τn/(1 − η)²` between distinct atoms (`lemma_2`), hence at most that many crossing edges when
every edge weighs at least `1` (`card_crossingEdges_atoms_nearCuts_le`). Every shore of the
family survives the contraction (`respects_atoms_nearCuts`).

The proof was first formalized for real weights in a separate project and is ported here
(`ALW.RWGraph`); the real-weighted copy `toRW G` transfers it to `WGraph`.

* **Claim 15** (`claim_15`): for a positive integer `r ≤ n/2`, if each `X_{i+1}` splits an atom
  of `{X₁, …, X_i}` into two pieces of size at least `r`, then `(k + 1) r ≤ n`. An invariant on
  an auxiliary coarsening of the atoms (`AL.Good`, `AL.good_step`) replaces the paper's binary
  tree. The proof of Lemma 2 uses the form `|K| · r ≤ n` for real `r` (`AL.good_card`) on a
  `Good` family of largest size (`AL.exists_maximal_K`).
* **Claim 16** (`ALW.small_side_satW`): a vertex on the small side of its `K`-atom under a
  near-minimum non-star cut has an `α`-fraction of its weighted degree on the edges of the cuts
  in `K`; otherwise moving it across the cut gives a cut lighter than `λ(G)`.
* **The count** (`ALW.ALW_count`): every crossing edge is an edge of a cut in `K` or is incident
  to a saturated vertex.
-/

open Finset

attribute [local instance] Classical.propDecidable

noncomputable section

namespace QuantumQueryProblems.MinimumCut.Upper

namespace AL

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Two blocks of a partition sharing a vertex are equal. -/
lemma part_unique {P : Finpartition (univ : Finset V)} {p q : Finset V} {a : V}
    (hp : p ∈ P.parts) (hq : q ∈ P.parts) (hap : a ∈ p) (haq : a ∈ q) : p = q := by
  by_contra hne
  exact Finset.disjoint_left.mp
    (P.disjoint (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) hne) hap haq

/-! ## Atoms toolkit -/

lemma atomise_respects {F : Finset (Finset V)} {X : Finset V} (hX : X ∈ F) :
    Respects (Finpartition.atomise univ F) X := by
  intro t ht
  rw [Finpartition.mem_atomise] at ht
  obtain ⟨hne, Q, hQF, rfl⟩ := ht
  by_cases hXQ : X ∈ Q
  · left
    intro i hi
    simp only [Finset.mem_filter] at hi
    exact (hi.2 X hX).mp hXQ
  · right
    intro i hi
    simp only [Finset.mem_filter] at hi
    rw [Finset.mem_compl]
    exact fun hiX => hXQ ((hi.2 X hX).mpr hiX)

lemma atomise_agree_of_common_part {F : Finset (Finset V)} {A : Finset V}
    (hA : A ∈ (Finpartition.atomise univ F).parts) {u v : V} (hu : u ∈ A)
    (hv : v ∈ A) {X : Finset V} (hX : X ∈ F) : u ∈ X ↔ v ∈ X := by
  rw [Finpartition.mem_atomise] at hA
  obtain ⟨-, Q, hQF, rfl⟩ := hA
  simp only [Finset.mem_filter] at hu hv
  rw [← hu.2 X hX, ← hv.2 X hX]

lemma atomise_mem_of_agree {F : Finset (Finset V)} {B : Finset V}
    (hB : B ∈ (Finpartition.atomise univ F).parts) {x y : V} (hx : x ∈ B)
    (h : ∀ X ∈ F, (x ∈ X ↔ y ∈ X)) : y ∈ B := by
  rw [Finpartition.mem_atomise] at hB
  obtain ⟨-, Q, hQF, rfl⟩ := hB
  simp only [Finset.mem_filter] at hx ⊢
  refine ⟨Finset.mem_univ y, fun u hu => ?_⟩
  rw [hx.2 u hu]
  exact h u hu

lemma atomise_exists_common_part {F : Finset (Finset V)} {u v : V}
    (h : ∀ X ∈ F, (u ∈ X ↔ v ∈ X)) :
    ∃ A ∈ (Finpartition.atomise univ F).parts, u ∈ A ∧ v ∈ A := by
  obtain ⟨A, hA, huA⟩ :=
    (Finpartition.atomise univ F).exists_mem (Finset.mem_univ u)
  exact ⟨A, hA, huA, atomise_mem_of_agree hA huA h⟩

lemma atomise_refines {K L : Finset (Finset V)} (hKL : K ⊆ L) :
    ∀ A ∈ (Finpartition.atomise univ L).parts,
      ∃ B ∈ (Finpartition.atomise univ K).parts, A ⊆ B := by
  intro A hA
  have hne : A.Nonempty := (Finpartition.atomise univ L).nonempty_of_mem_parts hA
  obtain ⟨x, hx⟩ := hne
  obtain ⟨B, hB, hxB⟩ :=
    (Finpartition.atomise univ K).exists_mem (Finset.mem_univ x)
  refine ⟨B, hB, fun y hy => ?_⟩
  exact atomise_mem_of_agree hB hxB
    (fun X hX => atomise_agree_of_common_part hA hx hy (hKL hX))

/-! ## Claim 15: few shores split atoms into big pieces -/

/-- `X` splits some atom of `K` into two pieces of size `≥ r`. -/
def BigSplit (K : Finset (Finset V)) (r : ℝ) (X : Finset V) : Prop :=
  ∃ A ∈ (Finpartition.atomise univ K).parts,
    r ≤ ((A ∩ X).card : ℝ) ∧ r ≤ ((A \ X).card : ℝ)

/-- The Claim 15 invariant: an auxiliary coarsening of the atom partition whose number of big
parts exceeds `|K|` when `K` is nonempty. -/
def Good (K : Finset (Finset V)) (r : ℝ) : Prop :=
  ∃ Q : Finpartition (univ : Finset V),
    (∀ A ∈ (Finpartition.atomise univ K).parts, ∃ Y ∈ Q.parts, A ⊆ Y) ∧
    (K = ∅ ∨ K.card + 1 ≤ (Q.parts.filter fun Y => r ≤ (Y.card : ℝ)).card)

lemma good_empty (r : ℝ) : Good (∅ : Finset (Finset V)) r :=
  ⟨Finpartition.atomise univ ∅,
    fun A hA => ⟨A, hA, Finset.Subset.refl A⟩, Or.inl rfl⟩

/-- Split `Y` into the two pieces cut out by `X`. -/
def pairSplit {Y X : Finset V} (h1 : (Y ∩ X).Nonempty) (h2 : (Y \ X).Nonempty) :
    Finpartition Y where
  parts := {Y ∩ X, Y \ X}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    · exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    · exact absurd rfl hab
  sup_parts := by
    rw [Finset.sup_insert, Finset.sup_singleton]
    ext x
    simp only [Finset.sup_eq_union, id, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff]
    tauto
  bot_notMem := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · rw [← h] at h1
      simp at h1
    · rw [← h] at h2
      simp at h2

omit [Fintype V] in
lemma mem_pairSplit {Y X b : Finset V} (h1 : (Y ∩ X).Nonempty)
    (h2 : (Y \ X).Nonempty) :
    b ∈ (pairSplit h1 h2).parts ↔ b = Y ∩ X ∨ b = Y \ X := by
  rw [pairSplit]
  simp [Finset.mem_insert, Finset.mem_singleton]

/-- The Claim 15 step: adding a big-splitting cut preserves the invariant.
The witness partition splits every part `Y` with both pieces `Y ∩ X`, `Y \ X`
of size `≥ r` (via `Finpartition.bind`); the designated atom's part gains two
big children, and no split loses big parts. -/
lemma good_step {K : Finset (Finset V)} {r : ℝ} (hr : 0 < r) {X : Finset V}
    (hG : Good K r) (hs : BigSplit K r X) (hX : X ∉ K) :
    Good (insert X K) r := by
  obtain ⟨Q, href, hbig⟩ := hG
  obtain ⟨A, hA, hA1, hA2⟩ := hs
  have hpos : ∀ Z : Finset V, r ≤ (Z.card : ℝ) → Z.Nonempty := by
    intro Z hZ
    rw [← Finset.card_pos]
    by_contra h0
    have hz : Z.card = 0 := by omega
    rw [hz] at hZ
    norm_num at hZ
    linarith
  set Q' := Q.bind (fun Y hY =>
    if h : r ≤ ((Y ∩ X).card : ℝ) ∧ r ≤ ((Y \ X).card : ℝ)
    then pairSplit (hpos _ h.1) (hpos _ h.2)
    else Finpartition.indiscrete
      (Finset.nonempty_iff_ne_empty.mp (Q.nonempty_of_mem_parts hY))) with hQ'
  -- membership in Q'.parts
  have hmemQ' : ∀ {b : Finset V}, b ∈ Q'.parts ↔
      ∃ Y, ∃ hY : Y ∈ Q.parts,
        (if r ≤ ((Y ∩ X).card : ℝ) ∧ r ≤ ((Y \ X).card : ℝ)
          then b = Y ∩ X ∨ b = Y \ X else b = Y) := by
    intro b
    rw [hQ', Finpartition.mem_bind]
    constructor
    · rintro ⟨Y, hY, hb⟩
      refine ⟨Y, hY, ?_⟩
      by_cases hsp : r ≤ ((Y ∩ X).card : ℝ) ∧ r ≤ ((Y \ X).card : ℝ)
      · rw [dite_eq_left hsp] at hb
        rw [ite_eq_left hsp]
        exact (mem_pairSplit _ _).mp hb
      · rw [dite_eq_right hsp] at hb
        rw [ite_eq_right hsp]
        simpa [Finpartition.indiscrete] using hb
    · rintro ⟨Y, hY, hb⟩
      refine ⟨Y, hY, ?_⟩
      by_cases hsp : r ≤ ((Y ∩ X).card : ℝ) ∧ r ≤ ((Y \ X).card : ℝ)
      · rw [ite_eq_left hsp] at hb
        rw [dite_eq_left hsp]
        exact (mem_pairSplit _ _).mpr hb
      · rw [ite_eq_right hsp] at hb
        rw [dite_eq_right hsp]
        simp [Finpartition.indiscrete, hb]
  refine ⟨Q', ?_, ?_⟩
  · -- the refinement condition
    intro A' hA'
    obtain ⟨B, hB, hA'B⟩ := atomise_refines (Finset.subset_insert X K) A' hA'
    obtain ⟨Y, hY, hBY⟩ := href B hB
    have hA'Y : A' ⊆ Y := hA'B.trans hBY
    have hresp := atomise_respects (Finset.mem_insert_self X K) A' hA'
    by_cases hsp : r ≤ ((Y ∩ X).card : ℝ) ∧ r ≤ ((Y \ X).card : ℝ)
    · rcases hresp with hin | hout
      · exact ⟨Y ∩ X, hmemQ'.mpr ⟨Y, hY, by rw [ite_eq_left hsp]; exact Or.inl rfl⟩,
          Finset.subset_inter hA'Y hin⟩
      · refine ⟨Y \ X, hmemQ'.mpr ⟨Y, hY, by rw [ite_eq_left hsp]; exact Or.inr rfl⟩,
          ?_⟩
        intro x hx
        rw [Finset.mem_sdiff]
        exact ⟨hA'Y hx, fun hxX => Finset.mem_compl.mp (hout hx) hxX⟩
    · exact ⟨Y, hmemQ'.mpr ⟨Y, hY, by rw [ite_eq_right hsp]⟩, hA'Y⟩
  · -- the big-part count
    right
    obtain ⟨Ys, hYs, hAYs⟩ := href A hA
    have hYs1 : r ≤ ((Ys ∩ X).card : ℝ) := by
      refine le_trans hA1 ?_
      exact_mod_cast Finset.card_le_card
        (Finset.inter_subset_inter_right hAYs)
    have hYs2 : r ≤ ((Ys \ X).card : ℝ) := by
      refine le_trans hA2 ?_
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff hAYs le_rfl)
    have hYsp : r ≤ ((Ys ∩ X).card : ℝ) ∧ r ≤ ((Ys \ X).card : ℝ) := ⟨hYs1, hYs2⟩
    -- Ys is itself big
    have hYsbig : r ≤ ((Ys).card : ℝ) := by
      have := Finset.card_inter_add_card_sdiff Ys X
      have hc : ((Ys ∩ X).card : ℝ) + ((Ys \ X).card : ℝ) = (Ys.card : ℝ) := by
        exact_mod_cast this
      linarith
    -- the injection from big parts of Q
    set f : Finset V → Finset V := fun Y =>
      if r ≤ ((Y ∩ X).card : ℝ) ∧ r ≤ ((Y \ X).card : ℝ) then Y ∩ X else Y
      with hf
    have hfsub : ∀ Y, f Y ⊆ Y := by
      intro Y
      simp only [hf]
      by_cases hsp : r ≤ ((Y ∩ X).card : ℝ) ∧ r ≤ ((Y \ X).card : ℝ)
      · rw [ite_eq_left hsp]
        exact Finset.inter_subset_left
      · rw [ite_eq_right hsp]
    have hmaps : ∀ Y ∈ Q.parts.filter (fun Y => r ≤ (Y.card : ℝ)),
        f Y ∈ Q'.parts.filter (fun Y => r ≤ (Y.card : ℝ)) := by
      intro Y hY
      obtain ⟨hYp, hYbig⟩ := Finset.mem_filter.mp hY
      rw [Finset.mem_filter]
      by_cases hsp : r ≤ ((Y ∩ X).card : ℝ) ∧ r ≤ ((Y \ X).card : ℝ)
      · simp only [hf]
        rw [ite_eq_left hsp]
        exact ⟨hmemQ'.mpr ⟨Y, hYp, by rw [ite_eq_left hsp]; exact Or.inl rfl⟩, hsp.1⟩
      · simp only [hf]
        rw [ite_eq_right hsp]
        exact ⟨hmemQ'.mpr ⟨Y, hYp, by rw [ite_eq_right hsp]⟩, hYbig⟩
    have hinj : Set.InjOn f (Q.parts.filter fun Y => r ≤ (Y.card : ℝ)) := by
      intro Y1 hY1 Y2 hY2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hY1 hY2
      have hne : (f Y1).Nonempty := by
        apply hpos
        simp only [hf]
        by_cases hsp : r ≤ ((Y1 ∩ X).card : ℝ) ∧ r ≤ ((Y1 \ X).card : ℝ)
        · rw [ite_eq_left hsp]
          exact hsp.1
        · rw [ite_eq_right hsp]
          exact hY1.2
      obtain ⟨x, hx⟩ := hne
      have hx1 : x ∈ Y1 := hfsub Y1 hx
      have hx2 : x ∈ Y2 := hfsub Y2 (heq ▸ hx)
      exact AL.part_unique hY1.1 hY2.1 hx1 hx2
    -- the extra big part
    have hextra : Ys \ X ∈ Q'.parts.filter (fun Y => r ≤ (Y.card : ℝ)) :=
      Finset.mem_filter.mpr
        ⟨hmemQ'.mpr ⟨Ys, hYs, by rw [ite_eq_left hYsp]; exact Or.inr rfl⟩, hYs2⟩
    have hnotimg : Ys \ X ∉
        (Q.parts.filter fun Y => r ≤ (Y.card : ℝ)).image f := by
      intro hmem
      obtain ⟨Y2, hY2, hfY2⟩ := Finset.mem_image.mp hmem
      obtain ⟨hY2p, -⟩ := Finset.mem_filter.mp hY2
      -- the common element forces Y2 = Ys, then Ys∩X = Ys∖X, absurd
      have hne : (Ys \ X).Nonempty := hpos _ hYs2
      obtain ⟨x, hx⟩ := hne
      have hx2 : x ∈ Y2 := hfsub Y2 (hfY2 ▸ hx)
      have hxYs : x ∈ Ys := (Finset.mem_sdiff.mp hx).1
      have hY2Ys : Y2 = Ys := AL.part_unique hY2p hYs hx2 hxYs
      subst hY2Ys
      simp only [hf] at hfY2
      rw [ite_eq_left hYsp] at hfY2
      have := hfY2 ▸ hx
      rw [Finset.mem_inter] at this
      exact (Finset.mem_sdiff.mp hx).2 this.2
    -- count
    have hins : insert (Ys \ X) ((Q.parts.filter fun Y => r ≤ (Y.card : ℝ)).image f)
        ⊆ Q'.parts.filter (fun Y => r ≤ (Y.card : ℝ)) := by
      intro b hb
      rw [Finset.mem_insert] at hb
      rcases hb with rfl | hb
      · exact hextra
      · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hb
        exact hmaps Y hY
    have hcard1 := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hnotimg,
      Finset.card_image_of_injOn hinj] at hcard1
    have hYsmem : Ys ∈ Q.parts.filter (fun Y => r ≤ (Y.card : ℝ)) :=
      Finset.mem_filter.mpr ⟨hYs, hYsbig⟩
    have hone : 1 ≤ (Q.parts.filter fun Y => r ≤ (Y.card : ℝ)).card :=
      Finset.card_pos.mpr ⟨Ys, hYsmem⟩
    rw [Finset.card_insert_of_notMem hX]
    rcases hbig with rfl | hbig
    · simp only [Finset.card_empty] at *
      omega
    · omega

lemma good_card {K : Finset (Finset V)} {r : ℝ} (hr : 0 < r) (hG : Good K r) :
    (K.card : ℝ) * r ≤ (Fintype.card V : ℝ) := by
  obtain ⟨Q, -, hbig⟩ := hG
  rcases hbig with rfl | hbig
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _
  · set bigs := Q.parts.filter fun Y => r ≤ (Y.card : ℝ) with hbigs
    have h1 : (bigs.card : ℝ) * r ≤ ∑ Y ∈ bigs, (Y.card : ℝ) := by
      have := Finset.card_nsmul_le_sum bigs (fun Y => (Y.card : ℝ)) r
        (fun Y hY => (Finset.mem_filter.mp hY).2)
      simpa [nsmul_eq_mul] using this
    have h2 : ∑ Y ∈ bigs, (Y.card : ℝ) ≤ ∑ Y ∈ Q.parts, (Y.card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun Y _ _ => Nat.cast_nonneg _)
    have h3 : ∑ Y ∈ Q.parts, (Y.card : ℝ) = (Fintype.card V : ℝ) := by
      rw [← Nat.cast_sum]
      rw [Finpartition.sum_card_parts]
      simp [Finset.card_univ]
    have h4 : ((K.card : ℝ) + 1) * r ≤ (bigs.card : ℝ) * r := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hr)
      exact_mod_cast hbig
    nlinarith [h1, h2, h3, h4, hr]

/-- A `Good` subfamily `K` of `F` with `|K| · r ≤ n` such that no member of `F` big-splits one of
its atoms. The proof takes a `Good` subfamily of largest size; the statement does not record that
choice. It replaces the paper's greedy sequence in the proof of Lemma 2, and need not arise from
such a sequence. -/
lemma exists_maximal_K (F : Finset (Finset V)) (r : ℝ) (hr : 0 < r) :
    ∃ K ⊆ F, (K.card : ℝ) * r ≤ (Fintype.card V : ℝ) ∧ Good K r ∧
      ∀ X ∈ F, ¬ BigSplit K r X := by
  classical
  have hne : (F.powerset.filter fun K => Good K r).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset F), good_empty r⟩⟩
  obtain ⟨K, hKmem, hKmax⟩ :=
    Finset.exists_max_image (F.powerset.filter fun K => Good K r)
      Finset.card hne
  obtain ⟨hKF, hKgood⟩ := Finset.mem_filter.mp hKmem
  rw [Finset.mem_powerset] at hKF
  refine ⟨K, hKF, good_card hr hKgood, hKgood, fun X hXF hsplit => ?_⟩
  -- X ∉ K: atoms respect members of K, so no member can big-split an atom
  have hXK : X ∉ K := by
    intro hXK
    obtain ⟨A, hA, h1, h2⟩ := hsplit
    rcases atomise_respects hXK A hA with h | h
    · have : A \ X = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr h
      rw [this] at h2
      simp at h2
      linarith
    · have : A ∩ X = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        exact Finset.disjoint_left.mpr fun a ha haX =>
          Finset.mem_compl.mp (h ha) haX
      rw [this] at h1
      simp at h1
      linarith
  have hgood' := good_step hr hKgood hsplit hXK
  have hmem' : insert X K ∈ F.powerset.filter fun K => Good K r :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hXF hKF), hgood'⟩
  have := hKmax _ hmem'
  rw [Finset.card_insert_of_notMem hXK] at this
  omega


/-- A set that splits an atom of `K` into two pieces of size at least `r > 0` is not in `K`. -/
lemma notMem_of_bigSplit {K : Finset (Finset V)} {r : ℝ} (hr : 0 < r) {X : Finset V}
    (hX : BigSplit K r X) : X ∉ K := by
  intro hXK
  obtain ⟨A, hA, h1, h2⟩ := hX
  rcases atomise_respects hXK A hA with hAX | hAX
  · rw [Finset.sdiff_eq_empty_iff_subset.mpr hAX, Finset.card_empty, Nat.cast_zero] at h2
    linarith
  · have hd : A ∩ X = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
      (Finset.disjoint_left.mpr fun _ hx hxX => Finset.mem_compl.mp (hAX hx) hxX)
    rw [hd, Finset.card_empty, Nat.cast_zero] at h1
    linarith

end AL

/-- **Claim 15** [AL]: let `r ≤ n/2` be a positive integer and `X₁, …, X_k` subsets of `V` such
that each `X_{i+1}` refines some atom of `{X₁, …, X_i}` into two pieces of size at least `r`.
Then `k ≤ n/r − 1`, that is `(k + 1) r ≤ n`. -/
theorem claim_15 {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 0 < r)
    (hrn : 2 * r ≤ Fintype.card V) (Xs : List (Finset V))
    (hXs : ∀ (i : ℕ) (hi : i < Xs.length), ∃ A ∈ (atoms (Xs.take i).toFinset).parts,
      r ≤ (A ∩ Xs[i]).card ∧ r ≤ (A \ Xs[i]).card) :
    (Xs.length + 1) * r ≤ Fintype.card V := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have key : ∀ i ≤ Xs.length,
      AL.Good (Xs.take i).toFinset r ∧ (Xs.take i).toFinset.card = i := by
    intro i
    induction i with
    | zero => exact fun _ => by simpa using AL.good_empty (V := V) (r : ℝ)
    | succ i ih =>
      intro hi
      have hi' : i < Xs.length := hi
      obtain ⟨hgood, hcard⟩ := ih hi'.le
      have hsplit : AL.BigSplit (Xs.take i).toFinset r Xs[i] := by
        obtain ⟨A, hA, h1, h2⟩ := hXs i hi'
        exact ⟨A, hA, by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hnot := AL.notMem_of_bigSplit hr' hsplit
      have htake : (Xs.take (i + 1)).toFinset = insert Xs[i] (Xs.take i).toFinset := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
          List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.union_insert,
          Finset.union_empty]
      rw [htake]
      exact ⟨AL.good_step hr' hgood hsplit hnot, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩
  obtain ⟨hgood, hcard⟩ := key Xs.length le_rfl
  rw [List.take_length] at hgood hcard
  obtain ⟨Q, -, hbig⟩ := hgood
  rcases hbig with h0 | hbig
  · rw [h0, Finset.card_empty] at hcard
    rw [← hcard]
    omega
  · set B := Q.parts.filter fun Y => (r : ℝ) ≤ (Y.card : ℝ)
    have hB : ∀ Y ∈ B, r ≤ Y.card := fun Y hY => by exact_mod_cast (Finset.mem_filter.mp hY).2
    have hsum : B.card * r ≤ ∑ Y ∈ B, Y.card := by
      simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum B (fun Y => Y.card) r hB
    rw [hcard] at hbig
    calc (Xs.length + 1) * r ≤ B.card * r := Nat.mul_le_mul_right _ hbig
      _ ≤ ∑ Y ∈ B, Y.card := hsum
      _ ≤ ∑ Y ∈ Q.parts, Y.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by omega
      _ = Fintype.card V := by rw [Q.sum_card_parts, Finset.card_univ]

namespace ALW

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A weighted graph: symmetric, nonnegative, no loops. -/
structure RWGraph (V : Type) where
  w : V → V → ℝ
  symm : ∀ u v, w u v = w v u
  nonneg : ∀ u v, 0 ≤ w u v
  diag : ∀ v, w v v = 0

namespace RWGraph

/-- Weight crossing from `S` to its complement. -/
def cutW (W : RWGraph V) (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, W.w u v

/-- Weighted degree. -/
def degW (W : RWGraph V) (v : V) : ℝ := ∑ u, W.w v u

lemma cutW_nonneg (W : RWGraph V) (S : Finset V) : 0 ≤ W.cutW S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => W.nonneg _ _

omit [DecidableEq V] in
lemma degW_nonneg (W : RWGraph V) (v : V) : 0 ≤ W.degW v :=
  Finset.sum_nonneg fun _ _ => W.nonneg _ _

lemma cutW_compl (W : RWGraph V) (S : Finset V) : W.cutW Sᶜ = W.cutW S := by
  rw [cutW, cutW, compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => W.symm b a

lemma cutW_singleton (W : RWGraph V) (v : V) : W.cutW {v} = W.degW v := by
  rw [cutW, Finset.sum_singleton, degW]
  have h := Finset.sum_add_sum_compl ({v} : Finset V) (fun u => W.w v u)
  rw [Finset.sum_singleton, W.diag] at h
  linarith [h]

/-- **The rewiring identity**: moving `x` from `S` to `Sᶜ` trades its outgoing
weight for its incoming weight. -/
lemma cutW_erase_add (W : RWGraph V) {x : V} {S : Finset V} (hx : x ∈ S) :
    W.cutW (S.erase x) + (∑ v ∈ Sᶜ, W.w x v)
      = W.cutW S + ∑ u ∈ S.erase x, W.w x u := by
  have hxc : x ∉ Sᶜ := by
    rw [Finset.mem_compl]
    exact fun h => h hx
  have h1 : W.cutW S
      = (∑ u ∈ S.erase x, ∑ v ∈ Sᶜ, W.w u v) + ∑ v ∈ Sᶜ, W.w x v := by
    rw [cutW]
    exact (Finset.sum_erase_add S _ hx).symm
  have h2 : W.cutW (S.erase x)
      = (∑ u ∈ S.erase x, W.w u x) + ∑ u ∈ S.erase x, ∑ v ∈ Sᶜ, W.w u v := by
    rw [cutW, Finset.compl_erase, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_insert hxc
  have h3 : ∑ u ∈ S.erase x, W.w u x = ∑ u ∈ S.erase x, W.w x u :=
    Finset.sum_congr rfl fun u _ => W.symm u x
  rw [h1, h2, h3]
  ring

/-! ### Minimum degree and minimum cut -/

/-- Minimum weighted degree. -/
noncomputable def dMin [Nonempty V] (W : RWGraph V) : ℝ :=
  univ.inf' Finset.univ_nonempty W.degW

omit [DecidableEq V] in
lemma dMin_le [Nonempty V] (W : RWGraph V) (v : V) : W.dMin ≤ W.degW v :=
  Finset.inf'_le _ (Finset.mem_univ v)

omit [DecidableEq V] in
lemma dMin_nonneg [Nonempty V] (W : RWGraph V) : 0 ≤ W.dMin := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := V)) W.degW
  rw [dMin, hu]
  exact W.degW_nonneg u

/-- The shores: nonempty proper subsets. -/
def ntShores (V : Type) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  univ.filter fun S => S.Nonempty ∧ S ≠ univ

lemma mem_ntShores {S : Finset V} :
    S ∈ ntShores V ↔ S.Nonempty ∧ S ≠ univ := by
  rw [ntShores]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Weighted edge connectivity `λ`. -/
noncomputable def lamW (W : RWGraph V) : ℝ :=
  if h : (ntShores V).Nonempty then (ntShores V).inf' h W.cutW else 0

lemma lamW_le (W : RWGraph V) {S : Finset V} (h1 : S.Nonempty) (h2 : S ≠ univ) :
    W.lamW ≤ W.cutW S := by
  have hmem : S ∈ ntShores V := mem_ntShores.mpr ⟨h1, h2⟩
  have hne : (ntShores V).Nonempty := ⟨S, hmem⟩
  rw [lamW, dite_eq_left hne]
  exact Finset.inf'_le _ hmem

lemma lamW_nonneg (W : RWGraph V) : 0 ≤ W.lamW := by
  rw [lamW]
  split
  · rename_i h
    obtain ⟨S, hS, hSeq⟩ := Finset.exists_mem_eq_inf' h W.cutW
    rw [hSeq]
    exact W.cutW_nonneg S
  · exact le_rfl

/-- `λ ≤ d`: star cuts are cuts (needs at least two vertices). -/
lemma lamW_le_dMin [Nonempty V] (W : RWGraph V) (hcard : 1 < Fintype.card V) :
    W.lamW ≤ W.dMin := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := V)) W.degW
  have hne : ({v} : Finset V) ≠ univ := by
    intro h
    have h1 : ({v} : Finset V).card = (univ : Finset V).card := by rw [h]
    rw [Finset.card_singleton, Finset.card_univ] at h1
    omega
  have h := W.lamW_le (Finset.singleton_nonempty v) hne
  rw [W.cutW_singleton] at h
  rw [dMin, hv]
  exact h

end RWGraph

/-! ## Sum helpers -/

omit [Fintype V] in
lemma sum_biUnion_le {ι : Type} (K : Finset ι) (g : ι → Finset V) (f : V → ℝ)
    (hf : ∀ v, 0 ≤ f v) :
    ∑ u ∈ K.biUnion g, f u ≤ ∑ i ∈ K, ∑ u ∈ g i, f u := by
  classical
  induction K using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
    have hint : 0 ≤ ∑ u ∈ g a ∩ s.biUnion g, f u :=
      Finset.sum_nonneg fun v _ => hf v
    linarith [hun, ih]

omit [Fintype V] [DecidableEq V] in
lemma sum_le_sum_of_subset_nonneg {s t : Finset V} (h : s ⊆ t) (f : V → ℝ)
    (hf : ∀ v, 0 ≤ f v) : ∑ u ∈ s, f u ≤ ∑ u ∈ t, f u :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun v _ _ => hf v

/-! ## The near-cut family, its atoms, and `K`-separation -/

variable [Nonempty V]

/-- Shores with both sides of size at least two and cut weight `≤ λ + ε·d`. -/
def nearCutsW (W : RWGraph V) (ε : ℝ) : Finset (Finset V) :=
  univ.filter fun X => IsNonStar X ∧ W.cutW X ≤ W.lamW + ε * W.dMin

/-- The Apers–Lee partition of a weighted graph. -/
def ALWPartition (W : RWGraph V) (ε : ℝ) : Finpartition (univ : Finset V) :=
  Finpartition.atomise univ (nearCutsW W ε)

lemma mem_nearCutsW {W : RWGraph V} {ε : ℝ} {X : Finset V} :
    X ∈ nearCutsW W ε ↔
      IsNonStar X ∧ W.cutW X ≤ W.lamW + ε * W.dMin := by
  rw [nearCutsW]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma compl_mem_nearCutsW {W : RWGraph V} {ε : ℝ} {X : Finset V}
    (hX : X ∈ nearCutsW W ε) : Xᶜ ∈ nearCutsW W ε := by
  rw [mem_nearCutsW] at hX ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hX
  refine ⟨⟨h2, ?_⟩, ?_⟩
  · rw [compl_compl]
    exact h1
  · rw [W.cutW_compl]
    exact h3

/-- Vertices separated from `v` by the single cut `X`. -/
def sepBy (X : Finset V) (v : V) : Finset V :=
  univ.filter fun u => ¬ (v ∈ X ↔ u ∈ X)

/-- Vertices separated from `v` by some cut of `K`. -/
def kSep (K : Finset (Finset V)) (v : V) : Finset V :=
  univ.filter fun u => ∃ X ∈ K, ¬ (v ∈ X ↔ u ∈ X)

/-- Weight from `v` to the vertices `K` separates from it. -/
def kWeightAt (W : RWGraph V) (K : Finset (Finset V)) (v : V) : ℝ :=
  ∑ u ∈ kSep K v, W.w v u

/-- Vertices with an `α`-fraction of their weight in `K`-cut edges. -/
def satVertsW (W : RWGraph V) (K : Finset (Finset V)) (α : ℝ) : Finset V :=
  univ.filter fun v => α * W.degW v ≤ kWeightAt W K v

omit [Nonempty V] in
lemma kWeightAt_nonneg (W : RWGraph V) (K : Finset (Finset V)) (v : V) :
    0 ≤ kWeightAt W K v :=
  Finset.sum_nonneg fun _ _ => W.nonneg _ _

omit [Nonempty V] in
lemma kSep_eq_biUnion (K : Finset (Finset V)) (v : V) :
    kSep K v = K.biUnion fun X => sepBy X v := by
  ext u
  simp only [kSep, sepBy, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion]

omit [Nonempty V] in
/-- A vertex not `K`-separated from `v` lies in `v`'s `K`-atom. -/
lemma mem_atom_of_not_kSep {K : Finset (Finset V)} {A : Finset V}
    (hA : A ∈ (Finpartition.atomise univ K).parts) {v u : V} (hv : v ∈ A)
    (hu : u ∉ kSep K v) : u ∈ A := by
  apply AL.atomise_mem_of_agree hA hv
  intro X hX
  by_contra hne
  exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨X, hX, hne⟩⟩)

omit [Nonempty V] in
lemma sum_sepBy_eq (W : RWGraph V) (X : Finset V) :
    ∑ v : V, ∑ u ∈ sepBy X v, W.w v u = 2 * W.cutW X := by
  have hin : ∀ v ∈ X, sepBy X v = Xᶜ := by
    intro v hv
    ext u
    simp only [sepBy, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl]
    constructor
    · intro h hu
      exact h (iff_of_true hv hu)
    · intro h hiff
      exact h (hiff.mp hv)
  have hout : ∀ v ∈ Xᶜ, sepBy X v = X := by
    intro v hv
    rw [Finset.mem_compl] at hv
    ext u
    simp only [sepBy, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hu
      exact h (iff_of_false hv hu)
    · intro hu hiff
      exact hv (hiff.mpr hu)
  have hsplit := Finset.sum_add_sum_compl X (fun v => ∑ u ∈ sepBy X v, W.w v u)
  have h1 : ∑ v ∈ X, ∑ u ∈ sepBy X v, W.w v u = W.cutW X := by
    rw [RWGraph.cutW]
    exact Finset.sum_congr rfl fun v hv => by rw [hin v hv]
  have h2 : ∑ v ∈ Xᶜ, ∑ u ∈ sepBy X v, W.w v u = W.cutW Xᶜ := by
    rw [RWGraph.cutW, compl_compl]
    exact Finset.sum_congr rfl fun v hv => by rw [hout v hv]
  rw [h1, h2, W.cutW_compl] at hsplit
  linarith [hsplit]

/-- The `K`-weight is at most twice the total weight of the cuts in `K`. -/
lemma sum_kWeightAt_le (W : RWGraph V) (K : Finset (Finset V)) :
    ∑ v : V, kWeightAt W K v ≤ 2 * ∑ X ∈ K, W.cutW X := by
  have hstep : ∀ v : V, kWeightAt W K v
      ≤ ∑ X ∈ K, ∑ u ∈ sepBy X v, W.w v u := by
    intro v
    rw [kWeightAt, kSep_eq_biUnion]
    exact sum_biUnion_le K _ _ fun u => W.nonneg v u
  calc ∑ v : V, kWeightAt W K v
      ≤ ∑ v : V, ∑ X ∈ K, ∑ u ∈ sepBy X v, W.w v u :=
        Finset.sum_le_sum fun v _ => hstep v
    _ = ∑ X ∈ K, ∑ v : V, ∑ u ∈ sepBy X v, W.w v u := Finset.sum_comm
    _ = ∑ X ∈ K, 2 * W.cutW X :=
        Finset.sum_congr rfl fun X _ => sum_sepBy_eq W X
    _ = 2 * ∑ X ∈ K, W.cutW X := by rw [Finset.mul_sum]

/-! ## Claim 16 -/

/-- **Claim 16**: a vertex on a light side of its `K`-atom under a near-minimum
cut is saturated — otherwise moving it across the cut beats `λ`. -/
lemma small_side_satW (W : RWGraph V) {ε τ : ℝ} (hε0 : 0 ≤ ε) (_hε1 : ε < 1)
    (hτ : ∀ u v, W.w u v ≤ τ) {K : Finset (Finset V)} {X : Finset V}
    (hX : X ∈ nearCutsW W ε) {A : Finset V}
    (hA : A ∈ (Finpartition.atomise univ K).parts) {v : V} (hvA : v ∈ A)
    (hvX : v ∈ X)
    (hsmall : τ * ((A ∩ X).card : ℝ) < (1 - ε) / 4 * W.dMin) :
    v ∈ satVertsW W K ((1 - ε) / 4) := by
  rw [satVertsW, Finset.mem_filter]
  refine ⟨Finset.mem_univ v, ?_⟩
  by_contra hnsat
  rw [not_le] at hnsat
  obtain ⟨⟨hX2, hXc2⟩, hXsize⟩ := mem_nearCutsW.mp hX
  set kW := kWeightAt W K v with hkW
  set w1 := ∑ u ∈ A ∩ X, W.w v u with hw1
  set w2 := ∑ u ∈ A \ X, W.w v u with hw2
  -- (*) the degree decomposition
  have hdeg : W.degW v ≤ kW + w1 + w2 := by
    have hsplit := Finset.sum_add_sum_compl (kSep K v) (fun u => W.w v u)
    have hsub : (kSep K v)ᶜ ⊆ A := by
      intro u hu
      rw [Finset.mem_compl] at hu
      exact mem_atom_of_not_kSep hA hvA hu
    have hle : ∑ u ∈ (kSep K v)ᶜ, W.w v u ≤ ∑ u ∈ A, W.w v u :=
      sum_le_sum_of_subset_nonneg hsub _ fun u => W.nonneg v u
    have hA2 : ∑ u ∈ A, W.w v u = w1 + w2 := by
      rw [hw1, hw2]
      exact (Finset.sum_inter_add_sum_sdiff A X (fun u => W.w v u)).symm
    have hkWeq : kW = ∑ u ∈ kSep K v, W.w v u := by rw [hkW, kWeightAt]
    rw [RWGraph.degW]
    rw [hA2] at hle
    linarith [hsplit, hle, hkWeq.le, hkWeq.ge]
  -- (**) the outgoing weight inside X
  have hout : ∑ u ∈ X.erase v, W.w v u ≤ kW + w1 := by
    have hsub : X.erase v ⊆ kSep K v ∪ (A ∩ X) := by
      intro u hu
      rw [Finset.mem_erase] at hu
      rw [Finset.mem_union]
      by_cases hk : u ∈ kSep K v
      · exact Or.inl hk
      · exact Or.inr (Finset.mem_inter.mpr ⟨mem_atom_of_not_kSep hA hvA hk, hu.2⟩)
    have h1 : ∑ u ∈ X.erase v, W.w v u
        ≤ ∑ u ∈ kSep K v ∪ (A ∩ X), W.w v u :=
      sum_le_sum_of_subset_nonneg hsub _ fun u => W.nonneg v u
    have hun := Finset.sum_union_inter (s₁ := kSep K v) (s₂ := A ∩ X)
      (f := fun u => W.w v u)
    have hint : 0 ≤ ∑ u ∈ kSep K v ∩ (A ∩ X), W.w v u :=
      Finset.sum_nonneg fun u _ => W.nonneg v u
    rw [hkW, kWeightAt, hw1]
    linarith [h1, hun, hint]
  -- (***) the incoming weight from outside X
  have hin : w2 ≤ ∑ u ∈ Xᶜ, W.w v u := by
    rw [hw2]
    refine sum_le_sum_of_subset_nonneg ?_ _ fun u => W.nonneg v u
    intro u hu
    rw [Finset.mem_sdiff] at hu
    rw [Finset.mem_compl]
    exact hu.2
  -- the rewiring
  have hrw := W.cutW_erase_add hvX
  -- the rewired set is a genuine nontrivial shore
  have hne : (X.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hvX]
    omega
  have hnu : X.erase v ≠ univ := by
    intro h
    obtain ⟨y, hy⟩ : (Xᶜ).Nonempty := by
      rw [← Finset.card_pos]
      omega
    rw [Finset.mem_compl] at hy
    have : y ∈ X.erase v := by rw [h]; exact Finset.mem_univ y
    exact hy (Finset.mem_erase.mp this).2
  have hlam := W.lamW_le hne hnu
  -- the numeric contradiction
  have hw1le : w1 ≤ τ * ((A ∩ X).card : ℝ) := by
    rw [hw1]
    have := Finset.sum_le_card_nsmul (A ∩ X) (fun u => W.w v u) τ
      (fun u _ => hτ v u)
    rw [nsmul_eq_mul] at this
    linarith [this]
  have hdv : W.dMin ≤ W.degW v := W.dMin_le v
  -- the single product fact that linearizes the endgame
  have hprod : (1 + ε) / 2 * W.dMin ≤ (1 + ε) / 2 * W.degW v :=
    mul_le_mul_of_nonneg_left hdv (by linarith)
  linarith [hdeg, hout, hin, hrw, hlam, hXsize, hnsat, hw1le, hsmall, hprod]

/-! ## The inter-atom weight and the final count -/

/-- Vertices lying in a different part of `P` than `u`. -/
def sepPairs (P : Finpartition (univ : Finset V)) (u : V) : Finset V :=
  univ.filter fun v => ¬ ∃ p ∈ P.parts, u ∈ p ∧ v ∈ p

/-- Total weight of the edges joining different parts of `P`. -/
def interW (W : RWGraph V) (P : Finpartition (univ : Finset V)) : ℝ :=
  (∑ u : V, ∑ v ∈ sepPairs P u, W.w u v) / 2

omit [Nonempty V] in
lemma interW_nonneg (W : RWGraph V) (P : Finpartition (univ : Finset V)) :
    0 ≤ interW W P := by
  rw [interW]
  have : 0 ≤ ∑ u : V, ∑ v ∈ sepPairs P u, W.w u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => W.nonneg u v
  linarith

omit [Nonempty V] in
/-- A single crossing edge weighs no more than the whole cut. -/
lemma w_le_cutW (W : RWGraph V) {X : Finset V} {u v : V} (hu : u ∈ X)
    (hv : v ∉ X) : W.w u v ≤ W.cutW X := by
  rw [RWGraph.cutW]
  have hinner : W.w u v ≤ ∑ b ∈ Xᶜ, W.w u b :=
    Finset.single_le_sum (f := fun b => W.w u b)
      (fun b _ => W.nonneg u b) (Finset.mem_compl.mpr hv)
  refine le_trans hinner ?_
  exact Finset.single_le_sum (f := fun a => ∑ b ∈ Xᶜ, W.w a b)
    (fun a _ => Finset.sum_nonneg fun b _ => W.nonneg a b) hu

/-- Vertices in different atoms are separated by some near-minimum cut. -/
lemma sepPairs_exists_cut {W : RWGraph V} {ε : ℝ} {u v : V}
    (hsep : v ∈ sepPairs (ALWPartition W ε) u) :
    ∃ X ∈ nearCutsW W ε, ¬ (u ∈ X ↔ v ∈ X) := by
  by_contra hno
  push Not at hno
  rw [sepPairs, Finset.mem_filter] at hsep
  obtain ⟨A, hA, huA, hvA⟩ := AL.atomise_exists_common_part (F := nearCutsW W ε)
    (u := u) (v := v) hno
  exact hsep.2 ⟨A, hA, huA, hvA⟩

/-- **The classification**: a separated pair not cut by `K` has a saturated
endpoint. -/
lemma sepPairs_classify (W : RWGraph V) {ε τ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hτ : ∀ u v, W.w u v ≤ τ) (hτ0 : 0 < τ) {K : Finset (Finset V)}
    (hstop : ∀ X ∈ nearCutsW W ε,
      ¬ AL.BigSplit K ((1 - ε) / 4 * W.dMin / τ) X)
    {u v : V} (hsep : v ∈ sepPairs (ALWPartition W ε) u)
    (hnk : v ∉ kSep K u) :
    u ∈ satVertsW W K ((1 - ε) / 4) ∨ v ∈ satVertsW W K ((1 - ε) / 4) := by
  -- u and v share a K-atom
  have hagree : ∀ Y ∈ K, (u ∈ Y ↔ v ∈ Y) := by
    intro Y hY
    by_contra hne
    exact hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨Y, hY, hne⟩⟩)
  obtain ⟨A, hA, huA, hvA⟩ := AL.atomise_exists_common_part hagree
  obtain ⟨X, hX, hXsep⟩ := sepPairs_exists_cut hsep
  have hnb := hstop X hX
  rw [AL.BigSplit] at hnb
  push Not at hnb
  have hsdiff : A \ X = A ∩ Xᶜ := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]
  -- the scaled smallness facts
  have hsmall_of : ∀ Z : Finset V,
      ((Z.card : ℝ) < (1 - ε) / 4 * W.dMin / τ) →
      τ * ((Z.card : ℝ)) < (1 - ε) / 4 * W.dMin := by
    intro Z hZ
    rw [lt_div_iff₀ hτ0] at hZ
    linarith [hZ]
  by_cases hbig : (1 - ε) / 4 * W.dMin / τ ≤ ((A ∩ X).card : ℝ)
  · -- the other side is light: use the complementary cut
    have hsm := hsmall_of (A ∩ Xᶜ) (by rw [← hsdiff]; exact hnb A hA hbig)
    have hXc : Xᶜ ∈ nearCutsW W ε := compl_mem_nearCutsW hX
    rcases Classical.em (u ∈ X) with hu | hu
    · have hv : v ∉ X := fun h => hXsep (iff_of_true hu h)
      exact Or.inr (small_side_satW W hε0 hε1 hτ hXc hA hvA
        (Finset.mem_compl.mpr hv) hsm)
    · exact Or.inl (small_side_satW W hε0 hε1 hτ hXc hA huA
        (Finset.mem_compl.mpr hu) hsm)
  · -- the `X` side is light
    rw [not_le] at hbig
    have hsm := hsmall_of (A ∩ X) hbig
    rcases Classical.em (u ∈ X) with hu | hu
    · exact Or.inl (small_side_satW W hε0 hε1 hτ hX hA huA hu hsm)
    · have hv : v ∈ X := by
        by_contra hv
        exact hXsep (iff_of_false hu hv)
      exact Or.inr (small_side_satW W hε0 hε1 hτ hX hA hvA hv hsm)

/-- The double count: inter-atom weight ≤ saturated degree + cut weight. -/
lemma interW_le_sat_add_cuts (W : RWGraph V) {ε τ : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (hτ : ∀ u v, W.w u v ≤ τ) (hτ0 : 0 < τ)
    {K : Finset (Finset V)}
    (hstop : ∀ X ∈ nearCutsW W ε,
      ¬ AL.BigSplit K ((1 - ε) / 4 * W.dMin / τ) X) :
    interW W (ALWPartition W ε)
      ≤ (∑ x ∈ satVertsW W K ((1 - ε) / 4), W.degW x)
        + ∑ X ∈ K, W.cutW X := by
  set S := satVertsW W K ((1 - ε) / 4) with hS
  set SatSum := ∑ x ∈ S, W.degW x with hSatSum
  -- split the outer sum at the saturated vertices
  have hsplit := Finset.sum_add_sum_compl S
    (fun u => ∑ v ∈ sepPairs (ALWPartition W ε) u, W.w u v)
  -- saturated `u`: bound by the degree
  have hbound1 : ∀ u ∈ S, ∑ v ∈ sepPairs (ALWPartition W ε) u, W.w u v
      ≤ W.degW u := by
    intro u _
    rw [RWGraph.degW]
    exact sum_le_sum_of_subset_nonneg (Finset.subset_univ _) _
      fun v => W.nonneg u v
  -- unsaturated `u`: every separated partner is K-cut or saturated
  have hbound2 : ∀ u ∈ Sᶜ, ∑ v ∈ sepPairs (ALWPartition W ε) u, W.w u v
      ≤ kWeightAt W K u + ∑ v ∈ S, W.w u v := by
    intro u hu
    rw [Finset.mem_compl] at hu
    have hsub : sepPairs (ALWPartition W ε) u ⊆ kSep K u ∪ S := by
      intro v hv
      rw [Finset.mem_union]
      by_cases hk : v ∈ kSep K u
      · exact Or.inl hk
      · rcases sepPairs_classify W hε0 hε1 hτ hτ0 hstop hv hk with h | h
        · exact absurd h hu
        · exact Or.inr h
    have h1 : ∑ v ∈ sepPairs (ALWPartition W ε) u, W.w u v
        ≤ ∑ v ∈ kSep K u ∪ S, W.w u v :=
      sum_le_sum_of_subset_nonneg hsub _ fun v => W.nonneg u v
    have hun := Finset.sum_union_inter (s₁ := kSep K u) (s₂ := S)
      (f := fun v => W.w u v)
    have hint : 0 ≤ ∑ v ∈ kSep K u ∩ S, W.w u v :=
      Finset.sum_nonneg fun v _ => W.nonneg u v
    rw [kWeightAt]
    linarith [h1, hun, hint]
  -- assemble
  have hA1 : ∑ u ∈ S, ∑ v ∈ sepPairs (ALWPartition W ε) u, W.w u v ≤ SatSum :=
    Finset.sum_le_sum hbound1
  have hA2 : ∑ u ∈ Sᶜ, ∑ v ∈ sepPairs (ALWPartition W ε) u, W.w u v
      ≤ ∑ u ∈ Sᶜ, (kWeightAt W K u + ∑ v ∈ S, W.w u v) :=
    Finset.sum_le_sum hbound2
  have hA3 : ∑ u ∈ Sᶜ, (kWeightAt W K u + ∑ v ∈ S, W.w u v)
      = (∑ u ∈ Sᶜ, kWeightAt W K u) + ∑ u ∈ Sᶜ, ∑ v ∈ S, W.w u v :=
    Finset.sum_add_distrib
  have hA4 : ∑ u ∈ Sᶜ, kWeightAt W K u ≤ ∑ u : V, kWeightAt W K u :=
    sum_le_sum_of_subset_nonneg (Finset.subset_univ _) _
      fun u => kWeightAt_nonneg W K u
  have hA5 : ∑ u ∈ Sᶜ, ∑ v ∈ S, W.w u v ≤ ∑ u : V, ∑ v ∈ S, W.w u v :=
    sum_le_sum_of_subset_nonneg (Finset.subset_univ _) _
      fun u => Finset.sum_nonneg fun v _ => W.nonneg u v
  have hA6 : ∑ u : V, ∑ v ∈ S, W.w u v = SatSum := by
    rw [Finset.sum_comm, hSatSum]
    exact Finset.sum_congr rfl fun v _ => by
      rw [RWGraph.degW]
      exact Finset.sum_congr rfl fun u _ => W.symm u v
  have hA7 := sum_kWeightAt_le W K
  rw [interW]
  linarith [hsplit, hA1, hA2, hA3.le, hA3.ge, hA4, hA5, hA6.le, hA6.ge, hA7]

/-- The saturation bound: `α · (saturated degree) ≤ 2 · (cut weight)`. -/
lemma sat_sum_le (W : RWGraph V) (K : Finset (Finset V)) {α : ℝ} (_hα : 0 ≤ α) :
    α * (∑ x ∈ satVertsW W K α, W.degW x) ≤ 2 * ∑ X ∈ K, W.cutW X := by
  have h1 : α * (∑ x ∈ satVertsW W K α, W.degW x)
      ≤ ∑ x ∈ satVertsW W K α, kWeightAt W K x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [satVertsW, Finset.mem_filter] at hx
    exact hx.2
  have h2 : ∑ x ∈ satVertsW W K α, kWeightAt W K x
      ≤ ∑ x : V, kWeightAt W K x :=
    sum_le_sum_of_subset_nonneg (Finset.subset_univ _) _
      fun x => kWeightAt_nonneg W K x
  linarith [h1, h2, sum_kWeightAt_le W K]

/-- **Apers–Lee Lemma 2, weighted form.** -/
theorem ALW_count (W : RWGraph V) (ε τ : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hτ : ∀ u v, W.w u v ≤ τ) :
    interW W (ALWPartition W ε)
      ≤ 68 * τ * (Fintype.card V : ℝ) / (1 - ε) ^ 2 := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hτ0 : 0 ≤ τ := le_trans (W.nonneg v₀ v₀) (hτ v₀ v₀)
  have hnn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hden : (0 : ℝ) < (1 - ε) ^ 2 := by
    have : (0 : ℝ) < 1 - ε := by linarith
    positivity
  rw [le_div_iff₀ hden]
  -- the degenerate cases: every separated pair then has zero weight
  have hzero : ∀ (h : τ = 0 ∨ W.dMin = 0),
      interW W (ALWPartition W ε) = 0 := by
    intro hcase
    have hall : ∀ u v : V, v ∈ sepPairs (ALWPartition W ε) u → W.w u v = 0 := by
      intro u v hsep
      obtain ⟨X, hX, hXsep⟩ := sepPairs_exists_cut hsep
      obtain ⟨-, hXsize⟩ := mem_nearCutsW.mp hX
      have hcut0 : W.cutW X ≤ 0 := by
        rcases hcase with rfl | hd
        · have h1 : W.cutW X = 0 := by
            rw [RWGraph.cutW]
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
            exact le_antisymm (hτ a b) (W.nonneg a b)
          linarith
        · have hlam : W.lamW ≤ W.dMin := W.lamW_le_dMin (by
            by_contra hc
            have hc1 : Fintype.card V ≤ 1 := by omega
            have h2 : 2 ≤ X.card := (mem_nearCutsW.mp hX).1.1
            have h3 := Finset.card_le_univ X
            omega)
          rw [hd] at hlam hXsize
          have hlnn := W.lamW_nonneg
          have : W.lamW = 0 := le_antisymm hlam hlnn
          rw [this] at hXsize
          linarith
      have hle : W.w u v ≤ W.cutW X := by
        rcases Classical.em (u ∈ X) with hu | hu
        · exact w_le_cutW W hu (fun h => hXsep (iff_of_true hu h))
        · have hv : v ∈ X := by
            by_contra hv
            exact hXsep (iff_of_false hu hv)
          rw [W.symm u v]
          exact w_le_cutW W hv hu
      exact le_antisymm (by linarith) (W.nonneg u v)
    rw [interW]
    have : ∑ u : V, ∑ v ∈ sepPairs (ALWPartition W ε) u, W.w u v = 0 :=
      Finset.sum_eq_zero fun u _ =>
        Finset.sum_eq_zero fun v hv => hall u v hv
    rw [this]
    norm_num
  by_cases hτz : τ = 0
  · rw [hzero (Or.inl hτz), hτz]
    nlinarith [hnn]
  by_cases hdz : W.dMin = 0
  · rw [hzero (Or.inr hdz)]
    nlinarith [hnn, hτ0, hden]
  -- the main case
  have hτpos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτz)
  have hdpos : 0 < W.dMin := lt_of_le_of_ne W.dMin_nonneg (Ne.symm hdz)
  set α := (1 - ε) / 4 with hα_def
  have hαpos : 0 < α := by rw [hα_def]; linarith
  have hrpos : 0 < α * W.dMin / τ := by positivity
  obtain ⟨K, hKF, hKcard, -, hstop⟩ :=
    AL.exists_maximal_K (nearCutsW W ε) (α * W.dMin / τ) hrpos
  set SatSum := ∑ x ∈ satVertsW W K α, W.degW x with hSat
  set WK := ∑ X ∈ K, W.cutW X with hWK
  have hB : interW W (ALWPartition W ε) ≤ SatSum + WK :=
    interW_le_sat_add_cuts W hε0 hε1 hτ hτpos hstop
  have hA : α * SatSum ≤ 2 * WK := sat_sum_le W K (le_of_lt hαpos)
  -- each cut of `K` is light, and `K` is small
  have hcutle : ∀ X ∈ K, W.cutW X ≤ (1 + ε) * W.dMin := by
    intro X hX
    obtain ⟨hnt, hsize⟩ := mem_nearCutsW.mp (hKF hX)
    have hcard2 : 1 < Fintype.card V := by
      have h2 := hnt.1
      have h3 := Finset.card_le_univ X
      omega
    have hlam := W.lamW_le_dMin hcard2
    linarith [hsize, hlam]
  have hWKle : WK ≤ (K.card : ℝ) * ((1 + ε) * W.dMin) := by
    rw [hWK]
    have := Finset.sum_le_card_nsmul K (fun X => W.cutW X)
      ((1 + ε) * W.dMin) hcutle
    rw [nsmul_eq_mul] at this
    exact this
  -- `|K| · α · d ≤ n · τ`
  have hKαd : (K.card : ℝ) * (α * W.dMin) ≤ (Fintype.card V : ℝ) * τ := by
    have h := mul_le_mul_of_nonneg_right hKcard (le_of_lt hτpos)
    have heq : (K.card : ℝ) * (α * W.dMin / τ) * τ
        = (K.card : ℝ) * (α * W.dMin) := by
      field_simp
    linarith [h, heq.le, heq.ge]
  have hWKnn : 0 ≤ WK := Finset.sum_nonneg fun X _ => W.cutW_nonneg X
  have hSatnn : 0 ≤ SatSum :=
    Finset.sum_nonneg fun x _ => W.degW_nonneg x
  -- α · WK ≤ (1+ε) · n · τ
  have hC : α * WK ≤ (1 + ε) * ((Fintype.card V : ℝ) * τ) := by
    have h1 : α * WK ≤ α * ((K.card : ℝ) * ((1 + ε) * W.dMin)) :=
      mul_le_mul_of_nonneg_left hWKle (le_of_lt hαpos)
    have h2 : α * ((K.card : ℝ) * ((1 + ε) * W.dMin))
        = (1 + ε) * ((K.card : ℝ) * (α * W.dMin)) := by ring
    have h3 : (1 + ε) * ((K.card : ℝ) * (α * W.dMin))
        ≤ (1 + ε) * ((Fintype.card V : ℝ) * τ) :=
      mul_le_mul_of_nonneg_left hKαd (by linarith)
    linarith [h1, h2.le, h2.ge, h3]
  -- α²·interW ≤ (2+α)·(α·WK) ≤ (2+α)(1+ε)nτ, then clear denominators
  have hstep1 : α * (α * interW W (ALWPartition W ε))
      ≤ α * (α * (SatSum + WK)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (le_of_lt hαpos))
      (le_of_lt hαpos)
  have hstep2 : α * (α * SatSum) ≤ α * (2 * WK) :=
    mul_le_mul_of_nonneg_left hA (le_of_lt hαpos)
  have hstep3 : (2 + α) * (α * WK)
      ≤ (2 + α) * ((1 + ε) * ((Fintype.card V : ℝ) * τ)) :=
    mul_le_mul_of_nonneg_left hC (by linarith)
  have hntτ : 0 ≤ (Fintype.card V : ℝ) * τ := mul_nonneg hnn hτ0
  have hfinal : α * (α * interW W (ALWPartition W ε))
      ≤ (2 + α) * ((1 + ε) * ((Fintype.card V : ℝ) * τ)) := by
    linarith [hstep1, hstep2, hstep3]
  rw [hα_def] at hfinal
  have hpoly : (0 : ℝ) ≤ 32 - 32 * ε + 4 * ε ^ 2 := by nlinarith [hε0, hε1]
  have hprod2 : (0 : ℝ)
      ≤ (32 - 32 * ε + 4 * ε ^ 2) * ((Fintype.card V : ℝ) * τ) :=
    mul_nonneg hpoly hntτ
  nlinarith [hfinal, hprod2]

end ALW

/-! ## Lemma 2 for `WGraph` -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The real-weighted copy of a graph. -/
def toRW (G : WGraph V) : ALW.RWGraph V where
  w u v := G.w u v
  symm u v := by rw [G.symm]
  nonneg u v := by exact_mod_cast G.nonneg u v
  diag v := by rw [G.loopless, Rat.cast_zero]

private lemma cutW_toRW (G : WGraph V) (S : Finset V) :
    (toRW G).cutW S = (cutWeight G S : ℝ) := by
  simp [ALW.RWGraph.cutW, cutWeight, toRW]

private lemma lamW_toRW (G : WGraph V) : (toRW G).lamW = (minCut G : ℝ) := by
  have hset : ALW.RWGraph.ntShores V = univ.filter (IsShore (V := V)) := by
    ext S
    simp [ALW.RWGraph.ntShores, IsShore, Finset.nonempty_iff_ne_empty, Finset.compl_eq_empty_iff]
  unfold ALW.RWGraph.lamW minCut
  rw [hset]
  split_ifs with h
  · rw [Finset.apply_inf'_eq_inf'_comp h _ fun x y => Rat.cast_min x y]
    exact Finset.inf'_congr h rfl fun S _ => cutW_toRW G S
  · simp

private lemma dMin_toRW [Nonempty V] (G : WGraph V) : (toRW G).dMin = (minStar G : ℝ) := by
  unfold ALW.RWGraph.dMin minStar
  rw [dite_eq_left Finset.univ_nonempty,
    Finset.apply_inf'_eq_inf'_comp _ _ fun x y => Rat.cast_min x y]
  refine Finset.inf'_congr _ rfl fun v _ => ?_
  rw [← ALW.RWGraph.cutW_singleton, cutW_toRW]
  rfl

private lemma nearCuts_eq_nearCutsW [Nonempty V] (G : WGraph V) (η : ℝ) :
    nearCuts G η = ALW.nearCutsW (toRW G) η := by
  ext S
  simp [nearCuts, ALW.nearCutsW, cutW_toRW, lamW_toRW, dMin_toRW]

/-- The ordered double sum over separated pairs counts every crossing edge twice. -/
private lemma sum_sepPairs (G : WGraph V) (P : Finpartition (univ : Finset V)) :
    ∑ u, ∑ v ∈ ALW.sepPairs P u, G.w u v = 2 * crossingWeight G P := by
  classical
  set D : Finset (V × V) := (univ ×ˢ univ).filter
    fun p => 0 < G.w p.1 p.2 ∧ ¬ ∃ q ∈ P.parts, p.1 ∈ q ∧ p.2 ∈ q with hD
  have hL : ∑ u, ∑ v ∈ ALW.sepPairs P u, G.w u v = ∑ p ∈ D, G.w p.1 p.2 := by
    rw [hD, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ALW.sepPairs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hs : ¬ ∃ q ∈ P.parts, u ∈ q ∧ v ∈ q
    · by_cases hp : 0 < G.w u v
      · simp [hs, hp]
      · rw [ite_eq_left hs, ite_eq_right fun h => hp h.1]
        exact le_antisymm (not_lt.1 hp) (G.nonneg u v)
    · rw [ite_eq_right hs, ite_eq_right fun h => hs h.2]
  have hmaps : ∀ p ∈ D, s(p.1, p.2) ∈ crossingEdges G P := by
    rintro ⟨a, b⟩ hp
    simp only [hD, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    simpa [crossingEdges, WGraph.edges, Sym2.mem_iff, imp_iff_not_or] using hp
  have hfib : ∀ e ∈ crossingEdges G P,
      ∑ p ∈ D with s(p.1, p.2) = e, G.w p.1 p.2 = 2 * G.wPair e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
    have hmem : 0 < G.w a b ∧ ¬ ∃ q ∈ P.parts, a ∈ q ∧ b ∈ q := by
      simpa [crossingEdges, WGraph.edges, Sym2.mem_iff, imp_iff_not_or] using he
    have hab : a ≠ b := by
      rintro rfl
      exact lt_irrefl _ (G.loopless a ▸ hmem.1)
    have hfilter : D.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [hD, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · exact fun h => h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hmem, Or.inl ⟨rfl, rfl⟩⟩
        · refine ⟨⟨G.symm x y ▸ hmem.1, fun ⟨q, hq, h1, h2⟩ => hmem.2 ⟨q, hq, h2, h1⟩⟩,
            Or.inr ⟨rfl, rfl⟩⟩
    rw [hfilter, Finset.sum_pair (by simp [hab]), G.symm b a, WGraph.wPair_mk]
    ring
  rw [hL, ← Finset.sum_fiberwise_of_maps_to hmaps, crossingWeight, Finset.mul_sum]
  exact Finset.sum_congr rfl hfib

private lemma interW_toRW (G : WGraph V) (P : Finpartition (univ : Finset V)) :
    ALW.interW (toRW G) P = (crossingWeight G P : ℝ) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (sum_sepPairs G P)
  push_cast at h
  rw [ALW.interW]
  simp only [toRW]
  linarith

/-- **The near-minimum non-star cuts survive the contraction of their atoms** [AL, Section 1.2]:
every shore of `nearCuts G η` respects `atoms (nearCuts G η)`. -/
theorem respects_atoms_nearCuts (G : WGraph V) (η : ℝ) {S : Finset V}
    (hS : S ∈ nearCuts G η) : Respects (atoms (nearCuts G η)) S :=
  AL.atomise_respects hS

/-- **Lemma 2** [AL]: if every weight is at most `τ` and `0 ≤ η < 1`, the contraction of the
atoms of the near-minimum non-star shores `{X : |X|, |X̄| ≥ 2, w(Δ(X)) ≤ λ(G) + ηd}` has total
weight `w(E(G')) ≤ 68τn/(1 − η)²`. -/
theorem lemma_2 (G : WGraph V) {η τ : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hτ : ∀ u v, (G.w u v : ℝ) ≤ τ) :
    (crossingWeight G (atoms (nearCuts G η)) : ℝ) ≤
      68 * τ * Fintype.card V / (1 - η) ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : crossingEdges G (atoms (nearCuts G η)) = ∅ := Finset.eq_empty_of_isEmpty _
    simp [crossingWeight, h0]
  · rw [← interW_toRW, atoms, nearCuts_eq_nearCutsW]
    exact ALW.ALW_count (toRW G) η τ hη0 hη1 hτ

/-- **Lemma 2, the number of crossing edges** [AL, Section 1.2]: if moreover every edge weighs at
least `1`, the contraction has at most `68τn/(1 − η)²` edges of `G` between distinct atoms. -/
theorem card_crossingEdges_atoms_nearCuts_le (G : WGraph V) {η τ : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η < 1) (hτ : ∀ u v, (G.w u v : ℝ) ≤ τ) (h1 : ∀ u v, 0 < G.w u v → 1 ≤ G.w u v) :
    ((crossingEdges G (atoms (nearCuts G η))).card : ℝ) ≤
      68 * τ * Fintype.card V / (1 - η) ^ 2 :=
  le_trans (by exact_mod_cast card_crossingEdges_le_crossingWeight G _ h1) (lemma_2 G hη0 hη1 hτ)

end QuantumQueryProblems.MinimumCut.Upper
