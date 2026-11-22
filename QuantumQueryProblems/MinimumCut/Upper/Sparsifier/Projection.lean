import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Cut projections: milestone 1 of the sparsifier plan

The cut-counting step of the half-sampling proof in `docs/minimum-cut/CUT_SPARSIFIER_PLAN.md`
(milestone 1), after the note `quantum-cut-sparsification.tex`, Section "Why half-sampling
preserves every cut". The input is a set of **slots** `ι`; a slot `i` carries the unordered pair
`ends i` of its endpoints. Sets of slots are `Finset ι`, and parallel slots are allowed.

Let `F₁, …, F_k` be pairwise disjoint sets of slots inside an active set `E`, each of at most
`n − 1` slots, and let `R ⊆ E` be residual slots whose endpoints are joined by a path in every
`F_i` (`Spans`). Write `d(S)` for the number of slots of `E` crossing the cut of `S ⊆ V` and
`P(S)` for the residual slots crossing it, the **projection** of the cut.

* If `d(S) < k`, then `P(S) = ∅` (`crossing_eq_empty_of_card_lt`): a crossing residual slot
  forces a crossing slot in each of the `k` disjoint `F_i`.
* For every `j`, the cuts with `jk ≤ d(S) < (j + 1) k` have at most `k nʲ` distinct projections
  (`card_cutProjections_le`). Some `F_i` has at most `j` slots crossing such a cut, and these
  crossings determine `P(S)` (`crossing_eq_of_spans`): the indicator of `S` xor that of `T` is
  constant along every path of `F_i` when `S` and `T` agree on the crossings of `F_i`
  (`crosses_eq_of_reachable`). A projection is thus named by the index `i` and a word of length
  `j` over the `|F_i| + 1` symbols `Option F_i`, which lists the crossings of `F_i`; there are
  at most `n` symbols when `n > 0`. With no vertices there are no slots, every projection is
  empty, and only `j = 0` has cuts, so the bound `k` is checked directly.

## Main definitions

* `crosses S e`: the cut of `S` separates the endpoints of `e`.
* `crossing ends S F`: the slots of `F` crossing the cut of `S`.
* `slotGraph ends F`: the simple graph of the slots of `F`.
* `Spans ends F e`: the slots of `F` join the endpoints of `e`.
-/

namespace QuantumQueryProblems.MinimumCut.Upper.Sparsifier

open Finset

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- **The cut of `S` separates the endpoints of `e`.** -/
def crosses (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => xor (decide (u ∈ S)) (decide (v ∈ S)), fun _ _ => Bool.xor_comm _ _⟩

/-- **The slots of `F` crossing the cut of `S`.** -/
def crossing (ends : ι → Sym2 V) (S : Finset V) (F : Finset ι) : Finset ι :=
  F.filter fun i => crosses S (ends i)

/-- **The graph of a set of slots**: an edge `{u, v}` for each slot of `F` joining `u ≠ v`. -/
def slotGraph (ends : ι → Sym2 V) (F : Finset ι) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ i ∈ F, ends i = e}

/-- **The slots of `F` join the endpoints of `e`** by a path. -/
def Spans (ends : ι → Sym2 V) (F : Finset ι) (e : Sym2 V) : Prop :=
  ∀ u v, e = s(u, v) → (slotGraph ends F).Reachable u v

variable {ends : ι → Sym2 V}

theorem mem_crossing {S : Finset V} {F : Finset ι} {i : ι} :
    i ∈ crossing ends S F ↔ i ∈ F ∧ crosses S (ends i) = true := by
  unfold crossing
  exact mem_filter

/-- **Agreement on a forest spreads along its paths**: if `S` and `T` have the same crossing
slots in `F`, they cut every pair of vertices joined by a path of `F` alike. -/
theorem crosses_eq_of_reachable {F : Finset ι} {S T : Finset V}
    (h : crossing ends S F = crossing ends T F) {u v : V}
    (huv : (slotGraph ends F).Reachable u v) : crosses S s(u, v) = crosses T s(u, v) := by
  have hadj : ∀ a b, (slotGraph ends F).Adj a b →
      xor (decide (a ∈ S)) (decide (a ∈ T)) = xor (decide (b ∈ S)) (decide (b ∈ T)) := by
    intro a b hab
    rw [slotGraph, SimpleGraph.fromEdgeSet_adj] at hab
    obtain ⟨⟨i, hi, hie⟩, -⟩ := hab
    have h1 : i ∈ crossing ends S F ↔ i ∈ crossing ends T F := by rw [h]
    rw [mem_crossing, mem_crossing, hie] at h1
    simp only [hi, true_and, crosses, Sym2.lift_mk] at h1
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases ha' : a ∈ T <;>
      by_cases hb' : b ∈ T <;> simp_all
  have hg : xor (decide (u ∈ S)) (decide (u ∈ T)) = xor (decide (v ∈ S)) (decide (v ∈ T)) := by
    obtain ⟨p⟩ := huv
    induction p with
    | nil => rfl
    | cons h' _ ih => exact (hadj _ _ h').trans ih
  simp only [crosses, Sym2.lift_mk]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hu' : u ∈ T <;>
    by_cases hv' : v ∈ T <;> simp_all

/-- **The crossings of a spanning set of slots determine the projection.** -/
theorem crossing_eq_of_spans {F R : Finset ι} (hR : ∀ e ∈ R, Spans ends F (ends e))
    {S T : Finset V} (h : crossing ends S F = crossing ends T F) :
    crossing ends S R = crossing ends T R := by
  ext e
  rw [mem_crossing, mem_crossing]
  refine and_congr_right fun he => ?_
  have hsp := hR e he
  generalize ends e = x at hsp
  induction x using Sym2.ind with
  | _ u v => rw [crosses_eq_of_reachable h (hsp u v rfl)]

/-- **A crossing spanned pair forces a crossing slot.** -/
theorem crossing_nonempty_of_spans {F : Finset ι} {e : Sym2 V} (he : Spans ends F e)
    {S : Finset V} (hS : crosses S e = true) : (crossing ends S F).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have h0 : crossing ends (∅ : Finset V) F = ∅ := by
    refine filter_false_of_mem fun i _ => ?_
    induction ends i using Sym2.ind with
    | _ u v => simp [crosses]
  induction e using Sym2.ind with
  | _ u v =>
    have := crosses_eq_of_reachable (hne.trans h0.symm) (he u v rfl)
    rw [hS] at this
    simp [crosses] at this

/-- The crossings of disjoint sets of slots inside `E` add up to at most the crossings of `E`. -/
private lemma sum_card_crossing_le {k : ℕ} (Fs : Fin k → Finset ι)
    (hdisj : Pairwise fun i j => Disjoint (Fs i) (Fs j)) {E : Finset ι} (hFE : ∀ i, Fs i ⊆ E)
    (S : Finset V) : ∑ i, (crossing ends S (Fs i)).card ≤ (crossing ends S E).card := by
  have hsub : ∀ i, crossing ends S (Fs i) ⊆ Fs i := fun i x hx => (mem_crossing.1 hx).1
  rw [← card_biUnion fun i _ i' _ hii' => Disjoint.mono (hsub i) (hsub i') (hdisj hii')]
  refine card_le_card fun x hx => ?_
  obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
  rw [mem_crossing] at hx ⊢
  exact ⟨hFE i hx.1, hx.2⟩

/-- **Small cuts have empty projections**: with `k` pairwise disjoint sets of slots inside `E`,
each spanning the residual slots, a cut crossing fewer than `k` slots of `E` crosses no residual
slot. -/
theorem crossing_eq_empty_of_card_lt {k : ℕ} (Fs : Fin k → Finset ι)
    (hdisj : Pairwise fun i j => Disjoint (Fs i) (Fs j)) {E R : Finset ι} (hFE : ∀ i, Fs i ⊆ E)
    (hR : ∀ e ∈ R, ∀ i, Spans ends (Fs i) (ends e)) {S : Finset V}
    (hS : (crossing ends S E).card < k) : crossing ends S R = ∅ := by
  by_contra hne
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 hne
  rw [mem_crossing] at he
  have hone : ∀ i, 1 ≤ (crossing ends S (Fs i)).card := fun i =>
    card_pos.2 (crossing_nonempty_of_spans (hR e he.1 i) he.2)
  have hsum := sum_card_crossing_le (ends := ends) Fs hdisj hFE S
  have : k ≤ ∑ i, (crossing ends S (Fs i)).card := by
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => hone i
  omega

/-- **Cut projections** (milestone 1 of the sparsifier plan): with `k > 0` pairwise disjoint sets
of at most `n − 1` slots inside `E`, each spanning the residual slots `R`, the cuts crossing
between `jk` and `(j + 1) k − 1` slots of `E` have at most `k nʲ` distinct projections on `R`,
`n = |V|`. -/
theorem card_cutProjections_le {k : ℕ} (hk : 0 < k) (Fs : Fin k → Finset ι)
    (hdisj : Pairwise fun i j => Disjoint (Fs i) (Fs j))
    (hcard : ∀ i, (Fs i).card ≤ Fintype.card V - 1) {E R : Finset ι} (hFE : ∀ i, Fs i ⊆ E)
    (hR : ∀ e ∈ R, ∀ i, Spans ends (Fs i) (ends e)) (j : ℕ) :
    ((univ.filter fun S : Finset V =>
        j * k ≤ (crossing ends S E).card ∧ (crossing ends S E).card < (j + 1) * k).image
      fun S => crossing ends S R).card ≤ k * Fintype.card V ^ j := by
  classical
  set 𝒮 : Finset (Finset V) := univ.filter fun S : Finset V =>
    j * k ≤ (crossing ends S E).card ∧ (crossing ends S E).card < (j + 1) * k with h𝒮
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · -- no vertex: no slot, and every cut crosses nothing
    have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have hι : IsEmpty ι :=
      ⟨fun i => Sym2.ind (f := fun _ => False) (fun u _ => isEmptyElim u) (ends i)⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · calc _ ≤ 𝒮.card := card_image_le
        _ ≤ (univ : Finset (Finset V)).card := card_le_univ _
        _ = 1 := by rw [card_univ, Fintype.card_finset, hn, pow_zero]
        _ ≤ k * Fintype.card V ^ 0 := by rw [pow_zero, mul_one]; exact hk
    · have h0 : 𝒮 = ∅ := by
        refine filter_false_of_mem fun S _ => ?_
        rw [eq_empty_of_isEmpty (crossing ends S E), card_empty]
        rintro ⟨h1, -⟩
        have := Nat.mul_pos hj hk
        omega
      rw [h0, image_empty, card_empty]
      exact Nat.zero_le _
  -- a projection is named by an index `i` and a word of length `j` over `Option (Fs i)`
  let somes : (i : Fin k) → (Fin j → Option (Fs i)) → Finset ι := fun i f =>
    univ.biUnion fun t => (f t).elim ∅ fun a => {a.1}
  have hsurj : ∀ i, ∀ X ⊆ Fs i, X.card ≤ j → ∃ f, somes i f = X := by
    intro i X hX hXj
    refine ⟨fun t => if h : t.1 < X.card then
      some ⟨X.toList[t.1]'(by rw [length_toList]; exact h),
        hX (mem_toList.1 (List.getElem_mem _))⟩ else none, ?_⟩
    ext x
    simp only [somes, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩
      by_cases h : t.1 < X.card
      · simp only [h, ↓reduceDIte, Option.elim_some, mem_singleton] at ht
        rw [ht]
        exact mem_toList.1 (List.getElem_mem _)
      · simp [h] at ht
    · intro hx
      obtain ⟨m, hm, hmx⟩ := List.mem_iff_getElem.1 (mem_toList.2 hx)
      have hm' : m < X.card := by rwa [length_toList] at hm
      refine ⟨⟨m, lt_of_lt_of_le hm' hXj⟩, ?_⟩
      simp [hm', hmx]
  let Φ : (Σ i : Fin k, Fin j → Option (Fs i)) → Finset ι := fun c =>
    if h : ∃ S ∈ 𝒮, crossing ends S (Fs c.1) = somes c.1 c.2 then crossing ends h.choose R
    else ∅
  have hsub : 𝒮.image (fun S => crossing ends S R) ⊆ univ.image Φ := by
    intro P hP
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hP
    -- some forest has at most `j` slots crossing the cut
    obtain ⟨i, hi⟩ : ∃ i, (crossing ends S (Fs i)).card ≤ j := by
      by_contra hcon
      push Not at hcon
      have hsum := sum_card_crossing_le (ends := ends) Fs hdisj hFE S
      have h1 : (j + 1) * k ≤ ∑ i, (crossing ends S (Fs i)).card := by
        calc (j + 1) * k = ∑ _i : Fin k, (j + 1) := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun i _ => hcon i
      have h2 := (mem_filter.1 hS).2.2
      omega
    obtain ⟨f, hf⟩ := hsurj i _ (fun x hx => (mem_crossing.1 hx).1) hi
    have hex : ∃ S' ∈ 𝒮, crossing ends S' (Fs i) = somes i f := ⟨S, hS, hf.symm⟩
    refine mem_image.2 ⟨⟨i, f⟩, mem_univ _, ?_⟩
    change (if h : ∃ S ∈ 𝒮, crossing ends S (Fs i) = somes i f then
      crossing ends h.choose R else ∅) = _
    rw [dite_eq_left hex]
    exact crossing_eq_of_spans (fun e he => hR e he i) (hex.choose_spec.2.trans hf)
  calc _ ≤ (univ.image Φ).card := card_le_card hsub
    _ ≤ (univ : Finset (Σ i : Fin k, Fin j → Option (Fs i))).card := card_image_le
    _ = ∑ i : Fin k, ((Fs i).card + 1) ^ j := by
        rw [card_univ, Fintype.card_sigma]
        simp [Fintype.card_option]
    _ ≤ ∑ _i : Fin k, Fintype.card V ^ j :=
        sum_le_sum fun i _ => Nat.pow_le_pow_left (by have := hcard i; omega) j
    _ = k * Fintype.card V ^ j := by simp

end QuantumQueryProblems.MinimumCut.Upper.Sparsifier
