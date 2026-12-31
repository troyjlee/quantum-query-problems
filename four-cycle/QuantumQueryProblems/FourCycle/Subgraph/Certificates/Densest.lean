import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Pattern
import Mathlib.Combinatorics.SimpleGraph.Girth

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The densest set of a graph as a pattern

G3 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 7) and `high-girth-certificates.tex`
(p. 3, "A density maximization that enforces (1)"). Fix `h ≥ 1` and `b = 2h − 1` (the note's `b`,
`B` in `GirthHyp`). For a graph `B` on `X` with `|X| ≥ 2h`, take a set `U` maximizing
`λ = e(U)/(|U| − b)` among the sets of at least `2h` vertices (`exists_isDensest`; `relDens`), and
let `H = B[U]`, with vertices `Fin |U|` (`onFin B U`, the pull-back of `B` along an enumeration
`finEmb U` of `U`). Write `v = |U|` and `m = e(U)`, so `m = λ(v − b)`. Then:

* **(1) holds with `α = 1/λ`** (`GirthHyp.ext`): every `U'` with `|U'| ≥ 2h` has
  `e(U') ≤ λ(|U'| − b)`, by maximality, which is `|U'| − α e(U') ≥ b` with `α = (v − b)/m = 1/λ`.
* **Large `λ` forces the rest** once `λ ≥ 16h²` (`girthHyp_onFin`): `e(U') ≤ |U'|²`
  (`eIn_le_sq`) and `v − b ≥ 1` give `λ ≤ v²`, so `v ≥ 2b` and `m = λ(v − b) ≥ λv/2`
  (`IsDensest.two_mul_le`, `IsDensest.le_card_edgeFinset`). Strict balance follows from
  `e(U') ≤ λ(t − b)` for `t = |U'| ≥ 2h` (as `t < v`) and from `e(U') ≤ t² < 2ht` for `t < 2h`
  (as `m ≥ 2hv`). Every degree is below `v`, so `Δ = v` bounds them, and `(h − 1)v < m`.
* **The exponent** (`girthExpo_onFin_ge`): with `Δ = v`,
  `γ ≥ (2h − 1)/(h + 1) − 4h/λ`, as `(h − 1)(v − 1/2)/m ≤ 2(h − 1)/λ` and
  `(2h − 1)/(h + 1) ≤ 2`. The note bounds `Δ/m ≤ 2/λ` the same way, with `Δ` the maximum degree.
* **Strictly 2-balanced** for `h ≥ 2` (`strictTwoBal_onFin`; `StrictTwoBal` is the form of
  `InterpHyp.strict2bal` of S0): for a proper set `J` of at least two edges, spanning the
  `t = |supp J| ≥ 3` vertices of `U' = supp J` (`three_le_card_support`), the inequality
  `(|J| − 1)(v − 2) < (m − 1)(t − 2)` follows for `U' ≠ V` and `t ≥ 2h` from `|J| ≤ e(U')` and the
  identity `(λ(v−b) − 1)(t−2) − (λ(t−b) − 1)(v−2) = (λ(b − 2) + 1)(v − t) > 0` (here `b ≥ 3`),
  for `t < 2h` from `|J| ≤ t² ≤ 4h²` and `m − 1 > 4h²v`, and for `U' = V` from `|J| < m`.
* **Connected** (`connected_of_strictBal`): the component of a vertex and its complement would
  split the edges, and strict balance on both would give `v m < m v`.

The graph `onFin B U` embeds in `B` (`SimpleGraph.Embedding.comap`), so it is bipartite when `B`
is, and its girth is at least that of `B` (`le_egirth_onFin`); `e(U')` is computed in `B`
(`eIn_comap`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open Finset

/-! ## Edges inside a set, connectivity and 2-balance -/

section General

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **`e(U) ≤ |U|²`.** -/
theorem eIn_le_sq (U : Finset V) : eIn H U ≤ U.card ^ 2 := by
  calc eIn H U ≤ ((U ×ˢ U).image fun p => s(p.1, p.2)).card := by
        refine card_le_card fun e he => ?_
        rw [mem_edgesIn] at he
        induction e using Sym2.ind with
        | h a b =>
          exact mem_image.2 ⟨(a, b), mem_product.2 ⟨he.2 a (Sym2.mem_mk_left a b),
            he.2 b (Sym2.mem_mk_right a b)⟩, rfl⟩
    _ ≤ (U ×ˢ U).card := card_image_le
    _ = U.card ^ 2 := by rw [card_product, sq]

/-- The edges inside the whole vertex set are all the edges. -/
theorem edgesIn_univ : edgesIn H univ = H.edgeFinset :=
  filter_true_of_mem fun _ _ u _ => mem_univ u

/-- **Strict balance gives connectivity**: the component of a vertex and its complement split the
edges, and strict balance on both would give `v m < m v`. -/
theorem connected_of_strictBal [Nonempty V]
    (hbal : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      Fintype.card V * eIn H U < H.edgeFinset.card * U.card) : H.Connected := by
  classical
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u w => ?_, inferInstance⟩
  by_contra huw
  set U := univ.filter fun z => H.Reachable u z with hU
  have huU : u ∈ U := mem_filter.2 ⟨mem_univ _, SimpleGraph.Reachable.refl u⟩
  have hwU : w ∉ U := fun h => huw (mem_filter.1 h).2
  have hsplit : edgesIn H U ∪ edgesIn H Uᶜ = H.edgeFinset := by
    refine subset_antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) fun e he => ?_
    induction e using Sym2.ind with
    | h a b =>
      have hab : H.Adj a b := by rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hiff : a ∈ U ↔ b ∈ U := by
        simp only [hU, mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.trans hab.reachable, fun h => h.trans hab.symm.reachable⟩
      rw [mem_union, mem_edgesIn, mem_edgesIn]
      by_cases ha : a ∈ U
      · refine Or.inl ⟨he, fun z hz => ?_⟩
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        exacts [ha, hiff.1 ha]
      · refine Or.inr ⟨he, fun z hz => ?_⟩
        rw [mem_compl]
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        exacts [ha, fun hb => ha (hiff.2 hb)]
  have hdisj : Disjoint (edgesIn H U) (edgesIn H Uᶜ) := by
    rw [disjoint_left]
    intro e he he'
    rw [mem_edgesIn] at he he'
    induction e using Sym2.ind with
    | h a b => exact mem_compl.1 (he'.2 a (Sym2.mem_mk_left a b)) (he.2 a (Sym2.mem_mk_left a b))
  have hm : eIn H U + eIn H Uᶜ = H.edgeFinset.card := by
    rw [eIn, eIn, ← card_union_of_disjoint hdisj, hsplit]
  have h1 := hbal U ⟨u, huU⟩ fun h => hwU (h ▸ mem_univ w)
  have h2 := hbal Uᶜ ⟨w, mem_compl.2 hwU⟩ fun h => (mem_compl.1 (h ▸ mem_univ u)) huU
  have hc : U.card + Uᶜ.card = Fintype.card V := card_add_card_compl U
  have h3 := Nat.add_lt_add h1 h2
  rw [← mul_add, ← mul_add, hm, hc, mul_comm] at h3
  exact lt_irrefl _ h3

variable (H) in
/-- **Strictly 2-balanced**, in the form of `InterpHyp.strict2bal` of S0: every proper set `J` of
at least two edges of `H` has `(v − 2)(|J| − 1) < (m − 1)(|supp J| − 2)`, that is,
`d₂(J) < d₂(H)` for `d₂ = (e − 1)/(v − 2)`, where `J` spans `supp J`, which has at least three
vertices (`three_le_card_support`). -/
def StrictTwoBal : Prop :=
  ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
    ((Fintype.card V : ℝ) - 2) * ((J.card : ℝ) - 1)
      < ((H.edgeFinset.card : ℝ) - 1) * (((support J).card : ℝ) - 2)

/-- A set of edges lies inside its support. -/
theorem subset_edgesIn_support {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) :
    J ⊆ edgesIn H (support J) := fun e he =>
  mem_edgesIn.2 ⟨hJ he, fun u hu => mem_filter.2 ⟨mem_univ u, e, he, hu⟩⟩

/-- **Two distinct edges span at least three vertices**: a set of at least two edges of `H` has
at least three endpoints. -/
theorem three_le_card_support {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset)
    (h2 : 2 ≤ J.card) : 3 ≤ (support J).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.1 h2
  have hmem : ∀ e ∈ J, ∀ u ∈ e, u ∈ support J := fun e he u hu =>
    mem_filter.2 ⟨mem_univ u, e, he, hu⟩
  induction e₁ using Sym2.ind with
  | h a b =>
    induction e₂ using Sym2.ind with
    | h c d =>
      have hab : a ≠ b := by
        have := hJ he₁
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
        exact this.ne
      have hcd : c ≠ d := by
        have := hJ he₂
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
        exact this.ne
      have hsub : ({a, b} : Finset V) ⊆ support J := by
        intro u hu
        rw [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hmem _ he₁ _ (Sym2.mem_mk_left _ _)
        · exact hmem _ he₁ _ (Sym2.mem_mk_right _ _)
      have heq : ({a, b} : Finset V) = support J :=
        eq_of_subset_of_card_le hsub (by rw [card_pair hab]; omega)
      have hc : c ∈ ({a, b} : Finset V) := heq ▸ hmem _ he₂ _ (Sym2.mem_mk_left _ _)
      have hd : d ∈ ({a, b} : Finset V) := heq ▸ hmem _ he₂ _ (Sym2.mem_mk_right _ _)
      rw [mem_insert, mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      · exact hcd rfl
      · exact hne rfl
      · exact hne Sym2.eq_swap
      · exact hcd rfl

end General

/-! ## Edges inside a set under an embedding -/

section Embedding

variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- **`e(U)` in a pulled-back graph is `e(f(U))` in the original graph.** -/
theorem eIn_comap (B : SimpleGraph X) [DecidableRel B.Adj] (f : V ↪ X)
    [DecidableRel (B.comap f).Adj] (U : Finset V) :
    eIn (B.comap f) U = eIn B (U.map f) := by
  rw [eIn, eIn, ← card_image_of_injective _ (Sym2.map.injective f.injective)]
  congr 1
  ext e
  simp only [mem_image, mem_edgesIn]
  constructor
  · rintro ⟨e', ⟨he', hU⟩, rfl⟩
    induction e' using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] at he'
      rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      refine ⟨he', fun u hu => ?_⟩
      rcases Sym2.mem_iff.1 hu with rfl | rfl
      · exact mem_map_of_mem f (hU a (Sym2.mem_mk_left a b))
      · exact mem_map_of_mem f (hU b (Sym2.mem_mk_right a b))
  · rintro ⟨he, hU⟩
    induction e using Sym2.ind with
    | h p q =>
      obtain ⟨a, ha, rfl⟩ := mem_map.1 (hU p (Sym2.mem_mk_left p q))
      obtain ⟨b, hb, rfl⟩ := mem_map.1 (hU q (Sym2.mem_mk_right _ q))
      refine ⟨s(a, b), ⟨?_, fun u hu => ?_⟩, Sym2.map_mk _ _ _⟩
      · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
        exact he
      · rcases Sym2.mem_iff.1 hu with rfl | rfl
        exacts [ha, hb]

end Embedding

/-! ## The densest set -/

section Densest

variable {X : Type} [Fintype X] [DecidableEq X] (B : SimpleGraph X) [DecidableRel B.Adj]

/-- **The density `e(U)/(|U| − b)`** of the note. -/
noncomputable def relDens (b : ℝ) (U : Finset X) : ℝ := (eIn B U : ℝ) / ((U.card : ℝ) - b)

/-- **`U` maximizes `e(U)/(|U| − (2h − 1))`** among the sets of at least `2h` vertices. -/
structure IsDensest (h : ℕ) (U : Finset X) : Prop where
  card_le : 2 * h ≤ U.card
  max : ∀ U' : Finset X, 2 * h ≤ U'.card →
    relDens B (2 * h - 1) U' ≤ relDens B (2 * h - 1) U

/-- **A densest set exists** when `|X| ≥ 2h`. -/
theorem exists_isDensest (h : ℕ) (hX : 2 * h ≤ Fintype.card X) : ∃ U, IsDensest B h U := by
  obtain ⟨U, hU, hmax⟩ := exists_max_image (univ.filter fun U : Finset X => 2 * h ≤ U.card)
    (relDens B (2 * h - 1)) ⟨univ, mem_filter.2 ⟨mem_univ _, by rwa [card_univ]⟩⟩
  exact ⟨U, ⟨(mem_filter.1 hU).2, fun U' hU' => hmax U' (mem_filter.2 ⟨mem_univ _, hU'⟩)⟩⟩

/-- The enumeration `Fin |U| ↪ X` of `U`. -/
noncomputable def finEmb (U : Finset X) : Fin U.card ↪ X :=
  ⟨fun i => (U.equivFin.symm i : X), fun _ _ h => U.equivFin.symm.injective (Subtype.ext h)⟩

/-- **The pattern `B[U]`** on the vertices `Fin |U|`. -/
noncomputable def onFin (U : Finset X) : SimpleGraph (Fin U.card) := B.comap (finEmb U)

noncomputable instance (U : Finset X) : DecidableRel (onFin B U).Adj := fun i j =>
  inferInstanceAs (Decidable (B.Adj (finEmb U i) (finEmb U j)))

variable {B}

theorem map_finEmb_univ (U : Finset X) : (univ : Finset (Fin U.card)).map (finEmb U) = U := by
  ext z
  simp only [mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (U.equivFin.symm i).2
  · intro hz
    refine ⟨U.equivFin ⟨z, hz⟩, ?_⟩
    change ((U.equivFin.symm (U.equivFin ⟨z, hz⟩) : U) : X) = z
    rw [Equiv.symm_apply_apply]

/-- `e(U')` in `B[U]` is `e` of the image of `U'` in `B`. -/
theorem eIn_onFin (U : Finset X) (U' : Finset (Fin U.card)) :
    eIn (onFin B U) U' = eIn B (U'.map (finEmb U)) :=
  eIn_comap B (finEmb U) U'

/-- `B[U]` has `e(U)` edges. -/
theorem card_edgeFinset_onFin (U : Finset X) : (onFin B U).edgeFinset.card = eIn B U := by
  rw [← eIn_univ, eIn_onFin, map_finEmb_univ]

/-- **`B[U]` embeds in `B`.** -/
noncomputable def onFinEmb (U : Finset X) : onFin B U ↪g B := SimpleGraph.Embedding.comap _ _

/-- **The girth of `B[U]` is at least that of `B`.** -/
theorem le_egirth_onFin (U : Finset X) : B.egirth ≤ (onFin B U).egirth :=
  (onFinEmb U).toCopy.isContained.egirth_le

/-- **`B[U]` is bipartite when `B` is.** -/
theorem coloring_onFin (U : Finset X) (hB : Nonempty (B.Coloring Bool)) :
    Nonempty ((onFin B U).Coloring Bool) :=
  ⟨hB.some.comp (onFinEmb U).toHom⟩

namespace IsDensest

variable {h : ℕ} {U : Finset X}

theorem one_le_sub (hD : IsDensest B h U) : (1 : ℝ) ≤ (U.card : ℝ) - (2 * h - 1) := by
  have : ((2 * h : ℕ) : ℝ) ≤ U.card := by exact_mod_cast hD.card_le
  push_cast at this
  linarith

/-- **`m = λ(v − b)`.** -/
theorem eIn_eq (hD : IsDensest B h U) :
    (eIn B U : ℝ) = relDens B (2 * h - 1) U * ((U.card : ℝ) - (2 * h - 1)) := by
  rw [relDens, div_mul_cancel₀ _ (by linarith [hD.one_le_sub])]

/-- **(1) by maximality**: `e(U') ≤ λ(|U'| − b)` in `B[U]` when `|U'| ≥ 2h`. -/
theorem eIn_le (hD : IsDensest B h U) {U' : Finset (Fin U.card)} (hU' : 2 * h ≤ U'.card) :
    (eIn (onFin B U) U' : ℝ) ≤ relDens B (2 * h - 1) U * ((U'.card : ℝ) - (2 * h - 1)) := by
  have hc : (U'.map (finEmb U)).card = U'.card := card_map _
  have hmax := hD.max (U'.map (finEmb U)) (by rwa [hc])
  have hpos : (0 : ℝ) < (U'.card : ℝ) - (2 * h - 1) := by
    have : ((2 * h : ℕ) : ℝ) ≤ U'.card := by exact_mod_cast hU'
    push_cast at this
    linarith
  rw [relDens, hc, div_le_iff₀ hpos] at hmax
  rw [eIn_onFin]
  exact hmax

/-- **`λ ≥ 16h²` forces `v ≥ 2b`**: otherwise `λ ≤ m ≤ v² < 4b² < 16h²`. -/
theorem two_mul_le (hD : IsDensest B h U) (hL : 16 * (h : ℝ) ^ 2 ≤ relDens B (2 * h - 1) U) :
    2 * (2 * (h : ℝ) - 1) ≤ U.card := by
  by_contra hlt
  push Not at hlt
  have h1 := hD.one_le_sub
  have hm := hD.eIn_eq
  have hsq : (eIn B U : ℝ) ≤ (U.card : ℝ) ^ 2 := by exact_mod_cast eIn_le_sq U
  have hL0 : 0 ≤ relDens B (2 * h - 1) U := le_trans (by positivity) hL
  have hLm : relDens B (2 * h - 1) U ≤ eIn B U := by
    rw [hm]
    nlinarith
  have hv0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  have hh : (1 : ℝ) ≤ 2 * h := by linarith
  nlinarith

/-- **`m ≥ λv/2`**, from `v − b ≥ v/2`. -/
theorem le_card_edgeFinset (hD : IsDensest B h U)
    (hL : 16 * (h : ℝ) ^ 2 ≤ relDens B (2 * h - 1) U) :
    relDens B (2 * h - 1) U * U.card / 2 ≤ (onFin B U).edgeFinset.card := by
  rw [card_edgeFinset_onFin, hD.eIn_eq]
  have h2 := hD.two_mul_le hL
  have hL0 : 0 ≤ relDens B (2 * h - 1) U := le_trans (by positivity) hL
  nlinarith

end IsDensest

/-! ### Arithmetic of the three conclusions -/

private lemma core_strictBal_big {lam v t b e m : ℝ} (hm : m = lam * (v - b))
    (he : e ≤ lam * (t - b)) (hlam : 0 < lam) (hb : 0 < b) (htv : t < v) (hv : 0 < v) :
    v * e < m * t := by
  have h1 : v * e ≤ v * (lam * (t - b)) := mul_le_mul_of_nonneg_left he hv.le
  have h2 : 0 < lam * b * (v - t) := mul_pos (mul_pos hlam hb) (by linarith)
  have h3 : m * t - v * (lam * (t - b)) = lam * b * (v - t) := by rw [hm]; ring
  linarith

private lemma core_strictBal_small {v t e m hh : ℝ} (he : e ≤ t ^ 2) (ht0 : 0 < t)
    (hs : t < 2 * hh) (hm : 2 * hh * v ≤ m) (hv : 0 < v) : v * e < m * t := by
  have h1 : v * e ≤ v * t ^ 2 := mul_le_mul_of_nonneg_left he hv.le
  have h2 : v * t ^ 2 < v * (2 * hh * t) := mul_lt_mul_of_pos_left (by nlinarith) hv
  have h3 : (2 * hh * v) * t ≤ m * t := mul_le_mul_of_nonneg_right hm ht0.le
  linarith

private lemma core_ext {lam v t b e m : ℝ} (hm : m = lam * (v - b)) (hvb : 0 < v - b)
    (hlam : 0 < lam) (he : e ≤ lam * (t - b)) : b ≤ t - (v - b) / m * e := by
  have h1 : (v - b) / m = lam⁻¹ := by
    rw [hm]
    field_simp
  rw [h1]
  have h2 : lam⁻¹ * e ≤ t - b := by
    rw [inv_mul_le_iff₀ hlam]
    exact he
  linarith

private lemma core_expo {lam v m hh : ℝ} (h1 : 1 ≤ hh) (hlam : 0 < lam) (hv : 0 < v)
    (hmv : lam * v / 2 ≤ m) :
    (2 * hh - 1) / (hh + 1) - 4 * hh / lam
      ≤ (2 * hh - 1) / (hh + 1) * (1 - (hh - 1) * (v - 1 / 2) / m) := by
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity) hmv
  have hq : (hh - 1) * (v - 1 / 2) / m ≤ 2 * (hh - 1) / lam := by
    rw [div_le_div_iff₀ hmpos hlam]
    have h2 : (hh - 1) * (v - 1 / 2) ≤ (hh - 1) * v := by nlinarith
    have h3 : (hh - 1) * v * lam ≤ 2 * (hh - 1) * m := by nlinarith
    nlinarith
  have hb0 : 0 ≤ (2 * hh - 1) / (hh + 1) := by
    apply div_nonneg <;> linarith
  have hb2 : (2 * hh - 1) / (hh + 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h4 : (2 * hh - 1) / (hh + 1) * (2 * (hh - 1) / lam) ≤ 4 * hh / lam := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hlam]
    nlinarith
  have h5 : (2 * hh - 1) / (hh + 1) * (1 - 2 * (hh - 1) / lam)
      ≤ (2 * hh - 1) / (hh + 1) * (1 - (hh - 1) * (v - 1 / 2) / m) :=
    mul_le_mul_of_nonneg_left (by linarith) hb0
  nlinarith

private lemma core_two_big {lam v t b E m : ℝ} (hm : m = lam * (v - b))
    (hE : E ≤ lam * (t - b)) (hlam : 0 < lam) (hb : 3 ≤ b) (htv : t < v) (hv2 : 2 ≤ v) :
    (E - 1) * (v - 2) < (m - 1) * (t - 2) := by
  have h1 : (E - 1) * (v - 2) ≤ (lam * (t - b) - 1) * (v - 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hid : (m - 1) * (t - 2) - (lam * (t - b) - 1) * (v - 2)
      = (lam * (b - 2) + 1) * (v - t) := by
    rw [hm]
    ring
  have hpos : 0 < (lam * (b - 2) + 1) * (v - t) := by
    apply mul_pos _ (by linarith)
    nlinarith
  linarith

private lemma core_two_small {v t E m hh : ℝ} (hE : E ≤ 4 * hh ^ 2) (ht3 : 3 ≤ t)
    (hm : 8 * hh ^ 2 * v ≤ m) (hv : 3 ≤ v) (hh1 : 1 ≤ hh) :
    (E - 1) * (v - 2) < (m - 1) * (t - 2) := by
  have h1 : (E - 1) * (v - 2) ≤ 4 * hh ^ 2 * (v - 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h4 : 1 ≤ hh ^ 2 := by nlinarith
  have h2 : 0 ≤ m - 1 := by nlinarith
  have h3 : m - 1 ≤ (m - 1) * (t - 2) := by nlinarith
  nlinarith

private lemma core_two_full {v E m : ℝ} (hE : E < m) (hv : 3 ≤ v) :
    (E - 1) * (v - 2) < (m - 1) * (v - 2) :=
  mul_lt_mul_of_pos_right (by linarith) (by linarith)

/-! ### The three conclusions -/

/-- **The pattern `B[U]` satisfies the hypotheses of G2** at `B = 2h − 1`, `Δ = v`: for a densest
`U` with `λ ≥ 16h²`, `h ≥ 1` and `B` bipartite. -/
theorem girthHyp_onFin {h : ℕ} (hh : 1 ≤ h) {U : Finset X} (hD : IsDensest B h U)
    (hL : 16 * (h : ℝ) ^ 2 ≤ relDens B (2 * h - 1) U) (hB : Nonempty (B.Coloring Bool)) :
    GirthHyp (onFin B U) h U.card (2 * h - 1) := by
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hv2 := hD.two_mul_le hL
  have hmv := hD.le_card_edgeFinset hL
  have hm := hD.eIn_eq
  rw [← card_edgeFinset_onFin] at hm
  have hle : ∀ U' : Finset (Fin U.card), 2 * h ≤ U'.card →
      (eIn (onFin B U) U' : ℝ) ≤ relDens B (2 * h - 1) U * ((U'.card : ℝ) - (2 * h - 1)) :=
    fun _ hU' => hD.eIn_le hU'
  have hb1 := hD.one_le_sub
  generalize relDens B (2 * h - 1) U = lam at hL hv2 hmv hm hle
  generalize hmdef : (onFin B U).edgeFinset.card = m at hmv hm
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hL
  have hv : (0 : ℝ) < U.card := by linarith
  have hm8 : 8 * (h : ℝ) ^ 2 * U.card ≤ m := by
    have := mul_le_mul_of_nonneg_right hL hv.le
    linarith
  refine ⟨coloring_onFin U hB, fun U' hne hU' => ?_, hh, fun u => ?_, ?_, ?_, ?_, fun U' hU' => ?_⟩
  · -- strict balance
    have ht : U'.card < U.card := by
      have := card_lt_card (ssubset_univ_iff.2 hU')
      rwa [card_univ, Fintype.card_fin] at this
    have htR : (U'.card : ℝ) < U.card := by exact_mod_cast ht
    have ht0R : (0 : ℝ) < U'.card := by exact_mod_cast card_pos.2 hne
    rw [Fintype.card_fin, hmdef]
    suffices hR : (U.card : ℝ) * eIn (onFin B U) U' < m * U'.card by exact_mod_cast hR
    rcases le_or_gt (2 * h) U'.card with hbig | hsmall
    · exact core_strictBal_big hm (hle U' hbig) hlam0 (by linarith) htR hv
    · have hsq : (eIn (onFin B U) U' : ℝ) ≤ (U'.card : ℝ) ^ 2 := by exact_mod_cast eIn_le_sq U'
      have hs : (U'.card : ℝ) < 2 * h := by exact_mod_cast hsmall
      exact core_strictBal_small hsq ht0R hs (by nlinarith) hv
  · -- every degree is below `v`
    have := (onFin B U).degree_lt_card_verts u
    rw [Fintype.card_fin] at this
    exact this.le
  · -- `(h − 1)v < m`
    rw [hmdef]
    suffices hR : ((h - 1 : ℕ) : ℝ) * U.card < m by exact_mod_cast hR
    rw [Nat.cast_sub hh, Nat.cast_one]
    nlinarith
  · -- `B > 0`
    linarith
  · -- `B ≤ v`
    rw [Fintype.card_fin]
    linarith
  · -- (1)
    rw [hostExpo, Fintype.card_fin, hmdef]
    exact core_ext hm (by linarith) hlam0 (hle U' hU')

/-- **The exponent of `B[U]`**: `γ ≥ (2h − 1)/(h + 1) − 4h/λ` at `B = 2h − 1`, `Δ = v`. -/
theorem girthExpo_onFin_ge {h : ℕ} (hh : 1 ≤ h) {U : Finset X} (hD : IsDensest B h U)
    (hL : 16 * (h : ℝ) ^ 2 ≤ relDens B (2 * h - 1) U) :
    (2 * (h : ℝ) - 1) / (h + 1) - 4 * h / relDens B (2 * h - 1) U
      ≤ girthExpo (onFin B U) h U.card (2 * h - 1) := by
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hv2 := hD.two_mul_le hL
  have hmv := hD.le_card_edgeFinset hL
  rw [girthExpo]
  generalize relDens B (2 * h - 1) U = lam at hL hmv ⊢
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hL
  exact core_expo hhR hlam0 (by linarith) hmv

/-- **`B[U]` is strictly 2-balanced** for `h ≥ 2` and `λ ≥ 16h²`. -/
theorem strictTwoBal_onFin {h : ℕ} (hh : 2 ≤ h) {U : Finset X} (hD : IsDensest B h U)
    (hL : 16 * (h : ℝ) ^ 2 ≤ relDens B (2 * h - 1) U) : StrictTwoBal (onFin B U) := by
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hv2 := hD.two_mul_le hL
  have hmv := hD.le_card_edgeFinset hL
  have hm := hD.eIn_eq
  rw [← card_edgeFinset_onFin] at hm
  have hle : ∀ U' : Finset (Fin U.card), 2 * h ≤ U'.card →
      (eIn (onFin B U) U' : ℝ) ≤ relDens B (2 * h - 1) U * ((U'.card : ℝ) - (2 * h - 1)) :=
    fun _ hU' => hD.eIn_le hU'
  intro J hJ h2
  rw [Fintype.card_fin, mul_comm ((U.card : ℝ) - 2)]
  have hJsub := hJ.subset
  have hE := subset_edgesIn_support hJsub
  have ht3 := three_le_card_support hJsub h2
  set U' := support J with hU'
  have htv : U'.card ≤ U.card := by
    have := card_le_univ U'
    rwa [Fintype.card_fin] at this
  have ht3R : (3 : ℝ) ≤ U'.card := by exact_mod_cast ht3
  have htvR : (U'.card : ℝ) ≤ U.card := by exact_mod_cast htv
  have hEleR : (J.card : ℝ) ≤ eIn (onFin B U) U' := by exact_mod_cast card_le_card hE
  by_cases hU : U' = univ
  · -- the same vertices, fewer edges
    have hltR : (J.card : ℝ) < (onFin B U).edgeFinset.card := by exact_mod_cast card_lt_card hJ
    have hcard : (U'.card : ℝ) = U.card := by
      rw [hU, card_univ, Fintype.card_fin]
    rw [hcard]
    exact core_two_full hltR (by linarith)
  · have hltR : (U'.card : ℝ) < U.card := by
      have := card_lt_card (ssubset_univ_iff.2 hU)
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    generalize relDens B (2 * h - 1) U = lam at hL hv2 hmv hm hle
    have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hL
    rcases le_or_gt (2 * h) U'.card with hbig | hsmall
    · exact core_two_big hm (hEleR.trans (hle U' hbig)) hlam0 (by linarith) hltR (by linarith)
    · have hsq : (eIn (onFin B U) U' : ℝ) ≤ (U'.card : ℝ) ^ 2 := by exact_mod_cast eIn_le_sq U'
      have hs : (U'.card : ℝ) < 2 * h := by exact_mod_cast hsmall
      have hE4 : (J.card : ℝ) ≤ 4 * (h : ℝ) ^ 2 := by nlinarith
      have hm8 : 8 * (h : ℝ) ^ 2 * U.card ≤ (onFin B U).edgeFinset.card := by
        have := mul_le_mul_of_nonneg_right hL (by linarith : (0 : ℝ) ≤ U.card)
        linarith
      exact core_two_small hE4 ht3R hm8 (by linarith) (by linarith)

end Densest

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
