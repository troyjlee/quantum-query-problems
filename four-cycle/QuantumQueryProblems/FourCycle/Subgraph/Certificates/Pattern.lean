import QuantumQueryProblems.FourCycle.Subgraph.Copies

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# High-girth patterns: the hypotheses of G2 and the exponent

G2 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 7) and `high-girth-certificates.tex`
(p. 1, "A sufficient condition on the pattern"). A pattern `H` on `v` vertices with `m` edges,
a degree bound `Δ`, an integer `h` and a real `B` (the note's `b`) satisfy `GirthHyp H h Δ B` when

* `H` is bipartite (`coloring`): the host is bipartite with a public bipartition;
* `H` is **strictly balanced** (`strictBal`): `v · e(U) < m · |U|` for every nonempty proper
  vertex set `U`, where `e(U) = eIn H U` counts the edges of `H` inside `U`;
* `1 ≤ h` and `d₀ = (h − 1)Δ < m` (`one_le`, `low_lt`), with `Δ` bounding every degree
  (`degree_le`); the note takes `Δ` to be the maximum degree, and any larger bound is allowed
  here (it only weakens the exponent);
* `0 < B ≤ v` (`B_pos`, `B_le`), and with `α = (v − B)/m` (`hostExpo`, the note's `a`), the
  **extension condition** (1) of the note: `|U| − α e(U) ≥ B` whenever `|U| ≥ 2h` (`ext`).

The plan's `h ≥ 2`, `2h ≤ v`, `B < v` and connectedness are not needed by the proof: G1 allows
`h ≥ 1`, `2h ≤ v` follows from `d₀ < m` and König's theorem (a set of edges without an
`h`-matching has at most `d₀` of them), and `B ≤ v` is what makes `n^{−α}` a probability.

The exponent of (2) is `γ = B/(h + 1) · (1 − (h − 1)(Δ − 1/2)/m)` (`girthExpo`). It is positive
(`GirthHyp.girthExpo_pos`), and it is the exponent `B e/(m(h + 1))` with
`e = m − d₀ + (h − 1)/2` that G1's bound `(δ p^e)^{−1/(h+1)}` gives at `p ≈ n^{−B/m}`
(`girthExpo_eq`).

Basic consequences: `H` has an edge (`GirthHyp.card_edgeFinset_pos`) and no isolated vertex
(`GirthHyp.noIsolated`), and `e(U) ≥ 1` forces `|U| − α e(U) > 0` (`GirthHyp.ext_pos`) and
`|U| − v e*(U)/m > 0` for the overlap count of the uniqueness step (`GirthHyp.overlap_pos`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Edges inside a vertex set -/

/-- The edges of `H` with both endpoints in `U`. -/
def edgesIn (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) : Finset (Sym2 V) :=
  H.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ U

/-- **`e(U)`**: the number of edges of `H` inside `U`. -/
def eIn (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) : ℕ := (edgesIn H U).card

variable {H : SimpleGraph V} [DecidableRel H.Adj]

theorem mem_edgesIn {U : Finset V} {e : Sym2 V} :
    e ∈ edgesIn H U ↔ e ∈ H.edgeFinset ∧ ∀ u ∈ e, u ∈ U := by
  simp [edgesIn]

theorem eIn_le (U : Finset V) : eIn H U ≤ H.edgeFinset.card :=
  card_filter_le _ _

theorem eIn_univ : eIn H univ = H.edgeFinset.card := by
  rw [eIn, edgesIn, filter_true_of_mem fun e _ u _ => mem_univ u]

theorem eIn_mono {U U' : Finset V} (h : U ⊆ U') : eIn H U ≤ eIn H U' :=
  card_le_card fun e he => by
    rw [mem_edgesIn] at he ⊢
    exact ⟨he.1, fun u hu => h (he.2 u hu)⟩

theorem eIn_empty : eIn H ∅ = 0 := by
  rw [eIn, card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_edgesIn] at he
  induction e using Sym2.ind with
  | h a b => exact absurd (he.2 a (Sym2.mem_mk_left a b)) (notMem_empty a)

/-! ## The hypotheses -/

/-- **`α = (v − B)/m`**, the note's `a`: the host density is `n^{−α}`. -/
noncomputable def hostExpo (H : SimpleGraph V) [DecidableRel H.Adj] (B : ℝ) : ℝ :=
  ((Fintype.card V : ℝ) - B) / H.edgeFinset.card

/-- **The hypotheses of G2** on a pattern `H` (`high-girth-certificates.tex`, p. 1): bipartite,
strictly balanced, `1 ≤ h`, every degree at most `Δ`, `(h − 1)Δ < m`, `0 < B ≤ v`, and the
extension condition (1), `|U| − α e(U) ≥ B` for `|U| ≥ 2h` with `α = (v − B)/m`. -/
structure GirthHyp (H : SimpleGraph V) [DecidableRel H.Adj] (h Δ : ℕ) (B : ℝ) : Prop where
  coloring : Nonempty (H.Coloring Bool)
  strictBal : ∀ U : Finset V, U.Nonempty → U ≠ univ →
    Fintype.card V * eIn H U < H.edgeFinset.card * U.card
  one_le : 1 ≤ h
  degree_le : ∀ u, H.degree u ≤ Δ
  low_lt : (h - 1) * Δ < H.edgeFinset.card
  B_pos : 0 < B
  B_le : B ≤ Fintype.card V
  ext : ∀ U : Finset V, 2 * h ≤ U.card → B ≤ (U.card : ℝ) - hostExpo H B * eIn H U

/-- **The exponent** `γ = B/(h + 1) · (1 − (h − 1)(Δ − 1/2)/m)` of (2). -/
noncomputable def girthExpo (H : SimpleGraph V) [DecidableRel H.Adj] (h Δ : ℕ) (B : ℝ) : ℝ :=
  B / ((h : ℝ) + 1) * (1 - ((h : ℝ) - 1) * ((Δ : ℝ) - 1 / 2) / H.edgeFinset.card)

namespace GirthHyp

variable {h Δ : ℕ} {B : ℝ}

theorem card_edgeFinset_pos (hH : GirthHyp H h Δ B) : 0 < H.edgeFinset.card :=
  lt_of_le_of_lt (Nat.zero_le _) hH.low_lt

/-- **No isolated vertex**: removing an isolated vertex would keep all `m` edges on `v − 1`
vertices, against strict balance. -/
theorem noIsolated (hH : GirthHyp H h Δ B) : ∀ u, ∃ w, H.Adj u w := by
  intro u
  by_contra hu
  simp only [not_exists] at hu
  have hm := hH.card_edgeFinset_pos
  set U := univ.erase u with hU
  have hUe : eIn H U = H.edgeFinset.card := by
    rw [eIn, edgesIn]
    congr 1
    refine filter_true_of_mem fun e he w hw => ?_
    rw [hU, mem_erase]
    refine ⟨?_, mem_univ w⟩
    rintro rfl
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hu b he
      · exact hu a he.symm
  have hne : U.Nonempty := by
    obtain ⟨e, he⟩ := card_pos.1 hm
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      by_cases ha : a = u
      · exact ⟨b, mem_erase.2 ⟨fun hb => he.ne (ha.trans hb.symm), mem_univ b⟩⟩
      · exact ⟨a, mem_erase.2 ⟨ha, mem_univ a⟩⟩
  have hprop : U ≠ univ := fun h => by
    have : u ∈ U := h ▸ mem_univ u
    simp [hU] at this
  have h1 := hH.strictBal U hne hprop
  rw [hUe, hU, card_erase_of_mem (mem_univ u), card_univ] at h1
  have hv : 1 ≤ Fintype.card V := card_pos.2 ⟨u, mem_univ u⟩
  have : H.edgeFinset.card * (Fintype.card V - 1) ≤ Fintype.card V * H.edgeFinset.card := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  omega

theorem hostExpo_nonneg (hH : GirthHyp H h Δ B) : 0 ≤ hostExpo H B :=
  div_nonneg (sub_nonneg.2 hH.B_le) (Nat.cast_nonneg _)

/-- `α < v/m`, since `B > 0`. -/
theorem hostExpo_lt (hH : GirthHyp H h Δ B) :
    hostExpo H B < (Fintype.card V : ℝ) / H.edgeFinset.card := by
  have hm : (0 : ℝ) < H.edgeFinset.card := by exact_mod_cast hH.card_edgeFinset_pos
  rw [hostExpo]
  exact div_lt_div_of_pos_right (by linarith [hH.B_pos]) hm

/-- `v − α m = B`. -/
theorem card_sub_hostExpo_mul (hH : GirthHyp H h Δ B) :
    (Fintype.card V : ℝ) - hostExpo H B * H.edgeFinset.card = B := by
  have hm : (H.edgeFinset.card : ℝ) ≠ 0 := by exact_mod_cast hH.card_edgeFinset_pos.ne'
  rw [hostExpo, div_mul_cancel₀ _ hm]
  ring

/-- **A set spanning an edge has `|U| − α e(U) > 0`**: by strict balance if `U` is proper (as
`α < v/m`), and `v − α m = B > 0` for `U = V`. -/
theorem ext_pos (hH : GirthHyp H h Δ B) {U : Finset V} (hU : 1 ≤ eIn H U) :
    0 < (U.card : ℝ) - hostExpo H B * eIn H U := by
  have hm : (0 : ℝ) < H.edgeFinset.card := by exact_mod_cast hH.card_edgeFinset_pos
  by_cases hUu : U = univ
  · subst hUu
    rw [eIn_univ, card_univ, hH.card_sub_hostExpo_mul]
    exact hH.B_pos
  · have hne : U.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      rw [eIn_empty] at hU
      omega
    have h1 : ((Fintype.card V : ℕ) : ℝ) * eIn H U < (H.edgeFinset.card : ℝ) * U.card := by
      exact_mod_cast hH.strictBal U hne hUu
    have he : (0 : ℝ) < eIn H U := by exact_mod_cast hU
    have h2 : hostExpo H B * eIn H U < (Fintype.card V : ℝ) / H.edgeFinset.card * eIn H U :=
      mul_lt_mul_of_pos_right hH.hostExpo_lt he
    have h3 : (Fintype.card V : ℝ) / H.edgeFinset.card * eIn H U < U.card := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hm]
      linarith
    linarith

/-- **The overlap exponent is positive**: for `e(U) ≥ 1`, with `e*(U) = e(U)` for `U ≠ V` and
`e*(V) = m − 1` (two distinct copies on the same vertices share at most `m − 1` edges),
`|U| − v e*(U)/m > 0`. -/
theorem overlap_pos (hH : GirthHyp H h Δ B) {U : Finset V} (hU : 1 ≤ eIn H U) :
    0 < (U.card : ℝ) - (Fintype.card V : ℝ) *
      (if U = univ then (H.edgeFinset.card : ℝ) - 1 else eIn H U) / H.edgeFinset.card := by
  have hm : (0 : ℝ) < H.edgeFinset.card := by exact_mod_cast hH.card_edgeFinset_pos
  by_cases hUu : U = univ
  · subst hUu
    simp only [↓reduceIte]
    rw [card_univ, sub_pos, div_lt_iff₀ hm]
    have hv : (0 : ℝ) < Fintype.card V := by
      have := hH.noIsolated
      obtain ⟨e, he⟩ := card_pos.1 hH.card_edgeFinset_pos
      induction e using Sym2.ind with
      | h a b => exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
    nlinarith
  · simp only [hUu, ↓reduceIte]
    have hne : U.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      rw [eIn_empty] at hU
      omega
    have h1 : ((Fintype.card V : ℕ) : ℝ) * eIn H U < (H.edgeFinset.card : ℝ) * U.card := by
      exact_mod_cast hH.strictBal U hne hUu
    rw [sub_pos, div_lt_iff₀ hm]
    linarith

/-- **The exponent is positive**: `(h − 1)(Δ − 1/2) < (h − 1)Δ < m` when `h ≥ 2`, and the
second factor is `1` when `h = 1`. -/
theorem girthExpo_pos (hH : GirthHyp H h Δ B) : 0 < girthExpo H h Δ B := by
  have hm : (0 : ℝ) < H.edgeFinset.card := by exact_mod_cast hH.card_edgeFinset_pos
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast hH.one_le
  have hlow : ((h : ℝ) - 1) * Δ < H.edgeFinset.card := by
    have : (((h - 1) * Δ : ℕ) : ℝ) < H.edgeFinset.card := by exact_mod_cast hH.low_lt
    rwa [Nat.cast_mul, Nat.cast_sub hH.one_le, Nat.cast_one] at this
  refine mul_pos (div_pos hH.B_pos (by linarith)) ?_
  rw [sub_pos, div_lt_one hm]
  nlinarith

end GirthHyp

/-- **The exponent from G1's bound**: with `d₀ = (h − 1)Δ` and `e = m − d₀ + (h − 1)/2`,
`γ = B e/(m(h + 1))`. -/
theorem girthExpo_eq (h Δ : ℕ) (B : ℝ) (hm : H.edgeFinset.card ≠ 0) :
    girthExpo H h Δ B = B * ((H.edgeFinset.card : ℝ) - ((h : ℝ) - 1) * Δ + ((h : ℝ) - 1) / 2)
      / (H.edgeFinset.card * ((h : ℝ) + 1)) := by
  have hm' : (H.edgeFinset.card : ℝ) ≠ 0 := by exact_mod_cast hm
  have hh : (h : ℝ) + 1 ≠ 0 := by positivity
  rw [girthExpo]
  field_simp
  ring

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
