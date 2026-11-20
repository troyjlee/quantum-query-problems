import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Main
import QuantumQueryProblems.MinimumCut.Oracle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The cut sparsifier in the adjacency matrix model

[the note, Theorem `thm:main` and Section "Putting the rounds together"; U3 of
`docs/minimum-cut/FORMALIZATION_PLAN.md`]. The input is any finite family `X` of weighted graphs
`G x` on `Fin n`, read through the adjacency matrix (`matrixRead code`), with a decoder `dec` of the
weights (`dec (code w) = w` for every weight of every input graph, `0` included). The slots of the
sparsifier are the `N = n(n − 1)/2` pairs (`Pair n`); the pair `e` holding the code `c` is the edge
`e` of weight `dec c`, a blank if that weight is `0`. The order on the pairs that breaks ties is
any fixed linear order.

* `sparsify_matrix`: one algorithm returns a `(1 + ε)`-cut sparsifier of `G x` as records
  `(e, c, ℓ)` (`IsSparsifierRecs`) with at most `sparsSize N n ε δ` records, with error at most
  `δ`, within `sparsBudget N n ε δ` matrix queries.
* `sparsify_matrix_u3`: the constant accuracy `ε = 1/100` of U3, at error `1/16`.
-/

namespace QuantumQueryProblems.MinimumCut.Upper

open Finset QuantumQueryComplexity Sparsifier

variable {n : ℕ} {C X : Type} [Fintype C] [DecidableEq C] [Fintype X]

/-! ## Helpers -/

private lemma card_pair_matrix : Fintype.card (Pair n) = n.choose 2 := by
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- Post-composing the readout with a map sending valid outputs to valid outputs keeps the
error. -/
private lemma solves_postcomp {ι σ O O' W : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [Fintype W] [DecidableEq W] {A : QAlg ι σ O W} {q : ℕ}
    {read : X → ι → σ} {Good : X → O → Prop} [∀ x, DecidablePred (Good x)]
    {Good' : X → O' → Prop} [∀ x, DecidablePred (Good' x)] {δ : ℝ}
    (h : SolvesWithErrorOn A q read Good δ) (φ : O → O')
    (hφ : ∀ x o, Good x o → Good' x (φ o)) :
    SolvesWithErrorOn (A.postcomp φ) q read Good' δ := by
  intro x
  refine (h x).trans ?_
  unfold successProbOn
  rw [QAlg.postcomp_state, QAlg.postcomp_readout, goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : Good x (A.readout k)
  · simp [hk, hφ x _ hk]
  · simp only [hk, ↓reduceIte]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

/-- The cut of `S` separates the endpoints of `e` exactly when `e = s(u, v)` with `u ∈ S` and
`v ∉ S`. -/
private lemma crosses_iff {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (e : Sym2 V) :
    crosses S e = true ↔ ∃ u ∈ S, ∃ v ∈ Sᶜ, e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [crosses, Sym2.lift_mk, mem_compl]
    constructor
    · intro h
      by_cases ha : a ∈ S
      · have hb : b ∉ S := by simpa [ha] using h
        exact ⟨a, ha, b, hb, rfl⟩
      · have hb : b ∈ S := by simpa [ha] using h
        exact ⟨b, hb, a, ha, Sym2.eq_swap⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hu, hv]
      · simp [hu, hv]

/-- `dec` recovers the weight of an unordered pair. -/
private lemma dec_wPair_matrix {code : ℚ → C} {dec : C → ℚ} {G : WGraph (Fin n)}
    (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v) (e : Sym2 (Fin n)) :
    dec (code (G.wPair e)) = G.wPair e :=
  Sym2.ind (fun u v => hdec u v) e

/-- A pair of positive weight is not a loop. -/
private lemma not_isDiag_of_pos {G : WGraph (Fin n)} {e : Sym2 (Fin n)} (he : 0 < G.wPair e) :
    ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ u v =>
    intro hd
    rw [Sym2.mk_isDiag_iff] at hd
    subst hd
    simp [G.loopless] at he

/-- The cut of the matrix table is the cut of the graph. -/
private lemma tableCut_matrix (G : WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v) (S : Finset (Fin n)) :
    tableCut (fun (p : Pair n) (_ : C) => p.1) (fun _ c => (dec c : ℝ)) (matrixRead code G) S
      = (cutWeight G S : ℝ) := by
  rw [cutWeight_eq_sum_cutEdges, Rat.cast_sum]
  unfold tableCut
  refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and, matrixRead, dec_wPair_matrix hdec] at hp
    simp only [cutEdges, WGraph.edges, mem_filter, mem_univ, true_and]
    exact ⟨by exact_mod_cast hp.2, (crosses_iff S _).1 hp.1⟩
  · intro p _ p' _ h
    exact Subtype.ext h
  · intro e he
    simp only [cutEdges, WGraph.edges, mem_filter, mem_univ, true_and] at he
    refine ⟨⟨e, not_isDiag_of_pos he.1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, matrixRead, dec_wPair_matrix hdec]
    exact ⟨(crosses_iff S e).2 he.2, by exact_mod_cast he.1⟩
  · intro p _
    simp [matrixRead, dec_wPair_matrix hdec]

/-- The cut of the slot records is the cut of their images. -/
private lemma recCut_matrix (dec : C → ℚ) (H : Finset (Pair n × C × ℕ)) (S : Finset (Fin n)) :
    recCut (fun (p : Pair n) (_ : C) => p.1) (fun _ c => (dec c : ℝ)) H S
      = (recWeight dec (H.image fun h => (h.1.1, h.2.1, h.2.2)) S : ℝ) := by
  unfold recCut recWeight
  rw [filter_image, sum_image, Rat.cast_sum]
  · refine sum_congr rfl fun h _ => ?_
    push_cast
    rfl
  · intro h _ h' _ hh
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext (Subtype.ext hh.1) (Prod.ext hh.2.1 hh.2.2)

/-- A slot sparsifier of the matrix table gives a sparsifier of the graph. -/
private lemma isSparsifierRecs_of_slot (G : WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v) {ε : ℝ} {M : ℕ}
    {H : Finset (Pair n × C × ℕ)}
    (hH : IsSlotSparsifier (fun (p : Pair n) (_ : C) => p.1) (fun _ c => (dec c : ℝ)) ε M
      (matrixRead code G) H) :
    IsSparsifierRecs G dec ε M (H.image fun h => (h.1.1, h.2.1, h.2.2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hH
  refine ⟨?_, ?_, card_image_le.trans h3, fun S => ?_⟩
  · rintro _ hx
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
    obtain ⟨hc, hpos⟩ := h1 h hh
    have hpos' : (0 : ℝ) < dec h.2.1 := hpos
    have hd : dec h.2.1 = G.wPair h.1.1 := by
      rw [hc]
      exact dec_wPair_matrix hdec _
    refine ⟨?_, hd⟩
    rw [← hd]
    exact_mod_cast hpos'
  · rintro _ hx _ hy hxy
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
    obtain ⟨h', hh', rfl⟩ := mem_image.1 hy
    rw [h2 h hh h' hh' (Subtype.ext hxy)]
  · rw [← tableCut_matrix G code dec hdec S, ← recCut_matrix dec H S]
    exact h4 S

/-- **The cut sparsifier, adjacency matrix** [the note, Theorem `thm:main`]: for `0 < ε ≤ 1` and
`0 < δ ≤ 1`, one algorithm returns a `(1 + ε)`-cut sparsifier of every input graph with at most
`sparsSize N n ε δ` records, with error at most `δ`, within `sparsBudget N n ε δ` matrix queries,
`N = n(n − 1)/2`. -/
theorem sparsify_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A (sparsBudget (n.choose 2) n ε δ) (fun x => matrixRead code (G x))
        (fun x H => IsSparsifierRecs (G x) dec ε (sparsSize (n.choose 2) n ε δ) H) δ := by
  classical
  let _ : LinearOrder (Pair n) :=
    LinearOrder.lift' (Fintype.equivFin (Pair n)) (Fintype.equivFin _).injective
  obtain ⟨W, hW, hW', A, hA⟩ := sparsifySlots (V := Fin n) (ι := Pair n) (σ := C)
    (fun p _ => p.1) (fun _ c => (dec c : ℝ)) hε hε1 hδ hδ1 (fun x => matrixRead code (G x))
  rw [card_pair_matrix, Fintype.card_fin] at hA
  exact ⟨W, hW, hW', A.postcomp fun H => H.image fun h => (h.1.1, h.2.1, h.2.2),
    solves_postcomp hA _ fun x H hH => isSparsifierRecs_of_slot (G x) code dec (hdec x) hH⟩

/-- **U3, adjacency matrix**: a `(1 + 1/100)`-cut sparsifier with error at most `1/16`. -/
theorem sparsify_matrix_u3 (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A (sparsBudget (n.choose 2) n (1 / 100) (1 / 16))
        (fun x => matrixRead code (G x))
        (fun x H => IsSparsifierRecs (G x) dec (1 / 100)
          (sparsSize (n.choose 2) n (1 / 100) (1 / 16)) H) (1 / 16) := by
  exact sparsify_matrix G code dec hdec (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end QuantumQueryProblems.MinimumCut.Upper
