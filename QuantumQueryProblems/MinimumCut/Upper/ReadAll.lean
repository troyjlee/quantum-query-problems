import QuantumQueryProblems.MinimumCut.Upper.Template
import QuantumQueryProblems.MinimumCut.Upper.Compose
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Array
import QuantumQueryComplexity.Quantum.ReadAll
import QuantumQueryComplexity.Quantum.IndexCopy

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Minimum cut by reading the whole graph

[`docs/minimum-cut/FORMALIZATION_PLAN.md`, the read-all caps of Theorem 19]. Reading the whole
input and computing the answer classically is exact. It is the better algorithm when the
edge-weight ratio `τ` is large.

* **Adjacency matrix** (`readAll_matrix`): the `n(n − 1)/2` entries determine the graph, so the
  library's read-all algorithm (`exists_computesWithErrorOn`) returns the canonical answer
  (`canonAnswer`: `λ(G)`, a minimum-cut shore chosen once and for all, and its cut edges) with
  `n(n − 1)/2` queries and no error.
* **Adjacency array with `m` edges** (`readAll_array`): the `n` degrees, then the `2m` filled slots
  `(v, i)`, `i < deg v`, chosen by the degrees: `n + 2m` queries and no error, for every valid
  neighbour order. The second read is selected by the outcome of the first (`Realizes.bind`); its
  positions are numbered by a fixed bijection with `Fin (2m)` and read through
  `Realizes.reindex`. Two graphs with the same degrees and the same filled slots are equal
  (`eq_of_slots`), so the slots determine the answer.
-/

namespace QuantumQueryProblems.MinimumCut

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The canonical answer**: `λ(G)`, a minimum-cut shore chosen once and for all, and its cut
edges (`(0, ∅, ∅)` with fewer than two vertices). -/
noncomputable def canonAnswer (G : WGraph V) : ℚ × Finset V × Finset (Sym2 V) :=
  if h : 2 ≤ Fintype.card V then
    (minCut G, (exists_isMinShore G h).choose, cutEdges G (exists_isMinShore G h).choose)
  else (0, ∅, ∅)

/-- The canonical answer is a correct answer. -/
theorem canonAnswer_spec (G : WGraph V) (hV : 2 ≤ Fintype.card V) :
    IsMinCutAnswerEdges G (canonAnswer G) := by
  rw [canonAnswer, dite_eq_left hV]
  exact ⟨rfl, (exists_isMinShore G hV).choose_spec, rfl⟩

namespace Upper

open QuantumQueryComplexity

variable {n : ℕ} {C X : Type} [Fintype C] [DecidableEq C] [Fintype X]

/-- Weighted graphs with the same weights are equal. -/
private lemma wGraph_eq {G G' : WGraph V} (h : ∀ u v, G.w u v = G'.w u v) : G = G' := by
  cases G
  cases G'
  congr
  funext u v
  exact h u v

private lemma card_pair' : Fintype.card (Pair n) = n.choose 2 := by
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- **Reading the adjacency matrix**: the canonical answer with `n(n − 1)/2` queries and no
error. -/
theorem readAll_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      ComputesWithErrorOn A (n.choose 2) (fun x => matrixRead code (G x))
        (fun x => canonAnswer (G x)) 0 := by
  have hdet : ∀ x y, matrixRead code (G x) = matrixRead code (G y) →
      canonAnswer (G x) = canonAnswer (G y) := by
    intro x y h
    refine congrArg canonAnswer (wGraph_eq fun u v => ?_)
    by_cases huv : u = v
    · subst huv
      rw [(G x).loopless, (G y).loopless]
    · have he := congrFun h ⟨s(u, v), fun hd => huv (Sym2.mk_isDiag_iff.1 hd)⟩
      simp only [matrixRead, WGraph.wPair_mk] at he
      rw [← hdec x u v, ← hdec y u v, he]
  obtain ⟨A, hA⟩ := exists_computesWithErrorOn (read := fun x => matrixRead code (G x))
    (f := fun x => canonAnswer (G x)) hdet le_rfl
  rw [card_pair'] at hA
  exact ⟨_, inferInstance, inferInstance, A, hA⟩

/-- A neighbour in one graph is the same neighbour, with the same weight, in a graph with the same
degrees and the same filled slots. -/
private lemma nbr_of_slots {G G' : WGraph (Fin n)} {nb nb' : NbrTable n} {code : ℚ → C}
    {dec : C → ℚ} (hdec' : ∀ u v, dec (code (G'.w u v)) = G'.w u v)
    (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v) (hnb : IsNbrTable G nb)
    (hnb' : IsNbrTable G' nb')
    (hslot : ∀ v (i : Fin n), (i : ℕ) < G.deg v →
      arrayRead code G nb (Sum.inr (v, i)) = arrayRead code G' nb' (Sum.inr (v, i)))
    {v u : Fin n} (hu : u ∈ G.nbrs v) : u ∈ G'.nbrs v ∧ G.w v u = G'.w v u := by
  obtain ⟨i, hi⟩ := hnb.surjective v u hu
  have hlt : (i : ℕ) < G.deg v := (hnb.isSome_iff v i).1 (by rw [hi]; rfl)
  have h := hslot v i hlt
  simp only [arrayRead, hi, Option.map_some, Sum.inr.injEq] at h
  cases hi' : nb' v i with
  | none =>
    rw [hi'] at h
    exact absurd h (by simp)
  | some u' =>
    rw [hi', Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hc⟩ := h
    refine ⟨hnb'.mem_nbrs v i u hi', ?_⟩
    rw [← hdec v u, ← hdec' v u, hc]

/-- **The filled slots determine the graph**: two graphs with the same degrees whose valid
neighbour tables give the same answers on the filled slots are equal. -/
private lemma eq_of_slots {G G' : WGraph (Fin n)} {nb nb' : NbrTable n} {code : ℚ → C}
    {dec : C → ℚ} (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v)
    (hdec' : ∀ u v, dec (code (G'.w u v)) = G'.w u v) (hnb : IsNbrTable G nb)
    (hnb' : IsNbrTable G' nb') (hdeg : ∀ v, G.deg v = G'.deg v)
    (hslot : ∀ v (i : Fin n), (i : ℕ) < G.deg v →
      arrayRead code G nb (Sum.inr (v, i)) = arrayRead code G' nb' (Sum.inr (v, i))) :
    G = G' := by
  have hslot' : ∀ v (i : Fin n), (i : ℕ) < G'.deg v →
      arrayRead code G' nb' (Sum.inr (v, i)) = arrayRead code G nb (Sum.inr (v, i)) :=
    fun v i hi => (hslot v i (by rw [hdeg]; exact hi)).symm
  have hz : ∀ (H : WGraph (Fin n)) v u, u ∉ H.nbrs v → H.w v u = 0 := fun H v u hu =>
    le_antisymm (not_lt.1 fun h => hu (by simp [WGraph.nbrs, h])) (H.nonneg v u)
  refine wGraph_eq fun v u => ?_
  by_cases hu : u ∈ G.nbrs v
  · exact (nbr_of_slots hdec' hdec hnb hnb' hslot hu).2
  · by_cases hu' : u ∈ G'.nbrs v
    · exact absurd (nbr_of_slots hdec hdec' hnb' hnb hslot' hu').1 hu
    · rw [hz G v u hu, hz G' v u hu']

/-- **Reading the adjacency array** with `m` edges: the canonical answer with `n + 2m` queries
(the degrees, then the filled slots) and no error, for every valid neighbour order. -/
theorem readAll_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      ComputesWithErrorOn A (n + 2 * m) (fun x => arrayRead code (G x) (nb x))
        (fun x => canonAnswer (G x)) 0 := by
  -- the degrees
  have hdet₁ : ∀ x y, arrayRead code (G x) (nb x) ∘ Sum.inl = arrayRead code (G y) (nb y) ∘ Sum.inl
      → (fun v => degAnswer (G x) v) = fun v => degAnswer (G y) v := by
    intro x y h
    funext v
    have := congrFun h v
    simpa [arrayRead] using this
  obtain ⟨A₁, hA₁⟩ := exists_computesWithErrorOn (ι := Fin n) (σ := ArrayAnswer n C)
    (O := Fin n → Fin (n + 1)) (read := fun x => arrayRead code (G x) (nb x) ∘ Sum.inl)
    (f := fun x v => degAnswer (G x) v) hdet₁ le_rfl
  rw [Fintype.card_fin] at hA₁
  have hr₁ : Realizes (id : (ArrayQuery n → ArrayAnswer n C) → ArrayQuery n → ArrayAnswer n C) n
      (fun z r => A₁.prob (z ∘ Sum.inl) n r) :=
    (realizes_of_alg (id : (Fin n → ArrayAnswer n C) → Fin n → ArrayAnswer n C) A₁ n).reindex
      Sum.inl
  -- the filled slots, chosen by the degrees
  have h₂ : ∀ r : Fin n → Fin (n + 1), ∃ P : (ArrayQuery n → ArrayAnswer n C) →
      (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) → ℝ,
      Realizes (id : (ArrayQuery n → ArrayAnswer n C) → ArrayQuery n → ArrayAnswer n C)
        (2 * m) P ∧
      ∀ x, (∀ v, (G x).deg v = r v) → 1 ≤ P (arrayRead code (G x) (nb x)) (canonAnswer (G x)) := by
    intro r
    by_cases h : (slotsOf fun v => (r v : ℕ)).card = 2 * m
    · let e : Fin (2 * m) ≃ {p // p ∈ slotsOf fun v => (r v : ℕ)} :=
        (finCongr h.symm).trans (slotsOf fun v => (r v : ℕ)).equivFin.symm
      let s : Fin (2 * m) → Fin n × Fin n := fun j => (e j).1
      have hsurj : ∀ p ∈ slotsOf fun v => (r v : ℕ), ∃ j, s j = p :=
        fun p hp => ⟨e.symm ⟨p, hp⟩, by simp [s]⟩
      let Y := {x : X // ∀ v, (G x).deg v = r v}
      have hdet₂ : ∀ y y' : Y,
          (fun j => arrayRead code (G y.1) (nb y.1) (Sum.inr (s j))) =
            (fun j => arrayRead code (G y'.1) (nb y'.1) (Sum.inr (s j))) →
          canonAnswer (G y.1) = canonAnswer (G y'.1) := by
        intro y y' hyy
        refine congrArg canonAnswer (eq_of_slots (hdec y.1) (hdec y'.1) (hnb y.1) (hnb y'.1)
          (fun v => (y.2 v).trans (y'.2 v).symm) fun v i hi => ?_)
        obtain ⟨j, hj⟩ := hsurj (v, i) (by simp [slotsOf, ← y.2 v, hi])
        have := congrFun hyy j
        rw [hj] at this
        exact this
      obtain ⟨A₂, hA₂⟩ := exists_computesWithErrorOn (ι := Fin (2 * m)) (σ := ArrayAnswer n C)
        (X := Y) (read := fun y j => arrayRead code (G y.1) (nb y.1) (Sum.inr (s j)))
        (f := fun y => canonAnswer (G y.1)) hdet₂ le_rfl
      rw [Fintype.card_fin] at hA₂
      refine ⟨fun z o => A₂.prob (z ∘ (Sum.inr ∘ s)) (2 * m) o,
        (realizes_of_alg (id : (Fin (2 * m) → ArrayAnswer n C) → Fin (2 * m) → ArrayAnswer n C)
          A₂ (2 * m)).reindex (Sum.inr ∘ s), fun x hx => ?_⟩
      have := hA₂ ⟨x, hx⟩
      simp only [sub_zero] at this
      exact this
    · refine ⟨fun z o => (constAlg (ArrayQuery n) (ArrayAnswer n C)
        ((0 : ℚ), (∅ : Finset (Fin n)), (∅ : Finset (Sym2 (Fin n))))).prob z (2 * m) o,
        realizes_of_alg id _ _, fun x hx => ?_⟩
      exfalso
      apply h
      have hle : ∀ v, (r v : ℕ) ≤ n := fun v => Nat.lt_succ_iff.1 (r v).2
      rw [card_slotsOf hle]
      simp only [← hx]
      rw [WGraph.sum_deg_eq_two_mul, hm x]
  choose P₂ hP₂ hP₂good using h₂
  have hb : Realizes (id : (ArrayQuery n → ArrayAnswer n C) → ArrayQuery n → ArrayAnswer n C)
      (n + 2 * m) (fun z (p : (Fin n → Fin (n + 1)) × (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))))
        => A₁.prob (z ∘ Sum.inl) n p.1 * P₂ p.1 z p.2) :=
    Realizes.bind (O := Fin n → Fin (n + 1)) hr₁ hP₂
  obtain ⟨W, hW, hW', B, hB⟩ := hb
  refine ⟨W, hW, hW', B.postcomp Prod.snd, fun x => ?_⟩
  have h1 : 1 ≤ A₁.prob (arrayRead code (G x) (nb x) ∘ Sum.inl) n fun v => degAnswer (G x) v := by
    have := hA₁ x
    simp only [sub_zero] at this
    exact this
  have h2 := hP₂good (fun v => degAnswer (G x) v) x fun v => rfl
  have h3 := prob_postcomp_ge B Prod.snd (arrayRead code (G x) (nb x)) (n + 2 * m)
    ((fun v => degAnswer (G x) v), canonAnswer (G x))
  have hb := hB (arrayRead code (G x) (nb x)) ((fun v => degAnswer (G x) v), canonAnswer (G x))
  simp only [id] at hb
  rw [hb] at h3
  rw [sub_zero]
  exact (one_le_mul_of_one_le_of_one_le h1 h2).trans h3

end Upper

end QuantumQueryProblems.MinimumCut
