import Mathlib.Basic.Real.Basic
import QuantumQueryProblems.GraphCollision.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Partitioning a bipartite graph into pieces of comparable degrees

[CGKLPZ26, Appendix C: Lemmas C.1–C.2 and Algorithm 13]. Everything here is query-free: it uses
only the known graph.

A **piece** is an exact edge list `E`, with graph `edgeGraph E`. On a side `A`, its vertices of
positive degree (`pieceSide`) have degrees between `d_A/γ` and `d_A`, and `d_A` is attained
(`IsPiece`); the same holds on `B`.

* `exists_partition` (Lemma C.2): the edges of a known bipartite graph with disjoint sides
  `A`, `B` on `n` vertices split into at most `partCount n = 4 (⌊log₂ n⌋ + 1)³` nonempty, pairwise
  disjoint edge lists whose union is the edge set, each a piece with
  `γ = partGamma n = 8 (⌊log₂ n⌋ + 1)²`. Marked volume is then additive over the pieces
  (`markedVol_eq_sum_of_partition`).
* `piece_bounds` (Lemma C.1): a piece `F` with `m` edges, whose sides `pieceSide F A` and
  `pieceSide F B` have sizes `a` and `b`, satisfies `m ≤ a d_A ≤ γ m` (so its degrees on
  `pieceSide F A` lie between `m/(γa)` and `γm/a`), and if its marked volume is at most `ℓ` then
  `|M ∩ pieceSide F A| ≤ a · min(1, γℓ/m)`; the same on `B`. (The bound is about `pieceSide F A`,
  not `A`: marked vertices of `A` isolated in `F` are not counted.) The count bounds are about the
  side labels fixed when the piece is created and the marks, so they stay valid after edge
  deletions, although the degree bounds need not.

Construction (Algorithm 13, adapted from [CDR19, Lemma 11]). While edges remain: group each side
by degree classes `[2^c, 2^{c+1})` in the current graph (`L = ⌊log₂ n⌋ + 1` classes per side);
take a pair of classes with the most edges between them (at least `m/L²`); repeatedly remove from
this edge set a vertex on side `A` of degree below `2^{c_A + 1}/γ` or on side `B` below
`2^{c_B + 1}/γ`; record what is left (at least `m/L² − 4m/γ = m/(2L²)` edges, since a selected side
has at most `m/2^c` vertices) with its maximum degree on each side; delete exactly those edges.
Edges trimmed from a candidate stay in the graph for later pieces. The edge count drops by a factor
`1 − 1/(2L²)` per piece, so there are at most `2L² ln(n²/4) + 1 ≤ 4L³` pieces.

**Constants.** The paper takes `γ = 32 (log n)²` and `O((log n)³)` pieces. Here
`γ = 8 (⌊log₂ n⌋ + 1)²`, which is at most `32 (log₂ n)²` for `n ≥ 2`, and the number of pieces is
at most `4 (⌊log₂ n⌋ + 1)³`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The graph of an edge list** `E`. -/
def edgeGraph (E : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

instance (E : Finset (Sym2 V)) : DecidableRel (edgeGraph E).Adj :=
  fun u v => decidable_of_iff (s(u, v) ∈ E ∧ u ≠ v) (by simp [edgeGraph])

/-- **The degree ratio** `γ = 8 (⌊log₂ n⌋ + 1)²` of the partition. -/
def partGamma (n : ℕ) : ℕ := 8 * (Nat.log 2 n + 1) ^ 2

/-- **The bound on the number of pieces**, `4 (⌊log₂ n⌋ + 1)³`. -/
def partCount (n : ℕ) : ℕ := 4 * (Nat.log 2 n + 1) ^ 3

/-- **The side `A` of a graph `F`**: the vertices of `A` with positive degree in `F`. -/
def pieceSide (F : SimpleGraph V) [DecidableRel F.Adj] (A : Finset V) : Finset V :=
  A.filter fun v => F.degree v ≠ 0

/-- **A piece** with sides `A`, `B`, degree ratio `γ` and degree bounds `d_A`, `d_B`: every vertex
of positive degree on `A` has degree between `d_A/γ` and `d_A`, some vertex of `A` has degree
exactly `d_A`, and the same on `B`. -/
def IsPiece (F : SimpleGraph V) [DecidableRel F.Adj] (A B : Finset V) (γ dA dB : ℕ) : Prop :=
  (∀ v ∈ A, F.degree v ≠ 0 → dA ≤ γ * F.degree v ∧ F.degree v ≤ dA) ∧
  (∀ v ∈ B, F.degree v ≠ 0 → dB ≤ γ * F.degree v ∧ F.degree v ≤ dB) ∧
  (∃ v ∈ A, F.degree v = dA) ∧ ∃ v ∈ B, F.degree v = dB

/-- **[P0]** Degrees as incidences: in a loopless edge list, the degree of `v` is the number of
edges containing `v` (biject `w ↦ s(v, w)`). -/
private theorem pb_pt_degree_eq (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (v : V) :
    (edgeGraph E).degree v = (E.filter (v ∈ ·)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj] at hw
    simp only [mem_filter, Sym2.mem_mk_left, and_true]
    exact hw.1
  · intro w₁ _ w₂ _ h
    exact Sym2.congr_right.mp h
  · intro e he
    rw [mem_filter] at he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he.2
    refine ⟨w, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    have hvw : v ≠ w := fun h => hE _ he.1 (by simp [h])
    simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj]
    exact ⟨he.1, hvw⟩

/-- **[P0']** Degrees on one side: in a loopless edge list between disjoint sides `A`, `B`, the
degrees on `A` sum to the number of edges. -/
private theorem pb_pt_sum_degree (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {A B : Finset V}
    (hAB : Disjoint A B)
    (hbip : ∀ u v, (edgeGraph E).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) :
    ∑ v ∈ A, (edgeGraph E).degree v = E.card := by
  simp_rw [pb_pt_degree_eq E hE, Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.card_filter, Finset.card_eq_one]
  induction e using Sym2.ind with
  | h u w =>
    have huw : u ≠ w := fun h => hE _ he (by simp [h])
    have hadj : (edgeGraph E).Adj u w := by
      simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj]
      exact ⟨he, huw⟩
    rcases hbip u w hadj with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
    · refine ⟨u, ?_⟩
      ext y
      simp only [mem_filter, Sym2.mem_iff, mem_singleton]
      constructor
      · rintro ⟨hy, rfl | rfl⟩
        · rfl
        · exact absurd hwB (Finset.disjoint_left.mp hAB hy)
      · rintro rfl
        exact ⟨huA, Or.inl rfl⟩
    · refine ⟨w, ?_⟩
      ext y
      simp only [mem_filter, Sym2.mem_iff, mem_singleton]
      constructor
      · rintro ⟨hy, rfl | rfl⟩
        · exact absurd huB (Finset.disjoint_left.mp hAB hy)
        · rfl
      · rintro rfl
        exact ⟨hwA, Or.inr rfl⟩

/-- One side of Lemma C.1: if the degrees on `A` sum to `m` and lie between `d/γ` and `d` where
positive, then `m ≤ a d ≤ γ m` and `|A' ∩ M| ≤ a · min(1, γℓ/m)` for `A' = pieceSide F A`. -/
private lemma pb_side (F : SimpleGraph V) [DecidableRel F.Adj] (A : Finset V) (γ d m : ℕ)
    (x : V → Bool) (ℓ : ℝ) (hsum : ∑ v ∈ A, F.degree v = m)
    (hd : ∀ v ∈ A, F.degree v ≠ 0 → d ≤ γ * F.degree v ∧ F.degree v ≤ d)
    (hℓ : (markedVol F univ x : ℝ) ≤ ℓ) :
    ((m : ℝ) ≤ (pieceSide F A).card * d ∧ (d : ℝ) * (pieceSide F A).card ≤ γ * m) ∧
    ((pieceSide F A ∩ marked x).card : ℝ) ≤ (pieceSide F A).card * min 1 (γ * ℓ / m) := by
  set A' := pieceSide F A with hA'
  have hsum' : ∑ v ∈ A', F.degree v = m := by
    rw [hA', pieceSide, Finset.sum_filter_ne_zero, hsum]
  have hmemA' : ∀ v ∈ A', v ∈ A ∧ F.degree v ≠ 0 := fun v hv => by
    rw [hA', pieceSide, mem_filter] at hv
    exact hv
  have h1 : m ≤ A'.card * d := by
    rw [← hsum', ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun v hv =>
      (hd v (hmemA' v hv).1 (hmemA' v hv).2).2
  have h2 : d * A'.card ≤ γ * m := by
    rw [← hsum', Finset.mul_sum, mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun v hv =>
      (hd v (hmemA' v hv).1 (hmemA' v hv).2).1
  have h3 : (A' ∩ marked x).card * d ≤ γ * markedVol F univ x := by
    calc (A' ∩ marked x).card * d ≤ ∑ v ∈ A' ∩ marked x, γ * F.degree v := by
          rw [← smul_eq_mul]
          refine Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_
          have hv' := hmemA' v (mem_inter.mp hv).1
          exact (hd v hv'.1 hv'.2).1
      _ = γ * ∑ v ∈ A' ∩ marked x, F.degree v := by rw [Finset.mul_sum]
      _ ≤ γ * markedVol F univ x := by
          refine Nat.mul_le_mul_left _ ?_
          exact Finset.sum_le_sum_of_subset (inter_subset_inter_right (subset_univ _))
  have h4 : (A' ∩ marked x).card ≤ A'.card := card_le_card inter_subset_left
  refine ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, ?_⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hA'0 : A' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [hm, Finset.sum_eq_zero_iff] at hsum'
      exact (hmemA' v hv).2 (hsum' v hv)
    simp [hA'0]
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    refine le_min (by rw [mul_one]; exact_mod_cast h4) ?_
    rw [← mul_div_assoc, le_div_iff₀ hmR]
    have h1R : (m : ℝ) ≤ A'.card * d := by exact_mod_cast h1
    have h3R : ((A' ∩ marked x).card : ℝ) * d ≤ γ * markedVol F univ x := by exact_mod_cast h3
    have hc : (0 : ℝ) ≤ (A' ∩ marked x).card := Nat.cast_nonneg _
    have ha : (0 : ℝ) ≤ A'.card := Nat.cast_nonneg _
    have hγ : (0 : ℝ) ≤ γ := Nat.cast_nonneg _
    calc ((A' ∩ marked x).card : ℝ) * m ≤ (A' ∩ marked x).card * (A'.card * d) :=
          mul_le_mul_of_nonneg_left h1R hc
      _ = A'.card * ((A' ∩ marked x).card * d) := by rw [mul_left_comm]
      _ ≤ A'.card * (γ * markedVol F univ x) := mul_le_mul_of_nonneg_left h3R ha
      _ ≤ A'.card * (γ * ℓ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓ hγ) ha

/-- **Marked counts in a piece** [CGKLPZ26, Lemma C.1]. -/
private theorem pb_piece_bounds {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) {A B : Finset V}
    (hAB : Disjoint A B) (hbip : ∀ u v, (edgeGraph E).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {γ dA dB : ℕ}
    (hP : IsPiece (edgeGraph E) A B γ dA dB) (x : V → Bool) {ℓ : ℝ}
    (hℓ : (markedVol (edgeGraph E) univ x : ℝ) ≤ ℓ) :
    ((E.card : ℝ) ≤ (pieceSide (edgeGraph E) A).card * dA ∧
      (dA : ℝ) * (pieceSide (edgeGraph E) A).card ≤ γ * E.card) ∧
    ((E.card : ℝ) ≤ (pieceSide (edgeGraph E) B).card * dB ∧
      (dB : ℝ) * (pieceSide (edgeGraph E) B).card ≤ γ * E.card) ∧
    (((pieceSide (edgeGraph E) A ∩ marked x).card : ℝ) ≤
      (pieceSide (edgeGraph E) A).card * min 1 (γ * ℓ / E.card)) ∧
    ((pieceSide (edgeGraph E) B ∩ marked x).card : ℝ) ≤
      (pieceSide (edgeGraph E) B).card * min 1 (γ * ℓ / E.card) := by
  obtain ⟨hdA, hdB, -, -⟩ := hP
  have hA := pb_side (edgeGraph E) A γ dA E.card x ℓ (pb_pt_sum_degree E hE hAB hbip) hdA hℓ
  have hB := pb_side (edgeGraph E) B γ dB E.card x ℓ
    (pb_pt_sum_degree E hE hAB.symm fun u v h => (hbip u v h).symm) hdB hℓ
  exact ⟨hA.1, hB.1, hA.2, hB.2⟩

/-- **Degrees as incidences**: in a loopless edge list, the degree of `v` is the
number of edges containing `v`. -/
private theorem pt_degree_eq (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (v : V) :
    (edgeGraph E).degree v = (E.filter (v ∈ ·)).card := by
  exact pb_pt_degree_eq E hE v

/-- **Degrees on one side**: in a loopless edge list between disjoint sides `A`,
`B`, every edge has exactly one endpoint in `A`, so the degrees on `A` sum to the number of edges.
-/
private theorem pt_sum_degree (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {A B : Finset V}
    (hAB : Disjoint A B)
    (hbip : ∀ u v, (edgeGraph E).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) :
    ∑ v ∈ A, (edgeGraph E).degree v = E.card := by
  exact pb_pt_sum_degree E hE hAB hbip

/-- Degrees are monotone in a loopless edge list: a sublist has smaller degrees. -/
private lemma tr_deg_mono {C D : Finset (Sym2 V)} (hD : D ⊆ C) (hC : ∀ e ∈ C, ¬ e.IsDiag)
    (w : V) : (edgeGraph D).degree w ≤ (edgeGraph C).degree w := by
  rw [pt_degree_eq D (fun e he => hC e (hD he)), pt_degree_eq C hC]
  exact card_le_card (filter_subset_filter _ hD)

private theorem tr_pt_trim (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, ¬ e.IsDiag) (θ : V → ℕ) :
    ∃ K ⊆ C, (∀ v, (edgeGraph K).degree v ≠ 0 → θ v ≤ (edgeGraph K).degree v) ∧
      C.card ≤ K.card + ∑ v ∈ univ.filter (fun v => (edgeGraph C).degree v ≠ 0), (θ v - 1) := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
  by_cases hall : ∀ v, (edgeGraph C).degree v ≠ 0 → θ v ≤ (edgeGraph C).degree v
  · exact ⟨C, subset_rfl, hall, by omega⟩
  · push Not at hall
    obtain ⟨v, hv0, hvlt⟩ := hall
    set C' := C.filter (v ∉ ·)
    have hsub : C' ⊆ C := filter_subset _ _
    have hC'l : ∀ e ∈ C', ¬ e.IsDiag := fun e he => hC e (hsub he)
    have hsplit : C.card = C'.card + (edgeGraph C).degree v := by
      rw [pt_degree_eq C hC, add_comm]
      exact (card_filter_add_card_filter_not _).symm
    have hlt : C'.card < n := by omega
    obtain ⟨K, hKC', hK, hcard⟩ := ih _ hlt C' hC'l rfl
    refine ⟨K, hKC'.trans hsub, hK, ?_⟩
    have hpos : univ.filter (fun w => (edgeGraph C').degree w ≠ 0) ⊆
        (univ.filter (fun w => (edgeGraph C).degree w ≠ 0)).erase v := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hw ⊢
      refine ⟨?_, ?_⟩
      · rintro rfl
        apply hw
        rw [pt_degree_eq C' hC'l, card_eq_zero, filter_eq_empty_iff]
        intro e he
        exact (mem_filter.1 he).2
      · exact fun h => hw (Nat.eq_zero_of_le_zero (h ▸ tr_deg_mono hsub hC w))
    have hvmem : v ∈ univ.filter (fun w => (edgeGraph C).degree w ≠ 0) := by simp [hv0]
    have h1 := sum_le_sum_of_subset (f := fun w => θ w - 1) hpos
    have h2 := sum_erase_add _ (fun w => θ w - 1) hvmem
    omega

/-- **Peeling** (the trimming step of Algorithm 13): repeatedly deleting all edges
at a vertex whose positive degree is below its threshold `θ v` leaves `K ⊆ C` in which every vertex
of positive degree meets its threshold; each peeled vertex has positive degree in `C` and loses at
most `θ v − 1` edges. -/
private theorem pt_trim (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, ¬ e.IsDiag) (θ : V → ℕ) :
    ∃ K ⊆ C, (∀ v, (edgeGraph K).degree v ≠ 0 → θ v ≤ (edgeGraph K).degree v) ∧
      C.card ≤ K.card + ∑ v ∈ univ.filter (fun v => (edgeGraph C).degree v ≠ 0), (θ v - 1) := by
  exact tr_pt_trim C hC θ

/-- The rounded-up quotient `t = ⌈x/γ⌉ = (x + γ - 1)/γ` satisfies `x ≤ γ t` and
`γ (t - 1) ≤ x`. -/
private lemma st_ceil (x γ : ℕ) (hγ : 0 < γ) :
    x ≤ γ * ((x + γ - 1) / γ) ∧ γ * ((x + γ - 1) / γ - 1) ≤ x := by
  have h1 := Nat.mul_div_le (x + γ - 1) γ
  have h2 := Nat.lt_mul_div_succ (x + γ - 1) hγ
  rw [mul_add, mul_one] at h2
  rw [Nat.mul_sub_one]
  constructor <;> omega

/-- In a loopless edge list, a vertex has positive degree iff it lies in some edge. -/
private lemma st_deg_ne_zero (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (v : V) :
    (edgeGraph E).degree v ≠ 0 ↔ ∃ e ∈ E, v ∈ e := by
  rw [pt_degree_eq E hE v, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
  simp [Finset.Nonempty]

/-- **Candidate edges** for the class pair `(c₁, c₂)`: the edges `s(a, b)` with `a ∈ A` of class
`c₁` and `b ∈ B` of class `c₂`. -/
private def st_cand (E₀ : Finset (Sym2 V)) (A B : Finset V) (cls : V → ℕ) (c₁ c₂ : ℕ) :
    Finset (Sym2 V) :=
  E₀.filter fun e => ∃ a ∈ A, ∃ b ∈ B, e = s(a, b) ∧ cls a = c₁ ∧ cls b = c₂

/-- Membership in the candidate set. -/
private lemma st_mem_cand {E₀ : Finset (Sym2 V)} {A B : Finset V} {cls : V → ℕ} {c₁ c₂ : ℕ}
    {e : Sym2 V} :
    e ∈ st_cand E₀ A B cls c₁ c₂ ↔
      e ∈ E₀ ∧ ∃ a ∈ A, ∃ b ∈ B, e = s(a, b) ∧ cls a = c₁ ∧ cls b = c₂ := by
  simp [st_cand]

/-- An endpoint of a candidate edge has the class of its side. -/
private lemma st_cls_of_mem {E₀ : Finset (Sym2 V)} {A B : Finset V} (hAB : Disjoint A B)
    {cls : V → ℕ} {c₁ c₂ : ℕ} {e : Sym2 V} (he : e ∈ st_cand E₀ A B cls c₁ c₂) {v : V}
    (hv : v ∈ e) : (v ∈ A → cls v = c₁) ∧ (v ∈ B → cls v = c₂) := by
  obtain ⟨-, a, ha, b, hb, rfl, h1, h2⟩ := st_mem_cand.1 he
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact ⟨fun _ => h1, fun hvB => absurd hvB (disjoint_left.1 hAB ha)⟩
  · exact ⟨fun hvA => absurd hb (disjoint_left.1 hAB hvA), fun _ => h2⟩

/-- Every edge of a loopless bipartite edge list is a candidate edge for some pair of classes
below `L`. -/
private lemma st_cover {E₀ : Finset (Sym2 V)} (hE₀ : ∀ e ∈ E₀, ¬ e.IsDiag) {A B : Finset V}
    (hbip : ∀ u v, (edgeGraph E₀).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {cls : V → ℕ} {L : ℕ} (hcls : ∀ v, cls v < L) :
    ∀ e ∈ E₀, ∃ c₁ < L, ∃ c₂ < L, e ∈ st_cand E₀ A B cls c₁ c₂ := by
  intro e he
  induction e using Sym2.ind with
  | _ u w =>
    have huw : u ≠ w := fun h => hE₀ _ he (by simp [h])
    have hadj : (edgeGraph E₀).Adj u w := by simp [edgeGraph, he, huw]
    rcases hbip u w hadj with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact ⟨cls u, hcls u, cls w, hcls w, st_mem_cand.2 ⟨he, u, hu, w, hw, rfl, rfl, rfl⟩⟩
    · exact ⟨cls w, hcls w, cls u, hcls u,
        st_mem_cand.2 ⟨he, w, hw, u, hu, Sym2.eq_swap, rfl, rfl⟩⟩

/-- **Pigeonhole over class pairs**: if every edge is in some `C c₁ c₂` with `c₁, c₂ < L`, then
some pair has `|E₀| ≤ L² |C c₁ c₂|`. -/
private lemma st_pigeon (E₀ : Finset (Sym2 V)) (C : ℕ → ℕ → Finset (Sym2 V)) (L : ℕ)
    (hL : 0 < L) (hcov : ∀ e ∈ E₀, ∃ c₁ < L, ∃ c₂ < L, e ∈ C c₁ c₂) :
    ∃ c₁ c₂, E₀.card ≤ L ^ 2 * (C c₁ c₂).card := by
  set P := range L ×ˢ range L
  have hsub : E₀ ⊆ P.biUnion fun p => C p.1 p.2 := by
    intro e he
    obtain ⟨c₁, h₁, c₂, h₂, hc⟩ := hcov e he
    exact mem_biUnion.2 ⟨(c₁, c₂), by simp [P, h₁, h₂], hc⟩
  have hsum : E₀.card ≤ ∑ p ∈ P, (C p.1 p.2).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hP : P.Nonempty := ⟨(0, 0), by simp [P, hL]⟩
  have hle : ∑ _p ∈ P, E₀.card ≤ ∑ p ∈ P, L ^ 2 * (C p.1 p.2).card := by
    rw [sum_const, ← mul_sum, smul_eq_mul, card_product, card_range, ← sq]
    exact Nat.mul_le_mul_left _ hsum
  obtain ⟨p, -, hp⟩ := exists_le_of_sum_le hP hle
  exact ⟨p.1, p.2, hp⟩

/-- **Trimming bound** (summand-wise): if `γ (θ v - 1) ≤ 2^{cls v + 1}` and `2^{cls v} ≤ d v` on
`S`, then `γ ∑_S (θ v - 1) ≤ 2 ∑_S d v`. -/
private lemma st_trim_sum (S : Finset V) (θ d cls : V → ℕ) (γ : ℕ)
    (hθ : ∀ v ∈ S, γ * (θ v - 1) ≤ 2 ^ (cls v + 1)) (hpow : ∀ v ∈ S, 2 ^ cls v ≤ d v) :
    γ * ∑ v ∈ S, (θ v - 1) ≤ 2 * ∑ v ∈ S, d v := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun v hv => (hθ v hv).trans ?_
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ (hpow v hv)

/-- **One side of the piece**: with `d = max_S dK`, every vertex of `S` of positive degree `dK v`
has `d ≤ γ dK v` and `dK v ≤ d`, provided all such vertices share the class `c`, degrees `dK`
lie below `2^{c+1}`, and positive degrees are at least `2^{c+1}/γ`. -/
private lemma st_side (S : Finset V) (hS : S.Nonempty) (dK dD cls : V → ℕ) (γ c : ℕ)
    (hle : ∀ v, dK v ≤ dD v) (hlt : ∀ v, dD v < 2 ^ (cls v + 1))
    (hcls : ∀ v ∈ S, dK v ≠ 0 → cls v = c)
    (hθ : ∀ v, dK v ≠ 0 → 2 ^ (cls v + 1) ≤ γ * dK v) :
    ∃ d, (∀ v ∈ S, dK v ≠ 0 → d ≤ γ * dK v ∧ dK v ≤ d) ∧ ∃ v ∈ S, dK v = d := by
  obtain ⟨u, hu, hmax⟩ := exists_max_image S dK hS
  refine ⟨dK u, fun v hv hv0 => ⟨?_, hmax v hv⟩, u, hu, rfl⟩
  by_cases hu0 : dK u = 0
  · rw [hu0]
    exact Nat.zero_le _
  · have h1 := hlt u
    have h2 := hθ v hv0
    rw [hcls u hu hu0] at h1
    rw [hcls v hv hv0] at h2
    exact ((hle u).trans h1.le).trans h2

/-- **[P2]** One round of Algorithm 13. -/
private theorem st_pt_step (E₀ : Finset (Sym2 V)) (hE₀ : ∀ e ∈ E₀, ¬ e.IsDiag) {A B : Finset V}
    (hAB : Disjoint A B)
    (hbip : ∀ u v, (edgeGraph E₀).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) (hne : E₀.Nonempty) :
    ∃ (F : Finset (Sym2 V)) (dA dB : ℕ), F ⊆ E₀ ∧ F.Nonempty ∧
      E₀.card ≤ 2 * (Nat.log 2 (Fintype.card V) + 1) ^ 2 * F.card ∧
      IsPiece (edgeGraph F) A B (partGamma (Fintype.card V)) dA dB := by
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (Fintype.card V) + 1 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = partGamma (Fintype.card V) := ⟨_, rfl⟩
  rw [← hL, ← hγ]
  have hγL : γ = 8 * L ^ 2 := by rw [hγ, hL, partGamma]
  have hγpos : 0 < γ := by rw [hγL, hL]; exact Nat.mul_pos (by norm_num) (pow_pos (by omega) 2)
  obtain ⟨cls, hcls⟩ : ∃ cls : V → ℕ, ∀ v, cls v = Nat.log 2 ((edgeGraph E₀).degree v) :=
    ⟨_, fun _ => rfl⟩
  have hclsL : ∀ v, cls v < L := fun v => by
    rw [hcls, hL]
    exact Nat.lt_succ_of_le (Nat.log_mono_right (SimpleGraph.degree_lt_card_verts v).le)
  have hlt : ∀ v, (edgeGraph E₀).degree v < 2 ^ (cls v + 1) := fun v => by
    rw [hcls]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hpow : ∀ v, (edgeGraph E₀).degree v ≠ 0 → 2 ^ cls v ≤ (edgeGraph E₀).degree v :=
    fun v hv => by
      rw [hcls]
      exact Nat.pow_log_le_self 2 hv
  obtain ⟨c₁, c₂, hpig⟩ := st_pigeon E₀ (st_cand E₀ A B cls) L (by omega)
    (st_cover hE₀ hbip hclsL)
  obtain ⟨C, hCdef⟩ : ∃ C, C = st_cand E₀ A B cls c₁ c₂ := ⟨_, rfl⟩
  rw [← hCdef] at hpig
  have hCE : C ⊆ E₀ := hCdef ▸ filter_subset _ _
  have hC : ∀ e ∈ C, ¬ e.IsDiag := fun e he => hE₀ e (hCE he)
  obtain ⟨θ, hθdef⟩ : ∃ θ : V → ℕ, ∀ v, θ v = (2 ^ (cls v + 1) + γ - 1) / γ := ⟨_, fun _ => rfl⟩
  obtain ⟨K, hKC, hK, htrim⟩ := pt_trim C hC θ
  have hKE : K ⊆ E₀ := hKC.trans hCE
  have hKl : ∀ e ∈ K, ¬ e.IsDiag := fun e he => hE₀ e (hKE he)
  -- the trimming bound
  have hsupp : ∀ v, (edgeGraph E₀).degree v ≠ 0 → v ∈ A ∪ B := by
    intro v hv
    obtain ⟨w, hw⟩ := (SimpleGraph.degree_pos_iff_exists_adj _ v).1 (Nat.pos_of_ne_zero hv)
    rcases hbip v w hw with ⟨h, -⟩ | ⟨h, -⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  have hAsum := pt_sum_degree E₀ hE₀ hAB hbip
  have hBsum := pt_sum_degree E₀ hE₀ hAB.symm (fun u v h => (hbip u v h).symm)
  have hSD : ∀ v ∈ univ.filter (fun v => (edgeGraph C).degree v ≠ 0),
      (edgeGraph E₀).degree v ≠ 0 := by
    intro v hv
    have h1 := (mem_filter.1 hv).2
    have h2 := tr_deg_mono hCE hE₀ v
    omega
  have hs : γ * ∑ v ∈ univ.filter (fun v => (edgeGraph C).degree v ≠ 0), (θ v - 1) ≤
      4 * E₀.card := by
    refine (st_trim_sum _ θ (fun v => (edgeGraph E₀).degree v) cls γ
      (fun v _ => by rw [hθdef]; exact (st_ceil _ γ hγpos).2)
      (fun v hv => hpow v (hSD v hv))).trans ?_
    have h : ∑ v ∈ univ.filter (fun v => (edgeGraph C).degree v ≠ 0), (edgeGraph E₀).degree v ≤
        ∑ v ∈ A ∪ B, (edgeGraph E₀).degree v :=
      sum_le_sum_of_ne_zero fun v _ hv => hsupp v hv
    rw [sum_union hAB] at h
    omega
  have hbound : E₀.card ≤ 2 * L ^ 2 * K.card := by
    have h1 : L ^ 2 * C.card ≤ L ^ 2 * K.card +
        L ^ 2 * ∑ v ∈ univ.filter (fun v => (edgeGraph C).degree v ≠ 0), (θ v - 1) := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ htrim
    rw [hγL, mul_assoc] at hs
    rw [mul_assoc]
    generalize L ^ 2 * ∑ v ∈ univ.filter (fun v => (edgeGraph C).degree v ≠ 0), (θ v - 1) = s
      at hs h1
    generalize L ^ 2 * K.card = k at h1 ⊢
    omega
  -- the piece
  have hKne : K.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [card_empty, mul_zero] at hbound
    exact (card_pos.2 hne).ne' (Nat.le_zero.1 hbound)
  subst hCdef
  have hside : ∀ v, (edgeGraph K).degree v ≠ 0 → ∃ e ∈ st_cand E₀ A B cls c₁ c₂, v ∈ e :=
    fun v hv => by
      obtain ⟨e, he, hve⟩ := (st_deg_ne_zero K hKl v).1 hv
      exact ⟨e, hKC he, hve⟩
  obtain ⟨e₀, he₀⟩ := hKne
  obtain ⟨-, a₀, ha₀, b₀, hb₀, -, -, -⟩ := st_mem_cand.1 (hKC he₀)
  have hθK : ∀ v, (edgeGraph K).degree v ≠ 0 →
      2 ^ (cls v + 1) ≤ γ * (edgeGraph K).degree v := fun v hv =>
    (st_ceil _ γ hγpos).1.trans (Nat.mul_le_mul_left _ ((hθdef v).symm.trans_le (hK v hv)))
  have hle : ∀ v, (edgeGraph K).degree v ≤ (edgeGraph E₀).degree v := tr_deg_mono hKE hE₀
  obtain ⟨dA, hA1, hA2⟩ := st_side A ⟨a₀, ha₀⟩ (fun v => (edgeGraph K).degree v)
    (fun v => (edgeGraph E₀).degree v) cls γ c₁ hle hlt
    (fun v hv hv0 => by
      obtain ⟨e, he, hve⟩ := hside v hv0
      exact (st_cls_of_mem hAB he hve).1 hv)
    hθK
  obtain ⟨dB, hB1, hB2⟩ := st_side B ⟨b₀, hb₀⟩ (fun v => (edgeGraph K).degree v)
    (fun v => (edgeGraph E₀).degree v) cls γ c₂ hle hlt
    (fun v hv hv0 => by
      obtain ⟨e, he, hve⟩ := hside v hv0
      exact (st_cls_of_mem hAB he hve).2 hv)
    hθK
  exact ⟨K, dA, dB, hKE, ⟨e₀, he₀⟩, hbound, hA1, hB1, hA2, hB2⟩

/-- **One piece** (one round of Algorithm 13): a nonempty loopless edge list between
disjoint sides contains a nonempty piece `F` with at least a `1/(2L²)` fraction of its edges,
`L = ⌊log₂ n⌋ + 1`. -/
private theorem pt_step (E₀ : Finset (Sym2 V)) (hE₀ : ∀ e ∈ E₀, ¬ e.IsDiag) {A B : Finset V}
    (hAB : Disjoint A B)
    (hbip : ∀ u v, (edgeGraph E₀).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) (hne : E₀.Nonempty) :
    ∃ (F : Finset (Sym2 V)) (dA dB : ℕ), F ⊆ E₀ ∧ F.Nonempty ∧
      E₀.card ≤ 2 * (Nat.log 2 (Fintype.card V) + 1) ^ 2 * F.card ∧
      IsPiece (edgeGraph F) A B (partGamma (Fintype.card V)) dA dB := by
  exact st_pt_step E₀ hE₀ hAB hbip hne

/-- **One step of the potential**: if a piece of `f ≥ 1` edges with `m₁ + f ≤ N f` is removed
from `m₁ + f` edges and the remaining `m₁` edges need `j` more pieces with
`N^(j-1) ≤ (N-1)^(j-1) m₁` (or `j = 0`), then the same holds for `j + 1` pieces and `m₁ + f`. -/
private lemma rc_inv_step {N m₁ f j : ℕ} (hf1 : 1 ≤ f) (hf : m₁ + f ≤ N * f)
    (h : N ^ (j - 1) ≤ (N - 1) ^ (j - 1) * m₁ ∨ j = 0) :
    N ^ (j + 1 - 1) ≤ (N - 1) ^ (j + 1 - 1) * (m₁ + f) ∨ j + 1 = 0 := by
  left
  rw [Nat.add_sub_cancel]
  rcases j with _ | i
  · simp only [pow_zero, one_mul]
    omega
  · have hi : N ^ i ≤ (N - 1) ^ i * m₁ := by
      rcases h with h | h
      · simpa using h
      · omega
    have key : N * m₁ ≤ (N - 1) * (m₁ + f) := by
      have e1 : N * (m₁ + f) = N * m₁ + N * f := mul_add N m₁ f
      have e2 : (N - 1) * (m₁ + f) = N * (m₁ + f) - (m₁ + f) := Nat.sub_one_mul N (m₁ + f)
      omega
    calc N ^ (i + 1) = N ^ i * N := pow_succ N i
      _ ≤ (N - 1) ^ i * m₁ * N := Nat.mul_le_mul_right N hi
      _ = (N - 1) ^ i * (N * m₁) := by rw [mul_assoc, mul_comm m₁]
      _ ≤ (N - 1) ^ i * ((N - 1) * (m₁ + f)) := Nat.mul_le_mul_left _ key
      _ = (N - 1) ^ (i + 1) * (m₁ + f) := by rw [pow_succ, mul_assoc]

/-- **Bernoulli's inequality** for `b / a = 1 / a`, times `a ^ (n+1)`. -/
private lemma rc_bern_aux (a : ℕ) :
    ∀ n : ℕ, a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := Nat.mul_le_mul_right (a + 1) (rc_bern_aux a n)
    rw [← pow_succ] at ih
    have e1 : (a ^ (n + 1) + (n + 1) * a ^ n) * (a + 1) =
        a ^ (n + 1 + 1) + a ^ (n + 1) + ((n + 1) * a ^ (n + 1) + (n + 1) * a ^ n) := by
      simp only [add_mul, mul_add, mul_one, mul_assoc, ← pow_succ]
      omega
    have e2 : (n + 1 + 1) * a ^ (n + 1) = (n + 1) * a ^ (n + 1) + a ^ (n + 1) :=
      Nat.succ_mul _ _
    omega

/-- **Bernoulli's inequality** in the form `2 (N-1)^N ≤ N^N` (for `N ≥ 1`). -/
private lemma rc_bernoulli {N : ℕ} (hN : 1 ≤ N) : 2 * (N - 1) ^ N ≤ N ^ N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hb := rc_bern_aux k k
  simp only [Nat.add_sub_cancel]
  have h1 : k ^ (k + 1) ≤ (k + 1) * k ^ k := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_succ k)
  omega

/-- **The count bound**: if `N ≥ 2`, `m < 2^s` and `N^t ≤ (N-1)^t m`, then `t < N s`. -/
private lemma rc_count_gen {N s m t : ℕ} (hN : 2 ≤ N) (hm : m < 2 ^ s)
    (h : N ^ t ≤ (N - 1) ^ t * m) : t < N * s := by
  by_contra ht
  have ht' : N * s ≤ t := by omega
  have h2 : 2 ^ s * (N - 1) ^ (N * s) ≤ N ^ (N * s) := by
    have := Nat.pow_le_pow_left (rc_bernoulli (N := N) (by omega)) s
    rwa [mul_pow, ← pow_mul, ← pow_mul] at this
  have h3 : 2 ^ s * (N - 1) ^ t ≤ N ^ t := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht'
    rw [pow_add, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul h2 (Nat.pow_le_pow_left (Nat.sub_le N 1) r)
  have hpos : 0 < (N - 1) ^ t := pow_pos (by omega) t
  have h4 : (N - 1) ^ t * m < 2 ^ s * (N - 1) ^ t := by
    rw [mul_comm (2 ^ s)]
    exact (Nat.mul_lt_mul_left hpos).mpr hm
  omega

/-- **Monotonicity of `edgeGraph`**: a sub-list has fewer adjacencies. -/
private lemma rc_adj_mono {E E' : Finset (Sym2 V)} (h : E ⊆ E') {u v : V}
    (huv : (edgeGraph E).Adj u v) : (edgeGraph E').Adj u v := by
  simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj] at huv ⊢
  exact ⟨h huv.1, huv.2⟩

/-- **The recursion** (Algorithm 13 on a loopless edge list `E₀` with `m` edges): `E₀` is the
exact disjoint union of `j` nonempty pieces, where `N^(j-1) ≤ (N-1)^(j-1) m` (or `j = 0`) for
`N = 2 L²`. -/
private lemma rc_gen {A B : Finset V} (hAB : Disjoint A B) (m : ℕ) :
    ∀ E₀ : Finset (Sym2 V), E₀.card = m → (∀ e ∈ E₀, ¬ e.IsDiag) →
    (∀ u v, (edgeGraph E₀).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) →
    ∃ (j : ℕ) (E : Fin j → Finset (Sym2 V)) (dA dB : Fin j → ℕ),
      ((2 * (Nat.log 2 (Fintype.card V) + 1) ^ 2) ^ (j - 1) ≤
        (2 * (Nat.log 2 (Fintype.card V) + 1) ^ 2 - 1) ^ (j - 1) * m ∨ j = 0) ∧
      (∀ k, (E k).Nonempty) ∧
      Pairwise (fun k l => Disjoint (E k) (E l)) ∧
      univ.biUnion E = E₀ ∧
      ∀ k, IsPiece (edgeGraph (E k)) A B (partGamma (Fintype.card V)) (dA k) (dB k) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro E₀ hm hE₀ hbip
  rcases E₀.eq_empty_or_nonempty with h | hne
  · subst h
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Or.inr rfl, fun k => k.elim0, fun k => k.elim0,
      by simp, fun k => k.elim0⟩
  obtain ⟨F, dA, dB, hFE, hFne, hcard, hP⟩ := pt_step E₀ hE₀ hAB hbip hne
  have hc : (E₀ \ F).card + F.card = m := by rw [card_sdiff_add_card_eq_card hFE, hm]
  have hlt : (E₀ \ F).card < m := by have := hFne.card_pos; omega
  obtain ⟨j, E, dA', dB', hj, hne', hdisj, hU, hP'⟩ := ih _ hlt (E₀ \ F) rfl
    (fun e he => hE₀ e (sdiff_subset he)) (fun u v h => hbip u v (rc_adj_mono sdiff_subset h))
  have hsub : ∀ i, E i ⊆ E₀ \ F := fun i => hU ▸ subset_biUnion_of_mem E (mem_univ i)
  refine ⟨j + 1, (Fin.cons F E : Fin (j + 1) → Finset (Sym2 V)),
    (Fin.cons dA dA' : Fin (j + 1) → ℕ), (Fin.cons dB dB' : Fin (j + 1) → ℕ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hc]
    exact rc_inv_step hFne.card_pos (by rw [hc, ← hm]; exact hcard) hj
  · intro k
    cases k using Fin.cases with
    | zero => simpa using hFne
    | succ i => simpa using hne' i
  · intro k l hkl
    cases k using Fin.cases with
    | zero =>
      cases l using Fin.cases with
      | zero => exact absurd rfl hkl
      | succ i => simpa using disjoint_sdiff.mono_right (hsub i)
    | succ i =>
      cases l using Fin.cases with
      | zero => simpa using (disjoint_sdiff.mono_right (hsub i)).symm
      | succ i' => simpa using hdisj (fun h => hkl (congrArg Fin.succ h))
  · ext e
    have hU' : (∃ i, e ∈ E i) ↔ e ∈ E₀ \ F := by rw [← hU]; simp
    simp only [mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ, Fin.cons_zero,
      Fin.cons_succ, hU', mem_sdiff]
    constructor
    · rintro (h | h)
      · exact hFE h
      · exact h.1
    · intro h
      by_cases hF : e ∈ F
      · exact Or.inl hF
      · exact Or.inr ⟨h, hF⟩
  · intro k
    cases k using Fin.cases with
    | zero => simpa using hP
    | succ i => simpa using hP' i

/-- **Few edges**: a graph on `n` vertices has fewer than `2^(2L)` edges, `L = ⌊log₂ n⌋ + 1`. -/
private lemma rc_card_lt (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card < 2 ^ (2 * (Nat.log 2 (Fintype.card V) + 1)) := by
  have h1 := G.card_edgeFinset_le_card_choose_two
  rw [Nat.choose_two_right] at h1
  have h2 : Fintype.card V * (Fintype.card V - 1) / 2 ≤ Fintype.card V * Fintype.card V :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h3 := Nat.mul_self_lt_mul_self (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2)
    (Fintype.card V))
  rw [Nat.succ_eq_add_one, ← pow_add, ← two_mul] at h3
  omega

/-- **The exact partition** [CGKLPZ26, Lemma C.2 and Algorithm 13]: the edge set of a known
bipartite graph with disjoint sides `A`, `B` on `n` vertices is the disjoint union of at most
`partCount n` nonempty edge lists, each a piece with degree ratio `partGamma n`. -/
private theorem rc_exists_partition (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) :
    ∃ (j : ℕ) (E : Fin j → Finset (Sym2 V)) (dA dB : Fin j → ℕ),
      j ≤ partCount (Fintype.card V) ∧
      (∀ k, (E k).Nonempty) ∧
      Pairwise (fun k l => Disjoint (E k) (E l)) ∧
      univ.biUnion E = G.edgeFinset ∧
      ∀ k, IsPiece (edgeGraph (E k)) A B (partGamma (Fintype.card V)) (dA k) (dB k) := by
  obtain ⟨j, E, dA, dB, hj, h1, h2, h3, h4⟩ := rc_gen hAB _ G.edgeFinset rfl
    (fun e he => G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
    (fun u v h => hbip u v (by simpa [edgeGraph] using h))
  refine ⟨j, E, dA, dB, ?_, h1, h2, h3, h4⟩
  set L := Nat.log 2 (Fintype.card V) + 1 with hL
  have hN : 2 * L ^ 2 * (2 * L) = partCount (Fintype.card V) := by
    rw [partCount, ← hL, pow_succ L 2, Nat.mul_mul_mul_comm]
  rcases hj with hj | hj
  · have := rc_count_gen (s := 2 * L) (by
      have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega) (rc_card_lt G) hj
    rw [hN] at this
    omega
  · omega

/-- **The exact partition** [CGKLPZ26, Lemma C.2 and Algorithm 13]: the edge set of a known
bipartite graph with disjoint sides `A`, `B` on `n` vertices is the disjoint union of at most
`partCount n` nonempty edge lists, each a piece with degree ratio `partGamma n`. -/
theorem exists_partition (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) :
    ∃ (j : ℕ) (E : Fin j → Finset (Sym2 V)) (dA dB : Fin j → ℕ),
      j ≤ partCount (Fintype.card V) ∧
      (∀ k, (E k).Nonempty) ∧
      Pairwise (fun k l => Disjoint (E k) (E l)) ∧
      univ.biUnion E = G.edgeFinset ∧
      ∀ k, IsPiece (edgeGraph (E k)) A B (partGamma (Fintype.card V)) (dA k) (dB k) := by
  exact rc_exists_partition G A B hAB hbip

/-- **Marked counts in a piece** [CGKLPZ26, Lemma C.1]: a piece with `m` edges (an edge list with
no loops) between disjoint sides `A`, `B`, with side sizes `a = |pieceSide F A|` and
`b = |pieceSide F B|`, satisfies `m ≤ a d_A ≤ γ m` and `m ≤ b d_B ≤ γ m`; if its marked volume is
at most `ℓ`, then `|M ∩ pieceSide F A| ≤ a · min(1, γℓ/m)` and
`|M ∩ pieceSide F B| ≤ b · min(1, γℓ/m)`, where `F = edgeGraph E`. -/
theorem piece_bounds {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) {A B : Finset V}
    (hAB : Disjoint A B) (hbip : ∀ u v, (edgeGraph E).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {γ dA dB : ℕ}
    (hP : IsPiece (edgeGraph E) A B γ dA dB) (x : V → Bool) {ℓ : ℝ}
    (hℓ : (markedVol (edgeGraph E) univ x : ℝ) ≤ ℓ) :
    ((E.card : ℝ) ≤ (pieceSide (edgeGraph E) A).card * dA ∧
      (dA : ℝ) * (pieceSide (edgeGraph E) A).card ≤ γ * E.card) ∧
    ((E.card : ℝ) ≤ (pieceSide (edgeGraph E) B).card * dB ∧
      (dB : ℝ) * (pieceSide (edgeGraph E) B).card ≤ γ * E.card) ∧
    (((pieceSide (edgeGraph E) A ∩ marked x).card : ℝ) ≤
      (pieceSide (edgeGraph E) A).card * min 1 (γ * ℓ / E.card)) ∧
    ((pieceSide (edgeGraph E) B ∩ marked x).card : ℝ) ≤
      (pieceSide (edgeGraph E) B).card * min 1 (γ * ℓ / E.card) := by
  exact pb_piece_bounds hE hAB hbip hP x hℓ

end QuantumQueryProblems.GraphCollision.Upper
