import QuantumQueryProblems.MinimumCut.Upper.LearnMatrix
import QuantumQueryComplexity.Adaptive
import QuantumQueryComplexity.Scan.Weighted

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Proposition 14 and the subroutines of Lemma 18 in the adjacency array model

[AL, Proposition 14, Algorithms 1, 4 and 5, Lemma 18]. The input is any finite family `X` of
weighted graphs `G x` on `Fin n` with valid neighbour tables `nb x` (`IsNbrTable`) and a public
number `m` of edges, read through the adjacency array (`arrayRead code`): degree queries and
neighbour queries. As in the matrix model the algorithm knows a decoder `dec` of the weights, and
each result gives one algorithm with an explicit fixed query budget and error at most `1/16` on
every input and every valid neighbour order.

**Enumerating marked arcs** (`exists_arcEnum_alg`). For a marking `mark v u c` of the arc `(v, u)`
with weight code `c`, the prediction tree reads the `n` degrees, predicting `0`, and then the
neighbour slots `(v, i)` with `i < deg v`, predicting an unmarked answer. It gives up at the
`(2m + 1)`-st nonzero degree, or before the slots if the degrees read give more than `2m` of them,
and stops at the `(t + 1)`-st marked slot. On a valid
input the degrees sum to `2m`, so the tree returns the marked arcs (`arcEnum`) whenever there are
at most `t` of them. Its two layers cost `8 √(n (2m + 1))` and `8 √((2m + 1) (t + 1))`
(`arrayBudget`). Predicting zero degrees keeps the first layer at `O(√(nm))` also when
`1 ≤ m < n`. (With `m = 0` the first layer still costs `8 √n`; Proposition 14 then needs no query.)

* **Proposition 14** (`proposition_14_array`): the edges of `Δ(S)` for a minimum-cut shore `S`,
  with at most `286720 √(mnτ)` queries; each cut edge is marked at both endpoints.
* **LearnContraction** (`learnContraction_array`): the crossing edges of a public partition with
  their weights, or `none` beyond `M` crossing edges, with `arrayBudget n m (2M)` queries.
* **FindMaxWeight** and the smallest positive weight (`findMaxWeight_array`,
  `findMinWeight_array`): maximum finding over the `n²` neighbour slots, `⌊8192 (1 + 24 n)⌋`
  queries. This is `O(√(mn))` when `m ≥ n/2`; when `m < n/2` some vertex is isolated and the
  minimum cut is `0`.
* **FindMinStar** (`findMinStar_array`, Algorithm 1): with `m` edges, the least weighted degree
  with the least vertex attaining it (`starMin`), with `⌊8192 (1 + 40 √(n (2m + 1)))⌋` queries.

**FindMinStar by one adaptive dual.** Lemma 18 reads the degrees and runs minimum finding in dyadic
degree buckets. Here one adversary dual does both. Its descriptor is the shared degree stage:
bounded enumeration of the nonzero degrees with cap `2m` over the `n` degree queries (`nzDegMark`,
`decDeg`, `decDeg_enum`, cost `8 √(n (2m + 1))`). Given decoded degrees `d` with `1 ≤ d v ≤ n` and
`∑ d v ≤ 2m`, the branch is one maximum finding over the vertices in the dual lexicographic order of
(weighted degree read from the slots `i < d v`, label). It uses the library's weighted maximum
finding (`exists_maxFun_dual_isWeightedCostLe`) with vertex costs `2 d v`, for
`32 √(∑ d v²) ≤ 32 √(2mn)`. Other descriptors get a constant branch. The library's adaptive call
(`HasDual.adaptiveCall`) charges only the branch taken. If some decoded degree is `0`, the answer is
`(0, least isolated vertex)`, computed without further queries from the joint output.
-/

namespace QuantumQueryProblems.MinimumCut

open Finset QuantumQueryComplexity

variable {n : ℕ} {C : Type}

/-- The arcs `(v, u)` of `G`, each edge in both orientations, marked by `mark v u` of the code of
their weight. -/
def markedArcs (code : ℚ → C) (mark : Fin n → Fin n → C → Bool) (G : WGraph (Fin n)) :
    Finset (Fin n × Fin n) :=
  univ.filter fun p => 0 < G.w p.1 p.2 ∧ mark p.1 p.2 (code (G.w p.1 p.2)) = true

/-- **Bounded enumeration of marked arcs**: the marked arcs with the codes of their weights when
there are at most `t` of them, and `none` otherwise. -/
def arcEnum [DecidableEq C] (code : ℚ → C) (mark : Fin n → Fin n → C → Bool) (t : ℕ)
    (G : WGraph (Fin n)) :
    Option (Finset (Fin n × Fin n × C)) :=
  if (markedArcs code mark G).card ≤ t then
    some ((markedArcs code mark G).image fun p => (p.1, p.2, code (G.w p.1 p.2)))
  else none

namespace Upper

/-- The query budget of arc enumeration with `n` vertices, `m` edges and cap `t`:
`⌊8192 (1 + 8 (√(n (2m + 1)) + √((2m + 1) (t + 1))))⌋`. -/
noncomputable def arrayBudget (n m t : ℕ) : ℕ :=
  ⌊8192 * (1 + 8 * (Real.sqrt ((n : ℝ) * (2 * m + 1))
    + Real.sqrt ((2 * (m : ℝ) + 1) * ((t : ℝ) + 1))))⌋₊

variable [Fintype C] [DecidableEq C] {X : Type} [Fintype X]

/-! ## Algorithms: post-processing, padding, constants -/

/-- Post-process the output of an algorithm and pad it to a larger budget. -/
private lemma alg_post_pad {ι σ O O' Y : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [Fintype Y] [DecidableEq O] [DecidableEq O'] {read : Y → ι → σ} {f : Y → O}
    {F : Y → O'} {q q' : ℕ} {ε : ℝ}
    (h : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      ComputesWithErrorOn A q read f ε)
    (g : O → O') (hg : ∀ x, g (f x) = F x) (hq : q ≤ q') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O' W),
      ComputesWithErrorOn A q' read F ε := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  have h1 : ComputesWithErrorOn (A.postcomp g) q read F ε := by
    have := hA.postcomp g
    simpa only [hg] using this
  have h2 := computesWithErrorOn_padAlg h1 (q' - q)
  rw [Nat.add_sub_of_le hq] at h2
  exact ⟨_, inferInstance, inferInstance, _, h2⟩

/-- A function constant on the promise, with any budget. -/
private lemma alg_const {ι σ O Y : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [Fintype Y] [DecidableEq O] (read : Y → ι → σ) {F : Y → O} (c : O)
    (hF : ∀ x, F x = c) (q : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      ComputesWithErrorOn A q read F (1 / 16) :=
  alg_post_pad ⟨Unit, inferInstance, inferInstance, constAlg ι σ c,
    computesWithErrorOn_const read c hF (by norm_num)⟩ id (fun _ => rfl) (Nat.zero_le _)

/-! ## The readings -/

private lemma arrayRead_inl (code : ℚ → C) (G : WGraph (Fin n)) (nb : NbrTable n)
    (v : Fin n) : arrayRead code G nb (Sum.inl v) = Sum.inl (degAnswer G v) := rfl

private lemma arrayRead_inr (code : ℚ → C) (G : WGraph (Fin n)) (nb : NbrTable n)
    (v i : Fin n) : arrayRead code G nb (Sum.inr (v, i))
      = Sum.inr ((nb v i).map fun u => (u, code (G.w v u))) := rfl

/-! ## Arcs and edges -/

/-- A symmetric loopless set of arcs has twice as many arcs as unordered pairs. -/
private lemma card_arcs {V : Type} [DecidableEq V] (D : Finset (V × V))
    (hsymm : ∀ a b, (a, b) ∈ D → (b, a) ∈ D) (hne : ∀ a b, (a, b) ∈ D → a ≠ b) :
    D.card = 2 * (D.image fun p => s(p.1, p.2)).card := by
  rw [card_eq_sum_card_image (fun p : V × V => s(p.1, p.2)) D, sum_const_nat (m := 2) ?_,
    mul_comm]
  intro e he
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 he
  have hfib : D.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
    ext ⟨c, d⟩
    simp only [mem_filter, mem_insert, mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hsymm _ _ hab, Or.inr ⟨rfl, rfl⟩⟩
  rw [hfib, card_pair]
  intro h
  exact hne a b hab (Prod.mk.inj h).1

private lemma mk_mem_image_arcs {V : Type} [DecidableEq V] (D : Finset (V × V))
    (hsymm : ∀ a b, (a, b) ∈ D → (b, a) ∈ D) (a b : V) :
    s(a, b) ∈ D.image (fun p => s(p.1, p.2)) ↔ (a, b) ∈ D := by
  constructor
  · intro h
    obtain ⟨⟨c, d⟩, hcd, he⟩ := mem_image.1 h
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcd
    · exact hsymm _ _ hcd
  · intro h
    exact mem_image.2 ⟨(a, b), h, rfl⟩

private lemma mem_cutEdges_mk {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V)
    (S : Finset V) (a b : V) :
    s(a, b) ∈ cutEdges G S ↔ 0 < G.w a b ∧ (a ∈ S ∧ b ∉ S ∨ a ∉ S ∧ b ∈ S) := by
  simp only [cutEdges, mem_filter, WGraph.edges, mem_univ, true_and, WGraph.wPair_mk,
    mem_compl]
  constructor
  · rintro ⟨hpos, u, hu, v, hv, he⟩
    refine ⟨hpos, ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hv, hu⟩
  · rintro ⟨hpos, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · exact ⟨hpos, a, ha, b, hb, rfl⟩
    · exact ⟨hpos, b, hb, a, ha, Sym2.eq_swap⟩

private lemma mem_crossingEdges_mk {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V)
    (P : Finpartition (univ : Finset V)) (a b : V) :
    s(a, b) ∈ crossingEdges G P ↔ 0 < G.w a b ∧ ¬ ∃ p ∈ P.parts, a ∈ p ∧ b ∈ p := by
  simp [crossingEdges, WGraph.edges, imp_iff_not_or]

/-! ## Maximum finding over the neighbour slots -/

/-- **Maximum finding over the `n²` neighbour slots** of any value map into a linear order, with
`⌊8192 (1 + 24 n)⌋` queries. -/
private lemma exists_maxSlot_alg {A : Type} [LinearOrder A] [Nonempty (Fin n)]
    (read : X → ArrayQuery n → ArrayAnswer n C) (val : ArrayAnswer n C → A) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (Alg : QAlg (ArrayQuery n) (ArrayAnswer n C) A W),
      ComputesWithErrorOn Alg ⌊8192 * (1 + 24 * (n : ℝ))⌋₊ read
        (fun x => maxFun fun j : Fin n × Fin n => val (read x (Sum.inr j))) (1 / 16) := by
  classical
  set S : Finset A := univ.image val with hS
  let m' : ArrayAnswer n C → {a // a ∈ S} := fun a => ⟨val a, mem_image_of_mem _ (mem_univ a)⟩
  have he : Function.Injective (Sum.inr : Fin n × Fin n → ArrayQuery n) := Sum.inr_injective
  have hd := hasDual_maxMap_block (κ := Fin n × Fin n) (A := {a // a ∈ S}) he m'
  have hcard : Real.sqrt (Fintype.card (Fin n × Fin n)) = n := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]
  rw [hcard] at hd
  have hne : Nonempty {a // a ∈ S} := ⟨m' (Sum.inl 0)⟩
  refine alg_post_pad (exists_alg_of_hasDualOn (hd.restrictToOn read) (by positivity))
    Subtype.val (fun x => ?_) le_rfl
  exact (maxFun_strictMono (φ := (Subtype.val : {a // a ∈ S} → A)) (fun _ _ h => h)
    fun j => m' (read x (Sum.inr j))).symm

/-- The value of a neighbour slot for the largest weight. -/
private def maxVal (dec : C → ℚ) : ArrayAnswer n C → ℚ
  | Sum.inr (some (_, c)) => dec c
  | _ => 0

/-- The value of a neighbour slot for the smallest positive weight, in the dual order. -/
private def minVal (dec : C → ℚ) : ArrayAnswer n C → WithBot ℚᵒᵈ
  | Sum.inr (some (_, c)) => if 0 < dec c then ((OrderDual.toDual (dec c) : ℚᵒᵈ) : WithBot ℚᵒᵈ)
      else ⊥
  | _ => ⊥

/-- Back from the dual order: `⊥ ↦ 0`. -/
private def unMin (b : WithBot ℚᵒᵈ) : ℚ := Option.elim b 0 fun a => OrderDual.ofDual a

private lemma maxWeight_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) :
    0 ≤ maxWeight G := by
  unfold maxWeight
  split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact (le_of_lt (mem_filter.1 he).2).trans (le_sup' G.wPair he)
  · exact le_rfl

private lemma maxFun_maxVal (code : ℚ → C) (dec : C → ℚ) (G : WGraph (Fin n)) (nb : NbrTable n)
    [Nonempty (Fin n)] (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v)
    (hnb : IsNbrTable G nb) :
    (maxFun fun j : Fin n × Fin n => maxVal dec (arrayRead code G nb (Sum.inr j)))
      = maxWeight G := by
  have hslot : ∀ v i, maxVal dec (arrayRead code G nb (Sum.inr (v, i)))
      = match nb v i with | some u => G.w v u | none => 0 := by
    intro v i
    rw [arrayRead_inr]
    cases nb v i with
    | none => rfl
    | some u => simp [maxVal, hdec]
  apply le_antisymm
  · obtain ⟨⟨v, i⟩, hj⟩ := exists_eq_maxFun
      fun j : Fin n × Fin n => maxVal dec (arrayRead code G nb (Sum.inr j))
    rw [← hj, hslot]
    rcases hvi : nb v i with _ | u
    · exact maxWeight_nonneg G
    · have hpos : 0 < G.w v u := by
        have := hnb.mem_nbrs v i u hvi
        simpa [WGraph.nbrs] using this
      have hmem : s(v, u) ∈ G.edges := by simpa [WGraph.edges] using hpos
      have hne : G.edges.Nonempty := ⟨_, hmem⟩
      simp only [maxWeight, hne, ↓reduceDIte]
      exact le_sup' G.wPair hmem
  · unfold maxWeight
    split_ifs with hne
    · obtain ⟨e, he, heq⟩ := exists_mem_eq_sup' hne G.wPair
      rw [heq]
      induction e using Sym2.ind with
      | _ v u =>
        have hpos : 0 < G.w v u := by simpa [WGraph.edges] using he
        obtain ⟨i, hi⟩ := hnb.surjective v u (by simpa [WGraph.nbrs] using hpos)
        have := le_maxFun
          (fun j : Fin n × Fin n => maxVal dec (arrayRead code G nb (Sum.inr j))) (v, i)
        rw [hslot, hi] at this
        simpa using this
    · obtain ⟨v⟩ := (inferInstance : Nonempty (Fin n))
      have := le_maxFun
        (fun j : Fin n × Fin n => maxVal dec (arrayRead code G nb (Sum.inr j))) (v, v)
      refine le_trans ?_ this
      rw [hslot]
      rcases hvi : nb v v with _ | u
      · exact le_rfl
      · exact G.nonneg v u

private lemma unMin_maxFun_minVal (code : ℚ → C) (dec : C → ℚ) (G : WGraph (Fin n))
    (nb : NbrTable n) [Nonempty (Fin n)] (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v)
    (hnb : IsNbrTable G nb) :
    unMin (maxFun fun j : Fin n × Fin n => minVal dec (arrayRead code G nb (Sum.inr j)))
      = minWeight G := by
  have hslot : ∀ v i, minVal dec (arrayRead code G nb (Sum.inr (v, i)))
      = match nb v i with
        | some u => ((OrderDual.toDual (G.w v u) : ℚᵒᵈ) : WithBot ℚᵒᵈ)
        | none => ⊥ := by
    intro v i
    rw [arrayRead_inr]
    rcases hvi : nb v i with _ | u
    · rfl
    · have hpos : 0 < G.w v u := by
        have := hnb.mem_nbrs v i u hvi
        simpa [WGraph.nbrs] using this
      simp [minVal, hdec, hpos]
  unfold minWeight
  split_ifs with hne
  · obtain ⟨e, he, heq⟩ := exists_mem_eq_inf' hne G.wPair
    induction e using Sym2.ind with
    | _ v₀ u₀ =>
      have hpos₀ : 0 < G.w v₀ u₀ := by simpa [WGraph.edges] using he
      obtain ⟨i₀, hi₀⟩ := hnb.surjective v₀ u₀ (by simpa [WGraph.nbrs] using hpos₀)
      have hmax : (maxFun fun j : Fin n × Fin n => minVal dec (arrayRead code G nb (Sum.inr j)))
          = ((OrderDual.toDual (G.w v₀ u₀) : ℚᵒᵈ) : WithBot ℚᵒᵈ) := by
        rw [maxFun_eq_iff]
        refine ⟨⟨(v₀, i₀), by rw [hslot, hi₀]⟩, fun ⟨v, i⟩ => ?_⟩
        rw [hslot]
        rcases hvi : nb v i with _ | u
        · exact bot_le
        · have hpos : 0 < G.w v u := by
            have := hnb.mem_nbrs v i u hvi
            simpa [WGraph.nbrs] using this
          have hmem : s(v, u) ∈ G.edges := by simpa [WGraph.edges] using hpos
          have hle := inf'_le G.wPair hmem
          rw [heq] at hle
          exact WithBot.coe_le_coe.2 (OrderDual.toDual_le_toDual.2 (by simpa using hle))
      rw [hmax, heq]
      rfl
  · have hmax : (maxFun fun j : Fin n × Fin n => minVal dec (arrayRead code G nb (Sum.inr j)))
        = ⊥ := by
      rw [maxFun_eq_iff]
      obtain ⟨v⟩ := (inferInstance : Nonempty (Fin n))
      have hall : ∀ v i, nb v i = none := by
        intro v i
        rcases hvi : nb v i with _ | u
        · rfl
        · exfalso
          have hpos : 0 < G.w v u := by
            have := hnb.mem_nbrs v i u hvi
            simpa [WGraph.nbrs] using this
          exact hne ⟨s(v, u), by simpa [WGraph.edges] using hpos⟩
      refine ⟨⟨(v, v), by rw [hslot, hall]⟩, fun ⟨v', i⟩ => ?_⟩
      rw [hslot, hall]
    rw [hmax]
    rfl


/-! ## The arc-enumeration tree -/

/-- Generic facts on `markedList`. -/
private lemma mem_markedList' {ι σ : Type} (mark : ι → σ → Bool) (x : ι → σ) (l : List ι)
    (r : ι × σ) : r ∈ markedList mark x l ↔ r.1 ∈ l ∧ mark r.1 (x r.1) = true ∧ r.2 = x r.1 := by
  obtain ⟨i, s⟩ := r
  simp only [markedList, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨hj, hm⟩, rfl, rfl⟩
    exact ⟨hj, hm, rfl⟩
  · rintro ⟨hi, hm, rfl⟩
    exact ⟨i, ⟨hi, hm⟩, rfl, rfl⟩

private lemma nodup_markedList' {ι σ : Type} (mark : ι → σ → Bool) (x : ι → σ) {l : List ι}
    (hl : l.Nodup) : (markedList mark x l).Nodup :=
  List.Nodup.map (fun _ _ h => (Prod.mk.inj h).1) (hl.filter _)

/-- Phase 1 marks a nonzero degree. -/
private def degMark (_ : ArrayQuery n) (a : ArrayAnswer n C) : Bool := decide (a ≠ Sum.inl 0)

/-- Phase 2 marks a slot `(v, i)` holding a neighbour `u` with code `c` when `mark v u c`. -/
private def slotMark (mark : Fin n → Fin n → C → Bool) :
    ArrayQuery n → ArrayAnswer n C → Bool
  | Sum.inr (v, _), Sum.inr (some (u, c)) => mark v u c
  | _, _ => false

/-- The degree recorded for `v` by phase 1, `0` if none. -/
private def recDeg (recs : List (ArrayQuery n × ArrayAnswer n C)) (v : Fin n) : ℕ :=
  match recs.find? (fun r => decide (r.1 = Sum.inl v)) with
  | some (_, Sum.inl d) => d
  | _ => 0

/-- The neighbour slots `(v, i)` with `i < D v`, in a fixed order. -/
private noncomputable def slotList (D : Fin n → ℕ) : List (ArrayQuery n) :=
  ((univ : Finset (Fin n × Fin n)).toList.filter fun p => decide ((p.2 : ℕ) < D p.1)).map
    Sum.inr

/-- A phase-2 record as an arc with the code of its weight. -/
private def toTriple : ArrayQuery n × ArrayAnswer n C → Option (Fin n × Fin n × C)
  | (Sum.inr (v, _), Sum.inr (some (u, c))) => some (v, u, c)
  | _ => none

/-- Phase 2: scan the slots `i < D v` (layer `true`), stopping at the `(t + 1)`-st marked one. -/
private noncomputable def slotTree (mark : Fin n → Fin n → C → Bool) (t : ℕ) (D : Fin n → ℕ) :
    PredTree (ArrayQuery n) (ArrayAnswer n C) (Option (ArrayAnswer n C)) Bool
      (Option (Finset (Fin n × Fin n × C))) :=
  scanTree true (slotMark mark) t none (fun r => .leaf (some (r.filterMap toTriple).toFinset))
    (slotList D) []

/-- After phase 1: phase 2 on the recorded degrees, unless they give more than `2m` slots. -/
private noncomputable def arcCont (mark : Fin n → Fin n → C → Bool) (t m : ℕ)
    (recs : List (ArrayQuery n × ArrayAnswer n C)) :
    PredTree (ArrayQuery n) (ArrayAnswer n C) (Option (ArrayAnswer n C)) Bool
      (Option (Finset (Fin n × Fin n × C))) :=
  if (slotList (recDeg recs)).length ≤ 2 * m then slotTree mark t (recDeg recs) else .leaf none

/-- **The arc-enumeration tree**: phase 1 reads the `n` degrees (layer `false`), predicting `0`
and stopping at the `(2m + 1)`-st nonzero one; then `arcCont`. -/
private noncomputable def arcTree (mark : Fin n → Fin n → C → Bool) (t m : ℕ) :
    PredTree (ArrayQuery n) (ArrayAnswer n C) (Option (ArrayAnswer n C)) Bool
      (Option (Finset (Fin n × Fin n × C))) :=
  scanTree false degMark (2 * m) none (arcCont mark t m) ((List.finRange n).map Sum.inl) []

private lemma slotTree_visits_le (mark : Fin n → Fin n → C → Bool) (t : ℕ) (D : Fin n → ℕ)
    (j₀ : Bool) (y : ArrayQuery n → ArrayAnswer n C) :
    (slotTree mark t D).visits j₀ y ≤ (if true = j₀ then (slotList D).length else 0) := by
  have h := scanTree_visits_le true (slotMark mark) t none
    (fun r => .leaf (some (r.filterMap toTriple).toFinset)) j₀ y (B := 0) (fun _ => by simp)
    (slotList D) []
  rw [add_zero] at h
  exact h

private lemma slotTree_unpreds_le (mark : Fin n → Fin n → C → Bool) (t : ℕ) (D : Fin n → ℕ)
    (j₀ : Bool) (y : ArrayQuery n → ArrayAnswer n C) :
    (slotTree mark t D).unpreds j₀ y ≤ (if true = j₀ then t + 1 else 0) := by
  have h := scanTree_unpreds_le true (slotMark mark) t none
    (fun r => .leaf (some (r.filterMap toTriple).toFinset)) j₀ y (B := 0)
    (fun _ => by simp [PredTree.unpreds]) (slotList D) [] (Nat.zero_le _)
  rw [add_zero, List.length_nil, Nat.sub_zero] at h
  exact h

private lemma arcCont_visits_le (mark : Fin n → Fin n → C → Bool) (t m : ℕ) (j₀ : Bool)
    (y : ArrayQuery n → ArrayAnswer n C) (recs : List (ArrayQuery n × ArrayAnswer n C)) :
    (arcCont mark t m recs).visits j₀ y ≤ (if true = j₀ then 2 * m else 0) := by
  unfold arcCont
  split_ifs with h hj hj
  · exact (slotTree_visits_le mark t _ j₀ y).trans (by simp [hj, h])
  · exact (slotTree_visits_le mark t _ j₀ y).trans (by simp [hj])
  · simp
  · simp

private lemma arcCont_unpreds_le (mark : Fin n → Fin n → C → Bool) (t m : ℕ) (j₀ : Bool)
    (y : ArrayQuery n → ArrayAnswer n C) (recs : List (ArrayQuery n × ArrayAnswer n C)) :
    (arcCont mark t m recs).unpreds j₀ y ≤ (if true = j₀ then t + 1 else 0) := by
  unfold arcCont
  by_cases h : (slotList (recDeg recs)).length ≤ 2 * m
  · simp only [h, ↓reduceIte]
    exact slotTree_unpreds_le mark t _ j₀ y
  · simp only [h, ↓reduceIte]
    exact Nat.zero_le _

private lemma arcTree_visits_le (mark : Fin n → Fin n → C → Bool) (t m : ℕ) (j : Bool)
    (y : ArrayQuery n → ArrayAnswer n C) :
    ((arcTree mark t m).visits j y : ℝ) ≤ cond j (2 * (m : ℝ) + 1) n := by
  have h := scanTree_visits_le false degMark (2 * m) none (arcCont mark t m) j y
    (arcCont_visits_le mark t m j y) ((List.finRange n).map Sum.inl) []
  cases j
  · simp only [↓reduceIte, List.length_map, List.length_finRange, Bool.true_eq_false,
      add_zero] at h
    simpa [arcTree] using (show ((arcTree mark t m).visits false y : ℝ) ≤ n by
      exact_mod_cast h)
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h
    have h' : ((arcTree mark t m).visits true y : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h
    simp only [Bool.cond_true]
    linarith

private lemma arcTree_unpreds_le (mark : Fin n → Fin n → C → Bool) (t m : ℕ) (j : Bool)
    (y : ArrayQuery n → ArrayAnswer n C) :
    ((arcTree mark t m).unpreds j y : ℝ) ≤ cond j ((t : ℝ) + 1) (2 * (m : ℝ) + 1) := by
  have h := scanTree_unpreds_le false degMark (2 * m) none (arcCont mark t m) j y
    (arcCont_unpreds_le mark t m j y) ((List.finRange n).map Sum.inl) [] (Nat.zero_le _)
  cases j
  · simp only [↓reduceIte, List.length_nil, Nat.sub_zero, Bool.true_eq_false, add_zero] at h
    have h' : ((arcTree mark t m).unpreds false y : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast h
    simpa using h'
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h
    have h' : ((arcTree mark t m).unpreds true y : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast h
    simpa using h'

/-! ## The output of the tree on a valid input -/

private lemma degMark_inl (code : ℚ → C) (G : WGraph (Fin n)) (nb : NbrTable n) (v : Fin n) :
    degMark (Sum.inl v) (arrayRead code G nb (Sum.inl v)) = decide (G.deg v ≠ 0) := by
  simp [degMark, arrayRead_inl, degAnswer, Fin.ext_iff]

private lemma length_slotList (D : Fin n → ℕ) (hD : ∀ v, D v ≤ n) :
    (slotList D).length = ∑ v, D v := by
  rw [slotList, List.length_map]
  have hnd : ((univ : Finset (Fin n × Fin n)).toList.filter
      fun p => decide ((p.2 : ℕ) < D p.1)).Nodup := (nodup_toList _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have htf : ((univ : Finset (Fin n × Fin n)).toList.filter
      fun p => decide ((p.2 : ℕ) < D p.1)).toFinset
        = univ.filter fun p : Fin n × Fin n => (p.2 : ℕ) < D p.1 := by
    ext p
    simp
  rw [htf, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_filter]
  dsimp only
  rw [Fin.card_filter_val_lt, min_eq_right (hD v)]

/-- The valid slots of `G`: `(v, i)` with `i < deg v`. -/
private def validSlots (G : WGraph (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun p => (p.2 : ℕ) < G.deg p.1

/-- The entry of the slot `p` (a default if the slot is empty). -/
private def slotNbr (nb : NbrTable n) (p : Fin n × Fin n) : Fin n := (nb p.1 p.2).getD p.1

/-- The valid slots whose arc is marked. -/
private def markedSlots (code : ℚ → C) (mark : Fin n → Fin n → C → Bool) (G : WGraph (Fin n))
    (nb : NbrTable n) : Finset (Fin n × Fin n) :=
  (validSlots G).filter fun p => mark p.1 (slotNbr nb p) (code (G.w p.1 (slotNbr nb p))) = true

private lemma nb_eq_slotNbr {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    {p : Fin n × Fin n} (hp : p ∈ validSlots G) : nb p.1 p.2 = some (slotNbr nb p) := by
  have h := (hnb.isSome_iff p.1 p.2).2 (mem_filter.1 hp).2
  unfold slotNbr
  cases hq : nb p.1 p.2 with
  | none => rw [hq] at h; simp at h
  | some u => rfl

private lemma slotMark_val (mark : Fin n → Fin n → C → Bool) (code : ℚ → C) (G : WGraph (Fin n))
    (nb : NbrTable n) {p : Fin n × Fin n} {u : Fin n} (h : nb p.1 p.2 = some u) :
    slotMark mark (Sum.inr p) (arrayRead code G nb (Sum.inr p))
      = mark p.1 u (code (G.w p.1 u)) := by
  obtain ⟨v, i⟩ := p
  rw [arrayRead_inr]
  simp only at h
  rw [h]
  rfl

private lemma toTriple_val (code : ℚ → C) (G : WGraph (Fin n)) (nb : NbrTable n)
    {p : Fin n × Fin n} {u : Fin n} (h : nb p.1 p.2 = some u) :
    toTriple (Sum.inr p, arrayRead code G nb (Sum.inr p)) = some (p.1, u, code (G.w p.1 u)) := by
  obtain ⟨v, i⟩ := p
  rw [arrayRead_inr]
  simp only at h
  rw [h]
  rfl

private lemma image_markedSlots (code : ℚ → C) (mark : Fin n → Fin n → C → Bool)
    (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb) :
    (markedSlots code mark G nb).image (fun p => (p.1, slotNbr nb p)) = markedArcs code mark G := by
  ext ⟨v, u⟩
  simp only [mem_image, markedArcs, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩
    have hpV : p ∈ validSlots G := (mem_filter.1 hp).1
    have hs := nb_eq_slotNbr hnb hpV
    have hpos := hnb.mem_nbrs p.1 p.2 _ hs
    exact ⟨by simpa [WGraph.nbrs] using hpos, (mem_filter.1 hp).2⟩
  · rintro ⟨hpos, hmk⟩
    obtain ⟨i, hi⟩ := hnb.surjective v u (by simpa [WGraph.nbrs] using hpos)
    have hlt : (i : ℕ) < G.deg v := (hnb.isSome_iff v i).1 (by rw [hi]; rfl)
    have hnbr : slotNbr nb (v, i) = u := by simp [slotNbr, hi]
    refine ⟨(v, i), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hlt⟩, ?_⟩, rfl, hnbr⟩
    simpa [hnbr] using hmk

private lemma injOn_markedSlots (code : ℚ → C) (mark : Fin n → Fin n → C → Bool)
    (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb) :
    Set.InjOn (fun p => (p.1, slotNbr nb p))
      (markedSlots code mark G nb : Set (Fin n × Fin n)) := by
  rintro ⟨v, i⟩ hp ⟨v', i'⟩ hp' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, hu⟩ := h
  have hs := nb_eq_slotNbr hnb (mem_filter.1 (mem_coe.1 hp)).1
  have hs' := nb_eq_slotNbr hnb (mem_filter.1 (mem_coe.1 hp')).1
  simp only at hs hs' hu
  rw [hu] at hs
  rw [hnb.injective v i i' _ hs hs']

private lemma arcTree_eval (code : ℚ → C) (mark : Fin n → Fin n → C → Bool) (t m : ℕ)
    (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb) (hm : G.edges.card = m) :
    (arcTree mark t m).eval (arrayRead code G nb) = arcEnum code mark t G := by
  set y := arrayRead code G nb with hy
  have hl₁nd : ((List.finRange n).map (Sum.inl : Fin n → ArrayQuery n)).Nodup :=
    (List.nodup_finRange n).map Sum.inl_injective
  have hdegle : ∀ v, G.deg v ≤ n := fun v => by
    have h := card_le_univ (G.nbrs v)
    rw [Fintype.card_fin] at h
    exact h
  have hsum : ∑ v, G.deg v = 2 * m := by rw [WGraph.sum_deg_eq_two_mul, hm]
  -- phase 1 records at most `2m` nonzero degrees
  have hlen₁ : (markedList degMark y ((List.finRange n).map Sum.inl)).length ≤ 2 * m := by
    rw [← List.toFinset_card_of_nodup (nodup_markedList' _ _ hl₁nd)]
    have hsub : (markedList degMark y ((List.finRange n).map Sum.inl)).toFinset
        ⊆ (univ.filter fun v => G.deg v ≠ 0).image fun v => (Sum.inl v, y (Sum.inl v)) := by
      intro r hr
      rw [List.mem_toFinset, mem_markedList'] at hr
      obtain ⟨h1, h2, h3⟩ := hr
      obtain ⟨v, -, hv⟩ := List.mem_map.1 h1
      refine mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [← hv, hy, degMark_inl] at h2
        simpa using h2
      · obtain ⟨q, a⟩ := r
        simp only at hv h3
        subst hv
        rw [h3]
    have hcard : (univ.filter fun v => G.deg v ≠ 0).card ≤ ∑ v, G.deg v := by
      calc (univ.filter fun v => G.deg v ≠ 0).card
          = ∑ v ∈ univ.filter (fun v => G.deg v ≠ 0), 1 := by simp
        _ ≤ ∑ v ∈ univ.filter (fun v => G.deg v ≠ 0), G.deg v :=
            sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.2 (mem_filter.1 hv).2
        _ ≤ ∑ v, G.deg v := sum_le_sum_of_subset (filter_subset _ _)
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ ≤ _ := hcard
      _ = 2 * m := hsum
  -- the recorded degrees are the degrees
  have hrec : recDeg (markedList degMark y ((List.finRange n).map Sum.inl)) = G.deg := by
    funext v
    unfold recDeg
    rcases hf : (markedList degMark y ((List.finRange n).map Sum.inl)).find?
        (fun r => decide (r.1 = Sum.inl v)) with _ | r
    · have hall := List.find?_eq_none.1 hf
      rw [hf]
      dsimp only
      by_contra hne
      have hmem : ((Sum.inl v : ArrayQuery n), y (Sum.inl v))
          ∈ markedList degMark y ((List.finRange n).map Sum.inl) := by
        rw [mem_markedList']
        refine ⟨List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩, ?_, rfl⟩
        rw [hy, degMark_inl, decide_eq_true_eq]
        exact fun h => hne h.symm
      exact hall _ hmem (by simp)
    · have hr := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      rw [mem_markedList'] at hr
      obtain ⟨-, -, h3⟩ := hr
      obtain ⟨q, a⟩ := r
      simp only [decide_eq_true_eq] at hp h3
      subst hp
      subst h3
      rw [hf, hy, arrayRead_inl]
      rfl
  have hlen_slots : (slotList G.deg).length ≤ 2 * m := by
    rw [length_slotList _ hdegle, hsum]
  -- phase 2
  have hnd₂ : (slotList G.deg).Nodup :=
    List.Nodup.map Sum.inr_injective ((nodup_toList _).filter _)
  have hmem₂ : ∀ r, r ∈ markedList (slotMark mark) y (slotList G.deg) ↔
      ∃ p ∈ markedSlots code mark G nb, (Sum.inr p, y (Sum.inr p)) = r := by
    rintro ⟨q, a⟩
    rw [mem_markedList']
    simp only [slotList, List.mem_map, List.mem_filter, mem_toList, mem_univ, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hmk, rfl⟩
      have hpV : p ∈ validSlots G := mem_filter.2 ⟨mem_univ _, hp⟩
      refine ⟨p, mem_filter.2 ⟨hpV, ?_⟩, rfl⟩
      rw [hy, slotMark_val mark code G nb (nb_eq_slotNbr hnb hpV)] at hmk
      exact hmk
    · rintro ⟨p, hp, h⟩
      obtain ⟨hpV, hmk⟩ := mem_filter.1 hp
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨p, (mem_filter.1 hpV).2, rfl⟩, ?_, rfl⟩
      rw [hy, slotMark_val mark code G nb (nb_eq_slotNbr hnb hpV)]
      exact hmk
  have hlen₂ : (markedList (slotMark mark) y (slotList G.deg)).length
      = (markedArcs code mark G).card := by
    rw [← List.toFinset_card_of_nodup (nodup_markedList' _ _ hnd₂)]
    have htf : (markedList (slotMark mark) y (slotList G.deg)).toFinset
        = (markedSlots code mark G nb).image fun p => (Sum.inr p, y (Sum.inr p)) := by
      ext r
      rw [List.mem_toFinset, hmem₂, mem_image]
    rw [htf, card_image_of_injective _ (fun p p' h => Sum.inr_injective (Prod.mk.inj h).1),
      ← image_markedSlots code mark G nb hnb,
      card_image_of_injOn (injOn_markedSlots code mark G nb hnb)]
  have htrip : ((markedList (slotMark mark) y (slotList G.deg)).filterMap toTriple).toFinset
      = (markedArcs code mark G).image fun p => (p.1, p.2, code (G.w p.1 p.2)) := by
    rw [← image_markedSlots code mark G nb hnb, image_image]
    ext z
    simp only [List.mem_toFinset, List.mem_filterMap, mem_image, Function.comp_apply]
    constructor
    · rintro ⟨r, hr, hz⟩
      obtain ⟨p, hp, rfl⟩ := (hmem₂ r).1 hr
      refine ⟨p, hp, ?_⟩
      rw [hy, toTriple_val code G nb (nb_eq_slotNbr hnb (mem_filter.1 hp).1)] at hz
      exact Option.some.inj hz
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, (hmem₂ _).2 ⟨p, hp, rfl⟩, ?_⟩
      rw [hy, toTriple_val code G nb (nb_eq_slotNbr hnb (mem_filter.1 hp).1)]
  -- assemble
  unfold arcTree
  rw [scanTree_eval _ _ _ _ _ y _ [] (Nat.zero_le _)]
  simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append, hlen₁, ↓reduceIte]
  unfold arcCont
  rw [hrec]
  simp only [hlen_slots, ↓reduceIte]
  unfold slotTree
  rw [scanTree_eval _ _ _ _ _ y _ [] (Nat.zero_le _)]
  simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append, PredTree.eval_leaf,
    hlen₂, htrip]
  rfl

/-- **Enumerating marked arcs, adjacency array**: for inputs with valid neighbour tables and `m`
edges, one algorithm returns `arcEnum code mark t` with error at most `1/16` and
`arrayBudget n m t` array queries. -/
theorem exists_arcEnum_alg (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (mark : Fin n → Fin n → C → Bool) (t m : ℕ) (hnb : ∀ x, IsNbrTable (G x) (nb x))
    (hm : ∀ x, (G x).edges.card = m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Option (Finset (Fin n × Fin n × C))) W),
      ComputesWithErrorOn A (arrayBudget n m t) (fun x => arrayRead code (G x) (nb x))
        (fun x => arcEnum code mark t (G x)) (1 / 16) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine alg_const _ (some ∅) (fun x => ?_) _
    have hE : markedArcs code mark (G x) = ∅ := by
      ext p
      exact p.1.elim0
    simp [arcEnum, hE]
  have hd := PredTree.hasDual_eval_layered' (arcTree mark t m)
    (T := fun j => cond j (2 * (m : ℝ) + 1) n)
    (G := fun j => cond j ((t : ℝ) + 1) (2 * (m : ℝ) + 1))
    (fun j => by cases j <;> simp only [Bool.cond_true, Bool.cond_false] <;> positivity)
    (fun j => by cases j <;> simp only [Bool.cond_true, Bool.cond_false] <;> positivity)
    (fun y j => arcTree_visits_le mark t m j y) (fun y j => arcTree_unpreds_le mark t m j y)
  rw [Fintype.sum_bool] at hd
  simp only [Bool.cond_true, Bool.cond_false] at hd
  have hd' := (hd.restrictToOn fun x => arrayRead code (G x) (nb x)).ofEq
    (g := fun x => arcEnum code mark t (G x)) fun x => arcTree_eval code mark t m (G x) (nb x)
      (hnb x) (hm x)
  have hd'' := hd'.mono (d := 8 * (Real.sqrt ((n : ℝ) * (2 * m + 1))
    + Real.sqrt ((2 * (m : ℝ) + 1) * ((t : ℝ) + 1)))) (le_of_eq (by ring))
  exact exists_alg_of_hasDualOn hd'' (by positivity)

/-! ## Proposition 14 -/

/-- **Proposition 14, adjacency array** [AL]: given a minimum-cut shore `S` of every input graph,
with `m` edges and edge-weight ratio at most `τ ≥ 1`, one algorithm returns the edges of `Δ(S)`
for every valid neighbour order, with error at most `1/16` and at most `286720 √(mnτ)` array
queries. -/
theorem proposition_14_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v)
    (S : Finset (Fin n)) {τ : ℝ} (hτ : 1 ≤ τ) (m : ℕ) (hnb : ∀ x, IsNbrTable (G x) (nb x))
    (hm : ∀ x, (G x).edges.card = m) (hmin : ∀ x, IsMinShore (G x) S)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Sym2 (Fin n))) W),
      ComputesWithErrorOn A ⌊286720 * Real.sqrt (m * n * τ)⌋₊
        (fun x => arrayRead code (G x) (nb x)) (fun x => cutEdges (G x) S) (1 / 16) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact alg_const _ ∅ (fun x => (hX.false x).elim) _
  have hn2 : 2 ≤ n := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (hmin x₀).1
    have hab : ({a, b} : Finset (Fin n)).card = 2 :=
      card_pair (by rintro rfl; exact (mem_compl.1 hb) ha)
    calc 2 = ({a, b} : Finset (Fin n)).card := hab.symm
      _ ≤ Fintype.card (Fin n) := card_le_univ _
      _ = n := Fintype.card_fin n
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · refine alg_const _ ∅ (fun x => ?_) _
    have hE : (G x).edges = ∅ := card_eq_zero.1 (hm x)
    simp [cutEdges, hE]
  set t₀ := ⌊((n : ℝ) - 1) * τ⌋₊ with ht₀
  let mk : Fin n → Fin n → C → Bool := fun v u c =>
    decide (v ∈ S ∧ u ∉ S ∨ v ∉ S ∧ u ∈ S) && decide (0 < dec c)
  refine alg_post_pad (exists_arcEnum_alg G nb code mk (2 * t₀) m hnb hm)
    (fun o => (o.getD ∅).image fun p => s(p.1, p.2.1)) (fun x => ?_) ?_
  · have hD : ∀ a b, (a, b) ∈ markedArcs code mk (G x) ↔
        0 < (G x).w a b ∧ (a ∈ S ∧ b ∉ S ∨ a ∉ S ∧ b ∈ S) := by
      intro a b
      simp only [markedArcs, mk, mem_filter, mem_univ, true_and, hdec x, Bool.and_eq_true,
        decide_eq_true_eq]
      tauto
    have hsymm : ∀ a b, (a, b) ∈ markedArcs code mk (G x) → (b, a) ∈ markedArcs code mk (G x) := by
      intro a b h
      rw [hD] at h ⊢
      refine ⟨by rw [(G x).symm]; exact h.1, ?_⟩
      tauto
    have hloop : ∀ a b, (a, b) ∈ markedArcs code mk (G x) → a ≠ b := by
      intro a b h hab
      subst hab
      rw [hD] at h
      simp [(G x).loopless] at h
    have himg : (markedArcs code mk (G x)).image (fun p => s(p.1, p.2)) = cutEdges (G x) S := by
      ext e
      induction e using Sym2.ind with
      | _ a b => rw [mk_mem_image_arcs _ hsymm, hD, mem_cutEdges_mk]
    have hcard : (markedArcs code mk (G x)).card ≤ 2 * t₀ := by
      rw [card_arcs _ hsymm hloop, himg]
      have h1 := card_cutEdges_le (hmin x) (by linarith) (hratio x)
      rw [Fintype.card_fin] at h1
      have h2 : (cutEdges (G x) S).card ≤ t₀ := Nat.le_floor h1
      omega
    simp only [arcEnum, hcard, ↓reduceIte, Option.getD_some, image_image]
    rw [← himg]
    rfl
  · unfold arrayBudget
    apply Nat.floor_le_floor
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hmn : (1 : ℝ) ≤ m * n := by nlinarith
    have hmnτ : (m : ℝ) * n ≤ m * n * τ := by nlinarith
    have ht : (t₀ : ℝ) ≤ ((n : ℝ) - 1) * τ := Nat.floor_le (by nlinarith)
    set r := Real.sqrt (m * n * τ) with hr
    have hrr : r * r = m * n * τ := Real.mul_self_sqrt (by positivity)
    have hr1 : 1 ≤ r := by
      rw [hr]
      exact Real.one_le_sqrt.2 (by linarith)
    have h1 : Real.sqrt ((n : ℝ) * (2 * m + 1)) ≤ 7 / 4 * r := by
      calc Real.sqrt ((n : ℝ) * (2 * m + 1)) ≤ Real.sqrt ((7 / 4 * r) * (7 / 4 * r)) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = 7 / 4 * r := Real.sqrt_mul_self (by positivity)
    have ha : 2 * (m : ℝ) + 1 ≤ 3 * m := by linarith
    have hb : 2 * (t₀ : ℝ) + 1 ≤ 2 * n * τ := by nlinarith
    have hab : (2 * (m : ℝ) + 1) * (2 * (t₀ : ℝ) + 1) ≤ 3 * m * (2 * n * τ) :=
      mul_le_mul ha hb (by positivity) (by positivity)
    have h2 : Real.sqrt ((2 * (m : ℝ) + 1) * (((2 * t₀ : ℕ) : ℝ) + 1)) ≤ 5 / 2 * r := by
      calc Real.sqrt ((2 * (m : ℝ) + 1) * (((2 * t₀ : ℕ) : ℝ) + 1))
          ≤ Real.sqrt ((5 / 2 * r) * (5 / 2 * r)) := Real.sqrt_le_sqrt (by push_cast; nlinarith)
        _ = 5 / 2 * r := Real.sqrt_mul_self (by positivity)
    nlinarith

/-! ## LearnContraction -/

/-- **LearnContraction, adjacency array** [AL, Algorithm 4 and Lemma 18]: for a public partition
`P` and cap `M`, on inputs with `m` edges, one algorithm returns the crossing edges of `P` with
their weights, or `none` when there are more than `M` of them, for every valid neighbour order,
with error at most `1/16` and `arrayBudget n m (2M)` array queries. -/
theorem learnContraction_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v)
    (P : Finpartition (univ : Finset (Fin n))) (M m : ℕ) (hnb : ∀ x, IsNbrTable (G x) (nb x))
    (hm : ∀ x, (G x).edges.card = m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Option (Finset (Sym2 (Fin n) × ℚ))) W),
      ComputesWithErrorOn A (arrayBudget n m (2 * M))
        (fun x => arrayRead code (G x) (nb x)) (fun x => learnContraction (G x) P M) (1 / 16) := by
  classical
  let mk : Fin n → Fin n → C → Bool := fun v u _ => decide (¬ ∃ p ∈ P.parts, v ∈ p ∧ u ∈ p)
  refine alg_post_pad (exists_arcEnum_alg G nb code mk (2 * M) m hnb hm)
    (Option.map fun E => E.image fun t => (s(t.1, t.2.1), dec t.2.2)) (fun x => ?_) le_rfl
  have hD : ∀ a b, (a, b) ∈ markedArcs code mk (G x) ↔
      0 < (G x).w a b ∧ ¬ ∃ p ∈ P.parts, a ∈ p ∧ b ∈ p := by
    intro a b
    simp [markedArcs, mk]
  have hsymm : ∀ a b, (a, b) ∈ markedArcs code mk (G x) → (b, a) ∈ markedArcs code mk (G x) := by
    intro a b h
    rw [hD] at h ⊢
    refine ⟨by rw [(G x).symm]; exact h.1, ?_⟩
    rintro ⟨p, hp, hb, ha⟩
    exact h.2 ⟨p, hp, ha, hb⟩
  have hloop : ∀ a b, (a, b) ∈ markedArcs code mk (G x) → a ≠ b := by
    intro a b h hab
    subst hab
    rw [hD] at h
    simp [(G x).loopless] at h
  have himg : (markedArcs code mk (G x)).image (fun p => s(p.1, p.2))
      = crossingEdges (G x) P := by
    ext e
    induction e using Sym2.ind with
    | _ a b => rw [mk_mem_image_arcs _ hsymm, hD, mem_crossingEdges_mk]
  have hcard := card_arcs _ hsymm hloop
  rw [himg] at hcard
  unfold arcEnum learnContraction
  by_cases hc : (crossingEdges (G x) P).card ≤ M
  · have hc2 : (markedArcs code mk (G x)).card ≤ 2 * M := by omega
    simp only [hc, hc2, ↓reduceIte, Option.map_some, image_image]
    congr 1
    rw [← himg, image_image]
    refine image_congr fun p _ => ?_
    simp [hdec]
  · have hc2 : ¬ (markedArcs code mk (G x)).card ≤ 2 * M := by omega
    simp only [hc, hc2, ↓reduceIte, Option.map_none]

/-! ## Extreme weights -/

/-- **FindMaxWeight, adjacency array** [AL, Algorithm 5 and Lemma 18]: the largest weight, for
every valid neighbour order, with error at most `1/16` and `⌊8192 (1 + 24 n)⌋` array queries. -/
theorem findMaxWeight_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) ℚ W),
      ComputesWithErrorOn A ⌊8192 * (1 + 24 * (n : ℝ))⌋₊
        (fun x => arrayRead code (G x) (nb x)) (fun x => maxWeight (G x)) (1 / 16) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine alg_const _ 0 (fun x => ?_) _
    unfold maxWeight
    rw [dite_eq_right_iff]
    intro h
    obtain ⟨e, -⟩ := h
    induction e using Sym2.ind with
    | _ u v => exact u.elim0
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact alg_post_pad (exists_maxSlot_alg (fun x => arrayRead code (G x) (nb x)) (maxVal dec))
      id (fun x => maxFun_maxVal code dec (G x) (nb x) (hdec x) (hnb x)) le_rfl

/-- **The smallest positive weight, adjacency array** [AL, proof of Theorem 19]: for every valid
neighbour order, with error at most `1/16` and `⌊8192 (1 + 24 n)⌋` array queries. -/
theorem findMinWeight_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) ℚ W),
      ComputesWithErrorOn A ⌊8192 * (1 + 24 * (n : ℝ))⌋₊
        (fun x => arrayRead code (G x) (nb x)) (fun x => minWeight (G x)) (1 / 16) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine alg_const _ 0 (fun x => ?_) _
    unfold minWeight
    rw [dite_eq_right_iff]
    intro h
    obtain ⟨e, -⟩ := h
    induction e using Sym2.ind with
    | _ u v => exact u.elim0
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact alg_post_pad (exists_maxSlot_alg (fun x => arrayRead code (G x) (nb x)) (minVal dec))
      unMin (fun x => unMin_maxFun_minVal code dec (G x) (nb x) (hdec x) (hnb x)) le_rfl

/-! ## The degree stage -/

/-- The degree queries mark the vertices of nonzero degree. -/
def nzDegMark : Fin n → ArrayAnswer n C → Bool := fun _ a => decide (a ≠ Sum.inl 0)

/-- The degree recorded in a degree answer (`0` for a slot answer). -/
def ansDeg : ArrayAnswer n C → ℕ
  | .inl k => k
  | .inr _ => 0

/-- The degrees decoded from bounded enumeration of the nonzero degrees (all `0` on an
overflow). -/
def decDeg : Option (Finset (Fin n × ArrayAnswer n C)) → Fin n → ℕ
  | none => fun _ => 0
  | some R => fun v => ∑ p ∈ R, if p.1 = v then ansDeg p.2 else 0

/-- **The degree stage is correct when it does not overflow**: on the degree answers of `G`,
bounded enumeration of the nonzero degrees with cap `t ≥ 2 |E|` decodes to the degrees. -/
theorem decDeg_enum (G : WGraph (Fin n)) (nb : NbrTable n) (code : ℚ → C) {t : ℕ}
    (ht : 2 * G.edges.card ≤ t) :
    decDeg (enumUpTo nzDegMark t (arrayRead code G nb ∘ Sum.inl)) = G.deg := by
  have hx : (arrayRead code G nb ∘ Sum.inl : Fin n → ArrayAnswer n C)
      = fun v => Sum.inl (degAnswer G v) := rfl
  have hmk : ∀ v, nzDegMark v (Sum.inl (degAnswer G v) : ArrayAnswer n C)
      = decide (G.deg v ≠ 0) := by
    intro v
    simp [nzDegMark, degAnswer, Fin.ext_iff]
  have hM : markedSet nzDegMark (fun v => (Sum.inl (degAnswer G v) : ArrayAnswer n C))
      = univ.filter fun v => G.deg v ≠ 0 := by
    ext v
    simp [markedSet, hmk]
  have hcard : (markedSet nzDegMark
      (fun v => (Sum.inl (degAnswer G v) : ArrayAnswer n C))).card ≤ t := by
    rw [hM]
    refine le_trans ?_ ht
    rw [← WGraph.sum_deg_eq_two_mul, Finset.card_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with h0
    · exact Nat.one_le_iff_ne_zero.2 h0
    · exact Nat.zero_le _
  rw [hx]
  unfold enumUpTo
  rw [ite_eq_left hcard]
  funext v
  simp only [decDeg]
  rw [Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj hab).1)]
  rw [Finset.sum_ite_eq']
  rw [hM]
  by_cases h0 : G.deg v = 0
  · simp [h0]
  · simp [h0, ansDeg, degAnswer]

/-! ## The minimum star -/

/-- **Maximum finding with unequal costs, over any linear order of values**: subproblems of costs
`c p > 0` give their maximum at cost `16 √(∑ c p²)` (the library's weighted scan dual, with the
values recoded into their finite range). -/
private lemma hasDual_maxFun_weighted {P ι σ A : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [DecidableEq A] [LinearOrder A]
    {g : P → (ι → σ) → A} {c : P → ℝ} (hc : ∀ p, 0 < c p) (hg : ∀ p, HasDual (g p) (c p)) :
    HasDual (fun x => maxFun fun p => g p x) (16 * Real.sqrt (∑ p, c p * c p)) := by
  classical
  set S : Finset A := univ.image (fun q : P × (ι → σ) => g q.1 q.2) with hS
  have hmem : ∀ p x, g p x ∈ S := fun p x => mem_image_of_mem _ (mem_univ (p, x))
  let g₀ : P → (ι → σ) → {a // a ∈ S} := fun p x => ⟨g p x, hmem p x⟩
  have hstrict : StrictMono (fun a : {a // a ∈ S} => (a : A)) := fun _ _ hab => hab
  have hcoe : ∀ x : ι → σ,
      ((maxFun fun p => g₀ p x : {a // a ∈ S}) : A) = maxFun fun p => g p x :=
    fun x => (maxFun_strictMono hstrict fun p => g₀ p x).symm
  obtain ⟨Q, hQ⟩ := exists_maxFun_dual_isWeightedCostLe (ι := P) (A := {a // a ∈ S}) c hc
  have hbase : HasDual (fun x => maxFun fun p => g₀ p x) (16 * costNorm c) :=
    HasWeightedDual.composeShared (hasWeightedDual_of_dualPair Q hQ) (fun p => (hc p).le)
      fun p => (hg p).ofKer fun x y => by simp [g₀, Subtype.ext_iff]
  refine hbase.ofKer fun x y => ⟨fun hxy => ?_, fun hxy => Subtype.ext ?_⟩
  · rw [← hcoe x, ← hcoe y, hxy]
  · rw [hcoe x, hcoe y, hxy]

/-- The first `d` slots of a list. -/
private abbrev Low (n d : ℕ) := {i : Fin n // (i : ℕ) < d}

private lemma card_low {d : ℕ} (hd : d ≤ n) : Fintype.card (Low n d) = d := by
  rw [Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hd]

/-- The weighted degree of `v` read from the first `d` slots of its list. -/
private def slotSum (dec : C → ℚ) (v : Fin n) (d : ℕ) (x : ArrayQuery n → ArrayAnswer n C) : ℚ :=
  ∑ i : Low n d, maxVal dec (x (Sum.inr (v, i.1)))

/-- The value of `v` in minimum finding under the degrees `d`: its weighted degree read from its
first `d v` slots, then its label, in the dual lexicographic order. -/
private def starVal (dec : C → ℚ) (d : Fin n → ℕ) (v : Fin n)
    (x : ArrayQuery n → ArrayAnswer n C) : (Lex (ℚ × Fin n))ᵒᵈ :=
  OrderDual.toDual (toLex (slotSum dec v (d v) x, v))

/-- Evaluating a vertex reads its first `d v` slots: cost `2 d v`. -/
private lemma hasDual_starVal (dec : C → ℚ) (d : Fin n → ℕ) (v : Fin n) (hd : d v ≤ n) :
    HasDual (starVal dec d v) (2 * (d v : ℝ)) := by
  have he : Function.Injective (fun i : Low n (d v) => (Sum.inr (v, i.1) : ArrayQuery n)) :=
    fun i j h => Subtype.ext (Prod.mk.inj (Sum.inr_injective h)).2
  have h := (hasDual_two_mul_card (ι := Low n (d v)) (σ := ArrayAnswer n C)
    fun z => OrderDual.toDual (toLex (∑ i, maxVal dec (z i), v))).pullback he
  rw [card_low hd] at h
  exact h.ofEq fun x => rfl

/-- **The branch after the degree stage**: when the decoded degrees `d` are all in `[1, n]` and
sum to at most `2m`, maximum finding over the vertices valued by `starVal`; otherwise a constant. -/
private noncomputable def starBranch [Nonempty (Fin n)] (dec : C → ℚ) (m : ℕ) (v₀ : Fin n)
    (δ : Option (Finset (Fin n × ArrayAnswer n C))) (x : ArrayQuery n → ArrayAnswer n C) :
    (Lex (ℚ × Fin n))ᵒᵈ :=
  if (∀ v, 1 ≤ decDeg δ v ∧ decDeg δ v ≤ n) ∧ ∑ v, decDeg δ v ≤ 2 * m then
    maxFun fun v => starVal dec (decDeg δ) v x
  else OrderDual.toDual (toLex (0, v₀))

/-- Every branch costs at most `32 √(2mn)`: the weighted maximum finding with vertex costs
`2 d v` costs `32 √(∑ d v²) ≤ 32 √(n ∑ d v) ≤ 32 √(2mn)`. -/
private lemma hasDual_starBranch [Nonempty (Fin n)] (dec : C → ℚ) (m : ℕ) (v₀ : Fin n)
    (δ : Option (Finset (Fin n × ArrayAnswer n C))) :
    HasDual (starBranch dec m v₀ δ) (32 * Real.sqrt (2 * m * n)) := by
  by_cases hok : (∀ v, 1 ≤ decDeg δ v ∧ decDeg δ v ≤ n) ∧ ∑ v, decDeg δ v ≤ 2 * m
  · set d := decDeg δ with hd
    have hw := hasDual_maxFun_weighted (g := fun v => starVal dec d v)
      (c := fun v => 2 * (d v : ℝ)) (fun v => by
        have : (1 : ℝ) ≤ d v := by exact_mod_cast (hok.1 v).1
        linarith) (fun v => hasDual_starVal dec d v (hok.1 v).2)
    refine (hw.ofEq fun x => ?_).mono ?_
    · simp only [starBranch, ← hd]
      exact (ite_eq_left hok).symm
    · have hsum : ∑ v, (2 * (d v : ℝ)) * (2 * d v) ≤ 4 * (2 * m * n) := by
        calc ∑ v, (2 * (d v : ℝ)) * (2 * d v) ≤ ∑ v, 4 * (n : ℝ) * d v :=
              sum_le_sum fun v _ => by
                have h1 : (d v : ℝ) ≤ n := by exact_mod_cast (hok.1 v).2
                have h0 : (0 : ℝ) ≤ d v := Nat.cast_nonneg _
                nlinarith
          _ = 4 * n * ∑ v, (d v : ℝ) := by rw [mul_sum]
          _ ≤ 4 * n * (2 * m) := by
              gcongr
              exact_mod_cast hok.2
          _ = 4 * (2 * m * n) := by ring
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      have hle := Real.sqrt_le_sqrt hsum
      rw [Real.sqrt_mul (by norm_num), h4] at hle
      linarith
  · refine (hasDual_const fun x y => ?_).mono (by positivity)
    simp only [starBranch, hok, ite_false]

/-- A weighted degree is `0` exactly at the vertices of degree `0`. -/
private lemma cutWeight_singleton_eq_zero_iff (G : WGraph (Fin n)) (v : Fin n) :
    cutWeight G {v} = 0 ↔ G.deg v = 0 := by
  rw [cutWeight, sum_singleton, Finset.sum_eq_zero_iff_of_nonneg (fun u _ => G.nonneg v u),
    WGraph.deg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [WGraph.nbrs, mem_filter, mem_univ, true_and, mem_compl, mem_singleton]
  constructor
  · intro h u hu
    by_cases huv : u = v
    · subst huv
      rw [G.loopless] at hu
      exact lt_irrefl _ hu
    · rw [h u huv] at hu
      exact lt_irrefl _ hu
  · intro h u _
    exact le_antisymm (not_lt.1 (h u)) (G.nonneg v u)

/-- With an isolated vertex, the minimum star is `0` at the least isolated vertex. -/
private lemma starMin_of_isolated (G : WGraph (Fin n)) {v₀ : Fin n} (h0 : G.deg v₀ = 0)
    (hleast : ∀ u, G.deg u = 0 → v₀ ≤ u) : starMin G = some (0, v₀) := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨v₀, mem_univ _⟩
  have hc0 : cutWeight G {v₀} = 0 := (cutWeight_singleton_eq_zero_iff G v₀).2 h0
  have hmin0 : minStar G = 0 := by
    rw [minStar, dite_eq_left hne]
    refine le_antisymm ?_ (le_inf' hne _ fun u _ => cutWeight_nonneg G _)
    rw [← hc0]
    exact inf'_le _ (mem_univ v₀)
  obtain ⟨v, hv, hcw⟩ := starMin_spec G v₀.pos
  have hvz : G.deg v = 0 := (cutWeight_singleton_eq_zero_iff G v).1 (hcw.trans hmin0)
  have h1 : v₀ ≤ v := hleast v hvz
  have h2 : v ≤ v₀ := starMin_least G hv (hc0.trans hmin0.symm)
  rw [hv, hmin0, le_antisymm h2 h1]

/-- On a valid table, the first `deg v` slots of `v` carry its weighted degree. -/
private lemma slotSum_deg (code : ℚ → C) (dec : C → ℚ) (G : WGraph (Fin n)) (nb : NbrTable n)
    (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v) (hnb : IsNbrTable G nb) (v : Fin n) :
    slotSum dec v (G.deg v) (arrayRead code G nb) = cutWeight G {v} := by
  classical
  set f : Fin n → ℚ := fun i => maxVal dec (arrayRead code G nb (Sum.inr (v, i))) with hf
  have hfv : ∀ i, f i = (nb v i).elim 0 fun u => G.w v u := by
    intro i
    simp only [hf, arrayRead_inr]
    cases nb v i with
    | none => rfl
    | some u => simp [maxVal, hdec]
  have hsome : ∀ i, f i ≠ 0 → ∃ u, nb v i = some u := by
    intro i hi
    rw [hfv] at hi
    cases h : nb v i with
    | none => rw [h] at hi; exact absurd rfl hi
    | some u => exact ⟨u, rfl⟩
  have h1 : slotSum dec v (G.deg v) (arrayRead code G nb)
      = ∑ i ∈ univ.filter fun i : Fin n => (i : ℕ) < G.deg v, f i :=
    (Finset.sum_subtype _ (fun i => by simp) f).symm
  have h2 : ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < G.deg v), f i = ∑ i, f i := by
    refine Finset.sum_filter_of_ne fun i _ hi => ?_
    obtain ⟨u, hu⟩ := hsome i hi
    exact (hnb.isSome_iff v i).1 (by rw [hu]; rfl)
  have hmem : ∀ i u, nb v i = some u → 0 < G.w v u := by
    intro i u hu
    have := hnb.mem_nbrs v i u hu
    simpa [WGraph.nbrs] using this
  have h3 : ∑ i, f i = ∑ u ∈ ({v}ᶜ : Finset (Fin n)), G.w v u := by
    refine Finset.sum_bij_ne_zero (fun i _ _ => (nb v i).getD v) ?_ ?_ ?_ ?_
    · intro i _ hi
      obtain ⟨u, hu⟩ := hsome i hi
      rw [hu, Option.getD_some, mem_compl, mem_singleton]
      rintro rfl
      have := hmem i u hu
      rw [G.loopless] at this
      exact lt_irrefl _ this
    · intro i₁ _ hi₁ i₂ _ hi₂ heq
      obtain ⟨u₁, hu₁⟩ := hsome i₁ hi₁
      obtain ⟨u₂, hu₂⟩ := hsome i₂ hi₂
      rw [hu₁, hu₂, Option.getD_some, Option.getD_some] at heq
      subst heq
      exact hnb.injective v i₁ i₂ u₁ hu₁ hu₂
    · intro u _ hu
      have hpos : 0 < G.w v u := lt_of_le_of_ne (G.nonneg v u) (Ne.symm hu)
      obtain ⟨i, hi⟩ := hnb.surjective v u (by simpa [WGraph.nbrs] using hpos)
      refine ⟨i, mem_univ _, ?_, ?_⟩
      · rw [hfv, hi]
        exact hpos.ne'
      · rw [hi, Option.getD_some]
    · intro i _ hi
      obtain ⟨u, hu⟩ := hsome i hi
      rw [hfv, hu, Option.getD_some]
      rfl
  rw [h1, h2, h3, cutWeight, sum_singleton]

/-- The least vertex of degree `0` under the degrees `d`, if any. -/
private def leastZero (d : Fin n → ℕ) : Option (Fin n) :=
  if h : (univ.filter fun v => d v = 0).Nonempty then some ((univ.filter fun v => d v = 0).min' h)
  else none

set_option synthInstance.maxSize 1024 in
/-- **FindMinStar, adjacency array** [AL, Algorithm 1 and Lemma 18]: for graphs with `m` edges
(public), the least weighted degree with the least vertex attaining it (`starMin`), for every
valid neighbour order, with error at most `1/16` and `⌊8192 (1 + 40 √(n (2m + 1)))⌋` array
queries. -/
theorem findMinStar_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Option (ℚ × Fin n)) W),
      ComputesWithErrorOn A ⌊8192 * (1 + 40 * Real.sqrt ((n : ℝ) * (2 * m + 1)))⌋₊
        (fun x => arrayRead code (G x) (nb x)) (fun x => starMin (G x)) (1 / 16) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact alg_const _ none (fun x => by simp [starMin]) _
  let _ : DecidableEq X := Classical.decEq X
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Lex (ℚ × Fin n))ᵒᵈ := ⟨OrderDual.toDual (toLex (0, ⟨0, hn⟩))⟩
  -- the descriptor: bounded enumeration of the nonzero degrees
  let D : (ArrayQuery n → ArrayAnswer n C) → Option (Finset (Fin n × ArrayAnswer n C)) :=
    fun x => enumUpTo nzDegMark (2 * m) (fun v => x (Sum.inl v))
  have hD : HasDual D (8 * Real.sqrt ((n : ℝ) * (2 * m + 1))) := by
    have h := (hasDual_enumUpTo (ι := Fin n) (σ := ArrayAnswer n C) nzDegMark (2 * m)).pullback
      (Sum.inl_injective : Function.Injective (Sum.inl : Fin n → ArrayQuery n))
    rw [Fintype.card_fin] at h
    push_cast at h
    exact h.ofEq fun x => rfl
  have hJ := (HasDual.adaptiveCall hD (hasDual_starBranch dec m ⟨0, hn⟩)).restrictToOn
    (fun x => arrayRead code (G x) (nb x))
  refine alg_post_pad (exists_alg_of_hasDualOn hJ (by positivity))
    (fun p => (leastZero (decDeg p.1)).elim (some (ofLex (OrderDual.ofDual p.2)))
      fun v => some (0, v)) (fun x => ?_) ?_
  · have hdeg : decDeg (D (arrayRead code (G x) (nb x))) = (G x).deg :=
      decDeg_enum (G x) (nb x) code (by rw [hm x])
    simp only [starBranch, hdeg]
    unfold leastZero
    by_cases hz : (univ.filter fun v => (G x).deg v = 0).Nonempty
    · rw [dite_eq_left hz]
      refine (starMin_of_isolated (G x) ?_ fun u hu => min'_le _ _ ?_).symm
      · have := min'_mem _ hz
        simpa using this
      · simpa using hu
    · rw [dite_eq_right hz]
      have hpos : ∀ v, (G x).deg v ≠ 0 := fun v h0 => hz ⟨v, by simpa using h0⟩
      have hok : (∀ v, 1 ≤ (G x).deg v ∧ (G x).deg v ≤ n) ∧ ∑ v, (G x).deg v ≤ 2 * m :=
        ⟨fun v => ⟨Nat.one_le_iff_ne_zero.2 (hpos v), Nat.lt_succ_iff.1 ((G x).deg_lt_succ v)⟩,
          by rw [WGraph.sum_deg_eq_two_mul, hm x]⟩
      rw [ite_eq_left hok]
      have hval : ∀ v, starVal dec (G x).deg v (arrayRead code (G x) (nb x))
          = OrderDual.toDual (toLex (cutWeight (G x) {v}, v)) := by
        intro v
        rw [starVal, slotSum_deg code dec (G x) (nb x) (hdec x) (hnb x)]
      have hne : (univ : Finset (Fin n)).Nonempty := univ_nonempty
      have hmf : (maxFun fun v => starVal dec (G x).deg v (arrayRead code (G x) (nb x)))
          = OrderDual.toDual (univ.inf' hne fun v => toLex (cutWeight (G x) {v}, v)) := by
        rw [maxFun_eq_iff]
        obtain ⟨v, -, hv⟩ := exists_mem_eq_inf' hne fun v => toLex (cutWeight (G x) {v}, v)
        refine ⟨⟨v, by rw [hval, hv]⟩, fun u => ?_⟩
        rw [hval, OrderDual.toDual_le_toDual]
        exact inf'_le _ (mem_univ u)
      rw [hmf, starMin, dite_eq_left hne]
      rfl
  · apply Nat.floor_le_floor
    have hs : Real.sqrt (2 * m * n) ≤ Real.sqrt ((n : ℝ) * (2 * m + 1)) :=
      Real.sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    nlinarith

end Upper

end QuantumQueryProblems.MinimumCut
